import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s32063 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864790088797028363) (lf 90117) (lf 90117)) (node (lf 1044936280432230536) (lf 98963563135028) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 6375989319) (lf 8412724223781565628506) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 828750302432985110) (lf 8121147479) (lf 8121147479))) (node (node (lf 385041) (lf 1026938369496236043) (lf 385041) (lf 385041)) (node (lf 169328347856916) (lf 954868679756480566) (lf 169328347856916) (lf 169328347856916)) (node (lf 136354475983060) (lf 1103472078591655956) (lf 136354475983060) (lf 136354475983060)) (node (lf 3350935) (lf 891813892027105312) (lf 3350935) (lf 3350935))) (node (node (lf 1270046982567772170) (lf 105560632983576) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 17114341567) (lf 9371864826031473524794) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 134703329247300) (lf 15504023779) (lf 15504023779)) (node (lf 3309873) (lf 1044957171689521246) (lf 3309873) (lf 3309873))) (node (node (lf 12013838499) (lf 7084387488397454164012) (lf 12013838499) (lf 12013838499)) (node (lf 125908377247941) (lf 8412679180088710447180) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712016103) (lf 6051207673089068548108) (lf 16712016103) (lf 16712016103)) (lf 3490145))) (node (node (node (lf 1597603) (lf 117653515976715) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 7896125296833490157620) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 9150612004428334268512) (lf 5704933395) (lf 5704933395)) (node (lf 206716307161192) (lf 882806692101259286) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 82209907429036952849055752) (lf 1144037459110920203) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 34638307581975) (lf 1117004865827602486) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 1103490770423824406) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 936849888569327652) (lf 3293453) (lf 3293453))) (node (node (lf 12684845205) (lf 1144030862041055256) (lf 12684845205) (lf 12684845205)) (node (lf 106115557171377) (lf 1035930176393625658) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047258149) (lf 1103512763877933126) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 7674755370644922777670) (lf 3506491) (lf 3506491))) (node (node (lf 11611185315) (lf 7896125292435443646508) (lf 11611185315) (lf 11611185315)) (node (lf 14027382981) (lf 9371972922318135263308) (lf 14027382981) (lf 14027382981)) (node (lf 925741) (lf 828753600296828940) (lf 925741) (lf 925741)) (lf 3424627))) (node (node (node (lf 10000375941) (lf 102262098051083) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 8412679166894570913844) (lf 7449485359) (lf 7449485359)) (node (lf 186922681647124) (lf 9372063008604333998182) (lf 186922681647124) (lf 186922681647124)) (node (lf 1810621) (lf 8191264178321450680342) (lf 1810621) (lf 1810621))) (node (node (lf 1220629) (lf 918828887084204056) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629402) (lf 1008926169741606966) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364418639) (lf 1103473179177041956) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408153) (lf 1071957877524906022) (lf 3408153) (lf 3408153))) (node (node (lf 1319067) (lf 1035953265466703896) (lf 1319067) (lf 1319067)) (node (lf 13356277955) (lf 954868681635692608) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365639) (lf 7305586267904576503816) (lf 61029808365639) (lf 61029808365639)) (lf 3227975)) (node (node (lf 1368103) (lf 8412679162496524402732) (lf 1368103) (lf 1368103)) (node (lf 50033081278531) (lf 9150566961834990714964) (lf 50033081278531) (lf 50033081278531)) (node (lf 7584211049) (lf 7453367388276404027404) (lf 7584211049) (lf 7584211049)) (lf 3441023))) (node (node (node (lf 1188963496839159814) (lf 1008918473160097803) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11216124835161333661712) (lf 9150620987438333214772) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14967038151) (lf 1103496267042521096) (lf 14967038151) (lf 14967038151)) (node (lf 1148553160883421374) (lf 8781415875692177211418) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1237015) (lf 117653515976728) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 136347495825462) (lf 12953559213) (lf 12953559213)) (node (lf 15101321425) (lf 1103509463195516966) (lf 15101321425) (lf 15101321425)) (node (lf 3227941) (lf 8781541988576371720240) (lf 3227941) (lf 3227941))) (node (node (lf 1297071879269580816) (lf 8264952087519248678956) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 11953868503918561476612) (lf 9371972915721065496640) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8781695141208057757862) (lf 5534689831825006821388) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539285)) (node (node (lf 15637815463) (lf 1026915280557473836) (lf 15637815463) (lf 15637815463)) (node (lf 5436448781) (lf 9150566962934502342742) (lf 5436448781) (lf 5436448781)) (node (lf 2007251) (lf 7674593213570546450452) (lf 2007251) (lf 2007251)) (lf 810742494416699403)))) (node (node (node (node (lf 155659) (lf 981883680853491723) (lf 155659) (lf 155659)) (node (lf 10994466657705893576714) (lf 8043618184630142189620) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62128917192783) (lf 8486529214475047567450) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800631) (lf 6493992586751244533782) (lf 8523800631) (lf 8523800631))) (node (node (lf 647175) (lf 117655261069323) (lf 647175) (lf 647175)) (node (lf 101716973740197) (lf 1026926274868150326) (lf 101716973740197) (lf 101716973740197)) (node (lf 1558297154224275530) (lf 1103486372243030036) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3547567) (lf 7674701306558673305632) (lf 3547567) (lf 3547567))) (node (node (lf 1532059) (lf 981896874993221656) (lf 1532059) (lf 1532059)) (node (lf 35738356162593) (lf 9371900854828492554298) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892579) (lf 134705074077790) (lf 1892579) (lf 1892579)) (node (lf 3424565) (lf 8191237178713918963774) (lf 3424565) (lf 3424565))) (node (node (lf 15235080355) (lf 8264979109117012951084) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172895966150788) (lf 8265123241897275113548) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908965) (lf 7305586270103599759372) (lf 1908965) (lf 1908965)) (lf 3457383))) (node (node (node (lf 1409359877) (lf 126450682740747) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 8486421107193269551156) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 9371981940512506298464) (lf 14430150867) (lf 14430150867)) (node (lf 17249018103) (lf 1044936278686892054) (lf 17249018103) (lf 17249018103))) (node (node (lf 5570207763) (lf 1117018059967332363) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578662) (lf 1026937269984591926) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843421) (lf 1103478676064174106) (lf 1843421) (lf 1843421)) (node (lf 3244303) (lf 8191210142822503530532) (lf 3244303) (lf 3244303))) (node (node (lf 12684894357) (lf 1035945568885194776) (lf 12684894357) (lf 12684894357)) (node (lf 141300197695649) (lf 1144016568390123578) (lf 141300197695649) (lf 141300197695649)) (node (lf 125909316706469) (lf 1103509466014089296) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375425) (lf 8781587036667273412678) (lf 3375425) (lf 3375425))) (node (node (lf 125905692565667) (lf 8486421102795223040044) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077639) (lf 1144026463994773580) (lf 15638077639) (lf 15638077639)) (node (lf 1957999) (lf 7453250294686092181516) (lf 1957999) (lf 1957999)) (lf 3375481))) (node (node (node (lf 13221666949) (lf 954868679756480523) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 8412697181293080428596) (lf 4228243495) (lf 4228243495)) (node (lf 14295916693) (lf 1103464381204840456) (lf 14295916693) (lf 14295916693)) (node (lf 1720444884563640414) (lf 6272613645666841002010) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 46732801155093) (lf 1008900880973791256) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399648939) (lf 1117012562409111606) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101321435) (lf 1103489671851704356) (lf 15101321435) (lf 15101321435)) (node (lf 3195163) (lf 8560289140584953397286) (lf 3195163) (lf 3195163))) (node (node (lf 1269911) (lf 126451354222616) (lf 1269911) (lf 1269911)) (node (lf 13624729795) (lf 963875880890449984) (lf 13624729795) (lf 13624729795)) (node (lf 108203214755541699262988326) (lf 6272631650169745866760) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3162443)) (node (node (lf 10847144907794593103878) (lf 9371909854331165917228) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221763) (lf 1026937270790029396) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856913457) (lf 8191264172823892541452) (lf 62129856913457) (lf 62129856913457)) (lf 3624075275))) (node (node (node (lf 352267) (lf 112157702848523) (lf 352267) (lf 352267)) (node (lf 3691421747) (lf 864793387331960886) (lf 3691421747) (lf 3691421747)) (node (lf 16577650839) (lf 1103464381473275916) (lf 16577650839) (lf 16577650839)) (node (lf 17249018081) (lf 1044936278955327514) (lf 17249018081) (lf 17249018081))) (node (node (lf 10256777044238822162438) (lf 126450682740760) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548461) (lf 7822284280641524072506) (lf 1548461) (lf 1548461)) (node (lf 15101305041) (lf 1103490771766001706) (lf 15101305041) (lf 15101305041)) (node (lf 3260711) (lf 936853188446388286) (lf 3260711) (lf 3260711))) (node (node (lf 1843361) (lf 9371756731943835041836) (lf 1843361) (lf 1843361)) (node (lf 13758931139) (lf 1116998268758130752) (lf 13758931139) (lf 13758931139)) (node (lf 1908841) (lf 6124985642184786214924) (lf 1908841) (lf 1908841)) (lf 3490135)) (node (node (lf 11879620745) (lf 9150620983040286703660) (lf 11879620745) (lf 11879620745)) (node (lf 114912724033677) (lf 9150593984532266614870) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023603) (lf 891813891221798932) (lf 2023603) (lf 2023603)) (lf 918828887084204043)))) (node (node (node (node (lf 548883) (lf 98963563118603) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 7527136372163099492404) (lf 12550758563) (lf 12550758563)) (node (lf 12396716465226540220432) (lf 1035947768579670106) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 17114800375) (lf 828753600967917590) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473613) (lf 1026940568519524363) (lf 3288473613) (lf 3288473613)) (node (lf 101716973625493) (lf 1144019866924613686) (lf 101716973625493) (lf 101716973625493)) (node (lf 12765570287405265141786) (lf 1103509461987557396) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227913) (lf 8191291205416773091360) (lf 3227913) (lf 3227913))) (node (node (lf 14698373275) (lf 112157702848536) (lf 14698373275) (lf 14698373275)) (node (lf 175926222913568) (lf 8412697184591615311930) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859747) (lf 1103509464806129726) (lf 1859747) (lf 1859747)) (node (lf 3359031) (lf 8560181067388035842110) (lf 3359031) (lf 3359031))) (node (node (lf 1351717) (lf 9371783753541599313964) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 9371927886321861476428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040681643) (lf 6272586616372495335436) (lf 16040681643) (lf 16040681643)) (lf 3309929))) (node (node (node (lf 2483134469) (lf 864793387331960843) (lf 2483134469) (lf 2483134469)) (node (lf 103915460010125) (lf 8043735278220454035508) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698602707) (lf 1035953266137808996) (lf 14698602707) (lf 14698602707)) (node (lf 17249018041) (lf 8781505945485701529622) (lf 17249018041) (lf 17249018041))) (node (node (lf 10403094675) (lf 1144040757645852683) (lf 10403094675) (lf 10403094675)) (node (lf 12953526453) (lf 1144030862041055286) (lf 12953526453) (lf 12953526453)) (node (lf 1826911) (lf 1103473178908606496) (lf 1826911) (lf 1826911)) (node (lf 3490065) (lf 828759099599880230) (lf 3490065) (lf 3490065))) (node (node (lf 12684796045) (lf 1008926169741606936) (lf 12684796045) (lf 12684796045)) (node (lf 9445602264933595480224) (lf 8043699256020504772672) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099004218327990436) (lf 5460866824533992112136) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522881) (lf 8781695136252470034526) (lf 3522881) (lf 3522881))) (node (node (lf 15369347237) (lf 7896161321232462676012) (lf 15369347237) (lf 15369347237)) (node (lf 15638077637) (lf 8412679184486756958292) (lf 15638077637) (lf 15638077637)) (node (lf 69826438291535) (lf 8560081960708442816524) (lf 69826438291535) (lf 69826438291535)) (lf 3506553))) (node (node (node (lf 188423) (lf 1026926274868150283) (lf 188423) (lf 188423)) (node (lf 35737416622125) (lf 8412724202890844700724) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 1103473177297993736) (lf 1761367) (lf 1761367)) (node (lf 141304358887647) (lf 6494019610548032061466) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10182981059645083369476) (lf 1144008871808172056) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 855787295844221082) (lf 1144037459110920246) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17114587355) (lf 1103512761596231716) (lf 17114587355) (lf 17114587355)) (node (lf 3178785) (lf 1044936280029069354) (lf 3178785) (lf 3178785))) (node (node (lf 1826967) (lf 139646433361944) (lf 1826967) (lf 1826967)) (node (lf 15235375299) (lf 8486484164185122619456) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 855785093397463048) (lf 131407143526567) (lf 131407143526567)) (lf 3211601)) (node (node (lf 15503515811) (lf 981879284283686956) (lf 15503515811) (lf 15503515811)) (node (lf 119860459299010) (lf 9150621005030519259220) (lf 119860459299010) (lf 119860459299010)) (node (lf 7583965233) (lf 7674521155976508391444) (lf 7583965233) (lf 7583965233)) (lf 116553869885451))) (node (node (node (lf 9887797105876965343236) (lf 981901273039798283) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550840499) (lf 981886979388424246) (lf 12550840499) (lf 12550840499)) (node (lf 16711868629) (lf 1103478675124649996) (lf 16711868629) (lf 16711868629)) (node (lf 3162371) (lf 7674755346455666966554) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768329) (lf 918836583665713176) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823350956091) (lf 864793390553235514) (lf 69823350956091) (lf 69823350956091)) (node (lf 17248821409) (lf 1103489672657010736) (lf 17248821409) (lf 17248821409)) (node (lf 3195179) (lf 909835988728627270) (lf 3195179) (lf 3195179))) (node (node (lf 2885984291) (lf 954857684640120876) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 8043735291414593568844) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 7010429357724455305228) (lf 66528037642341) (lf 66528037642341)) (lf 3440987)) (node (node (lf 12416589961) (lf 837768490630168628) (lf 12416589961) (lf 12416589961)) (node (lf 990906280989720716) (lf 9150611998930776129622) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1108019663920054450) (lf 7674728321559367811092) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1026915279751708683)))) (node (node (node (node (lf 1335429) (lf 105557411676171) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 8486367063997741006900) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1144034160576168026) (lf 1728595) (lf 1728595)) (node (lf 17114783959) (lf 7674611229068567592982) (lf 17114783959) (lf 17114783959))) (node (node (lf 5435957257) (lf 1144034160575987723) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424645268) (lf 1008918473160097846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999920078253801626) (lf 1103473178237517846) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178765) (lf 8560081973902582349860) (lf 3178765) (lf 3178765))) (node (node (lf 10805797005) (lf 981901273039798296) (lf 10805797005) (lf 10805797005)) (node (lf 106115691389089) (lf 8486529196882861523002) (lf 106115691389089) (lf 106115691389089)) (node (lf 6778806341) (lf 1103492972668338246) (lf 6778806341) (lf 6778806341)) (node (lf 3522871) (lf 8560289153779092930622) (lf 3522871) (lf 3522871))) (node (node (lf 55528894275589) (lf 8412580083304722071596) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503777987) (lf 9371954907919625748556) (lf 15503777987) (lf 15503777987)) (node (lf 15973564586) (lf 8781343810401557757964) (lf 15973564586) (lf 15973564586)) (lf 3342703))) (node (node (node (lf 4630814725) (lf 981886979388424203) (lf 4630814725) (lf 4630814725)) (node (lf 846773498580074636) (lf 9150539922645040398388) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 1144039658134306916) (lf 14698569875) (lf 14698569875)) (node (lf 2105565) (lf 8191246163922941165590) (lf 2105565) (lf 2105565))) (node (node (lf 14161207443) (lf 1144050653250650123) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261812) (lf 1035945568885194806) (lf 136352328261812) (lf 136352328261812)) (node (lf 69825498701911) (lf 1103489671583268896) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211543) (lf 909828290939273254) (lf 3211543) (lf 3211543))) (node (node (lf 990895282853200020) (lf 1144034160575987736) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 4765294659) (lf 9371864829330008408128) (lf 4765294659) (lf 4765294659)) (node (lf 57731273482279) (lf 7453115184498247565320) (lf 57731273482279) (lf 57731273482279)) (lf 3227973)) (node (node (lf 99517413499013) (lf 954857686519414828) (lf 99517413499013) (lf 99517413499013)) (node (lf 1712265) (lf 8265123246295321624660) (lf 1712265) (lf 1712265)) (node (lf 110621361578709332299202606) (lf 7305766414088694906892) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 954875276826345483) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11215908654132681342992) (lf 1026919678603984948) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672278) (lf 1103486371437723656) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140203773386943) (lf 7453250302382673575962) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12147925125) (lf 1144013269854748696) (lf 12147925125) (lf 12147925125)) (node (lf 12685107381) (lf 1144039658134208566) (lf 12685107381) (lf 12685107381)) (node (lf 53332689952801) (lf 1103489671985922086) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326241) (lf 891813893100847152) (lf 3326241) (lf 3326241))) (node (node (lf 35736342700049) (lf 7527082324569524437036) (lf 35736342700049) (lf 35736342700049)) (node (lf 55531042021443) (lf 1008911877164236864) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 1044936277747367944) (lf 131407143297191) (lf 131407143297191)) (lf 3375445)) (node (node (lf 11208532105) (lf 8486511174787770613804) (lf 11208532105) (lf 11208532105)) (node (lf 5167996997) (lf 8265123247394833252438) (lf 5167996997) (lf 5167996997)) (node (lf 679987) (lf 6272631656766815633428) (lf 679987) (lf 679987)) (lf 126450682494987))) (node (node (node (lf 13758472325) (lf 116555749425163) (lf 13758472325) (lf 13758472325)) (node (lf 12550824083) (lf 102262098051126) (lf 12550824083) (lf 12550824083)) (node (lf 1843413) (lf 1103496267310956556) (lf 1843413) (lf 1843413)) (node (lf 3252619) (lf 828752502127362080) (lf 3252619) (lf 3252619))) (node (node (lf 1261025489527685128) (lf 918839882200645656) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 69823216672815) (lf 8043699252721969889338) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913040483) (lf 1103503966308384816) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 936859785516154954) (lf 3178801) (lf 3178801))) (node (node (lf 6644097059) (lf 1026915279751790636) (lf 6644097059) (lf 6644097059)) (node (lf 13758931077) (lf 9150539935839179931724) (lf 13758931077) (lf 13758931077)) (node (lf 1621361844068098148) (lf 7674512144379207122956) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3318163)) (node (node (lf 828759099600830600) (lf 963869282075590708) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449747535) (lf 9371981935014948159574) (lf 7449747535) (lf 7449747535)) (node (lf 2007221) (lf 7674755343157132083220) (lf 2007221) (lf 2007221)) (lf 1116987273641295883))))) (node (node (node (node (node (lf 155653) (lf 918833285130780683) (lf 155653) (lf 155653)) (node (lf 1044936280432214152) (lf 1144013269854765108) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 7449731143) (lf 8486511200076538052698) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 7305631311597431685142) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 1035945568885194759) (lf 647185) (lf 647185)) (node (lf 1387137825643986964) (lf 963875879145439286) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 1103473178103300116) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 936849888300892192) (lf 3449251) (lf 3449251))) (node (node (lf 1270064574753816586) (lf 1144019866924613656) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 17114325179) (lf 8043735281518988918842) (lf 17114325179) (lf 17114325179)) (node (lf 1876195) (lf 134703463465030) (lf 1876195) (lf 1876195)) (node (lf 3326257) (lf 1071978769453793374) (lf 3326257) (lf 3326257))) (node (node (lf 15235063971) (lf 7527109346167288709164) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289221) (lf 963882477960216652) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908967) (lf 6272568601973985820684) (lf 1908967) (lf 1908967)) (lf 3514795))) (node (node (node (lf 106663500726404) (lf 119852807667723) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288703013) (lf 8043699249423435006004) (lf 3288703013) (lf 3288703013)) (node (lf 6107619411) (lf 9371972933313251541088) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161192) (lf 891813891356016662) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1204243) (lf 1035953265466703883) (lf 1204243) (lf 1204243)) (node (lf 65425170161687) (lf 1144026463994478646) (lf 65425170161687) (lf 65425170161687)) (node (lf 1810651) (lf 1103492969447112726) (lf 1810651) (lf 1810651)) (node (lf 3326221) (lf 999900283352629284) (lf 3326221) (lf 3326221))) (node (node (lf 12684845197) (lf 981902372551442456) (lf 12684845197) (lf 12684845197)) (node (lf 106115557171361) (lf 9150620990736868098106) (lf 106115557171361) (lf 106115557171361)) (node (lf 57731139018789) (lf 1103496271471706186) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522875) (lf 8191264204709729747014) (lf 3522875) (lf 3522875))) (node (node (lf 12148056227) (lf 8043699245025388494892) (lf 12148056227) (lf 12148056227)) (node (lf 1630405) (lf 1035940071998275660) (lf 1630405) (lf 1630405)) (node (lf 827469) (lf 7453232280287582666764) (lf 827469) (lf 827469)) (lf 3506547))) (node (node (node (lf 11074117765) (lf 1116994970222805003) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 963869283820683316) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 1144050653250650224) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140753864720572) (lf 8191291199919214952470) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 29138736029715) (lf 954857684640038936) (lf 29138736029715) (lf 29138736029715)) (node (lf 1414164371814563866) (lf 1026940568519524406) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12913153249393756520526) (lf 1103475378200330276) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3490073) (lf 7674701309857208188966) (lf 3490073) (lf 3490073))) (node (node (lf 1319063) (lf 125351842578456) (lf 1319063) (lf 1319063)) (node (lf 13624713411) (lf 9371900858127027437632) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365607) (lf 7674521149379438624776) (lf 61029808365607) (lf 61029808365607)) (lf 3260743)) (node (node (lf 56628540137507) (lf 8486466138791496826924) (lf 56628540137507) (lf 56628540137507)) (node (lf 99739700883462732043010058) (lf 8412724220483030745172) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211025) (lf 8191237151226128269324) (lf 7584211025) (lf 7584211025)) (lf 3506559))) (node (node (node (lf 1122437) (lf 1026932871938015239) (lf 1122437) (lf 1122437)) (node (lf 12953460909) (lf 9371981916323250487348) (lf 12953460909) (lf 12953460909)) (node (lf 14967038103) (lf 1103503963624030216) (lf 14967038103) (lf 14967038103)) (node (lf 17249067257) (lf 7674638252865355120666) (lf 17249067257) (lf 17249067257))) (node (node (lf 47832447000599) (lf 119852807667736) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581245) (lf 139646433361974) (lf 1581245) (lf 1581245)) (node (lf 17248821471) (lf 1103512761730449446) (lf 17248821471) (lf 17248821471)) (node (lf 3162407) (lf 882809992917844030) (lf 3162407) (lf 3162407))) (node (node (lf 1297089471455625232) (lf 8412526040109193527340) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 11953940561512599404548) (lf 1035933474928508992) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9076843046387410583718) (lf 5682263784414951669772) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359063)) (node (node (lf 12416508041) (lf 9150611975841031946284) (lf 12416508041) (lf 12416508041)) (node (lf 121510062301387) (lf 8412724221582542372950) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007219) (lf 6494019607249497178132) (lf 2007219) (lf 2007219)) (lf 94561624227851)))) (node (node (node (node (lf 286731) (lf 1026919677798285323) (lf 286731) (lf 286731)) (node (lf 10994520702000933650442) (lf 8412553066105004310580) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 62128917192781) (lf 1026940569324912730) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798679) (lf 828752501456273430) (lf 7986798679) (lf 7986798679))) (node (node (lf 9961593105863934033926) (lf 1144031961552699403) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 101716973740181) (lf 1035933474257109046) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558297154224275482) (lf 1103489670777962516) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3383707) (lf 7453376406470775062560) (lf 3383707) (lf 3383707))) (node (node (lf 1794203) (lf 1008918473160097816) (lf 1794203) (lf 1794203)) (node (lf 175926223028272) (lf 8412679170193105797178) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 134705745166440) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 8560172060188781084734) (lf 3473717) (lf 3473717))) (node (node (lf 12013887651) (lf 8412553061706957799468) (lf 12013887651) (lf 12013887651)) (node (lf 1630279) (lf 8412697194487219961932) (lf 1630279) (lf 1630279)) (node (lf 2040041) (lf 7453160222693544607756) (lf 2040041) (lf 2040041)) (lf 3178857))) (node (node (node (lf 2483101701) (lf 7516635143) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 918833287546896436) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 1117015860944175200) (lf 14698586323) (lf 14698586323)) (node (lf 16712130745) (lf 1071957876451164182) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812127763) (lf 1144039658134208523) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578646) (lf 1035944469373550646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832804045) (lf 1103496268250480666) (lf 14832804045) (lf 14832804045)) (node (lf 3260687) (lf 7453376408669798318116) (lf 3260687) (lf 3260687))) (node (node (lf 14832378005) (lf 117655261069336) (lf 14832378005) (lf 14832378005)) (node (lf 7121298999747529801888) (lf 9372062984415078187066) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1099005867797004484) (lf 1103512764549021776) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3408193) (lf 8560289158177139441734) (lf 3408193) (lf 3408193))) (node (node (lf 125906229436579) (lf 918828889500385324) (lf 125906229436579) (lf 125906229436579)) (node (lf 1908935) (lf 9372062994310682837068) (lf 1908935) (lf 1908935)) (node (lf 69826572574823) (lf 8191120057635816423436) (lf 69826572574823) (lf 69826572574823)) (lf 3408249))) (node (node (node (lf 13221798021) (lf 963875879145439243) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 8486484157588052852788) (lf 7449468967) (lf 7449468967)) (node (lf 14832803989) (lf 1103466580228128776) (lf 14832803989) (lf 14832803989)) (node (lf 1720444884563640382) (lf 6272640667264605274138) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 46732801122309) (lf 1026915279751708696) (lf 46732801122309) (lf 46732801122309)) (node (lf 105015911211163) (lf 1026943867054456886) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114603743) (lf 1103490771363348516) (lf 17114603743) (lf 17114603743)) (node (lf 3244315) (lf 8560081977201117233194) (lf 3244315) (lf 3244315))) (node (node (lf 1564827) (lf 1117019159478976536) (lf 1564827) (lf 1564827)) (node (lf 14161600707) (lf 9371909865326282195008) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777095) (lf 6493992579054663139336) (lf 131407277777095) (lf 131407277777095)) (lf 3195211)) (node (node (lf 10847144912192639614982) (lf 8265123224305089069100) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758980291) (lf 9150611997831264501844) (lf 13758980291) (lf 13758980291)) (node (lf 62129856716849) (lf 8560199054298754662412) (lf 62129856716849) (lf 62129856716849)) (lf 102258473893899))) (node (node (node (lf 614411) (lf 1117004865827602443) (lf 614411) (lf 614411)) (node (lf 3959857203) (lf 918836583665713206) (lf 3959857203) (lf 3959857203)) (node (lf 9076798001593970114710) (lf 1103472078054785036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018049) (lf 7674701303260138422298) (lf 17249018049) (lf 17249018049))) (node (node (lf 14362534034) (lf 7516635160) (lf 14362534034) (lf 14362534034)) (node (lf 1564735) (lf 7896071256936496496698) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 1103509463463952426) (lf 15101304993) (lf 15101304993)) (node (lf 3309863) (lf 999903583229689918) (lf 3309863) (lf 3309863))) (node (node (lf 15101075617) (lf 837764092583657516) (lf 15101075617) (lf 15101075617)) (node (lf 14295802051) (lf 1144019866925006912) (lf 14295802051) (lf 14295802051)) (node (lf 62129454243941) (lf 6272559594774731063308) (lf 62129454243941) (lf 62129454243941)) (lf 3539287)) (node (node (lf 15637815461) (lf 1116987273641852972) (lf 15637815461) (lf 15637815461)) (node (lf 990906280989769924) (lf 9371954913417183887446) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1859795) (lf 936849887495585812) (lf 1859795) (lf 1859795)) (lf 954857684640038923)))) (node (node (node (node (lf 548899) (lf 1116991671687872523) (lf 548899) (lf 548899)) (node (lf 102266125508770) (lf 7896071253637961613364) (lf 102266125508770) (lf 102266125508770)) (node (lf 12396716473473078771728) (lf 9150621008329054142554) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16712130791) (lf 7674593214670058078230) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957261) (lf 1035947767908483083) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759972) (lf 954875276826345526) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610245001371) (lf 1103512760522489876) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 8781587015776552484896) (lf 3260681) (lf 3260681))) (node (node (lf 14698373275) (lf 1117004865827602456) (lf 14698373275) (lf 14698373275)) (node (lf 106115691421873) (lf 981886980865081402) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876069) (lf 1103490773510832196) (lf 1876069) (lf 1876069)) (node (lf 3408183) (lf 8191291221909447508030) (lf 3408183) (lf 3408183))) (node (node (lf 29140078338083) (lf 7527136367765052981292) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736550504854511622) (lf 8412724216084984234060) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15235375275) (lf 7010456379322219577356) (lf 15235375275) (lf 15235375275)) (lf 3342697))) (node (node (node (lf 4630618117) (lf 918836583665713163) (lf 4630618117) (lf 4630618117)) (node (lf 846773498580123812) (lf 8412670159695316156468) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14430134467) (lf 9150621013826612281444) (lf 14430134467) (lf 14430134467)) (node (lf 16712016057) (lf 7674728322658879438870) (lf 16712016057) (lf 16712016057))) (node (node (lf 12013707411) (lf 136347495825415) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184565) (lf 981902372551442486) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034775) (lf 1103478676466827296) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 855785095410728998) (lf 3195157) (lf 3195157))) (node (node (lf 14832279693) (lf 1026940568519524376) (lf 14832279693) (lf 14832279693)) (node (lf 9445602264933327044768) (lf 8265060184905422045248) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099005867796758692) (lf 6051162634893771505672) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3547567)) (node (node (lf 12148056197) (lf 8043735273822407524396) (lf 12148056197) (lf 12148056197)) (node (lf 1908933) (lf 963886876006727764) (lf 1908933) (lf 1908933)) (node (lf 69826438291503) (lf 855785093665898508) (lf 69826438291503) (lf 69826438291503)) (lf 3539321))) (node (node (node (lf 319495) (lf 1035933474257109003) (lf 319495) (lf 319495)) (node (lf 62126769446959) (lf 1008905280094470196) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641470487) (lf 1103475376321282056) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204310388959) (lf 828755800259641370) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12147925139) (lf 918833285130780696) (lf 12147925139) (lf 12147925139)) (node (lf 855787295844155546) (lf 1035953265466703926) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 17114587351) (lf 1103478676869480486) (lf 17114587351) (lf 17114587351)) (node (lf 3211553) (lf 7305766430581369323562) (lf 3211553) (lf 3211553))) (node (node (lf 1827007) (lf 810742494550982700) (lf 1827007) (lf 1827007)) (node (lf 8338874188302428700867) (lf 981890279399964736) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 891813890416492552) (lf 127008828350631) (lf 127008828350631)) (lf 3244369)) (node (node (lf 15436406946) (lf 9150566939844758159404) (lf 15436406946) (lf 15436406946)) (node (lf 1679437) (lf 9371981933915436531796) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 7674539170375017906196) (lf 62129454063665) (lf 62129454063665)) (lf 119852807421959))) (node (node (node (lf 81000834017446539126980612) (lf 1026937269984591883) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170915) (lf 1008908577555300406) (lf 12148170915) (lf 12148170915)) (node (lf 1843415) (lf 134702523580428) (lf 1843415) (lf 1843415)) (node (lf 3187075) (lf 8560199061995336056858) (lf 3187075) (lf 3187075))) (node (node (lf 18143619751945) (lf 1026922976333217816) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356211759) (lf 9150449853951027707962) (lf 35738356211759) (lf 35738356211759)) (node (lf 141302345375905) (lf 1103490772168654896) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244331) (lf 936857586492899398) (lf 3244331) (lf 3244331))) (node (node (lf 6644080675) (lf 963864884029079596) (lf 6644080675) (lf 6644080675)) (node (lf 125908377182403) (lf 8265096220299510841420) (lf 125908377182403) (lf 125908377182403)) (node (lf 1621357445551800420) (lf 7231790286609372577804) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3490139)) (node (node (lf 15637881009) (lf 864790088797044788) (lf 15637881009) (lf 15637881009)) (node (lf 5436465227) (lf 9371972927815693402198) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 7453376399873705295892) (lf 2040053) (lf 2040053)) (lf 1035922479140667403)))) (node (node (node (node (lf 1597573) (lf 112155286749191) (lf 1597573) (lf 1597573)) (node (lf 3288703019) (lf 864790092018352180) (lf 3288703019) (lf 3288703019)) (node (lf 5839167571) (lf 9372063002007264231514) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 7305703369191469744150) (lf 16577781975) (lf 16577781975))) (node (node (lf 3288604689) (lf 1035951066443415563) (lf 3288604689) (lf 3288604689)) (node (lf 34638307680295) (lf 1026932871938015286) (lf 34638307680295) (lf 34638307680295)) (node (lf 990912328639266970) (lf 1103478675795738646) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 855785095276511268) (lf 3195149) (lf 3195149))) (node (node (lf 12684894363) (lf 1026937269984591896) (lf 12684894363) (lf 12684894363)) (node (lf 106115691323553) (lf 1026922977138868282) (lf 106115691323553) (lf 106115691323553)) (node (lf 6778806309) (lf 1103496271203270726) (lf 6778806309) (lf 6778806309)) (node (lf 3359035) (lf 8781650082664010203198) (lf 3359035) (lf 3359035))) (node (node (lf 10773132750418740527108) (lf 864785693971841068) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503909063) (lf 8486529206778466173004) (lf 15503909063) (lf 15503909063)) (node (lf 15168258218) (lf 828752500785184780) (lf 15168258218) (lf 15168258218)) (lf 3482023))) (node (node (node (lf 78582687194285503361908741) (lf 1026922976333217803) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 3288719403) (lf 9371900851529957670964) (lf 3288719403) (lf 3288719403)) (node (lf 8043744303020015894674) (lf 9372063007504822370404) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105533) (lf 8560181045397803286550) (lf 2105533) (lf 2105533))) (node (node (lf 12013756563) (lf 94561624227864) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 117655261069366) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 1103490771094913056) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227927) (lf 936849888703545382) (lf 3227927) (lf 3227927))) (node (node (lf 990895282853200012) (lf 1026943867054456856) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 5033730115) (lf 7896161332227578953792) (lf 5033730115) (lf 5033730115)) (node (lf 61029942616135) (lf 828743704423596040) (lf 61029942616135) (lf 61029942616135)) (lf 3342661)) (node (node (lf 125905692565637) (lf 9150539918246993887276) (lf 125905692565637) (lf 125905692565637)) (node (lf 1908873) (lf 8412697198885266473044) (lf 1908873) (lf 1908873)) (node (lf 13503584176538181550126) (lf 7453340366678639755276) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3359103))) (node (node (node (lf 9739988966106397196292) (lf 963882476215304203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11216124826914795126800) (lf 9150611980239078457396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104419007622332438) (lf 1103489669972656136) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153061708850118878) (lf 7674611231267590848538) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14295408773) (lf 102258474139672) (lf 14295408773) (lf 14295408773)) (node (lf 12685107373) (lf 126451354222646) (lf 12685107373) (lf 12685107373)) (node (lf 193520556818512) (lf 1103490771497566246) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522851) (lf 936849889374634032) (lf 3522851) (lf 3522851))) (node (node (lf 53328528744465) (lf 7822230229749414133804) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042086981) (lf 8486529200181396406336) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805189808295) (lf 7674701293364533772296) (lf 135805189808295) (lf 135805189808295)) (lf 3391829)) (node (node (lf 15637733541) (lf 1008900882047959084) (lf 15637733541) (lf 15637733541)) (node (lf 42336231399437) (lf 8412697199984778100822) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 6493992585651732906004) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 7516389387))) (node (node (node (lf 112711552835717) (lf 1117009263874179083) (lf 112711552835717) (lf 112711552835717)) (node (lf 837768498751226002) (lf 1116994970222805046) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16711950549) (lf 1103509461450686476) (lf 16711950549) (lf 16711950549)) (node (lf 3260675) (lf 828753601639006240) (lf 3260675) (lf 3260675))) (node (node (lf 1261025489527668744) (lf 981890277923356696) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11732696719620923932718) (lf 8265060181606887161914) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 6778806307) (lf 1103509463866605616) (lf 6778806307) (lf 6778806307)) (node (lf 3211569) (lf 999913478834339920) (lf 3211569) (lf 3211569))) (node (node (lf 87650737709102135901454371) (lf 94565516623916) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15369674949) (lf 9371900864724097204300) (lf 15369674949) (lf 15369674949)) (node (lf 136904835916005) (lf 8191020978444014092300) (lf 136904835916005) (lf 136904835916005)) (lf 3375457)) (node (node (lf 1044936280432230564) (lf 981883680853508148) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 5302214727) (lf 1117010363386036310) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 8191291198819703324692) (lf 2023543) (lf 2023543)) (lf 1144008871808172043))))) (node (node (node (node (node (lf 286725) (lf 954862082686615563) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 7084387492795500675124) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 1008926170815397978) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 7674566193072293806102) (lf 8523800679) (lf 8523800679))) (node (node (lf 385035) (lf 1035945568885194763) (lf 385035) (lf 385035)) (node (lf 169328347742228) (lf 981890277923356726) (lf 169328347742228) (lf 169328347742228)) (node (lf 52232909905947) (lf 1103478675661520916) (lf 52232909905947) (lf 52232909905947)) (node (lf 3457285) (lf 999900283084193824) (lf 3457285) (lf 3457285))) (node (node (lf 10404369013426299748362) (lf 954875276826345496) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 139650863194298) (lf 8412670162993851039802) (lf 139650863194298) (lf 139650863194298)) (node (lf 15369789635) (lf 134703731900490) (lf 15369789635) (lf 15369789635)) (node (lf 3375413) (lf 1071984267011932264) (lf 3375413) (lf 3375413))) (node (node (lf 11476983971) (lf 7822257251347178405932) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 9150548943038434689100) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712016101) (lf 6493929530858903093260) (lf 16712016101) (lf 16712016101)) (lf 3539297))) (node (node (node (lf 1089541) (lf 123151745204235) (lf 1089541) (lf 1089541)) (node (lf 3288702989) (lf 8265060178308352278580) (lf 3288702989) (lf 3288702989)) (node (lf 5839151123) (lf 1035951067114553440) (lf 5839151123) (lf 5839151123)) (node (lf 25233924214) (lf 936849887629803542) (lf 25233924214) (lf 25233924214))) (node (node (lf 1543675923) (lf 125351842578439) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 963886874261880886) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 1103496267982045206) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 7305766427282834440228) (lf 3162383) (lf 3162383))) (node (node (lf 14832328845) (lf 1008923970718318616) (lf 14832328845) (lf 14832328845)) (node (lf 106115288670369) (lf 9371981919621785370682) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778560549) (lf 1103503968053215306) (lf 6778560549) (lf 6778560549)) (node (lf 3211583) (lf 8781560015069509140550) (lf 3211583) (lf 3211583))) (node (node (lf 15369281699) (lf 8265060173910305767468) (lf 15369281699) (lf 15369281699)) (node (lf 15637995717) (lf 9150621000632472748108) (lf 15637995717) (lf 15637995717)) (node (lf 827437) (lf 7010528436916257636364) (lf 827437) (lf 827437)) (lf 3539315))) (node (node (node (lf 13221601413) (lf 1144016568389681163) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 9371909858729212428340) (lf 4228243499) (lf 4228243499)) (node (lf 1531270608053633044) (lf 1103458883646619656) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2089087) (lf 8560226081394077073430) (lf 2089087) (lf 2089087))) (node (node (lf 46732801122323) (lf 963864884028997656) (lf 46732801122323) (lf 46732801122323)) (node (lf 1414162721943142426) (lf 1035947767908483126) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913288357932669026382) (lf 1103478676735262756) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3522841) (lf 8191210143922015158310) (lf 3522841) (lf 3522841))) (node (node (lf 1564833) (lf 1117018059967332376) (lf 1564833) (lf 1564833)) (node (lf 14161584323) (lf 8043744292016778559552) (lf 14161584323) (lf 14161584323)) (node (lf 56631493189671) (lf 828750301493461000) (lf 56631493189671) (lf 56631493189671)) (lf 3293511)) (node (node (lf 56628540203047) (lf 963864885774172204) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175202411205714526218) (lf 1008922872280514644) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7584210993) (lf 7453376395475658784780) (lf 7584210993) (lf 7584210993)) (lf 3539327))) (node (node (node (lf 106507) (lf 1026932871938015243) (lf 106507) (lf 106507)) (node (lf 12886352044) (lf 1116991671688364084) (lf 12886352044) (lf 12886352044)) (node (lf 16577650887) (lf 1103509461182251016) (lf 16577650887) (lf 16577650887)) (node (lf 17249067233) (lf 909828290133966874) (lf 17249067233) (lf 17249067233))) (node (node (lf 10256632912558071889926) (lf 123151745204248) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12685058221) (lf 1144050653250650166) (lf 12685058221) (lf 12685058221)) (node (lf 15101321377) (lf 1103478677137915946) (lf 15101321377) (lf 15101321377)) (node (lf 3211559) (lf 891817192172601406) (lf 3211559) (lf 3211559))) (node (node (lf 1297089473536073744) (lf 810742498443296812) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 11953940565910645915652) (lf 9150620994035402981440) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266164902) (lf 5903624713299868942348) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3408215)) (node (node (lf 15637880999) (lf 9371972904725949218860) (lf 15637880999) (lf 15637880999)) (node (lf 114912724082829) (lf 8486511197877514797142) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023651) (lf 7674611227969055965204) (lf 2023651) (lf 2023651)) (lf 837764092583575563)))) (node (node (node (node (lf 548875) (lf 1035926877187244043) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 837768494254080052) (lf 11611234467) (lf 11611234467)) (node (lf 12396716473473078771788) (lf 9150612001129799385178) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7986798647) (lf 7305649325995941199894) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 1008926169741606919) (lf 1140957193) (lf 1140957193)) (node (lf 99517816152213) (lf 105560632983606) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224209946) (lf 1103490770289606676) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178761) (lf 7674737335355692335136) (lf 3178761) (lf 3178761))) (node (node (lf 12550627475) (lf 1026932871938015256) (lf 12550627475) (lf 12550627475)) (node (lf 175926223028256) (lf 963872582355566650) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 134706147819630) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 7453376422963449479230) (lf 3506485) (lf 3506485))) (node (node (lf 15235113123) (lf 837764096207568940) (lf 15235113123) (lf 15235113123)) (node (lf 12027664488512300269574) (lf 981896876469731404) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040878283) (lf 7674521151578461880332) (lf 16040878283) (lf 16040878283)) (lf 3211625))) (node (node (node (lf 4630585349) (lf 7516635147) (lf 4630585349) (lf 4630585349)) (node (lf 95119232770189) (lf 9371864822732938641460) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1144037459111051360) (lf 14295916739) (lf 14295916739)) (node (lf 17249018089) (lf 7674701301061115166742) (lf 17249018089) (lf 17249018089))) (node (node (lf 5570224147) (lf 126451354222603) (lf 5570224147) (lf 5570224147)) (node (lf 11437512780695877238806) (lf 116555749425206) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810645) (lf 1103509462390210586) (lf 1810645) (lf 1810645)) (node (lf 3293455) (lf 8781541981979301953572) (lf 3293455) (lf 3293455))) (node (node (lf 12684894349) (lf 1117010363385823256) (lf 12684894349) (lf 12684894349)) (node (lf 9445602264933595545776) (lf 7822338327135587500096) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099005867797004452) (lf 1103509466953613406) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3440961) (lf 8781650087062056714310) (lf 3440961) (lf 3440961))) (node (node (lf 12148121765) (lf 9150503889449974857772) (lf 12148121765) (lf 12148121765)) (node (lf 1630345) (lf 8043744303011894837332) (lf 1630345) (lf 1630345)) (node (lf 62129856897071) (lf 8560054939110678544396) (lf 62129856897071) (lf 62129856897071)) (lf 3424633))) (node (node (node (lf 7231862348606289805445) (lf 981890277923356683) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449600047) (lf 981883682330198068) (lf 7449600047) (lf 7449600047)) (node (lf 14295802005) (lf 1103469878763061256) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884563509310) (lf 828753601236353050) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10182836929063844724740) (lf 94565516541976) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 102816351084699) (lf 123152819290166) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612375) (lf 1103496268921569316) (lf 140202699612375) (lf 140202699612375)) (node (lf 3277083) (lf 891813892698193962) (lf 3277083) (lf 3277083))) (node (node (lf 1826971) (lf 1144040757645852696) (lf 1826971) (lf 1826971)) (node (lf 15235342531) (lf 8265123235300205346880) (lf 15235342531) (lf 15235342531)) (node (lf 128108608413863) (lf 828753600028393480) (lf 128108608413863) (lf 128108608413863)) (lf 3244363)) (node (node (lf 10847144912193109417990) (lf 8412697176895033917484) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698520779) (lf 9371972926716181774420) (lf 14698520779) (lf 14698520779)) (node (lf 7584161873) (lf 8781559983183671934988) (lf 7584161873) (lf 7584161873)) (lf 105557411430411))) (node (node (node (lf 1155085) (lf 1144026463994478603) (lf 1155085) (lf 1155085)) (node (lf 3959873587) (lf 954865381221548086) (lf 3959873587) (lf 3959873587)) (node (lf 15101255893) (lf 1103473177566429196) (lf 15101255893) (lf 15101255893)) (node (lf 17248821441) (lf 7453376403172240179226) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143619768341) (lf 139646432886808) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356244535) (lf 8412580091001303466042) (lf 35738356244535) (lf 35738356244535)) (node (lf 17248821457) (lf 134702523875376) (lf 17248821457) (lf 17248821457)) (node (lf 3326247) (lf 1044939579503476798) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 864785690750533676) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 9372062987713613070400) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755045) (lf 6493920523659648335884) (lf 66527500755045) (lf 66527500755045)) (lf 3359067)) (node (node (lf 12416491657) (lf 1144008871808729132) (lf 12416491657) (lf 12416491657)) (node (lf 990906280989769868) (lf 8486529212276024311894) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1859763) (lf 1044936278552674324) (lf 1859763) (lf 1859763)) (lf 981879282806915083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144013269854748683) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 8043645206227906461748) (lf 1417261) (lf 1417261)) (node (lf 15101206733) (lf 9371981937213971415130) (lf 15101206733) (lf 15101206733)) (node (lf 16712130775) (lf 6494019608349008805910) (lf 16712130775) (lf 16712130775))) (node (node (lf 2214731785) (lf 119854284357643) (lf 2214731785) (lf 2214731785)) (node (lf 9002857885867424759956) (lf 963882476215304246) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999920078253867210) (lf 1103469879702585366) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293449) (lf 828753601907441700) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868947) (lf 1144026463994478616) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691421857) (lf 8412724206189379584058) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731139264581) (lf 1103496271069052996) (lf 57731139264581) (lf 57731139264581)) (node (lf 3424567) (lf 8560226103384309628990) (lf 3424567) (lf 3424567))) (node (node (lf 29140078338053) (lf 7896071249239915102252) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768159698950) (lf 1008918474234003532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15973761226) (lf 7453178237092054122508) (lf 15973761226) (lf 15973761226)) (lf 3285391))) (node (node (node (lf 2483200005) (lf 954865381221548043) (lf 2483200005) (lf 2483200005)) (node (lf 846773498580123788) (lf 8486457135990288580660) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430134419) (lf 9371981942711529554020) (lf 14430134419) (lf 14430134419)) (node (lf 9445854497302812360888) (lf 7453376400973216923670) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161191059) (lf 136347495825419) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 1008923970718318646) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034767) (lf 134702523744288) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227925) (lf 882806693175001126) (lf 3227925) (lf 3227925))) (node (node (lf 846764701211852940) (lf 1035947767908483096) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9445602263833815416992) (lf 8412634137495366893632) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 15369412773) (lf 8265096202707324796972) (lf 15369412773) (lf 15369412773)) (node (lf 1613961) (lf 9150548947436481200212) (lf 1613961) (lf 1613961)) (node (lf 13503521126143398363182) (lf 891813890684928012) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 3187075))) (node (node (node (lf 581639) (lf 105560632983563) (lf 581639) (lf 581639)) (node (lf 35737416605713) (lf 9371954894725486215220) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641372183) (lf 1103478674856214536) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310388927) (lf 7010528444612839030810) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14295408787) (lf 1026919677798285336) (lf 14295408787) (lf 14295408787)) (node (lf 846779546229620890) (lf 125351842578486) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1144037465621479638) (lf 134702523793446) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244321) (lf 7453376411968333201450) (lf 3244321) (lf 3244321))) (node (node (lf 999903581619568790) (lf 6862999537914772619308) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1613893) (lf 8412724209487914467392) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 936849886690279432) (lf 135805726941383) (lf 135805726941383)) (lf 3293521)) (node (node (lf 11879637157) (lf 9371927868729675431980) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921925) (lf 1117009263874408532) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 828750302298767380) (lf 974931) (lf 974931)) (lf 119852807421963))) (node (node (node (lf 9887797121270329483274) (lf 1035944469373550603) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12148170899) (lf 1026922976333217846) (lf 12148170899) (lf 12148170899)) (node (lf 16711950551) (lf 1103486371706159116) (lf 16711950551) (lf 16711950551)) (node (lf 3195139) (lf 8560226083593100328986) (lf 3195139) (lf 3195139))) (node (node (lf 1261025489527685140) (lf 102262098051096) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 69823350956087) (lf 7822338323837052616762) (lf 69823350956087) (lf 69823350956087)) (node (lf 9445746397716005126304) (lf 1103492971191943216) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260715) (lf 1044943977549987910) (lf 3260715) (lf 3260715))) (node (node (lf 2886000675) (lf 981879282806997036) (lf 2886000675) (lf 2886000675)) (node (lf 14295867589) (lf 8412670172889455689804) (lf 14295867589) (lf 14295867589)) (node (lf 1621361843598311524) (lf 7305577262904345001996) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3539291)) (node (node (lf 15637815433) (lf 918833285130797108) (lf 15637815433) (lf 15637815433)) (node (lf 5436465223) (lf 1035945569556414550) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 7674737328758622568468) (lf 2007269) (lf 2007269)) (lf 94565516541959)))) (node (node (node (node (lf 1335443) (lf 112155286749195) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 9371810779537410097204) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 8486529217773582450784) (lf 6107603027) (lf 6107603027)) (node (lf 1144050661371723990) (lf 7674638250666331865110) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 5436088337) (lf 123152819290123) (lf 5436088337) (lf 5436088337)) (node (lf 34638307680279) (lf 1035940071326974006) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101305051) (lf 134702523662358) (lf 15101305051) (lf 15101305051)) (node (lf 3244301) (lf 882806693040783396) (lf 3244301) (lf 3244301))) (node (node (lf 14832378011) (lf 1035944469373550616) (lf 14832378011) (lf 14832378011)) (node (lf 141300197744817) (lf 9150611983537613340730) (lf 141300197744817) (lf 141300197744817)) (node (lf 55531981545509) (lf 1103503967784779846) (lf 55531981545509) (lf 55531981545509)) (node (lf 3391803) (lf 8781695118660283990078) (lf 3391803) (lf 3391803))) (node (node (lf 10773348923200854310916) (lf 9371810775139363586092) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127008023044291) (lf 1026932872743518284) (lf 127008023044291) (lf 127008023044291)) (node (lf 925797) (lf 7453223273088327909388) (lf 925797) (lf 925797)) (lf 3359091))) (node (node (node (lf 9463472261) (lf 1035930175722176523) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 8043744285419708792884) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 1117019159479058534) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 8781541974282720559126) (lf 2007261) (lf 2007261))) (node (node (lf 14161240211) (lf 837764092583575576) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 1117010363385823286) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909938767) (lf 1103496268653133856) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277079) (lf 999900283486847014) (lf 3277079) (lf 3277079))) (node (node (lf 990895282450497676) (lf 123152819290136) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 6644342851) (lf 8043735284817523802176) (lf 6644342851) (lf 6644342851)) (node (lf 61029942616103) (lf 7674512142180183867400) (lf 61029942616103) (lf 61029942616103)) (lf 3162439)) (node (node (lf 125906229436549) (lf 8043744281021662281772) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044949476048404616) (lf 8486484175180238897236) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 17114718439) (lf 8191210129628363997196) (lf 17114718439) (lf 17114718439)) (lf 3383707))) (node (node (node (lf 1188959098322862084) (lf 981896874993221639) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 91882494649641645491191824) (lf 9371972909123995729972) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134471) (lf 1103490769484300296) (lf 14430134471) (lf 14430134471)) (node (lf 1153061708850118846) (lf 8191120065332397817882) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14295670933) (lf 105557411676184) (lf 14295670933) (lf 14295670933)) (node (lf 1548475) (lf 1117019159478976566) (lf 1548475) (lf 1548475)) (node (lf 193520556818464) (lf 1103496269055787046) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178789) (lf 7453376415266868084784) (lf 3178789) (lf 3178789))) (node (node (lf 53330676293657) (lf 7896017206044386557996) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412128261) (lf 1026926275673751616) (lf 46734412128261) (lf 46734412128261)) (node (lf 9076870068535266394310) (lf 8191210127429340741640) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424597)) (node (node (lf 12416589991) (lf 9371954890327439704108) (lf 12416589991) (lf 12416589991)) (node (lf 5436448837) (lf 8486484176279750525014) (lf 5436448837) (lf 5436448837)) (node (lf 2023669) (lf 7674584206371291693076) (lf 2023669) (lf 2023669)) (lf 136347495104523))) (node (node (node (lf 13758734477) (lf 981902372551442443) (lf 13758734477) (lf 13758734477)) (node (lf 1482805) (lf 1144016568389681206) (lf 1482805) (lf 1482805)) (node (lf 2040021) (lf 1103464382010146836) (lf 2040021) (lf 2040021)) (node (lf 3318163) (lf 855785095008075808) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 1008911876090232856) (lf 1269787) (lf 1269787)) (node (lf 12953575611) (lf 8412634134196832010298) (lf 12953575611) (lf 12953575611)) (node (lf 6913024067) (lf 1103512762401538096) (lf 6913024067) (lf 6913024067)) (node (lf 3244337) (lf 1044949475108126800) (lf 3244337) (lf 3244337))) (node (node (lf 11208532131) (lf 1116987273641377836) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 8043744298613848326220) (lf 14295801989) (lf 14295801989)) (node (lf 15638257893) (lf 8559955859918876213260) (lf 15638257893) (lf 15638257893)) (lf 3408225)) (node (node (lf 1044931881714614408) (lf 1026919677798301748) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 6375989323) (lf 1144031961552912470) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 8560226080294565445652) (lf 8523817079) (lf 8523817079)) (lf 98959670804491))))) (node (node (node (node (node (lf 548869) (lf 963869282075574283) (lf 548869) (lf 548869)) (node (lf 90067113590792198824411146) (lf 7527109350565335220276) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 9150593986731289870426) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 6272631657866327261206) (lf 8523800663) (lf 8523800663))) (node (node (lf 647179) (lf 117655261069319) (lf 647179) (lf 647179)) (node (lf 103916265447603) (lf 1008911876090232886) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232909840411) (lf 134702523645972) (lf 52232909840411) (lf 52232909840411)) (node (lf 3514795) (lf 1044936279357980704) (lf 3514795) (lf 3514795))) (node (node (lf 1269907) (lf 963882476215304216) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 954865383100809274) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 134704134553680) (lf 15369789603) (lf 15369789603)) (node (lf 3391797) (lf 7674728344649111994430) (lf 3391797) (lf 3391797))) (node (node (lf 12013854883) (lf 8043618180232095678508) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 9371909871923351961676) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016101) (lf 7010438364923710062604) (lf 16712016101) (lf 16712016101)) (lf 3457381))) (node (node (node (lf 872488965) (lf 125351036895243) (lf 872488965) (lf 872488965)) (node (lf 3020201997) (lf 8412634130898297126964) (lf 3020201997) (lf 3020201997)) (node (lf 6107586627) (lf 9150621011627589025888) (lf 6107586627) (lf 6107586627)) (node (lf 25233924200) (lf 999900282413105174) (lf 25233924200) (lf 25233924200))) (node (node (lf 1812111379) (lf 125351842578443) (lf 1812111379) (lf 1812111379)) (node (lf 11437260579116744491030) (lf 981901273039798326) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101305037) (lf 1103509462121775126) (lf 15101305037) (lf 15101305037)) (node (lf 3211535) (lf 7674701308757696561188) (lf 3211535) (lf 3211535))) (node (node (lf 10805747853) (lf 1026938369496236056) (lf 10805747853) (lf 10805747853)) (node (lf 141300197695665) (lf 1116994970223247418) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134550210374361710628) (lf 1103509465611436106) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3350935) (lf 8191291226307494019142) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499043) (lf 8412634126500250615852) (lf 99517413499043) (lf 99517413499043)) (node (lf 1712327) (lf 1117004865827897420) (lf 1712327) (lf 1712327)) (node (lf 630829) (lf 7305676342096147333132) (lf 630829) (lf 630829)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 918839882200645643) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 8265123228703135580212) (lf 7449468971) (lf 7449468971)) (node (lf 186922681532436) (lf 1103463281693196296) (lf 186922681532436) (lf 186922681532436)) (node (lf 69826438225983) (lf 8781587010278994346006) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 29138736029701) (lf 981879282806915096) (lf 29138736029701) (lf 29138736029701)) (node (lf 11584834533905444192282) (lf 119854284357686) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140202833862875) (lf 134702523777060) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162395) (lf 7674737338654227218470) (lf 3162395) (lf 3162395))) (node (node (lf 1826977) (lf 1144039658134208536) (lf 1826977) (lf 1826977)) (node (lf 15235326147) (lf 8412679173491640680512) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 7674566185375712411656) (lf 61029808136231) (lf 61029808136231)) (lf 3342663)) (node (node (lf 10846928735012479320070) (lf 9150548925446248644652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12175256455500754599946) (lf 8486529211176512684116) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856913489) (lf 8781541968785162420236) (lf 62129856913489) (lf 62129856913489)) (lf 94560952975371))) (node (node (node (lf 221195) (lf 1035940071326973963) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 1144013269855240244) (lf 1466419) (lf 1466419)) (node (lf 14430036119) (lf 1103512759717183496) (lf 14430036119) (lf 14430036119)) (node (lf 17249067201) (lf 936849887898239002) (lf 17249067201) (lf 17249067201))) (node (node (lf 10256777027746147745798) (lf 125351036895256) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548469) (lf 7527136375461634375738) (lf 1548469) (lf 1548469)) (node (lf 123710025113761) (lf 134702523826218) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227943) (lf 909831590682116158) (lf 3227943) (lf 3227943))) (node (node (lf 1581217) (lf 9150395803058917769260) (lf 1581217) (lf 1581217)) (node (lf 11953940565911115702276) (lf 9371981922920320254016) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9076870067985174806694) (lf 6051198665889813790732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424599)) (node (node (lf 12416589989) (lf 1035922479812231212) (lf 12416589989) (lf 12416589989)) (node (lf 112713566560397) (lf 1008923971792142422) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 7674638249566820237332) (lf 2023635) (lf 2023635)) (lf 864785690750451723)))) (node (node (node (node (lf 286739) (lf 98963563118599) (lf 286739) (lf 286739)) (node (lf 12550774955) (lf 9371783757939645825076) (lf 12550774955) (lf 12550774955)) (node (lf 12396644407632502292496) (lf 9371972930014716657754) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986667575) (lf 7674584207470803320854) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 1008926169741606923) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447573) (lf 1116998268757737526) (lf 103916265447573) (lf 103916265447573)) (node (lf 1558295504352788506) (lf 1103496267847827476) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211529) (lf 8781541979780278698016) (lf 3211529) (lf 3211529))) (node (node (lf 14698111123) (lf 1035940071326973976) (lf 14698111123) (lf 14698111123)) (node (lf 1441187619047604256) (lf 9371909862027747311674) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1859779) (lf 1103496270666399806) (lf 1859779) (lf 1859779)) (node (lf 3522869) (lf 7674737351848366751806) (lf 3522869) (lf 3522869))) (node (node (lf 8338730055520019054755) (lf 9150422824656682041388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027736546106338197510) (lf 9150566957436944203852) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040878251) (lf 8781325796003048243212) (lf 16040878251) (lf 16040878251)) (lf 3228009))) (node (node (node (lf 1409392645) (lf 139646432886795) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 7896161325630509187124) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916691) (lf 9372063005305799114848) (lf 14295916691) (lf 14295916691)) (node (lf 141303956185273) (lf 8560145016600784257046) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10134659219) (lf 1117019159478976523) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503480342) (lf 1117009263874179126) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810637) (lf 1103472079396962336) (lf 1810637) (lf 1810637)) (node (lf 3326223) (lf 828755801064947750) (lf 3326223) (lf 3326223))) (node (node (lf 14832377997) (lf 1144031961552699416) (lf 14832377997) (lf 14832377997)) (node (lf 9445602264933595545760) (lf 7896125303430559924288) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9003056068993060733092) (lf 1103512766159634536) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506497) (lf 8191291228506517274698) (lf 3506497) (lf 3506497))) (node (node (lf 11611185285) (lf 9371864818334892130348) (lf 11611185285) (lf 11611185285)) (node (lf 1712325) (lf 8265105231896812109908) (lf 1712325) (lf 1712325)) (node (lf 69826572574767) (lf 7453277316283856453644) (lf 69826572574767) (lf 69826572574767)) (lf 3449251))) (node (node (node (lf 73735) (lf 1008911876090232843) (lf 73735) (lf 73735)) (node (lf 1450033) (lf 9371927873127721943092) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 1103472077786349576) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358953183) (lf 7453232287984164061210) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10182981044251920580612) (lf 1116987273641295896) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 855787295844221098) (lf 1117015860944044086) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967070935) (lf 1103509463061299236) (lf 14967070935) (lf 14967070935)) (node (lf 3293467) (lf 936849888971980842) (lf 3293467) (lf 3293467))) (node (node (lf 1564823) (lf 136347495825432) (lf 1564823) (lf 1564823)) (node (lf 14161633475) (lf 8412697187890150195264) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 6494019600652427411464) (lf 131407143526599) (lf 131407143526599)) (lf 3178833)) (node (node (lf 88859811120685952352403462) (lf 8486484153190006341676) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698504387) (lf 1035944470044786772) (lf 14698504387) (lf 14698504387)) (node (lf 7584161841) (lf 828744804740546580) (lf 7584161841) (lf 7584161841)) (lf 112155286503435))) (node (node (node (lf 9887652990688889487364) (lf 963886874261880843) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959840803) (lf 963872580610506806) (lf 3959840803) (lf 3959840803)) (node (lf 1761493) (lf 1103475376589717516) (lf 1761493) (lf 1761493)) (node (lf 1157564758855778496) (lf 7674737332057157451802) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 13745439023113) (lf 864793387331960856) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356244527) (lf 8486367067296275890234) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101206689) (lf 1103486374122078256) (lf 15101206689) (lf 15101206689)) (node (lf 3162411) (lf 936856486981271620) (lf 3162411) (lf 3162411))) (node (node (lf 2617548835) (lf 918828887084285996) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 7896161338824648720460) (lf 117111747289283) (lf 117111747289283)) (node (lf 66528037642343) (lf 828743704692031500) (lf 66528037642343) (lf 66528037642343)) (lf 3391835)) (node (node (lf 15637880997) (lf 9372062976718496792620) (lf 15637880997) (lf 15637880997)) (node (lf 990904631520952460) (lf 1026938370301657174) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1728691) (lf 7674701299961603538964) (lf 1728691) (lf 1728691)) (lf 1008900880973791243)))) (node (node (node (node (lf 1204357) (lf 102258474139659) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 8412580087702768582708) (lf 26941055131685) (lf 26941055131685)) (node (lf 15034097868) (lf 1117012562409291866) (lf 15034097868) (lf 15034097868)) (node (lf 17114783975) (lf 7305676347593705472022) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288473609) (lf 1117012562409111563) (lf 3288473609) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 981896874993221686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999920078253867162) (lf 1103472078725873686) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326217) (lf 8560054952304818077732) (lf 3326217) (lf 3326217))) (node (node (lf 10805797013) (lf 963886874261880856) (lf 10805797013) (lf 10805797013)) (node (lf 106115691389105) (lf 1008908578629353530) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731139264549) (lf 1103509465208782916) (lf 57731139264549) (lf 57731139264549)) (node (lf 3473719) (lf 8781587032269226901566) (lf 3473719) (lf 3473719))) (node (node (lf 55528894341157) (lf 8265006130714777223212) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430036163) (lf 9150593979034708475980) (lf 14430036163) (lf 14430036163)) (node (lf 15973761194) (lf 8191048000041778364428) (lf 15973761194) (lf 15973761194)) (lf 3309935))) (node (node (node (lf 4630683653) (lf 963872580610506763) (lf 4630683653) (lf 4630683653)) (node (lf 846771849111306380) (lf 954862084565925940) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 1117018059967430756) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 7674737329858134196246) (lf 2105589) (lf 2105589))) (node (node (lf 12013723795) (lf 139646433361931) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 1026938369496236086) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701915) (lf 1103486373048336416) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 891813892429758502) (lf 3162391) (lf 3162391))) (node (node (lf 990879889287708812) (lf 119854284357656) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1597507) (lf 918839884616663104) (lf 1597507) (lf 1597507)) (node (lf 57731273482311) (lf 6493884492663606050824) (lf 57731273482311) (lf 57731273482311)) (lf 3195205)) (node (node (lf 15369281669) (lf 8412670155297269645356) (lf 15369281669) (lf 15369281669)) (node (lf 1908945) (lf 9371909876321398472788) (lf 1908945) (lf 1908945)) (node (lf 13503584177088541343790) (lf 936849886958714892) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 3219847))) (node (node (node (lf 1122313) (lf 1144019866924613643) (lf 1122313) (lf 1122313)) (node (lf 62126769446957) (lf 8486529193584326639668) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856248672326) (lf 134702523547656) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310257855) (lf 7305676349792728727578) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 117110136283283) (lf 98963563118616) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559227) (lf 1117018059967332406) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 1103486373450989606) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 7674737340853250474026) (lf 3277089) (lf 3277089))) (node (node (lf 1318945) (lf 7084360466799689891884) (lf 1318945) (lf 1318945)) (node (lf 46734412128323) (lf 8486511185782886891584) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805726941351) (lf 999900281473581064) (lf 135805726941351) (lf 135805726941351)) (lf 3342673)) (node (node (lf 12416508069) (lf 8412724198492798189612) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921869) (lf 1144030862041284692) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 7674566191972782178324) (lf 974899) (lf 974899)) (lf 123151744958475))) (node (node (node (lf 11610988677) (lf 116555749425159) (lf 11610988677) (lf 11610988677)) (node (lf 12550824099) (lf 1035930175722176566) (lf 12550824099) (lf 12550824099)) (node (lf 2040023) (lf 1103490769752735756) (lf 2040023) (lf 2040023)) (node (lf 3227907) (lf 8781587012478017601562) (lf 3227907) (lf 3227907))) (node (node (lf 1261021641035644936) (lf 1144016568389681176) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 69823216705591) (lf 7896125300132025040954) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 1103496269726875696) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 1071965575314260038) (lf 3309867) (lf 3309867))) (node (node (lf 3422871587) (lf 1008900880973873196) (lf 3422871587) (lf 3422871587)) (node (lf 15369609413) (lf 954875278705459276) (lf 15369609413) (lf 15369609413)) (node (lf 1621361844068098150) (lf 7453151215494289850380) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3277151)) (node (node (lf 15637880969) (lf 954862082686631988) (lf 15637880969) (lf 15637880969)) (node (lf 6376005711) (lf 9150621006130030886998) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 8781541973183208931348) (lf 2007253) (lf 2007253)) (lf 94565516541963)))) (node (node (node (node (lf 1597587) (lf 116553870131211) (lf 1597587) (lf 1597587)) (node (lf 3020251173) (lf 7822338320538517733428) (lf 3020251173) (lf 3020251173)) (node (lf 5704933443) (lf 1026943867859796064) (lf 5704933443) (lf 5704933443)) (node (lf 2039929) (lf 855785094336987158) (lf 2039929) (lf 2039929))) (node (node (lf 5436219409) (lf 1117015860944044043) (lf 5436219409) (lf 5436219409)) (node (lf 30239992635415) (lf 112157702848566) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832853205) (lf 1103489670912180246) (lf 14832853205) (lf 14832853205)) (node (lf 3260685) (lf 891813892295540772) (lf 3260685) (lf 3260685))) (node (node (lf 10403094669) (lf 116555749425176) (lf 10403094669) (lf 10403094669)) (node (lf 141300197744801) (lf 9371972912422530613306) (lf 141300197744801) (lf 141300197744801)) (node (lf 7047258181) (lf 1103509465343000646) (lf 7047258181) (lf 7047258181)) (node (lf 3440955) (lf 8781541999571487998020) (lf 3440955) (lf 3440955))) (node (node (lf 10773348927598900822020) (lf 7822338316140471222316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 126458200121538) (lf 9150611993433217990732) (lf 126458200121538) (lf 126458200121538)) (node (lf 925773) (lf 8560027917512914272268) (lf 925773) (lf 925773)) (lf 3391859))) (node (node (node (lf 10000343173) (lf 102262098051079) (lf 10000343173) (lf 10000343173)) (node (lf 4228259887) (lf 8265105214304626065460) (lf 4228259887) (lf 4228259887)) (node (lf 186922681647172) (lf 1144040757645934694) (lf 186922681647172) (lf 186922681647172)) (node (lf 2007229) (lf 7674755344256643710998) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 864785690750451736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629418) (lf 1144031961552699446) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451415) (lf 1103509462792863776) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293463) (lf 1044936279760633894) (lf 3293463) (lf 3293463))) (node (node (lf 990895282853150860) (lf 1144037459110920216) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 5033746499) (lf 8412670166292385923136) (lf 5033746499) (lf 5033746499)) (node (lf 57731273252903) (lf 828744803935240200) (lf 57731273252903) (lf 57731273252903)) (lf 3211591)) (node (node (lf 8412526040113556504708) (lf 8265105209906579554348) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 981901274516242516) (lf 1663051) (lf 1663051)) (node (lf 17047609574) (lf 8560145011103226118156) (lf 17047609574) (lf 17047609574)) (lf 3408255))) (node (node (node (lf 1188963496369373188) (lf 981896874993221643) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11216124835161333678096) (lf 1035926877858742324) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134423) (lf 1103492968507588616) (lf 14430134423) (lf 14430134423)) (node (lf 1153061708849987774) (lf 8560054946807259938842) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 954862087049461892) (lf 112155286749208) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559221) (lf 1144040757645852726) (lf 12953559221) (lf 12953559221)) (node (lf 193520556703776) (lf 1103503965637296166) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195173) (lf 7674737344151785357360) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293649) (lf 8043591158634331406380) (lf 53330676293649) (lf 53330676293649)) (node (lf 11953940565911115702338) (lf 9150611986836148224064) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 9076870068535266394278) (lf 8781505937789120135176) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490133)) (node (node (lf 11879637129) (lf 8486529189186280128556) (lf 11879637129) (lf 11879637129)) (node (lf 44535388872717) (lf 981902374027870294) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 828753600833699860) (lf 2007267) (lf 2007267)) (lf 139646432641035))) (node (node (node (lf 112161729912964) (lf 1008923970718318603) (lf 112161729912964) (lf 112161729912964)) (node (lf 169328347856932) (lf 918839882200645686) (lf 169328347856932) (lf 169328347856932)) (node (lf 2040033) (lf 1103469879568367636) (lf 2040033) (lf 2040033)) (node (lf 3326211) (lf 882806692772347936) (lf 3326211) (lf 3326211))) (node (node (lf 50031738707987) (lf 1026926274868150296) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200686117051) (lf 918836586081779770) (lf 140200686117051) (lf 140200686117051)) (node (lf 6913024035) (lf 134702926594110) (lf 6913024035) (lf 6913024035)) (node (lf 3260721) (lf 1071971072872398928) (lf 3260721) (lf 3260721))) (node (node (lf 11476967587) (lf 1144008871808253996) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 8265105227498765598796) (lf 15369543813) (lf 15369543813)) (node (lf 15638257893) (lf 8781316788803793485836) (lf 15638257893) (lf 15638257893)) (lf 3440993)) (node (node (lf 1044936279761125512) (lf 1035926877187260468) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 7449731147) (lf 9372062999808240975958) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 8781587009179482718228) (lf 8121147495) (lf 8121147495)) (lf 837768490630152203))))))
set_option maxRecDepth 524288 in
private def p32063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc38746c58e661b12050c78301411e063c187808ee71e0c3b947698f061da23afc7830ebd00ee3cd803a8f131e6c3c447878f361e1a33fc7bd0cfd1c9e39387988ef31c9c3c947578e4e1d5a39dc7270e751dde3bc87968e6f1de43c846df8f2a1dda36bc7950dad19d63db86748db71edc39b46b18f6e1b7a2edc7a50bb51a163d185da8cff1e742ed417b8db605ea050c6b1014100ee342803a802b19fc00a467b8cf6005233bc677002919d633a80148ce319c400a4059812a013c02c50698156039602880e49ee317cc7b8452d8bea14b214bc5f9052d14ce2fa85328a5f17d429745318bea14c2227c5f7089d0a562fc8294853317e414c42938bf20a4a31ac5f30c69060e2fc8182a0cf19943214059a05e0162832c067014e040237ac50f004504de36a8160826b04dc32081348d9b08fc04d830904b10cce37a86cc86570ccc31d832aa0c712e44de46c78f6a1b1a830c06501220884018806ea0bf007c1c4505d80420e22378c6f104151aae2918c308393014c0e4408b8d56022a82dc5cb0821416639e868c8dc71b8c04550578e7e1d2e3db874a8d4b013c04586a50f6a1a3402e80050f713fc60458ff101cd415603390548dd70a84375505581560a848005053804e01ca828c3f3009e0cfc1c7504f809e0e3a826c74f08211abe357808aa097022c35287b50d1a0172824c04f01e2039a823c4d92065411634887528cf3013c33c4fd58d4a022a3dccfd503911e7e3dc879f0bb540f6027903ca0871a4437e504181e240fe04a8061809e018281ec02b00b140ee0788095047a1baa81cc04f1fa140de027802d00b53fde184825e9fbf136420946eb809e3fdc3bc86eb038e003c0028fde9fef013c34a86bf1fed1b8e37181cca06b1aec36546a7802a022c35386748e731e9c39c47478e4e1d1a7f1c2bd01163f8c0804f5b81163d6c20750338116104c7adcf5b0d491ace014804f012a016c35980cca0634084188502fa00a0582816c04f011a01bc02d902b8d221a72103c2bd040d40a621184b30915409e2598c22a04b0bc418550238f7e1c763dc871c8deb1e5437a46f78eae1c9c35146a18dee1de435050218f5a1cb280fc39b08d53f3620e8fcc8d0f1a1c3af4f739ee6137280ec5fd0c45406e3df876f8f721dba3d6c7af0f591ab6356808aa0331da43c187c28eb71ee43ad501781da0a0280ac26b05013ebe185871b9f5e1c6a809cfc104fd404630384b90c99403e135827ea01b1ecc79f500b8e1e1ccc804c7b30c49401e13682f705811eee3de87bb1f851ace35987b70d1d3ffe1358ffe8de3022c35386f08ddf1ed437746e78f4e1b9a802c6d50d231e9c348500381e20582800c05101163fc40744fff84fe3e741604ff98f7a1c6a7f9cfc10c453fbe3788ff304b51a6e3db869a9fa73f4c12d4feb80d2014c0ba8ff904121b943a0c7b70de11b8e7f786e68d03014c7fc467d8e8e022c34086ae8ce71b8c37586730cfa1a343a28fea8d531aa4045467981161a9435486730cf21a343a08feb9fd601727fec7a70e813fee37587790e893fe60ba81c89fef016400180e484bb09740454ff580de096434d8ff38f6e1bea7f6cfed01151aee3d386ba9fe31aec7f7c7a70d513fb63558f5f01c90976356825d0e0319f43804feb800e0e3a35bc7b50d6d3f4602c808b1fa21a327f4c7950d993f6e7ed86e29fcf1ed437146c98f6e1b2239ec7b50e793f96081808b1fc71b24353c7b70d4d3f8636881628d7b1af43ca86e89fbf039402c8fdd8d6e3f6e3da868c9fb31edc3594fd78cfa1baa7eac6eb011619f43564fd381161be47e8c7b50d493f3e7a286209e93101c1f547198bfa3d22344c6890e313e767ce871a8313061c0c485f09f9b11047e5c75f0c4a1a1e34387b09f931a2c7d34fc78bfa3f0c345c68b0f753f163af826b0d0e1c341404fc38bfa19327c7cf8f0e353f063d587078f721c1a7dfc7ab0c491a0e3d686830e5a0c2a3b1c7630d171a2c3d486249f7b093c1854fbb883611027dcc0c105013ede2ec82809f6b17f43124fb38302008a7d8c15d09b93ebe34587289f5b137420d877f1f571d742204fa98f021a1c397830c9f4f18243264fa582ba0c327d1c7290e231ef43884fa189b61d6c3dc877c8e131c2418686830e593e7e3dd8f9d8f7a1c127cdc26905013e6620d8f809f2f038c15547a18f42176a3aec7af0eb93e56308865c8d871a1c3614f938ee61e0c3904f918eb21db63de876c9f1f1ef43d44f8d8d061c541554f8b8bb61dc43d787a09f13115c7c3c7591f0b1ef43b14f838f5e1c227c0c60f1eff038c22c4f518bbe3d427bec2e30c853dee255838107d53de625083cd07d53dde3108f7589b63dce3d687af0efd14ae2fa852a9ee3198c31a4f6f8c120bd41544f6d883610fa7b5c2ff05a13da61a483d097473da45d1856b0ae22e925d1cba70ada2e8a7b4cb9f173a15bc5cd4f6785b60b527b2c6671ec70b843214f618e863d7e3ca86bc83070b641388292830306040c185f09ebb129c1f84f5b8f6a1d3a7acc5f9036a14ca7abc1bd0356008a7aac4af1ea70ba43214f5185c63d3e25786429e9b06141094f4b8ab23cda7a4c6231e8f192c7a2c7a91e871ef43dd4f418c02189279fc6030c493cf6216842f00453cee31285d704fd3ce613682ed057d3cde0c281d29e6b12cc799c4230911) (ReplayFast.packedGroup 6 0x127c24b80dd0222203480a883ca23b0f2443a864f1162447425c846f110944ae2838022a23b193c45885fd0c4a1ea47a186490b8e22b2885c4b709193de6033806b083210ac88543c9880e0304894889307921df43ad844706aa0f747bc886687930304894889307924472894c06700d64374893c41d1f573eac3b843c981820f2441e864f116217f47df806700d21c743ad84412243176416243c9894613640ab864f116217f416e81110276010431280c10c9e22c42fe87ab0f521d6c7a18441088e193420c82eb09360b44059827700460f241ee8866a23b030432788b100ce01a426e84b1096e12e444988850862447c3d5871d0eb611042ec911189460b148888496a1ef1df43bf875b0f5a11042ea8624a1eb057426f464f915a440c87b88a321ea22b431c806700d601942d087f300fa193c44983cd06b20fbc6ca820d06e20e1408780228c9f43dc45190f50c9e1c843b9871f1f0618e4033806b223a123c86e85d910ea0e0422780c101ba4482892c50300fa18ec107859b046e36441e581bb03520434011464fa1ee193c45151218502203288bc0db089d43be28385050045193e87a8665113643bc3d88781222e193c44984b1115a136c203840b10ce0ddc7bc50efa1ea198c45791170c9e224c2668f411109193e87a91170c9e1944456863700ce01a488e85a10b3a1fcc45185030be2165c133820f21dd445e033806b222e224c892887521ba1dc43d69120a24b445c44991250f564482892d11d21ea199444d88ad0c7218dc033806b00d21dbc24790290b3e16842ce85d9110a219c3f988a300fa0b1430c83810a0620f429883ef0be209e413b81bb22470f2c0115121a1ea198c457911f9e7e20a288ed0f50cca226c456863b0c72019c0358419091e1dc43b7875d0efa167c2d0859d10ce1fcc451807d223221d42148381110a0fc4259911b880e136a88cc441087e03041aa813f07e2055c20384dea22f43d431c90fb10ce44561e6911382161262888c1111079443e2158494a1d3019c03482db05ca43a2886c2db0c85442e2478892a0434084186510981ba0a5a883c5f51ea544161e691038b3e219a880c06700d612742529100a1eb43d425790fca203224c86e8874a1ff0bac18650fd90ce43ee2cf88aca1f3083c2cb50f5a1ea228c87bc59d115943d62fa864321e70ba4878c7f30b4222b2877c2c5107943b6281852ca1d7083c16750e9907a2034873c26b05894396131832c8caf195c16850e3a0521dc4870c7ad0c49437e13682f7058d437620e848ea1b7186433050d980a61d147fe8fd70d52002c0e450d78942126a86ac69b0e7d434e19f90d1871e416402e50cf805a433604b805ca19714242ca50c9895204fa863c02d071e431682c805aa1870a8407250c1812600cc1ef8072833f085c0b88fee81a31ad43708677033e034285fc12d0c851bd628886f4a17300ac02e4f2fa1721e72790cf2f07ee10047904f2f9e5e0fd479150bd803e02cc05a839f2177153c2aa85f0a173167c20750b7895a190a1a5c34d069617c2378c069048a1bc435780130e8e0e327f1c069048a3f8a85ac2e705251bc60348245057a1bc27edcfdb039142ce3c78771091142c620e8488a15f119c07550ad8bca18d27fdcffb039542ae01383df00b640ae8158070a153140c29550a7811a009c02d50a58cce1972851c4ab0c851bbe15e82450d8e1bbc84f800f041542861178264a13f0af40804feb82e208247f5819ca13b16fc284859aa1370ce41c650998e4e1bb284bc1c900260e3a84ac23d0a7a17242da43598a06166a0cfc359033d3fee7fd8392a12714242b15091a08a103a802d00502c5423e32c85bea11b09ac15f508b87be01c2844c68d00b9421e13f87070e560c2a33dc0e71ebe19ea118c2310c8542162f98642a107115407450818e923f82826c749209941fe00e81bea0fb034c0d18022a06b039c81a81028b6f1ddc2db507b88ee0ae283cc59b0a0614440df50778576040283ac181037d41ce2fc85f3057141c63a3838ea0df14fc836c339071d41ae2ce88ca9fdf08ec7f78208a0b70ddc7a8852aa0ab1da43425053805201621f4c3e900fd413e34880609fab009c7ea502d8e620c327fbc347068a17c27fac7110e091ebe04b823b0056085c0b882090f5e1bca7f5c6e10de53f7e3c084da8f4f024401882210f4d3f5603787af0d391ef63d786fc8f7303c483447419fae1a5402e47258e821c923dbc1cd0f6b3fec1c747af8d2201723d3c0651fe91e9602987b88dc7014c37147a3813e416a339c0550ce5081e03482068f430264207479d87ee3f7a3cdc23f1fed1e6612490548d67029c359479780ca40b23cac3f5209d1e4e03290528f23090c7f5405d809e017202fc04f00bd016e027805a8203019c08041c780a6071a039c06500e5082603482088207019c081410580ce04121c8c05507210e3e02a838e80df019403743c580d60f121c6c05507190e5602a8394872701541c941cb80a6072a0e7c053039d073602981cc81d3014407440e780a2039a1e1c06b078501c6032807080eb019403a420b80d2082a1e3c06b078d1e3e3d787a08ecf1ebc3b347158f5e1c5233bc7a70ced1e0e3d3878e8dc31e9c37046b58f4e1ad23a4c7b51fa919c63da86708e671ed43a4417b8e6605ea398c7330e611c8e39987228e1f)) (q (ReplayFast.packedGroup 6 0x1af407451f39a8603b469e4f3181e23a12795cf311e5614f47964f318a7e151c79851f18c9a3f7e7ef87c2a3df0bd47d391ed861647ae39887c491270ba444951e98946044409c51e78e0e0a028f2d1d51f01478e07880f31ba147861738f4ea3bf0b5c19851dd8946190a8edc6110b163dc26a9ce231aa603c474051d99c4a35540788e82a3af14042b151d59f0a1dea7c3c41b23a63e1c7c051d381923eea8e8c6930e860e34003805aa39f16442c9855ca39b08f43d246738ce607228e5cfa3061947262f585ef031d471e0b791c5849607223a6c7390e99470e1f391c186860f428dfc2dd1e9d46f602886aca3770d442f851b989263da28dbc049089a0e2281ac0ab01da40d28dac15d2042189a8d9c473236318043018abaa35f05a48d345158e0a1c3c33f87b30a2a1882474c8e90ada239a8d6c2d70c8546ae30b865aa35317fc31051718ae240727b1c66d1ec5175e2ea85d722e1469e25484f4a32b0adc8ca51a5827604e48d1c04100fd46861e683eea31f14048c740d784ea035c14b519f896e12228cec2e900fa08d28cdc36d06fe008a82fc01720bd466617a830ca32f184c8cac66b0c69464e0d682989fb73f6c02e51918eb23e1422c518f8afa14aa8c6c2df052542163359084a31719ac2c58634a3131a143af843ea30f1d7c3425185895e0fb28c1c7ab1e7d46060da852ca2ff1eac3839014a2fb0324805d00b05011e1e3c3870a8b7316e43bb86aca2f70bdc38c51798f561c1c8075177883a11027cbc60f1f2d45d6386875f1f7545ce20e80c922e311048b7c28122db1c3c3b0516b8856126a869c3fb21a545a630191689f1b3e343e05167a2ce0aaa8b4c2ab0c4a459e34487b2a25f17e48975165896e122a8b1c78f0f8120a61708828a2c3011403f515f8c6e45760c5818d0be1456e3b7877d09b94566029816f0ce1455e0558fc8a2ab01ac1fe8748a2a70924354419b82de066a8a8c041229f08ac03f514d8c0a192a8a5c229229305fc10947bb8f761ea2246c431091945068108f3ea18b43141c642afa036122a153c2a70bae0aba88fc02707ae01c2882c4870785440e02380dea20315640e950fd8cd2190a34fcfe90d3e01c2080c0ab020143ce05280ab1ac53fc633a868e9f9301447f848b1880614ec1c748af8596084a456cf830e59226e17b8fc8912712bc03e813e90a7106c42948858972404426e88758f021f0a429d011088220f63ae87c09053098c19a480d835a0a4a3f9c4a50c851f6621884968c9f0ddc29543c98fe6224c1e488af0c9e22c4033806b101a226c25b910b0ee21d9c41e887508e222143ec84231f0220a241ec64f116212dc035806722161dbc3be84dd0ee21d9c1e488af083a44a441e8477110920f632788b10c0e116407687d8901b0f2445787f3112620f4429866b05c6193c458806700d605ac23a847b0fb2221443a8607097e4374894877301921f0c406864d05660bac197483d879222bc32788b100ce01ac41e889b08ea11ec3ec888510ea181c20d84bf21ba1dc43b3845901c620a241ec64f1162019c03584b722161dbc3be88ad09b91fce1e488af094643cc2f986430cd6214c334889b0c9e22c403380690fe620f417882c30e3a1cac18688ad82ba1f623f9c11121e622b43f9806700d6019487e91051b291fce45684a30fe6042c09e47f38b421fcc03e9102a1fb128c08f864f21fa0f3424d85eb228543ee03e8238914712dc26e43c9915a0f242ce88a29ef312fc248486788361d6c21f43c98792193c88f87ab0ede3de444d910121f6219c8a08893228f140c8a2c3cd228716fc2ca514180ce01ac86e848f10ea106489e50f18856113a874c2f105853de687e90f100d6447c3d5876f00ce0f247bc887521ba224c25087b10f021d6c38e806921d201f48a09119224220f28a0c4a100fa044409e513b894217f428183cd092a44ec2ca513f8b5219227bcc64f1162019c0358f792216224c24f837b089d44f61c0844ea27716a42588648a26b09a417a82aaa25f0b7c3214445870214c21e4c0c10792226c89a889322762034222883d225e449638f8f8320291116254806700ca01a416e844510ea17dc32188ad0b3e16842ce88670fe6449445144458c9e22c42fe806700d6437420e87711f061eb43ae82850c4611140c885690a420d5429988a2a27744d444980c101ba44a443a5139841e3d9a89ac3c91136030432788b10bfa44e420c842b10ea11043ac875f1e863fe43d88621225e20f489a864b0b8222b289cc3c9113612742648495220a22b289bc5030b2944d6175849d0c9e22c416e811105a2178c32188290cda0bd4429512f8c9e22c40339007105144760b5832ea2230bac16843c9a23a21d406090f701820f2488e8875225e44a444984db0962447c3d5871d0eb611042ec9110a26712841e68494a223019c0349110a263128c246512fa252224c32788b1083210c422088850eb612e4896511d8792193c458911d08563de4449876f096e44b63be84daa23b0f24060864f116217f425680dd101a18943d587b10e0e1e0480a84db107a12c425b8893091b044424b43c9879221d4060864f116217f4033806b223a18843d587a90e0e1dbc7a1912d091a193444982eb01ba203480a883d05ba04441688267050144b61e488750ede3de438380c10c9e22c425884b71126) (ReplayFast.packedGroup 6 0x180c2ff8adea6d3180c30089f8a6cf4d9c52784b314894d9e25c84b714794d9619781e706614d8e16e82d126c3051409c535f85a24d7613b827900454d6e283818ea6b318949abc6030c022a0a9aac2ff065d4d4e175865ea6a30d4c011534f8cce0bfc32f534d8b1214aa9a5c5f504ee141c2f8512d896644b479a4fb9883217647dc51eda3da192a9a4c4bf240d4d1e2fa91bea68b4b6417a91eca68712e47e7534186f6463a7dccfb9089d4cfe07e848ea67b160431a51978b02465a99dc15702714ace20e92b2a673088c98053378ee21d9c7c053358ece1dc2982c66326093f067e08284a5cf12dc973533385ea40425f4c4bf096e2fa21c1c4ab00f20e0c1f8533183d23a8a997c0c10ac94cb625f8be2a65717b41674f739ee61892888c507034a14b27e1cfc301fa4442994c42313611a0e3418622a10f0bd48435309849e4c22993c41b17c14bc69788620a64b0324220532381921592990c2690f3e3efa98fc0c90bad4c762ee85df0ab94c6e22a8d7aa63345bc22353178e6e1d1298ac4b90c914c4e134860d0cfd4c462ff89fea25714cc296838522553ef61758fbca61f4c04111830aa593106c9648f9aa61b065c809d0131e7d4c2e8b791d2a613055c18853078ec21b1407a53058c22196a981c9bb032e4c06134827ea4e7128c16e9272a3770d3c8dd52ff8bc2190a97ec26925f946a612782329f6f15b48d445d78bae3eda97ec19104fd3eb625c8faca5f70d6c7b652f98c361572816d02d0f894bde1a19294a02709a480952f58c3217c2979c70725dd4bc63d5876f1e694bbe80a828104d229d2976cf3512654a8617092a08acb159431252eb81aa008a974c5c506153f067e08626a5cf12e45ed511789560e0c88b52e58bfa4382971c2ed22814a263319288a5c30bd48a0512d8ede44b296fc0fd21cd4b7600f801b01bd0a0e1348282a1fb17cc87e5031a062189296dc0c91f994b6630482f50c954b5e06080fd02794b56084813aa23312bc3d587b10eb61e0488c4f9d9f3a4232969c2f1203a3e3c84652d19f264372967d0151f8240721a8c351068614aa94bc56f257e4a5c3e052cd8ade46a2965c377231d4b1628092c49f6f18943d587070eb63eda964d16d08814b1e0c883550a613e4679a8f911f754b162bf855ca587404c31352c18af6140495c5127a24e4ada910c57b24414afe30285ab0c914af62598f86a577080411481fea573184c2ae4bad896e12e45d645658aca1eaa95bc41d233d4ad60118279086b10d42f852b3a33e3e4421f52b1897e2f92957c8ad06214ab63b6877aa5573e0c3b852a98bba190a953c1ef06594a968738f9d201d4a8e1788b1ca543098c11c529f8afe14b294ec37907e148469088f3ea5371d843878f9aa5330e140dd8530a52f1eb480e514d8b56453294ac1b10a614a4e38e8f38a5230bc47ff528f836214ca946c1b10a594a2e90d8446a513184432f528797f616745f85285924e16744955283997e34b426c8d28a503408c3254fb79f6e110293fc09f1fa5226e304889aa0fb06cc83e51d1813247428a9c05322a51e8e1fc87a2a44700c4911523380a648ca8d0c4a12341422e049908a9ef3108c7bc50ab812642aa829c0f320a5081e12282068f3b02743ce479b81361e6a359c0f30d6549d62519274a46300bc9185203895e480a93ec2f51f4d1236251848c8f2702343c94f6b85ae3daa933c27124cd3e563318f94a4f7010c0df5279a4de20ea93bc5470ce549d60888498a4e70444938c4970bde0b52937c06700d2439a936c40b09b51a1e3438f40a32b162c8ca526b82d6469a934c2ff0cb9499e16c82cea14b186485252658bda158a931c0f10dd549867ee805aa4bf09c416c82d087230ce41c850d1842e1b32339d0d10ce54976332865ea4b715c42b78b18a4b3182c300860718811e5e0138796a4af05bc12481c6a4ab10ac24b52538a1a008a7e7c5fd1f9e1922928c0390a460d8a927c50f07961652926c17d03a5492e1078232a06708fc04f85d32065492603380ab0d4d034601b80d0a38b151c8e25247895e04fa922c7330789490e255844ea48317842ee846aa47f107421f468b8d16192291ec6830c4d48de0f99236a477026c7e443298f021cba191c3290646190a370c45501cd066e110823d0f4e48ec183869d0dc2066c13e82b8a4770884037523984ae0c4291bc1e70a5948d625083ec8ec718043b18456a44b0254912522989d248a2919c06902ea19d2918c08f00e148be06786b50d9548b6295922b8bd6113a914c4ed0c85489e150903aa44b03c4802805aa447088403952218a0214aa90fc16f038d48762d582f52299486e3b0870f050948662f785e908d5485e0ba87a4a42b14f48e3468184861a023ddc7bb2039484e2818530a4231eac3838f9a82f305e40bb867ea41f1a1c310520d8a0214b28f0c5f923c11bae12486ea8acb1c1c14245618aca17942b0520b9d9a086476c52098c4e1a1c7b6513d885212ac89e52078bfa1922902c3cd0b29480e03e83f0a39b05bc8e6520185e23f0a1e1c33f078545fe8bf8626a3ff03b426e50d1802600148684f718c223dc28f4c2dd23d147f617190b6a3f71a3439e838ca3f30324223508784d2421a863c339218d47de821825a9bab1b6c1b04d3f81da34fa6e7cdd501e203cc6e74dd59baa03bc70051f5839e))) (q (q (ReplayFast.packedGroup 6 0x47f2a48c08d21a5523e121821f0a363faaa46c50921f1522e3038f8d202152262f782d0a90f47ac9f146578bd2179c088913105ba195aa42c3f902be4132a41c4510901520604f8310884b029421284589e63389c7988d56a8ff0b7416847b5880605bc3da547d877e1652a3dc71d28e951e630f8480a1af0f3486b502fa05e0182a3bc0ad014a1102a3ac26b058141c68388014a8e7106c22b547181fa401aa37c4a3210951b6076830ca8d709ac33f50898056456484454698766113aa33c5830ac53fc67f8805ca8cb09b417682a8a1d70b6c8755463a1f2083c995546181da50da9aac66726a93c862588f20a82f01f4a0b543b89465002935c66d24d5492e16d924aa447024491154138946504a8e8c2d92875066e046819a9fdb01447f647b58a8e1ed48e250c581e247447af90490022000c86252afa55e4052a29c665093a514a8b7d1d304d645baa2fc2e927c92036172880ca8bb14ac888919aa8b70b9432154598c023efaa2bc6c9020151562e78310a043408431147f38cca1fcaa29c4c709e94d5616b9354a30314048c05451896e3e9a2b3c5971e9a159aa27c5e70bd202faa26c3810a550dce28283730a55512e364868ea847155c2f848db85e2236a579d35d28450e1e1c38af2a89305140a5813aa84712b4a118022980f141c0d4852c97d304fc09d80b122052ebe02480de96db2fa45d78c0695cb2b945b65411828a04d292cc023021a4d7a7abc43306a5373e92c94109a7f06f47ab4d3b9b9e351469f8d3aa88f085c185544586e610b422744358c3610d2a21c15305a125ae17a82f112d5510617882c0a87f0bb45015413821e504a7e0c0c11f8150f6025852aa11700cc845543b84e20a52a1cc343004550de05280e69e430ff47905435869e0f427a3c5031e8d1c26384827ea8671c743cf848505813d5e1738f56a863041c09c8143017d455e3049134965711548ab4ae596560bb457253e385e20c32993d3e3264e2f027fad3011fea44d2a16c10b092d508e06a810d26c5459e2fe91671f693d5e7ab940f28592a3ea118a8ea85f20f4223542d81a60a52a15c02900b550a60698022a81f09cc13a802295e70b9c1b98af287d301141f449dd88d2117c2f849c993ba275425989c89e8f503c2cb4be18bfa3d1a345c5fd0d152bce06e9428951f2bcc17b8a8e975f12e45f04bad975a2eba811c2f10c9a408c161542981ae0a5c1398022a84f037414c528189623f3a8c2c07d23092ee61789281058529be17882f514dd29ee96c8a7b0c9523de17688f6975f2ebc25f8bb8a76f4edc49884bf124924e649c9425896624ba574c27b0be12a0657482f71501508e17a8a7b85e229eaa10c4a30216126aa0fc7150f81507605980b50be1506e07e93369f5b03247d65419828e04e2a0bc4af07dd29ce135826914e550568bc901ca81f140c0d8940ea82710e424b54118bfe2fe2a07c52d0afe16faa06c9f305ee28129eac2f527a94bde174807d036208da938c20f24e24bdc10785030b36501494c83cb26b949c61748111094649c4a05c15305a54bde10785030b364bdc1e8540982120b4aa03c4a91ec550160848f66a80717f43018ae294bf15b42b88a5ea803044424d53ff89520b7483353f1897e4fc29fed36b0c414fee20e841b17bd4fe6336912ea7ef0bd418553f585d645029f9c41d08362d129f8c4231efd43f616e90fca7df27ac0cb8a64a7db181c80c8648a7d70acc197533588464cd2157c607097e108c1578648a7d30b74181810905a14f9e16e93e5895243f2994c41d26514f8e20e842317694f861759168a70b0ecc0fe52538c3617c428592528a2b180c28a450d8a1a4e127e1c4bf1f854f7e1b7844ea7bb181c071927d2033406422c53db883a3f0e3d587a90ede3d0c7e1848aa5cb404497287c0a7b3068c0d98022a7af09a4304878ea7ab12dc8b2901b1f4d4f4e37b840ea7a31ccc34c451584d219fc8c485150f5209fc2918620a643180c99053598f564d629e7cf850f514cd630780e326691a1630782690d094f367fa8280a66b4cd424544c381161b7c26153cb8c0e108c25f82af0c993de625f8f79203649f29e4c079248d4f1e13480c905014f1607e8138a0ff011c83f53c3a2b63cd29e0c4b709722f7a9dfcc1920522ff29dec6070c122ada831c4b720c54eee93e8f9f26014ee6303860913f14ede25b84b912454ed67d288ad0501476e15a91daa76709940fe53b18032007406f5335a66a116221dc021087545ae256811122d54ebe25984dca66f108c259933720514eb65bf80e3153145be064916ea75704e409d93a98082037a9b8c02126e14e9e13480c92631464620d9190a74b102c510530781c63eec0ae9306a747102c87a4f479e8e1892871c60121c54e8605c80eaa73f479426d539d88664bd29cdd3351e693d261df8f48a73310cc1cb8352a72f06d4297539589724afa9c9c4b105d64a229c8c04502794e3e259926ca71b108c2598f80a717075c2b1530b81924c2a9c4c25504a2022a99dc0fd26754e1e0649176a6ff186c9bf538583a2158a9c1c6710e6a0d8a9c0c4b10cbd4dfe1cd8562a6fb05741884fcb8c063f2c91f4f759eea18929bdc07f0279459620e9164a6f306dc2995377899a12329bac37726994dce134860305514dc600e843b26954dbe9ae82cea6db12e47c3536b8bfa) (ReplayFast.packedGroup 6 0x3f6a84cd099039155ae0eb8d6eaad307946b752a383ee35ba801c6cd0dff0c2437f4b25a5462d7a53bc96b14ee16945724aef95de2c941768ade95cb2b645b082ed163d29de2d2899d933a2a2417b8aec933b0bd41788a7493032bbc17a82f114ed25b6232845d0be125ae4b5896d13020bdc4ce496b92d625fc176899091ef236c47b890291db493410148db91b623b2547ca8f15c9382679f8ad89b0b02548014d819b02087410b8d849b03360410c8e08aacf168c4d6542d894650b2ab2c4af07d5558eab18df907b635e2ab1c3df07aa35da458c339116155866978d1f0a8e3382aafc04b0711549e02285f50bee0d0ca93535387aa4d4a82ec5f50bee006482e555d84961a9266dccdb0a7a14fc6904cdb99c614ec66d46f78dee104246ec0110719236e46d88dc9f5710747d5848896972ac458482ed16852c3e5878abf05da2d2a41ec83d247d556e0da929eaab3102c26f4f8f9e7e3e3c79c520b8952419a8f5d1eb24f9376e10e82191bb536d6013905929cd352e2f485ed0ab934de73e80f11c3d34d69058db49a6734d46a58d33042e34da6a5c219043a352aaabc1e30ac549962f49264a1cb1de43764d4f9ace148c6b942e185c243926a4c2d705a534d669a8d490442353aa80c6170a125402aaad09d0b31554e010801f04f548ae255838124561112aa8c2db0456553e0a582d4822b008c08a935e9ecf007c107827906b23d9c08a83d0aa9b0b940d68232aa970bc4a3d93e2aa1b17cc2fb85f914ca54345ea55498322080aaa3c4b1226555162b8856f1281550e2b6894894af297c52b856f14b1550604c809719ed05de0b7817704fd3fce3018ff3260154fe4a3859d12a154f62ce8926aa7716744a7550faa1e296aa9cc59d179554de5d8859d176554d62ce88d6aa6705bca98c23d039154be632952d83de315aa95d05900bd2e4ea948b930b3e307aa94c5a30b3a2e52a93c3e70711549627c9312aa4718f42fa863f0bee0d0c8e0838909264e425e1cbc50b3a2f0aa90c099206d547e2ce859f170154762fa85f30bee5462a8dc56f128554665e58bd50ad62f42a8bc59d186552c6a588c22aa2717d42fb95132a2b15bc2b88bc6aa2717d42fb9511979215b45e7550f8b3a2992a86c0c9129d24e69db8939127d542e2848596aa1314242de8596a3530bb479c830b040a46a285bc5f705d242daa83d41d004554162849503873616f497cc58325f154062de855ca9ff167449e5275879a49d2a7ec61909a6197aa7dc2b903f5510e0a69442a9f3185c2de855e8f4f0c2411f87a6a087410c81e54f78856435a903c4b7240d3dde30084b31eed406620d8607202212e480c54f5805e023c03785a724611d3619d83c50e9a0d8aa79c03d00fd3e267b6841b1f1153c617b826d057d468e1f291a2a9df12b422754ed8c7e18f409c54eb847a14fc00647b78a7e09243db4e5f80d2019c72f54e98c3614341ce802295df2d9c57782f7151549de2019276a9cf023402e4faf9e720bb47d754e58cce0c0432f51eba3d64662849d0930b7d1bfe0b286d70dfd538e05580e6a9c302ac08154df85c604eaa6ec4932381536e24191c0a9b303c402c54d7804e4892a6ad15d0425410e8218258a9a714fc33954d184921d22a67c33f07f60e3a160c26d0581533603480671b21532e010801f04f63fda18fc31f0b31532639d86a2a98f14042bd852ca98b050c09c54c3807e037aa60c349073d436629e91c70dda1de42b9400da1b20e3c00680130f4952fe20283f909b516ee20285baa97b014402982aca97712742638496a97302bc07551e78192479aa5ac09723ee0172343c6871ed9460629090128a2f106c9908517202526a6025905d037d19268c089590c9226b44d5856f135215a42b889a70a0225bc29693cd8322404a9a9c3f3082144d602581be8c9344d44d08475134a19248c08959056e23044b7899304d24d4c4d782f5276a0324238899ea6a746044ac8649056e264c4b78269118244d44d086150cc611d423889a5133e45cc06489a3276a13349a951358c9246044ac847d133e106c460896f0192038c134860f226a0a044d787050c22198c3888f8505564e0422c513584d20adc460899301c64f3489a4649a96a192423f89a48c9315a432486350c2a26848c0895912de3dc44d784b91f0e2302324c669134a15a47b889af08ee268432494b588fa267a324c4b90c0e26ac2b486490eb63db42ce83552152269a8c0c56912de46044d682b51ee226bca5a86690cd626944c982f508ee23044d094b782ba2212a5ac569230226b485689a7056a18d430989a90ad626aa856c2b5036a52d4149863b215a14b2a5ac5ed0a5952ce16c8296a30346044d4856f135546062b49181134e15c44d5439d8a160e742b15163a2c61932a58cb1505ee2b2a94fc503253d52be1e78494a95b3cdc0fd54ab809650e2a54c3e5082d19263be87bf09b6171c3244ff58c123fd2a53c4871c9952962a3853d1de93e363048f8d1f4d528e16e82d10bc646fa85fc12f217d412e027904aa943027c12d84110eae1c0aa25c029014e0254081944b00b5527e1fd833f07190c7e109818d0b290c5618f83150c8552762c490eca9371624281928ca933140c2cb547ba8f61caa92ac49f24a9525e2fb90b6a92b0dd48b0546f85c651ba9c0c2eb2701524e33391fd8bee)) (q (ReplayFast.packedGroup 6 0x35e41c9808b1aea039c6b484bd1afe0e946b984c50492090c6b88d6b02a6353c2c88d7b206e558c26c9090898b19e46bc8393038a039c3528d68897b19e46bc8393038a039caae8d68801f19e46bc8393038a039c6b4800f028205146988d631ae2019c12486a48727026404e84bc838b022c6ba81c5075a34c20e2c39301ce35a412481c51ae2353c6b38fd08727022c6ba80e71ad20eac1d18d7d1ae62cac0168d7f209601a403586e31ad5022e0738d69072635840a78d71049219e46bc81431aca02743cc8d3107ea19cc2a38d7f0cf235e41c98d610286359404e83f50292358c03380e71ad2014c0a78d7104921d243a781511af613643cc8d31081e0f4c04586df0a6a16fc32284c50906121c6bb904b238200b46b947998cf235e41fa83931ac205246b1806701ce35a402981431aca02740a78d7104921aa47fe8d6c872719e46bc83f501ce35a402987991aca02741c984551af6054c0a68d711ac643cc12482a100ce1aa47f68ffd01e234c46b6c3bb076a35f48378d72872719e46bc87991aca02741fa80e71ad2014c7ed8d710296358c0338f4b1ada1aa47fe83929adb039c6b4823d1ada19e46bc87991aca0fd404e90c51add3d2e33c8d790f3235941fa809d218a34c40738f4b1ad13f6e33c8d790f3235941fa809d218a34c40738d69049240047a5c53f2af51e6633c8d7907ea039c6b4800f0282051c0a28d311ac635ec6b8809908aa1e626b7d5731a6119e633c83b91a611ede15092568cf319e41db8d7c8cf3039c6b486791ade02546b281431ac2051c6bd81451ae25604150853f08aa1edc0098ffa9adf19e40738d69074e35d429f800d049235c46a795851acf3f740304d4f828a053c6b280f11ac12cae1258fda8f7b14242c8855e8cf3020c2dd86791af516ee0738d6902a2054c0a38d610b7635c2371c5911aed16ee9318d6481cf039c6b292a30282051c0a28d311ac635ec6b880671ade07740eb8d6d1ace025c11f802b1a9e16ea33cc4012b01039e07391f48b7735e41d38d750802412a073c0e701e235846b781d71ace00ac0a48d6300ce07746b6814f1ae208fc0a88d7b0b7635fc04a87bd21a235ac79b8f4b0a6a35d4200867881cf55ac073809b012e12f66b292a31a61039eac18d6f03c607940eb8d311afa359c02790690dc61a546bd870101ce35c411f91551aee12f46b081431aca0c2486895692ada35aa25ecd6f03c6039c6b8823f1a6241a434a870103ca35f43718d7b0d22013c0eb8d672b061b1c35b8b2b207a35fc6b28141097a43cc12c86e1042e35d47a58d6a81cf560c35b814f029656146b090f31aea2cac0738d7f2636440225ec143028205148218d611ac643cc6b882f305da039c0338105097a1aa2ac2c14f0296054c6b090f30dc235eaac1c68d20d247d2ab4c2412b1541a6ab5809700c1410e0a181411ac241a46b14fd1828a053c0a58d65208635826a7c3f720951b8e0a98147207a35922ddcfd10dc635f42dd8d65028605040a381451ac2358c6bd8d71165635bc6b481f32b0a55a22ddcfd10dc635f46b785bb03ca35a22ddcfd10dc635f40788d61012a013c0a78d71049a05246b180670d5a1ddc0a88d7b0c8e16ec2a38d4eaad31e6422a8d4f875635d2371cd4f1ad2092c29e95691ac203c46b28141028e05146b190f31af635c403382a1039a1b8c37480991ebe35e48419581874e35d2ab4c24b0286359404a8fda9a9f013c02b8b2b1a9e56246b08d710292050c6b18d6500ce02543a48d6f0df256327e8c40307f2560c6ba4b2b9fa205146b28b2b01e247d68fa8d309fa347d46988fd100ce358c0a08d6501e255a27e8cd311ae209347e880f11ade35940ee81d7028e35b46b38d7b012e00ac202904a9fa334c46b8824d2ad235940a081471ac635ec2028fd10056359c0ea95812b0b025c6b64fd1828e35ec202824d00a23f4404b956bab1e35b2ab4d03d2ad235f2595d1f502a635ec202814b1ac6019c6988095165609046a79584a07b563c81e50438f72358a81ed03d1afe35b46988d71061208fc04a956b1ace00ac82182171ad63d2c79b8d750a6a16448698d76a07b34c404a8d712b1e35b42e4879b0dfa55ac348903d1acd563e0ee8d6eab1b07746b683092b17172412f558180ce560481c5589828a053c0a581531aca35846b18d7b012a03c40338b2b965656246ba4d4f9a620204123824d048235ac6b88d6d030a05140a7814b02a635946b090f31af603c40ea8d670056016c34686950d6e1cdc0e986e10a6a35d41d18d4f0ae60e9c2e38d78ab13019c81c802d074635ca98dd5890ab24c6aac4c45100420e7c98dd31b1ae956060159580ab0f0fcc19d83c4ab0b35f40f08d6ca547003c8fac1e31add003e0078745875a35d2007c00f028635820e5c09f0ba64d4a007cd69254635f429f83b51ae60ce40a38d7b08020e3c3a28fd70e863d7c00782a1028a35c2007c1cb001e420a800c051054247d435490010dce003c0e751f58012002c8fa41c982e2090c0e4504787ee411aac1c3a71af156066b781d71acd55fe11f8748aafb01a412286a8aaf74a8c6be5579805655d298dc153263555de00781c6aaeb026402e5317a62e0e3aab9c1f11add55c604f85d3082555be29f81c8aadb16446bf5317a62e15ca90bc069242d49de12592769fb714f4aae80010016) (q (ReplayFast.packedGroup 6 0x28fe52a84bf147d4cb69968c22a2f345e431055d78bee428aaeac2d7059d3d1679f8f4525b1529601f95069e0b3c14a528ebeaba7278c2ce89ea9bb7376c00055d19882310c2b58c3aab9f27a44f5856b13c557361fd8ef8ab97051c32f55c9860a3ba27b0cf6129c5571e014809501e6016a82bc06904761aa26d3c06900ca369a1e1c3c320ae527aae2c5ef085a10bc9ec8d6ea05b40b48a65567aace2e7c2d389e2aacf1694ab355c38b4a168c32455c189ee46220c7c20d031d51ee07e947aab7f30342ce8c169f473e8c18655bd8b3a2d7a8b6d16d22ed56ee2ce8a5a9f273e4c88555b98b3a56a2adbd5ab1635440619c9100ab6b0efc1028358ab672cfc2ce8b40ab632aa42ce8aaca7031df4395815d27023e9236ec6710dba0672572c4b715c94e069c084dca8f751ec1864209848605d4104503585da09b479f914122d21eac3d980ed014a518438e87310d763ce4160830b0daa01a411d9035013648ec25a81629743167c2ce8ba0ab5f0814a8555ad95fe168c58d55ab8b3a167c57e55a98b462cdaad3cb350b3e2d72ad2c1a1035e008a4f8c2f505e227c2a1fd43f141d568e17682c0ab431674515559f8a06161c94652a385da09b4951927c874b14c41d2852cab3b24342ce89109cff09241228eae9a8b39fc7408d451cf23a0c19c80392201566e0c8929095cb0bc47e3499d933a2b92accc2f128e91af616082bf29c61af4340559785ee404222bc601084612cc31093cf08ad565630185fd157d306e5b68c1a838f09240e353158c0e4c521e1c3fb0785561e1ea9586ab270fd484d53df89564f7aa7cc50929f15476281934caa27544ca8e5591804e539a1cec61b0739373e30f8dcea21f127c88754cd80ca5332856c5872159563e02a86f0a4b30b7492c524980a249229f8c60727e1563604b90d29b9f17f46e748ed91da0802ac5c0471f6556260478162ab0b08f4ab755778d761b9cabb90c2863b0b74174821286270c4c18e86428b73191c2dc558386ee0faaac0c4db0912101c1df9564aaf712e48f8557385da55aa975c38106e614ac2f5850729de445c97555718e2a0aa2ab6c2eb1f2d483627c84ff270538563338e14a3af038cab64f73896e47c2212c613241a075c8eb4137883618043128f730f561ea43d8875b1f0a1e047dd8f6d08b2109426d803701da033404e86b5026d55b617b826d291555ae1368f96a07b162481e5067894e419aab4c41d22ee122c9e2c0c12789558e1bb928f8b124a3a8adc58922b555765f48238a993129c886520fa41e48faa59d4650f223ce237fc09b0dfd34de69b8d50a92f0f3431c859b0b3217ac3288494a8bb1344a7244cf899e50b2703c5bd219536067038d811b05516eaa9834aa8b3070412781faa897038c15654418422063aa1cce7b1c2203c46a654238b0e43b2a08c62d0c85385670a865e9f473e8c15453eb85ee263a9e1c26d0f3d4de62669351886244ca99bc3f508214c6e0198361299201c2956c8f70bd6435a951cf8d0f7e1f14383871d0e6240549f19035288119f68bc8fb48aaf015433e427b85e240420c4c5570116062413d46ff8dfe1e6a931c59d163d49862ce8b1ca4af167461d521781b611349a850c587ea43128fdc0f328953d662c48f58a3eb19ac16f93eaa2b70ddc2994e158cce051c1974e0780da360470382211c2944761489102872b100422a8394a213185c32f507ba0f603aa882c3fd22094406aba83f523f543ce09d80410271425e0238043027942462fc940f0be12a0e5378a82a0df13749568488949f12dc8ad848a91b323645018a55148a4cdc527506d8b36470c11b4c2f96da30ba264c4c9285941a601082128cfb22c4201867c8d3f00cc047869f0205410e10782db046d40f6a2e911121de466c9bc4f9fa6023e7c96c500185ca503c14b4db18c720fc23c3c2e90271149e3c385269b5b167460c4d9f89664f0a371c6e31b62367c10b8dac9ebb10547ae4ffb9c4a37ac0778d549fdb2e342d18c0a9fb712cc5fe4fd18b3e16745c54fc5aa3e2ff27e1cbdd0972300a7a5cc0527823062765c59d17e53a664a78e978b3e244a6bfc9331afb167449b4d7b8c820cba6bcc66d05c644726bbc243242d35d67e284469ae717e4a2d4d719f6a108c7e14d6f85ce44226b6c3cf0b29358616e8d609ad7026c7e94333a9e2401c1048333020535a62d18b7e9acf0bdc13680e322cd35964bb85a11599358e2d18a989ac3510c8984d4f84d2479ca2c4d31984616746164b2b841e166a47bc3cd0b3523be16e949691b706c494f479987ee1d222a9c09b0aa51d2e46d88f705ea0bdc477474585c60cc2371c6e31d96087474c46e38442086474b46df82965042352c045287119e616e807924b119ce13894b28b7700b4aba43c587a60f122adc02b0e81154e12086a88aa308f41fa853f2ae21d4c7fe86e7212d13161fa906c897b061c0e943938d2601820e3c2a1038d07162a9855b0be1039e3a583c681171544a11400f8dda3f9c3a3868d071e001c02f40018cf235e41c9800107ee35ec00785bb1a6100060008d31001f022c3a24001801e359433c8d790726039c6b481c500ce00040048d630292052c6b08d7101e2498486141c5801e359433c8d79072607140738d69097a35f42dd86a51af609246b88d4f00c21a5c3ab85cd0f3912f60078d650cf2) (ReplayFast.packedGroup 6 0x4cae16d932a86e314141b84d9580ce36529efc42d27bd485e22492169fe3013c7f8419b804e066a212c57b084955fe04d957ea007026c8014d3f9a7e5a82b6bc59d15b15b5691483f0ada701241c456d183ba5532b67c169027159c61bc95ff80f20132848c36906f24242a13c2e7284d578e0d9804905312ceeaf18b3aaaaf160caab83bca7c32c842b68b1aa67f0d5499f4d6f923e3eec49540d7abfe35bc06b827306fa59c261fc0e327c106f661c856d187d06ae06e8d6f29de06f40d553978bda09cc13a919b272d5b360719156ad9708bc03f56c996ba15b45b156c7829e050c19756c597de15b45fa5543aa86250a612c26d05891cee60f856d1849005600a873b06c95b0e56a856d15b55a1e2b69686ad8318043018ab6ad7f0dec94756bd84d229e2b5dc94711ce0bd447f56b994ce235c5218a0d1ace2802b5bcaad0ae22aa2b09c23d29693b8e7748ee51c3e3b8c6d996131dd55ad62b68980a9d30e6ca7456b3a5ce5a02b58c10924bd5abe0a8814f0cbd5ab639891a8a887180c2ff8ad2a8030434ad241138226500424c85ef28852bbe39b85729303260457756ab874e0d4a476c2b911d94c462b68926a563180c9884ab98bfe2ae27e1cfc3096e4ac2b54c2b12d4f037417395f5052a0df41b5940ead4b2ce41768b00ad475a840d981a32d3d5a8617390b505320364a07569f85ce50a4a0782948b7310142dc4ab98c02180c55c437387020dca0d5c1ab1e795a762d388ccad37303c2598bf2ad3317f43255697a47e2932b4ac7050e223dbab49cad523522c6a6b5cf3f0f661cc47a2840525c235ac9fb517d8c0609a48be569187a20d62b47c043008e04fab2fca0d14ce597c50d522d8ad248b2b46c569215148b61bd90a886e712b42b4922d0a6603541b949698b4225a2b45c5a714555a262d088c29efb12a43368f7cad0f2f3c98f8948ace706dc0d2802286e715a41b985f50a5617ac2f2967286e30dc4295512b8a660dc48955685896630a2a17d42f17595a0e4db85a716e951ae20d946aad034cb460044cf8862133ab3fc3551ed959f624a863d0be159ee3ad92faacf346dc1de56779c4a03c46aa5675a85204fa7bac5fd096e3dd2b39d58b089d59c61b58022a40312fc900566f8a461592b36d413275559a67a087ab0eb659a2b35c5a513cd04de25c8136acd3147c7b6532f83224cbab33c0d52b15599680788ad2049598e178965cacc30354720565f85e22f82b2ecfb50f661cc45f0965b8b920c2ab2cc4b90d15595e2d089e4acab16844db56538b42258ab28cc1f0b42275aa31d4f91e9a5422929c2db28c510ce2199252ac9f0304a77564d895e58bab25c5cf0b824d12b12c41d2c495926174948b80fa12bc09d4f6381c6522a252c4a51ec556bead7908ca2cf19b40b587448d7b0bdc13685fd0c4a402c8b387ab0f52032438e87110a2e1af49b9489b85ee09b42fe8f451e7e4b8c3d587a90f66226c38e87110e621014a7882a9204a026c6bb533f895e4cfab23c15d25c559160718e28ac87108ca92560185ca113cb00842f085a06e40d38022ac83185c2de86608787121c1e1431b8cce0c6cae5563f84763aba350c6a1027945ae1e6916aac7b03748e85637a026180c0c89637206158ee9808f9b032258e60609308a3970bb40ae91cb2ad54c26449930921f558de12790faac470ba4b115635829253129b0c14b26c158ce90d91d2a73b143c9ce50e1a75e1dfc30090e0ac6309acb14562f80fa224cb16c141027958ae1858205049e4672b14c5250a3e4b0a99fc2e900fa505c09e83bf267d159e2848566a10b0b8c2579084ac4f08142cb5625a786146491f562380fa08da949c205252558861e885948877007421d561faa023da4703540b85b6502a995c20f26562caab0dc2dd022245ac1e7935e8597586c16590d6ac370f3447b85990a12423aaf7c4a305b20444b0d913101b257bab0ec2dd23b952beaef94af0045586e339827105b2044493a909722724deab0cc6f50be1585e0da90eca91b16f4a4656158b7a46aa7d4cfa909bd1a860a0813e840f00c410e817100de1a84103561388aa4302a14c0d928514fe625493f8ac230ce41b0560f86721ed2b06d3cd03fd5806b0082969adf03746b785ef29dd3a8e73c8ea309b23a82ab4c4b72ad1582e07880ed188d1fce2fb87f2a1e30374a77449f893e43c2b04c1912939581e7f3868d219958161fa838cac07120c1e856018bde113aaffc1ad1add57f60da949cabf709a4985544785da511c79c50fb85d243eaafcc2f511090ca61bb951c861f0ca418755f78b3a0d8aafac0dd05ce53bc2f78294abe70deca8e55f1a40a17ac899520d89fa4832af7c5ef2bbe57b610882d4a72301249c8540b841e502a166c5f1059a5352af5c9e10b4e2e7270ac3011c2957a6a6a859aa6cf30842d18b96a69705440a79288a45b0e04255922c948f17d49a592b48a0f141c0be852c947f4d9c51f8a46abcf18dc31f8334abcb303425b8c209b2b01940358d94ab2b1804aca4e419e7a113a71cc2f715e138d67208e3507fa38e2720c40107f63902af1c423167957862f895df887210dc011425d86120972aeec3f90b96104aaedc511041a165aaeccf370b2d464e16d820f046943561729192a183564c86a90c0aadf019c3a44fe580ce3f928fbc16f2add295604b91f7219d))))) (q (q (q (ReplayFast.packedGroup 6 0x81479b812b026608e40fa841724ae2a3c83e93671756102c7878ec31d4e1ed478b5257860a4dac9fe87ab0f521c74388919b2b3a0afc69b95ab01c25a7a8cdc75b133a2d2c2d1917716622be41788b90a3170d0c7ac89a6a15b143c010970ea0d30d0cafa850f25f2120214ad6a3052a0d341a2970a9abb0e64773434586925a8a14ac345052a2bac1b496a295d7505cb5188c38a1e0d1e83481d4868b0a541e596a2852b466c8568aeb2d4e0a54af18389068a0d1c4619143035a17e430995e89187466c2c58477215a5a9c57581b9052a417c07595e307120d1c1a283550bf20a6414985e90c6a0ed431c82032bd2085406085a9060a166c115918b1aba045c0a3849b1dd63d2c5d0859d277a230a6aec13b1a6e042c0a689391aba1e5c6de42958b165c4c85a82950366034c37a92570bce2034b8a856322855c567a6859aae2717bc2f6925786a65a8a8cdc1b9060a2bacb518021003e495c40681ad21aa17bc2f6942701820d4c1aa919b076a0ecc9fc82030a6a093c3378b0f04563a6cab8c99d151e2d2c22387610ebe1cc43d8859d1e7e29e457190251519495e2df955b134d2baeab88aeb21aa06b4b51859103720c1423b94b924ae08dc0939711823e0552ab8caeb21aa06b40dc85910cde2c3e11b81331ae529be5378b0e95d72bac80f90b4a4af0f3c26a4aeba72e269a541c6090c9655c43e04a6f95060bdc5378aeaa1833c547888f0b218236fa614d2571885305660a8c28ad075a0c2d185a5133d52461e783529dcf0d248a14ee58b3a168c5d34e9b9b66354474d8ee51dce00c4a48570d86a65c2e1cc9142ae13167460c8bd71f962b8a5cfcb9f0b3e30dab83c99d2b2a192c56c8b611f5e2c7ab7dcba118715746569914d15a950bea888bd496972d2c540ca8105e20bd453653f983a607fa784c4d50a4630bc784506b9e9a1582468c2130b35232633793f889d713c42758d72918b5c1c83588cc837b06f4ae8485390a62342461d42f0c95214e46188c910a62312b5ac56b129d5aa683e859f0b3a2e7ab4fc2ab14f15a6e4ce96b5151d5a065c38a9505ea2cbaae9c8eb0b3a239aaced59d0b3e168c4a1518b933a38562ce85a3153e2ea417b8afe8657168c2ce8a9e85bf09c4a07906923150ac60a4814f05a106e60dc82b105be0c046bc42df837238548ed8481065606b416f81b90cce06d49fcd5d7134d462e2f681d5281d385615881b90c320b7c70a4c358732160c6a541bd837a15bc2b88c34a04f409c6074c2f985e3d2a159c1d5134d06e69fc82b103720acc16f82950bd2462cb538480a94b17a42f7832c85670ac416f832b034606b40d981b9052a4744a0785e90bda5a7c1cb82b2a8cf17b42f49466865b053c0a9846a8567160c2b181d91e9a5c040ea8343082e0ef20eac3cb0b3506e615894a501ba075416f85f9090219ac15981b90659529619581ad03aa068ca1495d303a606d4158850f072e57aca528f5697572eac5c7912716f157ae1da83b30401574e19596a9051a068c0d982b10bf2465c21a8480a94b0f2c4d352e7979245dc605518d8b4216744ef507d974e168c61b501f836a269a1cec3b9076a0fc20eac39d03a93f0e2b8856f178e3f34604439d82123f0a0eac2b106565aa40ea84810366034c8a591972df5075619581b301a6452c0ea907d03d60e74b7d4d599ab23a1c0788e28934f407c2d0859f0b3a269a80fd5eb0b4616944d54fc385fa497a617cc2f182a15ac973969a982b3f0c60a84b317f130be614856b2d0130a67e18c2898373d2c798892b12a2247c429893c97ff574c2d085a5186d0caeb8582b105be0a648c685e923165294b8481fb2d524a8411981271e6e0cac0a78153203d2db65b68c2f183612cc5ff570987765c32a52d6a9056246342f4918b09020ac48c685e92e1617e416f82990bda09ccb8694a500c6060c1cb83bb03f63d342f685e90bde5c22b87c2132df95c36158918d04e65c2c10181f90b06074ab85d6a9056246342f482df0532060c13996a101b2385413182132e165a7e109969eae17098c2f4918b0bda17bc1cc84812e13059cb85846b02a60534b84570b8292053cb84c32f0c72166c09d83cb00fd0c562f485ef0629407e24085e90bde407ab83c5a10b4a250ab4fc5ed2df90c561d5846a837304ac18a41a7ad42069c0dc969e9fbb3f74a1b44358a1210ce21a843300455c161fa958ea4cf08449335703963630e44a18ad51ace2fbab80d1490b355bfeb7f853d0a7e3bdab7fceb70a763b02b7ec5bf0b2d5bee2df96f98dea165a159c2df056619ac19a55e18bf209c4af056f78052009c00056f597e2303425f8c3a9fb7115477b4f4b9fb63d2a9e0c5ed06a53d2e5f38c2d097e3d2a7edd3c11fb63d2ab79d1d527194cf630982b526792bee57b84b315f55bc60b490f2addf29d42d18a6a84373ce410d830aac4b1d6cb1256eda5b217149fb56eba2ee2932b74d1772dcf48fc060933eadcb16745a9527f896a49fab71c41d26255b860c891a8a6c34d8492c53f388464c4a59dd3f316755b7e0d39000ab0312ccac04995932a16845a456dd8b3e2432b6dc20529e143be06d80d521dd5b6606a95a4abbb16844b955c595aa16844bc50f1ab8a43c24e1c9c30b422fd20d5c1b5035550c607580b728614e5e2c49396a18b027caee4387812a43120d5c3870355) (ReplayFast.packedGroup 6 0x158613a9657187113ae27596c32d92226c9f044eb8ae259745ad44358ac213acb4d89a71f8e10d45f04561a6d616b4b4d83990ac20b1c2b7954316365b0cb648d67206a3f1a2d6d36b0c461ea47a187ab14ee1eec38c85ad0b3a16944bd89d1137258944c645ada6d60b1c39d95d1229a250c58d8b5d1816359c81a8fcc8ac316742d2856d13cd13ae4d38a770f761c6421ac4b10b5257c2144c1b5056a2bac16c81b90bf20a242b042c793be1684618428995d609c416c81b9036a0ad42fc8289058e50a21cccfc3285e3f34608856d18150b1e5d5866f237e269a144c211051d09d62d2859d13d9063e1448aeb037209d44ce81b5031e0b9c0d682970bde17a421a8e1484eb06d40c782e7051206b414b82750b522bac2f785e9086a0ad406b82670a1217e42d68481095213ac91496cf1ae6432407e84e300ee50b480083992aae0d5483682052d5256545f086250f563f1438e875b058e3db458445ad836a063c1738289035a0a5c13a85a9037217bc2f484350b060ad406b85090bf20e6c23985630cde07748ee8c1b2a9a01dc2c8900106a60d54b548be12e125bea13ac27504e617a40d685090b06157c61a81dd004601dc60d44358b0606b428484af21f6588c03e909103ba1ef41f7428985ce06d415a81b9051211e44644289934e06d415a85f90b5a068c144818f05ce06cc21a84810952272428483470c864f642788107027116b64e4818f0a12269c173829704ea09cc25783470b5a008c03195fe939317e40dc81b5056a063c17385618ce6068c0d989a7095e46fc9b089c90cdd129e28485971e9a157a147d54f059d063e0da82b5037217e4148828b01ba03646178aeb031e10d418294b9090212a42758d7309c60a3c0ee971118350a3e0da82b50bf20a2c06c8291185e063c21a80dd090212a46b984e309d60a3c9149429073252e40dc8aeb060a129c06085090b0615842b185a90bf6055408f8c1b046e093c0f88205077a0d54b5486250f561ea43ad8f432e0e16742238b41155a3e3c5834c2f894e269a5a1cb432851129e06980d9036a0a3c14582910a12160c15a81b90bf212bc321866f139250a40e89441031e0c146178d3329720ed425384f109c65c42699c58329d130be0e893b2968714245a14c1b85ca08e20c7c50903a2063a429c85313c530566c080ef1a652d0e0e8944095d709c4490c20f2809233e2d08bd490a7168461b480d95b2167457144a7894e5b522d6c2e7182a01143504595a2224fe2285c01927f113b6b2882df8b4a16744ed429987660a561da93f8836b0b9c0da428d851a0bdc17a8ae6851b29ac1788a7e836b142c14a93e505320a342d696a30c3a42d40da880d0bf23fdc8dd8aeb134d0a66b51801b053206b416f901e85330a549f29397051a17b4b518b43052a0a342f696a310a62724a1381b90532030413a85ad095217e44d386431dce5aa410a80eb00360c1425489210b521654b7c83431e6e07ec0b4822b0276053446784ed1dc5233e9b5969b119d2486490969b17c206f2429c28d0bda5a8c4298b43879e450a429c3bb051a5a8c60d8295139215a4a138299018209d42d681b92d5203ac00d830509ae4dac46789210b525be479b81f902d208ac4294921a6d64ff44678be10f561ea47e2875b0e223eec5588b09168655cc4904c1b852a2eacb514c158d420b7c03f4bab9392269a146c28d0a17060c0d98271101a5a8c14a81690952142c4e4c36907961054ab2450b80fe4b52159c59d128d0a36b51850b051a203485a955b0346084c15948cf8c42466c3d548539aa239f470f94d71b6511064a785a1119d0a36b51828d21aa0a5400d82df02d201fc864428d87320a542c18d4b24ca0a3442981df21da11041da86990b2255344d34853851a160c101824f037216b413a80dd052a214c0b490ed018203ac1828535095217e41328d732452138c1de815506aa0d0c08f89c90e963a6a4e4c3052ae234da429c669267916b623982948883006c2fc82df079648a48c244338222128c21b83cf09350a5614a8183036a09c4b51880d0866493c4d344338b7e10cc2c584770b520a54b518271101a143c8e882b10182060c0d981b5034658f42fc933d0c260e6431c95e11fee17c48dd8563083207644d383ef024e5ac417584d5183611042d089c91e62214a220c4d5183616b422087591e86192c30386092bb916b65d68f310b592c3e9df8c2c8b5b5a2448f4433852a16fc13885f92d46143c0c181b3034658f42198480852b5a8c14a924f0b591cee5e38bcd0b562f222d6c2950b5a0d141a685948d3317bc9e045ad852a143c2ca82950a1e1cec3da8b0f17560f3c23b84d506863d64afa801b003e06e418283b9134e20340d690d504ce0304b7c8f3703f608ac34c85ad185e3c4c78d8ea91d8a171c78490d88d3326745a5898114de13e420d860b230e3eea2d6c4d51e3a3c4478a8f0b1b7e3c6402a840300ca024c8458c151e961a642d68748975700849fc81ad21592c3e2c5873a8f6b160495c473b8f6a0d0c7ac829520d257d40dc866f079e0efc010918b042a06b486a8b0f27f203042408d731e6e0ee422881332d524dac5d581bd1f861ceca8891272dfe30425d5c30527fa1eac8cd90c08f6b0d0c7ac829520d206e433795f5079e0efc19b83050ad2462c40681ad21aa099c58780c11ae6)) (q (ReplayFast.packedGroup 6 0x2be657c968b12c92c662d0859f12dd2bee2cf85a113492be62cf85a112b128962cf8a2495d75bac51b4adb85fe0b5c333850326aa48dc1984abd85b6083c836424384863faa35fcb8d0b4e27422dbc5b70d7d26362b490ec8d331a644c1859f131929ee2de949893af425c9bd436b81ba58041be836b2dbe008a4c0c4d329c90b9630782e49197010cb65489b8c2e46ac0a9865c8dbf1b7c5bb85a713711b7e2d0859f133d1a662d385a115fd11ae2cf859d166910d64bd85a7153d0e661e684a121ae12642f5865124090e5e2d18b76868b2a4c2cf8aac862b2f142cf8b7285cb41549c642b5856a2af43058adc856b18343078bf68533035c4d6859f13d506d62cf89a2831f10541e841838cca132cb0a40d381a6476c0c740d9875e4612069c18301a603640da427387460e9c1f841b5abfa2ffa0c1c183036a034cafe8272852f2c9461d429397e23eec5e54273a3b65aa20d6d1e323e5060e13981ad03060ad406990ed2d5109ce15a80d32ace585c0c1c2b501a65aa4a4d818283730df424f41a38b2e166428783d083070ad406985892acd035e2d385a1174d034e069818f01ae381c0c183452a01034e0d1818f01ae16f4aed85090c2e0b940d685f901a6493c0c194f903ba08e403d95072001060e2c180d781ae068c06cc2e5035a01f4b11820d01b250a41e58369282d0366257962d248d035e0d1818f05ca06b406982930bda5a8486a80d90bf2482ca1380c104e617a42f788cb01ae11440c18397082e0a6434c889b09a6529423590db0292050c2c8861f037206cc1cc41b99cd23a1c77e8ef51dda3b4404e97048307035c22881a3031e17e40dc82e5241606b406982930bda5a8486a80d9284e03041398183119615a41cb83b705320eec44d84d3062a03840a186271a8a1eac3ad959d052e4b9c4c0815d2b510a5e2ce859f2b56569c21a8a9a81af068c0c785f905ca482c30f81ad01a6509c24040d38346063c0d685f901ae0a5c14580d901a64e7437a942925ea0834b6891c8852f035c0d1818f0bf20b9490581ad052e17b44eb81f103e6133c36f822b20da166c7b494a907791b7e35086390dbe53f24ebc1a3035a0b9414b85ef031e186411c80772002134c1cb94a508d6275cb1a40d78346063c2fc82e52416187c06b848094ef1344a1649df95f62be206bc0d70345275e31c94fc939348fc5bb4981983e168c5ca48cba936068eafe81a29193376c6ec48c19182167cb4e48c19222168446048b38ca6588244dd5df29210d1e37a8347004520fe37a8d6d004520ae2c1855e8f7b2b542b78ad28e7726dc2d08bc88dc71b8c2ce85a513191b8e4c585a1163519ce92d93e08ac3185c2de82d98b06129a0d1c18f05b2068a21ac26d05da45a216cc9a70cca47820d1c1b90c3e068c16c88c5058e10d42d08b1b183e591c56a44359316275cb23897885b306e430f81a3118a0b1c2ce82df0b4a05744c692e312f506ce2ff860315a617fc301859d15b5068e2fc818f05b2068c83389a68347063c0d196a32c7a17e41388560834710d433986e30366068c878836b15e51b8e0c784350ce609c42fc89a7095e4d8c086856127b110d606e8271031e17e42b0818f037209c421a873b0182037416387bd023e044406c80d30dea0a440118b432882084493381dd03ca0bac41586e30732180cb6146e38dc646d44ed482b919a550c37147bd81ba030413882d90bf20b4416a82eb042250a49ce91b10c4a1eac3d9875b0e620c343de815d1add1ef62d289da8e7703740608b5d12862b5460f8bc90c0643dc7d88fcd096257bc60544358372063c2ce82c704e2036406e85f9086a0bac93392590ac34e742404435886a594446285cd051110d631387b30e620c2c12b89d7236a232a163c2c70b4210d2163c99b0b3a2662160c5a30b4a2692144c15d1f51063eafe818e837b16844f4418f837206d415a85f9037a063c5ff82e508f219bc85196a8831f06f40c780d7835a0b9406b418f831e06f414481b9058e1584160873b107e1ef42b687190f7616942d987f512f61fdc6b547bd88de5c0a39dc99b086b16945ae42c78372063c14482c126d615842b786230f523d0c53b914c85830b1c8c6966a837b0a240c781b9036a0ad421a81ad037a13ac6148a8f05ca181410a873b186e22cc45a8b6915c22f5459384f91dca0b04389872b0f7e5194186830b14f6092c04d85b11fa50b0638e93c329e20b0420e820501fa4ab460b473ba29a1efc3e2871d0e6256f493091a90b5b167456b44ebaa2e30f20dec43505ca06b40da82b50512063c0dc936b09d606f431187ab0f661c7439885ad16522dac8d48ae28b5b16b493186230f661cc43d5871d23525b5a2d6c59d16c113ae0c7936b086a0b940d68289037213ac17281ad037216b439d882b0ada1ef4312482b907e188c3d587b30e3a1cc4415483f85e20bd453c482b85ca06b410a87190b6216cc41f91a9204a4f8c415882d11d605647e9483f8e3216cc3dd821514f2210441f8d6a8f7b1ecc39887ab0e3a5a4a39dd6c9151a2bc45a08b5d0c4645ec17b826d09f21ea42d487bb0cfe56a4258841d2be22d4a2d6cb2115b6226c5b144eb89d615bc2d587190b3a2672275c98109d64dac31187ab0f661c7439885ad0b3a2b4c8d48b188b5b16745ad4435836a0ad45ff81b5056a0a240c781b9086a) (ReplayFast.packedGroup 6 0x12bc16e839925fe359a1ccc1110731132e0698274894b128ca0994ae85b30f2c1b4850f273109d616c84cb04ea15c4131916705d612a4252889b23660b8c0b5847305fa5ae431287ab0e0e1c7483e8b0711ea29e46a78b0c9137226c13a42d984ea132c16c85711136500c46c8571280618943d48f4308de168c54f8b9517522e0c97296592b2e0bac2d4925315fd236661a88d90b4618943d5875b0ae224446a2966f23f123662b883969137524c44d88d914bd226e333889a91b315c4b4344cb85b2570c13a42d985c60b6433695d7215a0b8c13a82d90cda575c2b891b3082a11cc93584b1099628dc521862508361ea47c28e1489970b6413a8513082a49ac25882e30cda15c426584af25523d442b489e71d8a3f1c34582eb0b5235e48b381dd0abd0b6646c82d8930f148c14148d980fa4a8433c8375282e37641e596d88cf301f495084af05c6059c5f442d984ea15c416c94030c4a1ea47c2867908de3ef446c88d714a62804521938d14992366a0186250f523e1476285a520e919e62b88fc30c3b3ea42b8930d242226e406488cc85b309d417184af0cce4aa4a4985710a260c0432e865f0b7a12c42698a5f2d865444aa18f872d8909d60b389c913220dd44c889c904ea224c06a82e305b2505c1e58023041a424213ac167132209d42fb8f7c84eb264423782e31392264416c90db21de09d433c8b41085a0dbc1e5970c85b3036c9e44275932227241ba861d0a120b8c4e484af04ea04e407e90db1322189c3d5844f093e10642f388d9077e261c4c485a905b126263b78fcf0b4a3fbc8318f591311261e3b7859d161d236628495650b360edc1d38f4d0ac518764e4899106ea0b8c4e484af04ea04e407e93c921b6264431387a91f0a3d0c3d5876f0e3a3904227849f0a221064b7e9143040a0efc30e88d90b4a27648738bab130d2366aca8a3f1c2a4a5c2488a4a8c3b1c7428988d921ce1b8a13ac991089a27244c880db01aa187437a94b921b612bc8778fbd09aa09d40aa811f07e20edc1d38b2520d6165a30ec9c91186264406d80d500461bd42fb82e3095e190c86d84490c392c962d48fcf0b3a3d2a30ec61f0c3a189c3d495e922be0f34b7c82750b523f3c51f85a5164943be17e82eb21b6272425782e302a6430431387ab0e0e1c7413a87bb147e169483e90631311436ea49899182ce264286ac0b1175d26464c8830121a943665d791a0a1ab26444e482e30cce0cc419784af060e4d940f981f10c864aa465f8ccf18ca00aca6c96af194d26460b38990a123098c8ce49919392264403e84af212143261d983b7240541560a9814b2cd926460b389908cf30b8c288850f0cf2496482a8049248d4156288850f0bda12bcaea86790b260fba6b3c3cd287526464c889c9095e0b8c17e810920cd2c9683189d8822712bc1e68112932327244c88d670a124dac31287ab20aa4dac28985a50dc63f143ad8b24a0ab17ac1e690d7023246841d792349323359c82a850926d6188c3d589c9095e0b8c4c885eb079a5082860c4af222926469b58fc50ede1d6c2d28991164b45e42ce85251649359e2d28d66a16b0524851c0af275526464c38989132255a44c2505593924154265c66d095e0b8c32185dd0996539282ac9c9095e428c82a50ad895e428e03e816b21230b8c5f492a0a0ab19b44e484af05c6190c2f1905505fa0424a3f50558b4a19b47a88d678a2616743718fa91eb227b26a2c91101922dda4e4cd452926351482a8c350b460cac31387ab0eb616747f985251ace272283ed015278a51d26a2cd51203a1eac171905504c61c74289832b186a3fcc0c8924b1a8a08ca83ac8cd12f627449f889c496832d0492c5069895a0444b0d80db2722127a833d47f04f24eaa82ac513134d411e16d820f00f63c740ea82792b49410e102950880f70b6c107924b2086075403d935d2aa24dba80fc1911e1140062ce8a4c9fef410c784807b26b93fbe4bb919f12e92d06108936e965315c431287ab0a3e14843ad8b41164219f4594489b8b7a226a4ecc9d912ee26fcb2189ca9f8b16747e1c5a512c92eae9038bab233d0b2e1e68b2b265617ac1654fbd879a10ac887814d21ad3ea62d2859d12f53dfe2159205226616a49404f59a03a1eac38e917b29e216a4b134d45840a351278ec20f051d3c6e25c926c9e3306447f9832a9e2f09acb5e4f11877e467a785cab725ca2b2a784d0eb1f7a492a77ac4831ed13bb638987070a424c02773c5a112bd3b8e0e18fee93cf15b42b88a572d864c344f34ed184c6269a762c9ed261a2b8a754c0d31cd330d47344e9b8bae5ada734ca59144f167c5134d459a8a354270aca4314023dfc46b4e03819258ca6ecc2e92c9935ae1508d6a83ab143c0ea4dbf81aa485a0c4c0d3031136ce06994fa9b030b9cb3a4d7381a641d22dcc24d0b7135be04e904685970b2c93a4d6d8c0e55ea6b5c2492aed359e2518f650bba51726a8c5a30b3a2ea26a5d31f16e912962fb84a49a8b0cac2ce94f12b5934ce10781091a9130d62d195a0985f554c8dd4c2989f25b8a60dc0ef1c052eae2d4947c96df167c5b74ba78bd643bca774b738b4e167c4f64b198b42254a1bfc37f06da496221acb1908692d0e2cf8aa295e7084457949c993922e325a0cc19247e2f5a594cb13247e2c1a592c9b9247e2742590d697146d))) (q (q (ReplayFast.packedGroup 6 0x40148534fdb8e66561a7a7c68f0d3653d2781c1512871324664886429bc717cc33191be9883183417a85ab23d90d661e68358987b17d47a745858cd6161482d49e9879a48142f589e921ad30ce09e820525bd13ae088820f09d5309e0698a32858b40543828ff904d60ba4b1190fb040a093c16292af01fa055ca454c1385da2fda5d2c10f0872435a5b2c1a109490e0e1748239046601dc1c14b238322263256ec19114c3095c843437186e259cc89549e9895e053424a44eba81649ca0dec1bd164630f42d089e90b3a49c461941bd837a13ac5b28add05da034c5d28a6097ef2fdc06090150e0a1c1c7fc872b2c5642325fbc4af00fa0ba4449813d02ae51ea5d2cc3d17ee16742cf820518662e94846871f0e3a3e0c39581b12c7240525fbc1bd187a16742cf8c3325ee2e925e8c2f100fa2f4439587070e3a405496b947497a34f8c8128157049e522c87d80fd2b3513ae7ed8bd1187a13ac59181bd0b3a30cc281929921d6083c0ea935c97a313ac59181bd05fe3c0c619820f1bc5252eb6d949889d730f44a58c4109d6462c882494b89d6304c5e891bb184e2b7417b826d08de252c7b18bf6982713ac8e28c13187a19148a39104a38b2b7417b84eb238a309ca2887bf0e3a1dbca7895b5256d471627591bb8bea3df241ec83d28a144162cf8ba4837b06f461e4fdb974a167c61e4f038b3a30f2715cf031fb638aa7efca8f01b2267260acf372df92ebe25c8fdf2629297e47288df081623aa249c49307a10f6e19d83db220a4f4403840bf8bd617b405f428f889a2eba0c3c187051d0d2e4b6834a93cf279c52d48c9982a297c46440138c3e132c15c400f8806151c00791c500260014a95838ea363171c20851ab812a0264702519f95c209d456a519b8da61b2436a86bb0156538c08184511753120c26a4b7396e626bc2d08ba89e7b036c79e518da26e3da4962518b85c617d43338f4ea30f0644a2c44918b52191c89b83bf09213e767ce9014a30b108c25f90b29eb3184c7ac517b8c120aa4a0f8fa6a2cf09a417a93b49f5b05747d6515f832243b289fc0c92702449e383875b224d44b6a43827aa24f0a042ec9324a24706ec0d48022a2334fac4be5115880241d2887c5f1030202eca5550f780aa01ac1fd86a8a1e308f490f50ef8ad60d8a09fc13f027602c4a6150e78b462a52813d0272d662fca86dc17f01a606fa86ac2ff1a653b161cc83cd282e3b12864d1390bda2caa856c15727c50d668a4835893af03f44eb50918a064b2c8a1507d8972106c98a93ed0f7e1f0c3ad878123fe3eea2d6c5ad15c141e63d587a90ede3d0c5d55075812e08f4a6947a187e60f543d0506b813e3f4c826821507a653ca46ec6b70e7a115420088dd0dc110ee21d8180a04f5acc81343e387c6190a831c145028e4a227f7c93f11ca0bd447e434b86960e7a7e7d1bb07a1351e6eb8d4701de38127e1c3b51c813ea600e8017037d3e8675b84011d793d662bd86349ea30ba4aae4f4b896e3e848bb4f178be6198c7aa4ec58a06484c1e697009c2b259c2d08a649bc7140cb7e4ddb86aa42a26ecd13f226d36fe46180232ce60e149094d7b8a0648126bcc5a1132d359e25c887589b621d495f4d4f8962504c51f4d4581922f22594c3552341293e20e8a4e964b480c8c28355077e4aca4ecc3752406505c20389d8961f475422c4ae58832551a52fc0011bb608846f14a4b84c62ffa1bec0db06fa53ba0dcc0db0371279e532856b14c127661df912c939318e46bd4991808e06fa1c1c20d094906bea1a859a809b01dc0d7806306fa036c026436f85ba0e0c1b78b4086d30f2c1b4956486df0dbc1e5956480c341140304989821243ca30ec7070e3a41f22b0c07d05d212bc44990d502750b7e25780792539036606c847901b20b7c0b480d300fa0ba42578893027602c45d78f5c873b06fc0bf907885bf036423c82de85e7043416a41b38bd61bd408790d681b30bcc03e80d905e6187c26580d3036615a42b0839d216e0dd4337899124050e7606981b30ac21424179807d05d215c425789c9032206bc5f48989073a540ca018b28873b034c8d886250f561874383839c9393034c0d9856105e615a4b1194790736186c8e7918511370ebca0b461d946e294c9fd91188ac315c42898a5f23025b0a179c5130996034c0d9857113ce142417983cd240a381c2d481131f7a1874b2f42f38996144c30f80d30366279c15c85710ad212bc16f846f2362189413287ab0e0e0bcc0c8856105ba23bc33781090606381c84b83cb26bd15860698561073a28345268a1b14a62b9453342f386ea14242578db3040607440318e41075a03548918dbe85bf034c44d41b385be01f40d980d9879a03648d041b389960b7c30f82b9095e06cc85b83750cde505c90183cb11b243241798991874e540246cc1a1035e5984ad241b38996187c16f82e900fa0ae425788d905e606bc5f481b31313083c0ea814526dd236628485831a163d5424095030cdd06ce265861f0c4e1eac38382df0572144c17981910b3a06cc1ce8a37141a2934b128a00873b3c5c13f42f380fa12bcb11820d21920e749fc42df91363ef426586270f661cc43d887810a2616742d282c71f520b7c46287f50fee27440ae8fa50622137c26e82f324fd226e289859d0b4a3f14462931f1371044e16e81128733) (ReplayFast.packedGroup 6 0xb419d81330d1a1ccc1e2841682673534039805e81cf0ebc02c40b580e6429c34986d72b11018604e807300c100fe057803f1b6902ce6a68073209d016675d80e700e607ec73d809d066e3ad402c8d4d075a00fc1dd8eb701a60ce4a619033016602d40578e4d1c2204cc75e836102c20c1c1b3845109023dc426a81531ac2094a1b3cf612b250d8636a919b1ffa3dc4a41959286bb0274039816323b61b646d08757002a103a099c09d09b223747f0405980e60cdc75a95210d2e1d5c34986d70d1a1b1c35b80571cf6027407380c121563684098811f02663934033816309b23af4895815109023844a7194e100b2247c9a98f90866f39ec19b86dd1c210cde1d18eb7076a35341d9809d01ce01cc1c3845108aa120475e8f710726135424180731fd21b5ca708d851c9a0c1c088815304a71d2c75941fb9d7607ec75a83b51d76353404c8073024e045c6d08e4d004e429c346868f0d8e1a6c038911f07a63ae41a191b71a7e0a3c05194db020507ee0fd8d4d075a0eec75b8ebf06720fd40938da100660f7c845869f05461a74262873921dd07ee03981272156368202cc09d00e633546a6804f005a548402c868d0d260c1c36b816308121d241298eb1214250440ff412f84d25a547cd40e781ce3aec21e8073089a112475a846f08fa04bc1e981fb1a9a0eb41dd8eb71d7e0dcc151826f09890a8e19c873f1ffa1b6c3a992511d2a07a4758809f0ba64cda137c26f2a362512137c56d2d6907ee0398cd5013200b4a90868f0d2e1b6c3ab961106c20d9c75b833706760eac75c8ebf298244142918ec11d2a42f42aa958a825f04bc2268eb501ce3aec039846f07ba241a097c44d1d6a039c75d843d00e611f40fd8eb7067209bc48986010c4a1eac38382a31a9a00b40979520854701cc2268eb501820eec75f80d311a642a446f8987121909be22683dd1d6907ee23e844d1d6a10f403983ad0756353475f802d2a421a3434786c70db607ec1ef83d51b423ae47b4811f0906393492a815123a107ee039891306ce15c4488412f9baa1a3a073c41707a6039c0978e7a82e324a4988892c825f10f41dc844d1a9a3ad404a802d00e60e9c02d8eb70d1e1b6cb0840e787a610f403983751d6a050c70883b9074e353475b802d2c221cd446e81fa80e7039c73d80731d7613bc0b88da1025e3534013808d2b221a3c34d807107a6105a0bdc3b91a9905c60738e7b024e377c0b8812f9e5e01ce03980e71cf6049c6ef817106ba3adc02a807301ce39ec0938ddf0de238441da8eb5067200f408c8e4d00ce0fd41dd80a7002a00dc75f812d025e50640a28ebd1d661154ac9873f0e861b2436d86751ebe0404081909f24a20d8c27d826f210612140bd82a30bb50d761d6807301ce39ec1ae81271bbd0d760738e7b02e33534077817080e701cc75a83a300e63ad41d98da101ce39ec0a08e4d028e3af475b86f11c2211541e18eb9028a3acc1ae80510126019475f85b91d6639342c8958f1d5d1bde1da8eb487870f5c1e145b99d825bfc2e385b88de3039c0a18e7a8dbb034c351c0af051d1a7e04986f700e101ce6d080731a9a0f7c04980e71cf60d742dd868f0d2e1a6c3ab91470f2505c60a18e1080e70eec75f81711b4207a474a83df00e61ce4928833923a901ce1ef803301261a74113807282e33afc6d08eb10ba60f7c04980e71cf605c4208835d87ee07ee0a38ebc82e31d4434d908a81cf039c6a686f11c2203b46ef83ad076a00fc1dc8eb71d6a3aec19c83f50776034c04e8ebf2066393405581fb1b420f7c8ed908b1f421a7c0b884d90d463eac7588757039507ee3788e1101da377c0738d4d007e0ed475a83b91d760eb475b833901a602748198e4d0156019c1dd83f500a2005483b817181ce35341da8eb507723aec1d68eb7067202741dd8ebf07ea07a474a92510e721d4c2e68410802b3afc1e9807f042a07ec0f4914f002a3a54757835b06ba05c436e41fb9d7e3ac40fd85d320d608b4b1f401583d2453c74a8eaf0072148c0b88014a0ef019c75f8eb103f6174c835841104761d4475786c902fe08b483b8212a06702c406f811f087a36847d0c3df26351bc60a486f09e5f0ee475d46f181ce353437881511e073c0c00b83ad1d6e01541dc8ebb07ea02741dd8ebf003e00741da8eb51c9a377c0538ebd09b2476c6d08f2f029e3aca797c06705d640cc7f18eb11d5e08ac92c82129e070ed475a81511d7a0ee41d68ebb1d6e3e8407584d9013a1144ac98ffd0ea63cba378c0af01ce353406994c305b311bc07540e782ae015c07994391bbe02bc85780e700ae055c78180f31bbe50e406980af051e03ac75a8fa11d6e02bc66a845108be11a43788da100825862073c2d91b42015c0ab8f0301e6377ca1c80af029252e485784511d6e3e840734db581a6037a073ce4d1d7a1bc475a8049089a037ca07833706860e3475c873f090e039a378c3391b6a0e3216cc05702ae3c0c0798ddf287202bc04a804f029e052472694b9215e3e8475b845100ce3acc02086f10316008c19b838d1ffa1aa411f8eb105b24542378ceb70de23aba82bc04f07ee415c8f0c691207d476e1ef93d3211547561d68eb6a3a3040c0558e10a38b0ed46a651b1a3f63932895c46122563ada8a3c5a1082144ae2288463070e3842882c3f92361416e2c88ec0a00b)) (q (ReplayFast.packedGroup 6 0x17f4b11932f0166039410781d505b612bc03e9623280204f2099d31f0bae251c06082cb1f6a24cc3d5841d021f1d6c3b7933f087d040603d81912026239c98f8aa880e7039c060807281cf484474d917e80e702cc072807d05d212bc135859d027a03f4039819104fe404c952870f040a1ecc31395090f7901ce449815704fa02d487d871f0e3a093c3d6872b0622189403985fb063503962ce85a1118a4c7c4db40b5895e0ba403e8c332c4502ce2cf859d1a965672040c8f3263e2c12039ca17167e4c7c47f40618042006c0df405b94ae279a022cbc3062a0114ab189b4808b16845e24041829205449d08496805f199c93440158082353401780151d7201cc1d383a31d76016c75a4041875a00be0178e7b0286384475b80151d7201046ef807300c20114a4f40619c223adc22a8ebd005e051c73d405baa423f6c34640458e863d7ca1b402f805e011475d84d9002a3ae403980611d6e016c75a80b5075a3532030c06100b63ad2030c0151d720cfc01780451d76136404e83fd00e60f5405a840f1a9a1d4c0308ffd2c09016e022802f1d76136404e8073076a02cc36a8162808b005475c80411bbe01cc1d78eb5006e01141dc83a71a9a3adc04a805b0d2243da022c04502f5018601784b1008204cc22a8366808b02040208ddf075e3ad401b802f00e6016c34683a71d6e237470880151d720524a538392805f00bc75e403d8f3655fc37c402f805e005475c803d1d6e0fec02a806b0082377c03983af076a3aec6a6809d0052016c059868d0d961adc0a98eb32afe55f40a681511c9a3844053906529b23ebc072402f802a3ae401e8eb707f601ac75a802f077235340a881011c2100be75a80151d7200f475b833f07f601cc75d83d5008a0eec01740459d6a3adc75f83bd002a3ae475d83d50082377c01b83fb00c2011474a85230e9901861ea8037067e1d4c39c851f06c5011600a8eb9039607a4758403d802a3ae403983a31d6a0cec1d38ebb07e60f541d6802f9a9a5484922868c802b00f46d080151cf601046ef802f008a3ad401b807306ba0f4c19b403d807a0f9475d80151cf6039c75e84d907ee043c75b809d07a6103c1d680611a99039e0878eb7002a39ec01e83e51d7602740208ddf08c205341d683ab298239346a691fb0906039c26b94f909a9043e0208ddf002a39ec12e8e4d00ce043c01e83e51d760f4c0228eb5070e054c1518eb2870f0fd419c8055013a00dc3a4904d0e6a57da12ec14d021f00f41f28ebb002a0e1c73d403d878a005473d80411bbe00f475b8f692372120c1d68e4d23f6353201ec3e11a9a53cc10a803d021e3aec1fa8055078a005473d809d0082377c0a68e4d00ce029c0a98eb31fc63abc2c8914f1d823ac412685cb04b90f860878ebb07ea011475a833900aa0f1425880151cf602740208ddf006e0efc0399521218e1a3439e86c72b26182c0a68e4d00ce029c359810320ca19c4799842304d613fc7c543c5802a39ec0878ebb070f02740398ebd09b2058c0228eb500e61b5434895211a9a47543688073008a3ad436a86912a4235347fe8ebd002a39ec0209593026623741b3cf031c21043e00a835d1cf500560878da1002a0f941b34015808a3ad40398ebb002a353402780992a421a340a38141028a3af47268eb307ee55bc151c24d20b639fa00ac0451d6a0eb41dd8eb71d7e0ce41fa801505460f841c783870d6e01cc0a181471c221b8475e4387867201046ef80370e6a1d3c92883631d2a15ac0f49337013e3ac200ac10f1b4200f41d68eb707ea011475a833900aa0eec0208ddf0232393403380a70029043e02080451bbe00bc1dc8d4d1d6a00dc039825307a60e1a022c0451b420ebc0174045868601046ef807307ce01141da8d4d00520ebc75d809900b61a3c7ec810f071210f41e280ce821f470c25183b307ce458460386a52386504c0878041028e1e1a0fdc0a7245e4192073cf6907a6039c0a6814702a61b4c36886d91c9a39ec759869b0eae07ec3778ebb1d5e164420783f91d810e4e0208ddf028605248d88e7a805f10246a68ebb0082377c0178073072510261da8ebb1d6a01cc8558d4d0082377c01791d521161a7439c83df07860ce4afb43e18082377c1e2c0a5014e38440a48e4c87870fd41ef869e87270f8412943879a9a01cc75a90ab1d760d9e277841686bb05ec04a835d0d261b5c20b807306c3135c0b1435d8082571c6ef41fb8082377c1e983e524623682099c45502923842073c073028e058c73d40b5aa4241143d0405980d60fcc1ea8f5a8083016426b8073016a36840208127023e39ec726806702663ad40fd8ebb013a058c36a86912a4235341d680e71d6e0eec708805506720fd4055835c83f702d46d0813103f504ce05a8da10262016409991c5016a36840938e7b00b2135c0398ebb013a058c8f086d483f70164099ccd5245102d60fd8e7b0266353402c84d7016907ee0b4805882671bdc0998093011a05ec75d413380b2135c09983b9075a3aec75b83f523b504ce26b80731a9a42ac75d84ef200a39ea073c479007d0166039805901ce3ad409981fb07a60f946d08033066f05ec129d0a7011a40aa0fdc41700b104ce0998eb8820300b40288073012a536481b868d0d8e1d240a98eb305de05340808e4c826701641d38eb707f6039c75a83b91a9a) (q (ReplayFast.packedGroup 6 0x24ac1598373128648b41bd82dd03560d74a4e81911f825274256849f29de511449b842f02f6438c89189d6878b05c41e2837312850f160b888f508de24ac300922d03560d741c9d60922f10dce28981710b462444462837508de05c449582b313b2505c1e6893686c7168c48442b388f224f40b8c17108f257cc2ce893a82e30acc0b895f301a655141ae859d1fe6239a0b8c47d056611bc0c8949d06c6189c7a0817086c706443d5859d293a0acc4a0856f08de249c3b783732b3a12ac1b189331eee3d2479a437386ea5b72159c0d326820dcc1599341078a0e4c28485bd0c2e0ffc1f0882a87ff185c28485bd105607041c98601078a18843d887810f521c443d5876f07fe0bac70396410cba0efc258863b0cce3cd493680d911be23e4484906928ca23c21ffc3c506ba185c28485bd105607041c986010c421ea4388937301b2167c46f43e183820d7430086210f621e043d487110f561dbc1f082eb26e6239a1f0ce072c820efc258814d1e6a49b449994f712190f161c983730ad215c491688e7128e034c2de861729f254041ae81c107160e8c7a087ab0f521c1c388937305d6590432e84b10c723ee43b1439388de0e4c1d2c59f120d0e4e965953c870f034c1ae4373870e0dec2fe83730c421ea47a1859f215215f41c9850326864e542d4890f240a05ec49a43938c8a11e4237890712523ef449c9296870f16742fe83730c421ea47a187ab0ede167c237890d124e4d0c9ca85a91282432c7de83bf25d90dce2cf85fd08de15bc2b8922d121a25047de85091266189483c8423124d0dbe49d8927121a250c78d894686bb0d741b3c36711a50d76a9a88d507a60d721b3c59f11ad0d8e8d0842b093e047c86b435d8652234a1acc143029e0cc219fc33f07fa1014792433f9e460ffc796433781e6306a18dd43d0a590c5617e91de85df5bfc78242a38c86178c16742518896537a0ddd4b9274250c20d9c0d3140105fe551840b15c504ce8c891d2821f034c4fc40ff8bce1322066c80f102204cc51b817f149a10740878a0d0546286c0dd8a5303661eac3d887b30eb61dbc3c0873116422bac18a825104ea033425a848907e6136a066c0ff006e1aa43a486b50e9e03340ae84df07ba104213ac15f2902137a128c27502fe04cc15181b30f561d6c590835524265a340878a1b141a0bbc91e82510362259218ac2a303661eac38e810f14362834ad18a008377235c0dd91b3021e0a8c50d82750a0628340998a3702fe293420e85f51f9a18943d587a924161d6c3b7871105d22c841aa92132e020efc50084892ae640d2151c275062a06ec8c58af881cb16f430b80e48377043c5338a0d04ea06ec15182f12376286a151ca0114ce09d40878a0d1f6a2f843d585a90e3a252a087c10f24e209d2087c27505ba0a8c0878c3d15f1043e0878af885470b7413a85f514ce06ec2548643026605fc7da87ab0eb62bac06084f105ba042409c41bb84ea140c0bf8a4d026628dc529825d1f6906a62818b2b035206ec7b383cf004505fe13a82a302fe527218ad49b04e90a8e13a85f5026628dc2508503079a0a8c18d810f26f23d9476291ad14865c0418a431b879a424413a42a394360a8c500431586aa263490442a384ea140c47b82051af616a47a28f8f14ce0e64506427594b2168c06c8a2a84bb107483c417f83622be2099c13315f205fc0e5d49b14b105fe61a81338266043c85b817f020104ce0bf8a5904ea299c099817f14b2187c33790b71f8904ce236861f0bee3df409981cb149a40743d48f431436290c90084bf082a28343dd82eb06dd072e2158ba51efe445c37a417f8396294c1c0968d0c4e1ea47a1825d14ce05fc526842b227505fe1c0968d0c4e1ea47a187ab0ede2e9c222956317563dd425b92070832101c3dd85a924860bac2cb80d506de05fc6df425d87022e9c22295630396294c2fb810f1d8a23bc52688c302f6290c214913d0c32599a0e5c1cb14ce0e04b46846d236618843d48f430f561dbc5d384452ac6290c25591bb1436097416e916b149a108c25f93490f7616a41758491249e2d0407e909684bb299c5068359240229320e5c3812d1a11b48d986210f521c4446b8a43021e462c4778a1b141a55cc500417b8c020e04b468f7725e2101c1df8f7a821f043c0bd87ab03673cfc500417b82f6293451b876f0eb62c841aa80b312ca1694a8e8a5882f7199c50d8a011e7e0e64a4b87ab25262832087c66514a6043c2378a42826729941b980d914b1043e3338a1b021e057446b410fa1c229342159117226619440d9920482033f1452c40e78a0214ac1d1842481cb140453d856722920e92040c59d0b4201cc04080d312c5020603980811d5102ce20e96e88103034c04080730b3a28cc52e8fb50f561dbc3ad85fd00fa02cc52489e9234216a41aa868b15ca10fa059cfcd083a5b9a040c0730b3a168406989631cd228cc040948d059627f49588a491e7e3f3420e87ab0182043a040c59d00e6034c5198e690b42258c04080c100fa02cc5248fcd0c0627f2059cba521b102062ce807301a639a42d089631126055c0408679142d02062ce80d314164b8c4fe40738b3a02cc07280e700e6040404040e781ca167405981330102039c060817b128e4c7c5e6417b8cfa3ed40c887ab0e3a02d2099c0e5041e16740598133179a) (ReplayFast.packedGroup 6 0x1d6c2d282b512de267c4ac851513410ad606c85130c3e523415a8e690cfb036478c820f05ba492c127868305d650220cfc0d90c4e1eac3ad819f15462dec5168b870a2b09a4244d6291ed9067e06c86270f561ecc39885a50f523d0c244819f0a2a10944fa93331441145627582e90c4e1ecc39887ab01b214549618ff304ce2a546b88a968a2b565406c84cb0322146c9258f09049e099c34193f70f3e5a0420d8a92833f0ba4aca871d0e0e03642658515051a167438c87bb20420c2c2d484b102ae026c12795db1056277c51f9415033e4b4a28acaa3145a2c04b709300891326bc4d2896f2666268212ec0fd077e4322123c5a309961e8406c85a50f7a2ce4599899314fe11bc5968fb50f523d0c12e8ae7051a514412380d31421091e7da87a90e221eac38e8489211a19f48bf871926e605d4123851b0a2a02a4199425d85d213ac59884b704ba17b49ed47bd88de1ef43d080d90b4a203c3ec8d5084eb1c7417694651e72167413a8ee306151f6606c87d901b2132c7da87a90f623d0c3c0885d153a206c40e856d10ce2a5c25b92071eea228c94b85b32909219e7da87b30e6213ac1468a6b0e323f1c9f190250b5212c40ab824f2bb620aa42ecf450b52576c7da87a91e8649f425887b10f0252fc17a94510f661cc406c859d228209d49fb8157049e0904415885f10ba3f4a415c2e909460e0cb4784a48fb326bc324896f203a0bd43d58fc70e3a12c425b89a3094610c489887d928e2260a407c5090f7a1e8406c859d1aa22ddc7da825d099e2e32138c2711e391ef606c95288f43168c06c87a108de187c28995051746132c06c80d30b3a2ddc59b832b186a09a4301859d01b20ba47f986230322146c3d587b30e3a1e7c39891a915fe10749bb8b8c8f43144c3c9c0d9134d06e60dc843302222bcc9ae82d48e9f034c5024749991e32142e58c928e8716ac83e473586ba405428f41ad835a351a37cc0210def144410686f187a2166a282c5051ead1bbe30c89808dc3059c3a246dd990e190a36cc2fd05a11b569d0849d0be11b4e8ef8ae88da30d747ce851e8d7b014ca6846b58b3e168c56a46a985ae053c16945398b3e2a5219bc5a112b90c8e2ce8a4081f30514ae540c381a61242006c0c104de034c02d80c90d66030c23781bd001a0cdc07c856b17e2038c56b40f984de0304069805b0192003406186b308de2fec1918c2b01f2127c60b8d9f077e5aa4a0b8bfe866f1acc13781bd01a6016c19b8539186e13e423c84ad08de2fec1348c2b01f2113c24f841905ca305a29cc1bd0d6611bc137856b17e20c8c61080f9093e0acc60643378d660cdc29c8323184114e60de84ad08de2fc430580f9089e127c20c8c0d09662c3c9d74337837a15ac57043238d525aa207cc3752d51030e006826f01a6016c06486b32a2611bc06380c301f205b6b6185710f7903e6256846f01a6016c134826f018e2ae42b486250f521ec438886c3055a03e40e080572c1a0c8c15c40c782da15c406396c282db05b43de80e317d905b62b6856f0f7a031e07196c48187030413780d300b6032435986bd095a11bc55c800d018e030c70080130f7a09a435a84790c4a45a43d48711055a092419b844f02da106429c9320866f0e8c1d783371c0a46ac1fa94d28d6b11bc55c826f01f21b14804400d84de034c02d80c90d66031c06180c101da03cc23c86b502ae1af42378ab901a6016c137800d093e05b42b6856f0f7a307cb628c0b0c4a4f3c9c6416d893e1af4256846f04de0f243688d3b1c42018c1d683b91f86388c712816d00aa0ce41fa90708da3034c13782b900260b8c3de8c1d17da3024a0d8138801b055c1d183af076a35046a18d3b07ea027400987bd0c4a09a43d491690e220ab429f824900191af6256846f02924e8409a8787292a53ba35ac15717fe224cb5446b3a85e5454a8c46a988f250bca8c80d90ade2f1a137c26f129225042b881bc8d3b472c58346998b3a2b32342c979099625f232ec59d169d1946309918c8bb7034c09f45b983aa052c9b742b981a60ae22bec5690c9d159e301852d9f061eb49808b230c45147e28f88f30a5a558c45e85a111e914b6478859f11e9147e2ce88f48a332b7487644ff8952441a278c1911c05131e3af8684896b45b47cd4253804e094a049c093223d0dae256836a893b02dc07542b595720ad2248c0cd14c912262b686bc889b1794459444b8a1e35721e1c033078511267b185d927b911168b187bf0a32219a221c02b2c0e43c221ec71d2b5d02ce3ad876f016510a64908304884b294c2148a252ac61092214c59d14a11096212896081cf18cc07340e586aa483a017c5bd0c2e00bc07244258b42294a207c36d231d10265cb859f18550dce1b98b150a0652749a681b106ee1a621ffd2fd29390dce2ce8b1685cf310c1788b6881ff1994263961501a60dcca2982e7098e12741dc847300820ffc0a5878701fd0ffe085815485cf199424e82e70bce52ec09092a885cf13242f0920b05ce0dcca29849d098e10ac332865f0772415417480ff81fe0dcca29826508fe0edc47643e18126476a1e2d21b08850dce0a284c724ba179c0a094ba81ff131c18080ff24b90aceb7993ae83571624975417ba7364e320b8c47d02e2253c74b817108fa0dd40bd8945174e4d320bdc47d2a7605c61e2817108de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43403380651b2e366423b876d060a364a3b6c647035e228425988988ebb18bc086806700ca01a40a681531b2a36442c88f9508ee135237bc10d041e0424a66462f89d618ba28ec8450a3a2052317c62f021a042c1e68d948c5f0ba42f9862f0cc64772317c4a3021a0ba403380650c5e042ca248d930eba167c37b475d916e0bc4420467d91420bc41b9462f8cfa2152316c2e9046e069c35041af9096222c1788836834f440c14881a6821b0ba42f981af0cc6477408681af0cc6034c03e862d216e1d7431785a310bd18be033806b0c5e43723aec5a310b118be31785a3100518be3ba872324de168c419462d821a06bc33180d300ce01acacf883b1122202c9378721216e1dcc86e8872821b06bc08682e906d7083c18182d284f7019c0358069109e223c1b9804525a243a20d7c07d035e09ec316836b0c5e112e033806b00d2167c225884686d70ba408681af04f601f41b5862f8b3e21821b5c06700d2432410794a91cb60b4c0a281531c92136472e427b80ce01ac44e8855116e225488584b70ee61f0c93e882c835f04340d7807d082e18bc45b885500ce01a4275884121d21c8c3e2827b06d518be03e806700d213ac33e862f0eba396c735822d0456054c1c1475d80ce01a4205886d106643a439187c504f6133c42d462f80fa18bc20586f790da0bc4419462f85d217cc033806b00d239c472d822b0b2247747318e770b92399c3178e748d4b034c400467d8b3e211a0d7c07d035d0436085867d0cc601f4033806b00d204340d784a50b3e211c436844b9066112c42f44a580ce01ac0348855116e210444a844b9f2643a21a7c06700d23fe41a7884d113243a441c434f9ff21db4033806b00d2442c2479121108906be430859f113904360d78077021a1bd459541af869e053403b8b65089619f4331834f045a3d1c03e84a5035e18b645b859f10d906be0a6842d00ce06bc428883b1122220417893ca885b05247b485f30c2a48647e741af9ed208b4a5485f3085a0f243098509035e542c88786630c5a424c0ec83bc885b18140338069085a168c25c8847204620ca252c07d0df2047c0928077021a1a9472084a510a2168c42344a5894a22dc2ce88aa894b1294287c5a30b3a21a2252c067104e21cc9ea8890889719f4331834f045a3d1c03e8b92869f042433e814d00ee01f41a786f7094a0f421a7c663003e143c225834f0eba08ac33185910896143c2c587b50c6252b23aec6630be65be4b7e86130312160484946f780fa042c37b467d824a17cc7a942d5a8be0b52216c8810b3a222216ac17b01a60b52215d5a30ff90df63f885a1114d0b5623d847527ca0b741be82d510090df61be82b5856a1f821bec37d019214743f285a110810df63e385a10fb50b5642487d110de20d4937871f0e2a55cc40f417b82f611fc0bd91bb05a905ee1be842b02f61f74215837d02f6225c033806b00ca01a40698813091221eca4988b9221612dc3ba872324de210c45a859f0b4221ac3fc807d041e34cc0a98daa82f7034c216867d02f611f43e8417b8cfa01ac23e847710de05ec40f467d8cfa0d740358477100e05ec3fe467d80d6019c86e87750e461dc43ae866b0be64e1c93787cb237e1f3c2cf87da885b10b423b887c8a3b4494937442d90121f5421688710cd647f2216d1d30ec21c3c9e3882288570df444f888f08ee21fc211806700d6034c24784250eea1c8c9378373085a2094308934f096210aa216c8a101a62094212842d10fe11c402287d709130324894442d80ce12fc215d3350fad0df6a3782c086d711dc44442c185820b56454859d11690b0645a82c12ac6167c43542c18ff2168445a42b58b42204212ec42f085610b437c804d0045067e265819f01b256e2123d0e304ba3cd20dcc0d90b462cba0cfc24701b20ad487382b501b2067c24481b91ac603642d18a9711be057487042b581b20ad4160837d05aa0524244810d056a132c0cf81b905ba036430f820f06d60ae421285a31712242c21180e32642404c27b851d032241b4710437d856a091c06c8d6885ab168c15a848905ba091c06c85a5134a2dfc107913912160b4c1338c3e856b067c244824701b216942d182b50cfa3d043d587a90e0e1c447c282d5041e0df233ec2dd1342083c48382d302ba4fd215ac5a3033e122412380d90b4a043433e89a106d6241c510815d23024b8415a8b868cfb122408680fd0b46180c0cf81b901b21694289861f1e82438c3d587a913461c1c7a1836b2666288c5c88f9b291a003433e437d83720b74256837d26f605c406080dd271a3e6c4af437d895a036c1be85ef26c50b5616e82d305aa0bac13385159f2e05c20dcc2dd037112262d1824701b214542448b7f152a2bdc17691b5120d122606c859d0911145612380d90ae22e0c244caff153e2e548e58910833f091c06c819f0ae2168c5c180d90ae259a45bb419f8b46067a13ac4d10705067e069824701b2169431387ab0f521ec43d987110f021cc40cf8515091210949b489f5140e09d47c790431451122628a82470912036431387ab0eb6144c5498a952dde58c47b64489848e036431387ab0f521c443d887810f661cc428a87a105d21d6c38e870704d24c040c891a915ea122457b47a181b216944d2896f1306180c7c782750f22519228ac24701a6067c06c86270f56) (ReplayFast.packedGroup 6 0xdf42d281138fd206bc03580670ede43743f6871d24de044c3f241158b4604540d4949d0b4e1fc20d4c7070322169c069818b8fc24c043f1411580d6019c3b7811521ba1c740d48191031506a6a4e889109d6034c1a7418b87a61c7438380d303164c04937882724e2205a0c5c76f0e3a00bc034880b0ffa09ec79c81a90ffd045638e88730b4e1fac069880524de49c441a410d8b4a1faa017c009058218940048603005e034c3fe402f801217fc1e485fd0c02180c0c5802f104220bc40b82ff0b7a4292017d26f0e421dcc00486030baa00bc024c06700d6123c411402f801200bc416860305821892017c00905820434004802f0316132c16081150862186c024929f0a0206dc2198a468093012400441158012062c26582c1022a3d044404115831600bc94f81a5036e0b5c20782fd0229043696683c8805f00240c584cb01a6187c017880b0922526c2d087e0805f00240c584cb058200bc024cf3f104d00be004818b09960b04024949b021a180c017884124de14b438f402f8582062c00486230ade00bc1e441cf8b421f8a024c00900ce01a402483c926d6188c2b788a7039e2102024c0091f6a019c03488ab108a012494f42c183160b0416a831e869f49e4405431f8012132c45342d581a61eac383881107fe20b213dc06700d609ea160c7ab0e3a062c00484cb05820c7c069834f24e21c74033806905aa1ff461287fe869f034c405926f21aa20ea18fc7ab0582002426587a91e861c7418f88271156180c1a7883b041e0d2c1758d328697192c8a6834a869f019c03490de869716a4a8583c8863f0b04069831f2ac6167c401431f85821eac93882d58e3a49bc38383ff102d0b0600484cb0b421fc43f1949d0f561dbc383806700d6064416087ed21ba1fac2cf87e905aa199c33687fb22161fba16ac4ab225e4c043f042c18582167c3f442c18a0623dc089914884f7201486e880883171a9442a818b0b421f9a0c5c27d03162144033806924e220c40e7c0492939062e00488190c062154033806b0ae2188c3d5871d0ede062c275884d21ba123c424842308de212a0d7c0d30fc1063638d902483172004937883082f7034c40a4125906649c4432404983224a92004c2c102f60b5402481250316034c0c686110cc60024447880911de21c489f87d4801301240c68de301a600240e78049031a198c00481251bc623bc0c5827b0cc623bc24481ae831b034c0c58125063e0634412842506961f5c1a7847100890d3e033806b21ba4aac9e3418d801204940c580d3031a0c7e44788231012226418f82690faa3d8c8b3887d019211c4438434784ae31020c6c10d068e0632086c10d0fc50d1e17a83468697019c03588a1104a3de443f434780ce01ac885901b28a10c7e41182f511310b0e064916684f71fac2d38858839f1f842d38802835f1f1c0d78de30b4e1f3a0d7c0670f921f543eb87d127aa1f7a0d1c0c90089062e02480090226062c3f4859f0fed062e2d085a710d104362d0882c80930124004806701a6049408687e50fc2068caa5412580120492086c009021a012400481af0e56062c420825726fa1f2a0d7c06700d21c742d090e91081062e178818a83471fbc3f3815d0f8d062e033806905861c7439593e3061605740c54049809200240c6c7fb0b4222da0c5c7c70f9a095c3ed413187ca01fa091d0950a7a4262086c7ef0b422272024c00900ce01a40248065021a4a2498285911cba051472494cd00ce01a4a5482651cb6394426c884f0fde095c44e410d80ca012400486630be60434091806900ce3954a6690bf04ca39247288309024b1f9c2d08854824701240048065021a196403480671cc2048c2cb806700d214241e494c11cae151c29d8e4b1cbe07947294123821a533433185f3099a165c0d18511095e190c03c83470262118c05f410d8b22054c7ca4065829a0d3a024c6630be601240328009063e01ac03380691cb20024109818d03163d3472785bd1cca0f2430885f300ce01ac1a586331cda14fc73940658246049432140499b2a01240a692888093052c6ca4009821a1d740248d95069e04340248d9500ca01ac004814b1b750026035804900ca04340d78dcd04f618bc37b8d950292362c3ae8dc90012021c042876d0c8e114442b884510da0bb4074859f0b6d06be23b810d00ca01ac02486f71b2a052c6dd862f0292362c3ae8dc9035e11546e283a31b8216fc0e79221204d073e032806b00d236a400580850a6a15642a58da31b960a8429181cf1b3a3f9c8a5868d1b5e433c1d68d3884f7012408684af11360fb2024c75d0dee18bc0868049299a09ec1a7c14b251109eea66806500d2052c6d2834f2c46041c13d434f80d20194a6681491b0636ac7b4842d1b4e11540d7427b87965692024c75d0dee1644982810d05d2019c03295db0b260d3c257924f289201246cb8d99027a364c32380c128521472024c4af05d2493caed875d260a1bdc317810d0292050408392471b02008c060804d00921474901827b080e12941d393050f6a0f2423b88750f421dd21a7c75d260a1bdc317810d00ca3da48e087710292052c21687750f42370c1a7867d109d0d3e1a7877b09b6112c1ee886c8897112c25247a1835e01943b68dc708aa363a3bac0651b7a36e46c3845510fe222c25b887c8ee31d7498286f70c5e)) (q (ReplayFast.packedGroup 6 0x5304232845d08de1634a0e896d2b160a2c70793a91b1a0874123408b87ee101472384011c6e0ff471f8ca5010600a40458175298216344b6408b87ee101472384011c6e0ff471f80830052022c0bac5350ab209f4709408b8bda0eac72294c1074611dc295800c811310041fb808903263bcc790808b035e3c841fb84011a3611cc23b8149057239bc2c689dd029e3c3c25e8ec70b223b5c6a48175057a0dcc25d817a811706bc68d808b0b1a519c4ee408b88ee117c0a4808b057202dc0c485910d5106bea5c81431bea414c74641938112119c9d08467093a091425890bb0bee17cc31b863d0902050c27a408988020fdc2028f2908ce52e40a18dff20a63a4a008c40107ee101418381cf0022391c77f8f29048a119c28482da8023073c1058307080210140448083042a12c40a183a7075e3bdc747833f1e3e00b402e868d0d1e1b6c7ec82ff1bee06bc0798dc707ca0bec069951d06ce3ab40c981970022243217fc2b5297109ee20084b1067e101400b80af026237dc0d78dc68417073c2008405074e38f20e7c4010962082c0e7827b05fe0e9c70d42ff85fe0c7e1d38e3485ff0e9c170c2e10b22385a170c2150432085c6c482fb1c1909ee0e7820b07fa1004170827b074e3b6217ec3a71de109ee0a1814f074e09ec74042fb808604c2170c1cf04160ff4200814305c20e9c17d858d1d150bee1d3858d1dba053c13d42e1860e0ad416d427b861209ec78642db858218ac15c427b8612085413d8db90262010c2c88ea5042e3b4a13dc2190b223b4a0e7c20b07fa10041fb827b05b609140e742db85b6073e76f814f1e1e0c240e742db860e015c23385590aaa152c2a78201058341cc36a427b860e38747128e3f1c6e0b0429a85591c2609ec7f3868d219e0b561d18e3285830ad4a60420b860e082a15ac477057109f602e868d1fce09ee34082478b223862122c467073e007c857420b842a09920e7c1431d1906be7a795c6802306bc00880c506c906be00480cf06ae19c20d4c66b105219ac0a282e0831719ac414417b848a082c39282fa824b2e142cf8bfa8247404c21a4115a2ea0a12089cb3d08fe2a9c17680d3146209ac02281130e120c340c8872b0e3a4234102821f1366588c5b8859f177d044e0ae8918821b16745dd4087808a2dc42058bbe810b0d840cf406b801214fc1fa91cc80d30b8c17e8109062a04e409d94a322a23522033c20f05fa5022024d53b128a3a64ab18440805f02cc592877d2235002e2d08490801301243d580091e7e00bc0058067104e49c40e74067805e01243d58009033e3edc8b883c9030620ba017c82d00921eac79f80088017002c01788410012002c017881700921eac30186230ad221142b8856f10760f2446d9462805f01243d58713001200bc035860328ca188c0e0856900ce05ec06994f9102215bc1e4406780d20024017806b00ce4a940c880490f56180c31185691f5e093c389946503820c1c30f8db280d701243d580090c4e034c3fe806900ce4a940c8898d0352209c2d1881c801701243d5800900d64074005806700d200bc00485fd1772012439590250b9220b2005c06700d200bc00485fd177201243d587130016021c04294651f5e048c80e406b80921eac004802f102e40743df92d90e564fdc2e488408093034c086811300d6002427580490c49044e38e802f00ce044c035871d001249bc79f881680931dbc00485d50c060122086c0d3022a01ac004810d024a1fdc3f885710c46180c3f141258b4220440cb88a6821b045408685a10b4a229a08ac06b0e0e0024a4e819101a604342d08f3b10210436383818a80d7034c086806b0569043608a806b021a1ea47a1876f0012034c092842508de13ac40382471011049616d820f005e002430f846d0fe6201c24888150c020d2c17a87fc822b034c035871d005e019c089c42b0ffd01ae089806b04fa043438e8115032204941a7838124250496035871d24de167442041158e3a49bc3839301102d044e035871d24de09f441985a70fca168ca4d834e80d704343b7870700ce01ac08a812504f6044c0c8828504fe03042ec849f035e169c247885e835f019c03581ae822709ec0928115021a1dbc383949d095a3ee416082d502250b0616e849f022210cc06d80d526ba57b4011427b824a045408682c1293a09ec16ac5a50b461fa2160c19105820dec13d42c18e0e4c042d287e284f71fc42d38864824b04341ba810d0e0e04940c8828501824f7c13f85d909560454227849f085e59cc3b7806700d6044c2d281af891e1fb2092c12504d252740d4c00901b2209a092c115021a1c1c14080c12456002406c837c822b00bc3d987310e0e083c08a81d51fee00bc0c8828504fe030413390eb05d60c340ab8892822b13ac017810d0f661cc4383811503223c242f782670bda0a0455e964e822b1c1c938876f04fe1764287811380ce01ac2478890821b0454086811310b20494ab18872824b044c08a81a910b1044e08a810d022601ac033876f21ba1c74092885f09d620cc93780d31005049603580670ede437409288910353036400441258e3a002416580d301b20d3a089c10d0e3a558c0698513100649bc092410d821a52740d481130b4221a40d281b700d6019c3b790dd0a0622541e695df287623420d4c7eb0b4221e2086c37d021a) (ReplayFast.packedGroup 6 0x18440698e14870743ac32a90f88303093c0c88382823b2f542cf8b78800349ec4c8800080d301a4a4d80690a064dd408e80690bea12f4069949d0a22140cb809435185e060410996908a2301a408e934f028e2b6a287c5a111750c062f29374823b0474034918b293a0b8c2f284bd0cce5c048a4969129320d4432a81eb254d047603486670bea0b8c32185e91ed6047456d40698cce0b8c28784af2552059c28784af05c653940a681390182034c265866700d20c0428894fd09d35b0427486248a2359247aa814d0bba197a287c66706023b44370450586e655ac5f1436793fa2924520938d06cd13ae53a8a0b16222c14479860325b513a63d592f3088113662c1937e8987403c8098a74897b1344a7285e714ed12967349013093f1ad454d448fa602403c535448981964842236c60b28d50ad615a8ad088d3270c234949b17d90d3e96c927d080a0bd413487310e1e1a24185830d26023dbc04d834e88d316745fa446797ca220c5ee80ff17f249f417a919925b21014185809b04820e4a17dc09f07ee0bea232c2dd1681118ead985030b12526c32786de88bf183c07187111f0a3e5c9c9845888bb12cc9cf4113aab21dfc3b3938d2c3a044a225d44726011116022842506e603246ba44419f8a258c2d080cc8867167c510400980121af201ec009007910be004867a885b00249c1442b801241aa207c00921010fb6004920c87d300242ab43e58012154a1f1c0090f310f26004903887270024261437f801235ba1bec0090d4d0dee0048ff086cb00248254361801242221abc00927110d3e00491cc8697002491d40d1801203421a4c00923790cfe0049158864f00248a9432180123f2218fc00920990bfe004867485fb002435742fb80121ab2170c0090ced0b6e00487a485b300247e942d597f616844e342cdaa1606f2164ce3916d50af617b826d0c12106c25c844520210ad625b84bf15690696322810d82f604340d28c1708fe18448ca8c050cc618440698a4d16a611f45df913f126d0a460139612851758247f941a5834a2e347f685a7293a06c44e841a5852206940698a4d16264b2c1bb8c112d1a17fc1c941a585160694ab181a505230364605428b84160ca40d2c1a50d7d082e4e885a5181506969388fec821b0694a4d817b034a044c086820b0b3a2d3c145829117b611bc5dd85d70182224c0ab963715850a467a087ab0f661c1c398963b15850a2e2cf8b8a821b082ca4d84cb158624cc8be94930219044e0bd8113034a526c1454285816a1c6c98441a582f60694089827c834b16840bd820b0b3a27340d2856f2d1a273c1bb86170b7a46320d2d49d036e06940c882910c461eac3838285118e030406489b306f612b472042918c0625d2145c59d18190a1e2ce89cc84fb16844e9427b8b12140ca8e97010c9e4702128d00f1fe629c2122c59d043b16844e6420b81a616740d7c59f149254741bb8a22822711f430880d3232a11dc0898b3b142a2d1459e8a8511f64c941348f870eb212c4388956d2511044e08981af0b3a24ca0d7c47f0226062423b81af008a2f64afd8ac0835f184408981890cc644fc086418981a6167452441138b16184423f866308ee034c0898a3d084a27ec1ae91cb14124dc421293472152288c1bf840b05d60a22089c61108fe198c23b9195031206bc089820b0b42567c463420b8cc6184489f916f17b106be1b9851f227e2c0a0c4c4770311064e6ed915f251506269a3859f16fa2a5c48495fb16e105ee0bd8dad2936303a0bdcc190b4227520bac0c9224d02e605c840507ee3ca205ccf2707f23cb2044c45f2741010e021821d04423392021ccc304323312008c3fd080212c40088089032605d402180b905fa085413283a70286053c0a48e811392414c6f491a329bd02e610a826503e6077415b814906420c9c19283a70172179c2ee846901d652e400f817b035e3a2a0bdc3e3041613a420b40b9a9ca424a021c40109620ff402183a702f616442c682450172053c0a480eb0286117c0e785f1031218ec143907b029e050c3a24189839e0b4c123863105720edc37785bf0312424a123c3310569073e31b863f066241ca05cc215002e02dc05c8131039e17c2122c5e70c5611a415c814901d652e400f820b0c7219041ac420b875e125c227818f0901073e63b8ce9043233ca0bdc5911db208547668d35042e0bec74f404385fa0e9c02180af1be6050c8298e8a80870e9c76e817b05b203ac1d38edd1a32085422f8469039e3b5410c82171b8a3aac0218fb2839f11a422f814f074e34642c7814329aa45744ee82cd24be0b2468c847705721b4c31c93aa835f414c6f9417b874e03ac22f846902f63b542c783af1ead05ee00d8d19042a086410b8dc51d560fa42828d7282eb064c0448011080212c40e781750802101410a83a71dee3b840bd81431d1e09ec15c847701d505ee0a18405074e100477b8e8f0292085413d90531bee468c6e382211d5a094488e4175880a10040ba8ef7011212c40e781af042a05ea0e7c3a7067d06be1d38d2083271004202819302ea38f20c9c08909620c7c0448401042a05d46508e2305c2386c0bdc265064e0c841f19229082d05d61d3808881174474148907e811300441fe840107ee101404180891c4a38fc7238e37011637440bd8175005a0b520bdc349194a))) (q (q (ReplayFast.packedGroup 6 0x34c03480e5033e110437182c722fe189c13587ab0f521ecc961871d0e221cc401a82430c065712121c2432b89002e28185f501a600dc0058569131a5a348a494cb0c9e5a42005c0d30c3e189c3d587070eb6162485490ed06aa0644128923f00150946069861f0322094477384908437086c4dc85a51791086e2ce965484174c7cace41fb8b46167c5e441838cba2d4a072c0e5006e060a0d2c2b91a15060e0c1866509523d4c03484d70c3e0ae4b578d0b193a05a465a83b31a020eec62b802d2449060e33284a91ea601a40c191070c3e11cc15c826f2d5e031c64e40e581ca069207fc71d0e221cc412140e588e603fc0fd82e50416086c1a2827b2366039490943458436034c06680690f262c6c4f08ad516ba0f647f9421b80d2034c066856928c6086c339879302da27841f68b5c843703fc13d898c841701a406980cd08c62c1c1058aad13720bb42b3871f0e5a086a172c34500d2034c0fd861f0812118c10585a112e226144ad82ed0ace1cb418585cf05c91026040859f0b42140c20485690c9e1922204c0810a0617d41a280d303f603fc01b86210f561d6c91f835524265c0421d8c2f04264dd437843458c02180caee41fb83f60c0610580d308824c7c462420b8e760364b4141fb8bea4ffa0d2c0ff0349047610e820a806f00dc08e81fb01a6526c73441fb806e034c57c811d806e047430880d32a1e184406995631c29047601b861101a60c040408490806f0d1418085dd006e0d143328f550bba00dc1a281fb00d2199430c80d9023a270455b8b47237e2c2c1f6d01307b3087c7c7411d83f60d1406c811d0707020456a411d83f604742ee8037068a17ec33280d907063d043d987310f521c443d5871d202612248df86e304873e3ca23824328c90e0e03489990b422d721a2c0370cca177409289a703f652740c881b1024507ee0fd949d0c220d140fd81b105310d1618081fb8c2216b408e81fb0c2257ec02441fb8c221864943411d8c2204745ea81fb0b4226ea08ec1fb023a1b7a172c00b0c461ecc39887ab0e3a144c1728aad1372511c58342e585ca188c3d487110f561c1c2d0895b130a3e6c7c79465006a090a08ec11d0c2217942be80d303f65824005c3450016256a1a2cff3155a0b962d0897083f7526c08ec1fb0c22185c08e81bd006e03fc5e08aaf0c322ed40698a39179613e49f98705260507ee01b86650bba049208ec11d006e19942ee9683024b12a47a9411d80d203640698a331552118c2fd862520261eac3d9871d0e62047458282e50e750476176944717ee26da01bc6170c3217ec08e8069033e00dc02284630c4a1eac3d487070ede1c447c28125068a2aa45e38bb11f364c0401a83830a3a2eec259938d20524fcc211876303f61514a324383823a00dc0cf83451792067c2cf8b74868b047401b81250bf618943d58707060252740c893010689049608e8611006e17ec31287ab0ede01140cf86170c32034c5178a33146a12442b7859f143e14745188f351eee0efc20384af2b0500de08e819f01a604941c18037144e04740cf8037070604942cf80690bf6185c31287a90e221eac383861915362e6c4318b81166a12247cd841b0d0e4c0406283d91716195c57e8f8f097a4f0a1ecc3ed27e500de2fd811d070618943d5876f0eb604940cf86190bca52740c8844d083a48fc8bb8355006e5a3423683d90b3e102479a845707f61d32204c4091531113608e8383024a1134236c59f01a618642f28a210d0e16841aa929512b11136092811d293a06441c181a50bf618943d587070b3e195c24743d9a02614e21c1c11d033e18641ec838308361134a4e93cd1575113630c841b17dd0f6606980cc870704740cf812507060f64226811d0bf618943d487110f561c1c2eb80cb033e04941c186170c322fbc6058c3115aa195c9808b1b1f1e11b425ed48f28c9113608e819f024a0e0c2fd86250f561d6c21f83550bca5274204968d032206948bc865714f10f66034861926b201a43ad843f06aa2d7403485fb293a5a345a9819122f2195c57843838c2217ec2f280d3083a0e0ca4e8491032218943d58707201e102453c927108690e0e20e85fb0c4a1eac3ad876f087e307c30c8bef173a0f6479a4125823a067c30c85fb024a0e0c20e83010c4a1eac3d8875b0ede1e0421f8355183e56045f743838a3a186430885e501a60e0c2488ac727f6460c204c7070eb610fc9639300870714746054125823a0c04040411d823a147430881252d510b962f285e90705049609286110bca0a641d9928c824b18442f2929505310476308861905ca049417286110c324c9c08e8aaf159e2b2455084b3081210fc3ad877d24da2b82204c35506b6547456b411d8c220b9477282e50c220474322810d05ca18445cf8611097a1024259826905ca18649938617037a17ec2c4951d22220d541b681d323123e2422685450a6e3b22204c61108120b962f293750a5a184430c9327097a185c0de8c2b15c22fec61b8c1704d213e417280488a5b18442f2852d26ea54e2296c6110c3214b42ce8bf10c321844ab182d48a5b1844296830117fd14b6308859d0a5a558c610452d8b3a191408684bd0c221794296861109663e1c024452da6ea2b5a25ec61101a6124425e95ba8a3b17942f392050ca644ca25ec5e5097a14462c4928c897b) (ReplayFast.packedGroup 6 0x7ac65a801518ae331c04a816f005642e43468fe7006205cc024403198ae32d4018824f0c7a18fc31b85f70016373c04c86dd046e021204cccb5049e18f431f80c102720524042cc9d29b2071c341405981f202140f8816102da0774018863d0c6e17cc2fb85f90132313402c81491892582c058811f09020a3c6228f5d09ae059462d83bd18c213d41f091b907e6317a02cc08503e2077404c8c5100a603e462681e7189e05840b680310c7a17d42ef85dd0c7e18dc2f985f70bf21784a76813b21e6030496e82371892120426b809d02ca318427a84b104ea158c1d1815318b6316429184c9054209245548ac300b23eaa13ac5f50be617e41cf8c5d0a7e06f4234801301c62b4a0b2cc510bea177c2ee85f3074e09ec62e409d98a217d42ef85dd02b2027463083a7082a0ebc03f8c5d0ac6316c131853f0a462d6a04cc0f9010a07c40b0816d03ce077401885f50bbe17742f98165195e32c413a8237192a09dc04c8cbd074e32ec13dc5630a7e031c0de427782de17cc85c868d1fce071c65b8317057109d631e863f18fe04e407781491929059607c808502c218f431f80f101e6059409c814918f9059607c808502c203c404a81e7006217cc2fb8237192e120485c84d70d261b5c04a85f302ca094618382b8846f18f431f85f70bf242d20b6c63d0c7e18dc2fb85f9197e31940b680f3194e42d464841618bea41cc13188c4810b03e42f980310bea17dc65a823718ae02540b98049207e002c34986d702c202140b183072d76249c972894682e7315c65a863d0c7e18dc2fb85f902e603cc0a490a30db9090e04a863d0bea18fc2f985f7009240fc005868d0d2606ec36b8c9d1b0a021446e83072d763f1c4a342378be617e468580310bea177c2ee85f703be07a400a8cc7075a340c29f8563037a11a411b88e906ba250428b891c846f18f42fa863f08d206ec1da8c9d1a02038c2918ad281f308dc018863d0bba18dc2f08147028203e4684849702d208a211bc5f3064a0ae2115c63d0c7e18dc2fc8c65197e03cc0788c910d46329a114c5f50be6086e5b6819f204d06963a382fc82e705cc64e416d81e207c4632403180620e6c0d2816d03ba177431f86370bc2059c196832e834b00c42ef84d882db0994018816d029e054c1cd924082db41cc018863702da134c884416d99fe178c31f85f302da33fc2fa85e321d6086c4ce416d9e3a2a3a018c03103ea07cc0f58451198e315c01583b707660eac6818d0722023402018c5f50be600c4525816d0be606920b6c16d006241cc2f981bd0bbe16fc686853d182a00520b9cc5701e232d20b6c4730be617dc01885f50bba18dc2fc8173006e296c610816d16bd05ce2f985f70062177431b85f90b3a2f542488c2b16d205b689f80488063086c01885f70bea02046184031806215bc2fc85f50bee17cc0b6951114ae45f413740318062177c2fb800b2dfa08a42c88d2f045633842a38d1f074e34a42fb800b0b2234bc2fa85ff1a16188c3d4823702e6150c2fa85f70bf205bc12185ab14b22f2498981f1083e1084632809906c1090e2fa85f70bf229745e681f12626319420f8421013200ac1bd423795b216ac56a422b83ba342a114c5f70016177c8a140318bbe17dc00596fd0452168c2ce85f70ada342c2d28031137108a62d1856d1a16177c2fb800b2dfa08dc018c22b045231ec0188cce846f177c2ff85f7001617cc2fc859d092216944d5914513a24b6c4664031806215b40f88c65011a0886815805c843711cc0cf4173999e079c685402f896e00ba091c0c10509044e7cf85c5210d0396229834a81970ba45e840918122088412c4037806e002c23f8bca806f00dc0058477179500de0228aa91236002c5e586630be600dc5d891950196118c8df91cb1609032e5ba804500162f2c33185f3006e19148ca846302ba472c58281131791002e0728645033e002c0c181230732043406585bd21960efc0b995052d82189427680810f562f245f7876f096642c20b9c0cb0a124dd409140cb81a60394005812307a60e64322810d0652086c0cf94430c3e05b43598a57046e12d48098269083a1eac3d480cb018a1e7c38881731f9652f419e842c843703940cf81230652510c069800b03060e64322810d0c4611043d5875b04364e1c46241fb84ee57b2091c12303f508de0cf94430c4907ee00589a703070b74084836a8017090c174800b04a2504c0fd80e501a6060c01b827b079e0b94a848345032208dc13a80772952133c1c4802314ee53048e481e103be0ef21a2c19f09490b96a0984a30b220834330883f02960514879427b8946444a128c4d10015090e0c189a703f7002c26890c08307002c0918ba52079048ea4d949d032203fe069812315f1002e005949b001603940cf806901fe118c5448183230503fe072819f01fe1eac79f838281ff090c2b4800b01ca067c03480d301fe1cb43d68f3f02da5adc56180b32c3d03fe0cf81fb01fd090e00580e5033e01a406986270f561ecc39880ff030607ee0fd8ac30d6a02cc54d418396ba060c059846a83f71c7438382e903f658ec0598a4883f712940c891a92b6d03fe383819f08c62aa451981fb2c762dd2005c61f01ca01a40cf80d30c8a002c121856928c6510c0b686b314ae19cc0868625096a404c3d587a90f660b1c06580fe8487)) (q (ReplayFast.packedGroup 6 0x349c82c9050810b01dc018858319f501de042803100ee075c6764085810a00c403b8c55001e33dc2b48535198a55e434a82030e6e04c2042c03100ee003c2e68cf680ef14d40078077010a17242e98d2b0ab2003c2b48d1b077a00c4aa08099005642e4869868f1a461a6ca93906118f1021603b8535001e0214120810703ae04c401895410a6a1e2c3bc873d0d2e017485c8007013233443ca85591995041e04282410a6a01dc0078d07027234343c587790ab21cf434b8d032aea001c3ca40858a6a01dc00785f303a217e424880312a8215a42fa80850132041c10181390f061de437e869704b655d4ac882150052000209cc535001e18dc2fb85730aee002c0cf816909ae46bc65a817309621bfc7e38950820f00c4aa085f3020e04c62bb85730bf2004a083c7830dfa094412f4099999a075c683408580564334a5a8695032e2bba03bc5f30bf2003c63085d30922027c29a81c10bea17dc03b800b280602142b98ad518721e0c31286fd0f521ecc7a18711069e4dcc11f825e810b132c8398c5680ef003c63085d3006217d431f85f30bf215dc61b878b0e7a315c0eb8c4f03ea4fbc1d1823918ba549ca678c5e8037177c2fb800b1829003e04c8569001e00c42ef85dd0bc618fc2f083a7075e021409c817d03c2059429a801b04660614a8085912cfa0d4c098818f08e613bc0ed8077029218f411b878680ef00c431f823902aa01dc083802283b700c431f800f046616442d4863d029e052c3c380c105d600c431f800f0466083c10280990bea178c2f985f70bf210a418381db2dea2f842758f9d14b9076e04281f503b632e4114c523195d07d6627852318b5076ea6c80951942434c651401b874e04e40be81e102ca14d400783af010a02642b4863d0bbe17742f185e10036473ca80967d0262076c1f784170272006c7a680990ad2003c018863709de0c54839820283b73d341d3863d0c7e063c20a84ef131201fa0c7c569006218fc31b85f30452080c9208359057104c60188c631a3a33e4ac68d24803704e40f085a9001e18f431f81db213a08ac0fa94a9026213bc00d90f30216063a115c0990c7a17d431f86370456090c5f0823b05d60a8a121c9e50ae227b211dc5f50be62f844b584cb0d0a0bdc4c5422b8be607042f1863f0bf227bc4b3897d04d22a0c17582cf223107d6018804318e231ac10b8c6e82cb026400780310bea177c31f85f30bee16fc0058f3703a608cc2cd80192b9e04c40218c7102ca31aa0f5cf370465078604c83a7027215a42ee85df0aba57620bec4e10be617dc0be848083b717cc2fb85f500162ffa09cc0990ad2003c09c417d82a6051c018863f0c6e02642b4800f048e080a04cc00f006202641d383af076e021468b8c6519f6347c866868d0e7a05f42288391213614d420084031a5a423c697417d876e319400783af010a00c467d90cd0d1a1cf404c85f30bee05f4270848082fb0e9c1db8d1f075e345c19c8d2d08020e3422a814f194d026604c83b718c905b6632809d83ca315a04cc0990a6a00c42ef85dd02da0e9c1d783b70ac6347c68b8cfb0672025c85c868d0d2a1cf4380838f080234b40a3809d197d05b600783b7199d026631b85dd0132197c00785bf076e00c46328cfb199e34446968d2f012e00ac11f840506c9059662287af18dd058662d8c5d189e583c628413b806233c46798cc52c1e334a09cc03103f902660078031013202141db8c6519f6333c6888097047e04e4273841707a6017434786910d36488c63d94a91a4e0e9c87b8d1e827300c41db8cfb18ca003c66780970132021465f805d0d2a1c040fe809d806233ec68885e30c7e43443668ceb042a3d340a682d0810b021462d8039189d02661d083b1001e333c6888d1f028e3194015803119f608fc65f809907f6349ca9387a718f50266632803119f6025c11583c8801f0ebc007406f99b65582007c099001e0e9c2b481910bbe17742f9806f18ba075c2b1809d18a101be0378d130ad206442ef85dd0be6075c2b18cd9013b027429f81bc80df15a40c885f50be617dc2fc90730272075c006805b013a06f407c911d011602c410a806e81f3323429f8c82813b17e42fa85f300b600342fb800b26d61592037c3070062178c31f85f3037a1b640378cf30a7e334a037c5f50be6025c86786950e02098412c856b047e08ec7ce8b1c801f0e9c04c863d0c7e18dc04e80f91a2e347c016833900de32440078ca703ae00c467d80971a3e177c2ee856319c249dc69785f30bee16fc0a1800b197e03cc024406f806233ec04b85f50bee075c0458ce1223a085486680a30d1e48cc34d8ceb00de08b463d400f9a3e04e400781d719c1003e077803119f6025ca15868d11ba34b435b80a5001e430c697908f1a2104e62ef85dd271503e60f78098813b02640f78c64813302641d78d00813302640188ced18ae343404e8d0b219e1a3439e88b1074e340a04ecc570132076c00a83a9006233b404b8d0d24ee340a04cc03101320edc1004099874e17d42ef85f902fa026493d822d0b3652a423984ef18ae340c0b98243196902660be81db074e00c404c859119da315c6858c7319ce086411d85cf14a902660e98535006233b462b8d031a0a00b4ac64085805a00ac664403181f200c202cc081009100c602c85690be607cc2c181e103ea) (q (ReplayFast.packedGroup 6 0x10c03b85f30bee17e403881ef00ea337465e8c8f220602bc652903b053e0a94078804920160d7203ac63d0bea18fc31b85f70bf2174c65f8c9119c2440c0458be9015e08b46538ceb244e03c482b8d1102a634b2038c01100960094007803d0086174401885f3197a333401582b9039e0c1c0a794d919490046025803d008601dc00785f300e233740088c8f0126049c666819b18f1004603a8043001e01dc0388cdd047a012c018803d2a8217d42f98029001a0174694868d0d2a07bc3638fe70e02333404284430c1a0ae4183831904b202446878c790f6e0a6c08c8cab014e0d841b2810309fa0f040088427216501d603b804b0bbe17cc2fb84d900ea1202049c0312a8217d42fb808b024e08547ea8c7880eb17cc0b582b880e3010c2e880248097003c02180250ba2341a023d30115ad0096018800f007a010c03b8047004a07e410081910b06005401895e71a0e013c11e8cb506fe3424025830902a633fa025c5f90be612442fb8b6908c624045b180c90bfe1592012c0470be617e42488031001e00f4aa0804300ee17d431f86370bee009411e9073060e0cc412f919f05d61bf413486910dce42e402e8005005200b4a9882830c1a1c1438882ab208232bc63f8cb925ba022c2b0955e804b00c4aa08cdd20e632c4018863f0c6e0cc4012805d0d2e1d5c3ce815319bd00962fa85f70bf20094014802d004e00ac6418cd918da330406f811f0116592482f40478062003c01e9541008601dc2fa85f30bf2011c02583070632467c03a8cd7047e097c37e86912b220174014807080eb08f412f86fd0d221b9cac8805d000a00a403a8c890542050c63e40758286049c63481c718e901c663681271905012e8398047806200f4021807703f200542f985f9092218f42fa863f0c6e17dc02386dd0052584c2d28d451285011e2fa85f70bf2011c06f8fa9024e08541488c72807b01d462380710096316c021807718a208f4029800f18c2027c2fb85f925ba024c631803d18ce0fe404c83d307aa0f7c62f8c4507a2124c9d484831896028c7f2403d813a003c630807718a2014c021823d0096316c0388075188e024c6318c570bbe177462e955707ea0f0c8478c4518b2049c01e8c4c813b003c630807718a2014c021823d0096316c0388075188e17dc0498c6318ae00c42fa85f3075611840fe84810116135c2728215189a400c0a98c588133315c038804300ee314411e800f18c2027c20887550e02097c183907281270fdc1bf8c4d024e31141ef80330d3d01d6038804300ee314411e8053001e318404f807507ee0c7c2d382d880eb17dc03885f30bf21244a86800b0126315c02580770bea01d4345800d18ca0eac0f78160812725440648bd680eb17dc038950d001601dc01885f50bbe17742fc85830abe08042d4868b002630e2038c043001e1744630404b801e3184021804b0ba60264632404b808601c40258093188a027403b8c51047a003c630809f0bea17dc12d86fb0d3601d40d0813107a60f5c82f94ab18bd04c631f80310126003c6308043013e01c4622804b013a01dc628823d04b61bec34d87030eae01d411a94a10f460fcc633859118bd01d62fc85f50bee26a41e98074813b17d410a821921b6314a049c0712a5e024c0078c612a4e317c1f98071008601dc628823d013e17d42fb85d32942096c1e986fd2abe3ff41a08c5d0a7e533a04cd52d00e1024ea938071009617d42fc8215073901c603b80312709010e007803119ee3154aa080990d1e1a6c346807719a601c402180c1012633140fe802b006217dc2fc83b3075633c4679908b067231c419f80a32751024e2fb85f30092002c2fc835d006233b42fa85df032207bc67d826f09b256542b24043801e00c467b8c5500ee334caa08071013a00c463880990d1e1a6c348863d0bea18fc2fb813d0f2e42ac1298093042a33c41e98cf506864174a91955f19f2010c1fb8327115e33ba04ec031001e33dc62a807719a6550404e410780fa2ffa04ec0710062321404c86930dae1a3436386b7013a326c3758cef020e538ca308ca9023232ca083c0310bee17cc024800b19da1144300848109ae058c659903102320c642728903195233e425f94e0813b05240a194ec80e30264347869b0d1a013c0188071190a03bc64d814f19de09241f1815119f101c601885f50bee17e496e809d18e2009c845807119e20f4cb69409d8bee17e401893a9024e02bc65980f11935026601885f50bee17e42dd8cf12172564402e8cc518e200a46428ced01164b7403e96d2810b01dc007803118c2337467b8ccd2a82156ca99407780ee021410a85f50be6006c5ff408580ee3cdc04e81e5006201dc31f80990466041c67d8ceb010a1ebc66741078bea17cc00d95ce813b0264018808500ee3cdc6768cc70f5e339a04cc0772499021604281d718ad021603b809d18ca006c2f985f5006231540078c610ba630dc2fc863f189e07ac9f7407780ee05b42c18031001e041c04280770a6a18fc69481391a5e156468f83bd1a16075c04c4107810a01dc0078107026215342ac8d291a5e04e609c8ccf03ae342a09cc02b0b96090411194b48263003c08381d1010a01dc29a85f50bf2160c68f931d077a44d4667802b219a1a3439e94cf1a4e16443d78cea820f01dc0b640998472333ca93802b219a) (ReplayFast.packedGroup 6 0x10bc20f93d70a3613f403b409185ea459c7d280c90e523d0c96c82890b862efa02cc2f5111a011449895fb278e03243828707025e3d0c39592d924fa0c2c186824b080a026c1c9404382f61684012c9751366231c16189ca8037167c5c440138122004c02c8c0b01b23fb2009c59d004a01640698013169e292400d8043162209140638fd0808705ec0c1821c803701640698a4900262d3c0218091203a1ea43d98f43048a006c0498b1080370bc400d92d28087024402c85711586004c5a7964b0219009602c80d3002602440c880430ae22d3c012810c8087064404f809100b23fcc021409f80b20622012c0910bfa15c45618a4905ea0094980409385d22b0c0098b4f030605ec138921d069e2922009c09100d205ec02c809301f62c4404f811d1816034c5248c0104d6024405a856f1586302417b850900264b940e084d917b502d6048901d259e50543d580c103221c7405a8fd0823b03ec02c8ac302d612a402c809301f62c440698a49012201a40bd85fd05c60bdc30e8fbe81f7132c0484093813e098c02c80910996083c8ce8092813f016404884cb0239016602c809e80d7087ca78405980b2526c194806a80b30244563805901220a2c563409f81a6027a07cc5a90b560b32063c123058902e612289d0814f1ea43d98f430e624ba4b4c409f949a16842cf895f2ac6288a04ec0d3200102662cf893681272e2c2cf8fec812356fc60b827d2ac62e3c2cf8c168117010c563408585e22f84b3185c52479003e007901c80ef24cca63893480eb16746024071a84624ca037c00d299101ae2d081b480b34f344c640438b3a2b0a01fc2b72d8e389a01ec0d314b900c604d85b50e4e1ddc17e834900a60a9a012c7050e0e3d0c395965b0c95006e2fe8719259e505434185af006a085c7f54013a6e62a0c38985a90879004604d82d8801f17f42b785cf0b8247b4b4c8a1715122bb43df82690e3a2a0c3c882be801b00f4009800f001a07b400d400d8022003c1d6931d0c7a17d431f86370be617dc685800d007e1b7200dc00f075a0ed40088025003634ba012c011001e0eb498e83b5077200c42fa85f30bee00340f1803f00de1d2464086ab1915006e0078d1f1a2e333c0f1960f19c1004e0098011001e17d42f9801b007a4c741dc83b5004a135c23984e500e209bc03580750b92010c02c8cb880eb00c42fa85f3193633cc063853b0379010e035800f008632746508ca503c6154464c40438be617d413780c7008606f429d8d1280e300440188d2f194e33ec6948d1f00a20904862809f07ea1d5c17e4025807a006c007801307720ed42f985f7090211440a3802480b701d407d40258062003c31e863f0bee17e4012806b00b634546788c9f1a26172c1fa824100a210ac09f406b8022003c0188cfd1a563434690809f07ea078ca758ce280b7003c018805b19da078c0f6813a80b709042e480590136010c1f48ca080b3003c65e8cbb196a0fd419c853b03da08a498b404380a21724120800f0c7a18fc2fb809b07d2346c1fc842b0bb5009600880311a5e329c67d8d291a3e345c12083f900a2027c0d2959280370eb40074013804a003c00983bb002200c400783b5075a344c68f8cf31a42328468d80b90b920904028809f063e0f7c2158c7680270e2c92085f30bee120400783b5007a18dc31e84f500260e2c008931d2482177431b865b001e17cc0f1806f037a11a46e786250f621b0c0358ca708aa34b2009c011006234346838d0b1a0233b4120809f07d10046007801b03da003c1dd80310772010c2fa85f30036177c1da85dd075a555c0068cfb00260044a864043807a006c02185f9001e17dca6180b1007e078c01883b9075a0ed402c8d1719f6333c6948ce1194e32b468f8039013e08f40b7833907ea492202cc5df0026006c2ee800f07720ed41d69557007a010c2fc85f7007e17cc02485f52a26016c0388481248201dc02c40718bbe004c00d85dd001e0ee41da83ad2aae17e42fa85f300b6544c024807100ef01ac03ac1750d8101c631b8059234d010e007801b03c6004c31e85df0bba18fc31b85f319220ee41d683b52aae03e40de40138036010c0ab80710bee002c00780570bea17e40098bcd128e297456c80c901f61b1480640718036010c2d4868b17c201c400781ed006207dc0f18cfb199e33841dc823f00a634a417d8fd70f6e050c653407180363ed43d886c3008601ae00783b5001e055c02b85f50bbe17742f983b9075a555c00680fb04dd010e0218059803600c40a981ce8087006c00780310c7a18fc31b85f30bee010c02c83b9075a0eec240924103da078c01f8c811906321463f8c8f191a324404d806a80b318fc02185f70036003c01885f50bbe177431b85f307720eb41da83bb09024904aab814f001a0cc46888cfb197e4a0c18486ff009716745aa4043801e18f431b83b909e9006e00780310be617dc676801b007a342c1dc83ad076a341c6818d01013e174c24084512b263ff43a983dd266d00f61dd800e8037003c00d83bb1a15006e0188ced004a341c04f84d7001e17d42f985d3075a0ed46818d0107ea154420980150ea607647fe8cc7098a148c29a801b186d00961dc800e80231744694400f804a003c01e80430bea17cc2fb80110096174465e80f300b1012e008804b004a00c4007803d2a82))))) (q (q (q (ReplayFast.packedGroup 6 0x5bd432687bf0f8a1c1c398830b049e04949258191008d049658e810d060e0a5c0928bfe821b057c0868b1c82bf034c52d82bb026105560698a5b026204e65ff82cb2d5104c6b548bff163a09ac4a2807d02624054386875f027211bc5e5917326322ca40094139ad5200841494131928a03240108bca8247308456b8123163a04e48f5815d1289048e06981331842296c09184b728a247bc9dd87bf0f8a0644111871d13c60ba4b56412394b61144099830700264a8c25184310962125c07e813102463ffc0c09566827747a4009413194b6191407e8131163a19bc049413196be048c5fb8fff0446278a07cd6a916be30dc254807d0116199461d8133041e464c07c824f026104e626b84b1097257942468bf0805f00bc5e5413385ea2b5a098d1ed0c122b5a092cbf72d51048e0c69598823b034c52d410d8306214a083ca6712a22b8c5fe95fb17ad03ee1748be881b7036ca4d899481b7036c5a340dd83722d1c0698a1326ae52740c895f32646118a06dc59d1691003600686d481ab0034a2d40c7801a3d4a062c00d280d02e60068312816b00340e2409f801a4ad204ec00d1ea90266006941c812700348df408b801a4432043c00d046101de006864280eb00342f8402188fa008201ac60f2895008623c81ab09560dd4010844f083205c403a8fbd002611bc01a807700d2067cb6086250f561ea43d8876f0e221e0403d9581168e2c2cb238ab680f70dcc5aa8be32ae62b2a03bc4ab004201dc1748bfe80ef041c350403589560dd4010844f083205c423780751f7a004c26a821b00ee0b8c350807d17fe067c01a87ab0f521ec43b78f850f0201e45f18acb27e2308a03cc48b2676137203bc30500f1008603b802106ea12ac03d820d11b2588a03dc07b00ea0374060846f033e06ac274407b83562ffa03bc0db01aa0dd403b407985723f7c775407580ea0dd425582dd27be01e47208465029607ea03cc4ab05ba01e4084813c80eb0dd406a80db00ea01de79e802307960da437a96aa80eb036c16e82110b7207ea038c4a10025010e2ce8396807f101420740359f6a3822012c50703a5006e06481928027004c23b8013006a043423e80250b0a11fc00d8bdf0b3e2df200dc03f0086006c83e8087175d006e00d8c0480b3106c26391d28087004c2d48043180a16ac3288c028087181c00984b900861d943b487670eb61f0c3bf864d09ba136c1758157010e47d48e98a4d24da288a021c4b9008601642d58ac7177e4fec7c04059958a3e645de40438b521944009403f802624c449189371212102c6b38baf126a16a43284025802600d423e810d004a2d14231803f169a010c83e88fa8087004c0128b53021a16a42d58b512596194201fc47f002500d6009847f01a6003401a810d0c8a004c021866b08fa00fc51e8425147e54d451893b913f6475c071841b141211648df87652cf6288a01fc00d0026010c23e866b021a00fc5608ab311c62a9c25c91d322de1d6c538877d237e136c54b840b158d00fe009804308fa00d4086803f0b4a26f415b81a8807f1824134803f276e13045d680e323a6032420d91e70eb21b04389867f01ea03dc7cb82ad09f613e404a82f905b500fe304864509aa00fc022893101c604ca01fc0130cd600fc9b68059057a147a02cc00d26da46fc1b1403f802619ac171891901c600fa021c035004a5b9201ac10d00262f6c23f847d126630045dd80d314924db4561402581a600945268025035e0274012c10d0c8a009410a805909ae01c401a8043158d01c623e801280b3009403b8059004a0434009807108f6300c1a38c0480e30434012805900ea004c0388c010af61464602405980b2022c563405980f6004c049805900ea009408682f5013203249e387070e5611d4964830b04ae2f7a04cc0130cd22eec0738f5880f7024c012810d00f62efc5de8347154d024e0868035158101ee012807b00ed022e2d0802480f7004c02c80c9021a4f1c38287071e861cac23a92c925b2119c2d58bde80ef168456340758b4a0096086802500ee01d423780351586043403b807508de00d42ce8ac680eb016403a815d004a043403d81910116024613482f50e1101ee03b8075012612b404882e9004a043402c807b15662f6c8b380c1013101ee03a805902ba024408684b9225a47ac5388ac70b3e01ec54b4075804a01dc03a8c008133168cb178b7c8127043402c8035154e3eb45594091804a02e203bc07713a201dc012828680ef003400986690249009600980250cd213fc009802500b225d403889b301924b2423a89bc80e311ec009402580b20434009807112ea272c012826905ea3d8c23889bc80e3004c086956300e211f401a4071958e167c54b4059821a016446380710b4e2422038c059118e004c257807721fa147c03881972cca095c49b407180b2231c009807111c60644530893680ef004c6be893311c6140c01a85872899016604c89092ac635fa01ac26905ea01640488919006a1c4c39587bf22ae3dbc185830d24fa4ccc11e84bb069651dc052929a806b0bd4383871d26023e6c01a8191018a01dc185824f0446231c17482332352083c28f407782be09a439687290e5e1c547a1878122ae3dbc96c9333297e092c19040359f360314980803503221f4c17a860904d2004c7d18885061a05dc396871522ae) (ReplayFast.packedGroup 6 0x547b88ba90b7e0bbc23480d71c563c042e3810a82bf062c0054155975202e46ab8e85012a40ba09bc00b0cd60b8c0a5832e82634214005412581a6016c9d8410d83461092085c53d238e439403d405b88fa002a025c00b01a6011402d805702ea1cac064858b08ee04347b881250216012c6f68e8706224b74127859d028e080c78081a703624cb401e41259af2016c02b81750e560c4491c824f137e13c4101410d80b6015c0ba872b16b22f9c1888e03049e5522085c1750e565154025d49b0095016e064805a8213290c50d8a670326280207fcbc917de2d7452c8fad187102e60399425127d01ce25f8072814f11dc005407997c616745f34073896e2492034c5810015019e5d48efa8017002caf9818e809b042c0c440438836181c33f400b801601ca020c3bf25660612005c00b01a60ca433c80fe8017034c098832901fe002c02180a7008201a2024c4b1096e0362005c161024a1674194800a808304240248041008601cc03395630016013413580b922e60432033c043019201cc09b8067202a1c343af938702190106039804102aa01e42ce8162821b057c06c410988a20424240404d8b3a0132084c0730cca02740d440d788d212fcb4240c58222004a061c071030a0faa045c0d9030a12c46ec408184d218247d14073821a526c092404380e61684061819b030601cc06b85a1008612bc08480c502fa020400e8017003e05ac06084b48103140c16e8371010215fc1e591428103140cb398531070a008c9ae817104224d6a039c08b00e602040d4c32901fd01ce045859f00e5061e211845c818b022c062417d82220b740bb8077030e07ec0be81a902f65bc401141a982ee138c009418785ba05dc03b819b02ee05f416e81fb030e43cc92c8023034b054c01e418782ce19ba0c0d489002505f60be8181030d066e04580ff27d209e481e4183811603fa084c08b00420492062c15500f1022e0c18109011502e62ce80c4811702e423c80b909520b740cd807d2c92034c045419ba4e2043205cd271021a083c2578093233a19bc05c8d328267066c77c40a78c8a013409980d3014e2fdc24841a18112004a033c0670b4201320cfce2501da3a0a0cdcefb090e399a0c9c4b905ea11220c7c02102190636195849e831301c40c281888027125c00941898932004a0c3c49b002506161e680128217042c0094181879e004a088c111002505f621b801282f710e400941778946004a0b9c4310025032e25780ca82e306140c3416d806e2f32017c2dd005d05ae16e936082d30144217403380660f6a0b2c53f01b9058eab1800a826304c424881618b3a526c005415f899a004a017c27905e5002e005802e82ab002c467413780160b52024c00b009104ce00582e68263002c70a40d78016035a092c00b0531043600596a881ff002c5ff40dd801615d2066c00b0af103160058bfa814f002c5b44081801626b203dc00b0aed01e600589ba80e7002c4f540698016310a033c00b131d01360058b268087002c570404180162f5201ed4130025002e0058479007a002c033846f004212b430f825d009a0ae40208a77007a002c03396bf008611bcb60862500d20ba425680d3060a26740928e1f02e2038c52080dd161601e45f9404d807a002c03382e902e2008437c801308de010cb5f825d01a601a40268215095a187c15c96c1037618943d587a90f621c1c3888f850f0201ec1b384c325de064406094691f8634ec9fc81570a6a587c451813080d300f40058067095a187c06381830cdd019e005802100ce269a01ec03d00cf57cc005403d80d200f416b8066807b01cc01e800b293a064401080fe80e700f4034c10d001500f6034800b0086526c010846f2b2a0314b8186250f521ec47a187110f020dbc01e80732a3e2e84acb84b924da2a6a039c04316162c7c25c8132807b010ca5885051595002e01e949b0086002c04089428017002c98f807280f31eac3d9861d0e6242b2039c00b008601cc5e4403f8136090401f403d860201e401e408592fe1684571403d807a0c0203cd49d0322404c005403d865210d2007d49b12d1002e005949b01a62be4194800b8016034c0218c27007a003c2128085060e0b8c09b8a411cd212bc03c84cf002501e67da87b10f021eac3b7875b00f10216021803d01a6187c066866f010a024c73440858086034c50b80851415003e0058043007a034c06681551416057c50b82f10b42029c007415f81a60314220415581a611048238e6880f345dc25b841d018201e209cc2df06d21192099c04324da2bf2098c7a90e221eac38e8043163e2d84a598ad8824b010c7858ad881b34d440094043808611e40cf4043808603640698513041630d2021c0d90085048e24a8012823b4954009410d8042269a07cc28d2d49011e1758465133900be08e81310272011c5af802f018a2ffa017cbff021a308400980f9187611bc0178b9e81f32ffc0698a5b17e2011c5af8ad704d204e40628013041e043461d8607184203e42d48599077e43e427b918481f3108c98a82af0f7e03f43b78f112191011e08e8125021a30ec1838047024603e45ff408b811604f42798db125ba0de49ae9138808f04340aa8c3b17e25bd4303804713c604cc32687c50e620c2c12b8c36826704340998c3a808f043461d8133021a30ec5f8860702aa)) (q (ReplayFast.packedGroup 6 0x12e420d84db0efa1d6c21f800b06aa001c17a80d300660054000951d13fa18c41ad809313e9001e003801300c6034c02b8def1c5a0d7402880a5000203bc0768d5b1d120ed40f681e31e0e3a9c7618147028205bc0688f131cd61b2c25b94e0800f002c00980d300ae001c02f803305ba0ac423b849c80bf05447894007896e05dc0034013829e015c069801300ce01fc1758645060a27dc02f811080cf002c03f835d05d635b4033815d08ee036a033c07f01fa191426f877d0ede45940888304802701fc175806301a6015c322835d1ada019c0bb806d0026506416e830480db01fc1ae81730512036a033c4b702a637ec72180ed028a3a42031c07f00ce030406980570c8a018c182817702220b740a281a52755019e06983870182015c031817700ce00cc0038e2d00da045c090811f1d1204fc0788d5a80db002c06980670066000402b80c100c605dc0038e2d0c663c546b68e6b0156538436586bb01d218248f884b1007a004c147911d0bd605cc783852f1d4e148c520406781a6015c060806302ee4ec496e82dd24b20444a3f90f30bde051c00940639e9627dc00a805f8c123dca02bc0d30073059c212403380fe27c4a06402d85ba04440c0401580fe118c17a89f6800f05240a881a0800701fc00585a12b3e22fa000c00b01a611dc2c5847f1ee2000c0038063000205040a3803d02ee047406f80130bde4d8c01940018016001c23f84770b163dc400180d300020d7477e80151df600b407e80390a3e0ed41d68eef1de600f481e805702921154712405780fe249c06d892f0a464a4201cc00b005a11fc23b858b1ee2000c0884033801601fc2c58f7100021d2cae4402d8016005423f84770b163dc400180d3023a00f40bb93ab002618ec2f38634802b002c03f8e83000e11fc23b858b1ee2000c0008efd02a63ba40a681511cce3894055874b0576041436586cf1ad61c0400a81df1db6173c3cd4007801601fc23f84770b163dc4001847d01a6000400381531dd21d2c014c17705ba04440a39066800f002c2c58007077a3bcc23f84771ee2000c6aa800101a63bec01e828f01d637ac712802908aa3f7402f4007801601fc0008d5508fe11dc2c58f7100060e8c777802d00be1a34363800702a2054c7128ee90e96053415d8e67004f02ac0824007801611dc2c580011aaa0e8c777802d00be1a5439b8efd000e530429a807b0b3a0372003c00b1df600046aa847f08ee162c7b8800307463bbc016805f0d1a1ccc77c833b07fa0f1a001c0010172019a000c00b01a600046aa84770b16000c01c8147000e3bec0a18e251ff6045c0938e671b6e11f41d180ab004e4b7477794e7073e00cc34686131df21b1c31a81031b623bd201cc0011aaa015c741400380163bcc2c58efd000614ec77f85351ee216fa003c0011aaa023404a8db71d06050c0938ffa8007002c000858b1de60ef477e8d550072144c1bb80dd0f161de439e869700060e3c00394e700ba36dc04a91611d0640f42888143024e046405f40038016162c77e847f000200e428980dd0ef21a5c3c686c9077a0ddc7798f7108ee3554041840107f6017477d8ef900062ea4a6e81031ccd00e600580010b160ef40698d55007238943518deb01e6050c7414039801600042c5847d01a6355407080f11ff63a0c09392dd2cf236dc1e9808d004e0882000c00b01a605c4741815b1c4a067c6f580a70b1611fc1da847d075a3dc477e8eef29864b749d88ef30672028c0588e67026601b46db80391db6026c0be81d9002a14fc11e808f07d2144c77f8001010e08b43148ecf013235dc2c695cc82fb002c73383390b163bf47b8847f1d42148c04785350a7616fc77f408f81ba1e343c586c90e7a53841ca80668073002c19c858b1dfa07a40ef8ea1002a148c01c853f067e1e2c06e406d801601fc06980a70b1611fc0b8815b033e37ac23e92dd298602c40998e6727623dc4741806d011e04fc0be82dd063a07a41828ecf1d42081c774413380163dc40bb84af1752580c099417d801605c4069847d0b160ed41f88f5102a9056e0058477001601fc06980af1bd603840b88e8300b6162c23f83b5075a3dc477e810d1dde3bcc0ae815b08c6036c0648a1d20322ebc12683e8815f002c057847d298505c6005807f20c6050c0a08147028a38947338efb1dd211dc1da83ad1dde3bcc19c845508020e34537873f0576515a02bc00b00ae03ccb3b8deb08ee52e20b5c47b0015059e23f800a82c701fc23193a30089058623a800a82bf01248f5407f80160adc03f4155a152269a09bc4b1096e03160bb80c480ff059c03f41358b3e242a098c26b04d229f2092c58b0015042e2c3800a81af45cc5db407f801604c4171866b066a465c0af858b01ae53cc465850b00fd035e0058137026a11dc23f858b1ee2057c09882e30cd646940bb8ba92d8e0cd4183810b01ae055405c933081af002c8cb812503a6005423b847f0b163dc45d491950bca034c0b0816301ae05ac9fc8d59132214fc29583a31aa505ae20383b503d2366c7518e9d1c160f7c9d64163a6623cc20b0c00b1ee22ea42df816105de035c79883b91df505861d683a723b1042e005866b05c6465c09b8135024a074c00a847708fe162c7b8815f026246940bb8ba92d8e06449fc83ad0772042c77d8ef31dfa14fc06b410b8016) (ReplayFast.packedGroup 6 0xd7405d859d020e249a05dc0d306ba02c449580bb1279041e05f893b017712e40bf402b820e059c06980a7024a049c015842506ba291452e8a0301c638a42b5810880570494093953f024a049c05380bb0056016c0928127025e2b645588e0322de4c2c0ba8191032e29f4133872b1e1225fa097c05b024a049c08380e32bf605b471441078066034c053812500b611a40938bd315be2534afd8a62805700ac05ec0a701b500ae0d3802b0096017a015c0330056012e09281268057034c015809b009e13e402c805b01e100ce0698069024e029c02d812f0066012c04d80db01e257ec02f404b806604bc08380a7009601a409380bb101a05740718e01028e389c259804c806704bc08380d300b6029c0258069024e06040199537029602f40d2c0d305860c8a0a5cabb05860422019c15d01a601a409381930972221426e877d0f0a1d6c39880330212474c55640338326057491c80330296411c4b8403381a6064c7d68033208e254a0c0c12f00b6029c0258069024e034c06d80f1097241f40c081a50b3a02320d2c05b01e2106c0d285c7273d060606d808726da0422097c0a7009601a40978181034f05bc058418181a60d7494284b92ba605fe13482f5277647bc8c3917a825f01a4093953e820f01a409380d302ce012c053805b01f6105c00040fb81f6567420580ff020e05fc5bd95fb170d041e0c6810701b64db407841078326547a07fca21145a27d40c980e081f703ec084835c81f7041c07d80871576297c7d68aac81f703ecace85a301fd03ee06f8b8303262442025c16700b6011403480a701a61094093804b03822e4c2768d3101f6067c2ce8acd025e018207dc4250182043444980ab11ca06040ab80808097059c276816700d2012c10095eb077203ea025c167022e01a404180a70c7618e402581ff07720ed407dd2031725012e02d804501a6109411780fb0d42055c060804b29fe067a0d2c0a700d2591406d41a3883647947d841a1957e2a944fc88e1020a048489f419f95964b245f1419d82ba03c20b6cbd70ad605b20b7c59d017d02f62ce8ab681773b2c5fe4075817a02ec03a401d806650fc04d4019803a006437a82110b2d03e607c816f154501fe08b80690a19012e03f804a821301fc08440ff80fe03fa07cc07f01f1011e03f80468017117c005419ba7ce002a032c0650015063e03f82c8831701fc3a740e781ce002a0c4cde30015060e78b800a830301fc7f7417da0c6002a0b9c07f08d505c603f82c682df01fc1464165a696002a0adc07f04c9054e03f8b4a829b517c005414b80fe2a020a0d3e5001504fe960800a82674a2400541279ee2002a090c6630015047e334800a823b18a400541198c2a002a08bc61300150416308800a820701fc5ab40f380fe29fa06dc07f01b503c603f846281d301fc59940e180fe284206fc07f166d037603f830481ab01fc5ae40d180fe2d52066c07f11f102fe03f88fe816301fc48040ab80fe23f2052c07f1435028e03f8a16813701fc50e409780fe2a2a047c07f13e5023603f8a88810f01fc54640838c6a002a03dc07f12ad01b603f899680cf01fc4cd406380fe2a1a030c07f16b1017e03f8a9080bb01fc5b5404f80fe2d82015c07f16cd009e318800a804b01fc534400d80fe2812004c07f15e1001600584770016000400286331bf900160028df5075a002c00680091bce34f40028df5000218ac01283a31be2433c34a8737004e37840eb805d0a463772013c009000a37d4a60856901a607040fe839f01aa0d345958060801b002c0048de71a7a025c02780051bea000429a8613074637c4867868d0d2a3f9c39b80dd00f6148c2e48ddd1bfe075c2a78de1001a08f43408dd1039a37941508def02a637ec8aa85911bf100160048de7071600140048de70002078c0f68de11bba08f429f91f70dda1de406e8523076a37c2004c00b08fe029c005807f000207746f081e71bba07cc6fe80630d1a3f9c90a8dff00be009c0a8814f1bf637bc00483fd0c560b042c68df8804f00040ee8de103ce3774031868d1fce05bc0f88dd1038e37bc0a98027028a06b2013c0631ba237ec013800b00fe034c000835d03ba37840f38ddd02de1a347f381c71bde1a3c35886b703e234f4015906300ca0c0c1328dd71ba61b4439a82150f72538c0e48705033a114ca92402780fe00040ee8de103ce37740b780630d1a3f9c0e38def0d8e0c1405c82bb0296009c6e9406380be00040f88d3d03ce42e46ee405f801600040ee8de103ce37740f88d3d012a375c0a181450282418c6e881471bde374c6fd82a10f6e02ac37286e90d923d7ca7080e908ee12cc15a40058016162c23e80251bfa0ef46fa8d3d049e025c0028de103fa08f488a853f20ea37ec1fd81511bf237440a983431bde557c15083e7039a5bdc3a040058016162c6fe8df5000a00040eb8ddd0a420176005858b1bfa173c066402580160004319805f1bce144c6fe8d3d00c637d400280dd02ca14d40128de0800b025c000878b0ef23f9c34b805d000a00acac28ddd03ae3782031c3a32a39017e00081e72939015e2ce859f0b422aa4009ca932ac625c2003c0a700fe002c02b80d3000e00549dc801313e6036c25c8baf0836136c2d4877f0ece51cc22c838b053a1e3c27b85410f6a2862009c0d300ae001c00a82f513f2))) (q (q (ReplayFast.packedGroup 6 0xec00c82690b6216ac2d980211ede3bb40134021803213e413485ab0c0a020415487130f3e0084078841b01b60584030917b009201aa040c03b0b5619142d4807785d6019c929818e80430084035c5a301bd00ee2d280198b5600ec06a810b007616ac2d49499040a0ffc3828ff929e2002400c87110a0644dc1348351063602c403580db0232027a035c5350b5211447cb80e3006a5304323853d0a8e38ec0a88f2a807701ac085807704d21c147c1871100763dba03bd15f260101ae03b82690b6216ac2d9860500d6020c0298543038602048ab803b1f061e3c9808f9b032a02248f7809301da0242049c453015a50dc0b486b9083e3f64067409185ea0c2c39791ef09624c040ca80ad08323e6c0778137018a109c1be82ff0b4e089c05087510819022603b808300763e0c99c403b8c0a16cc2d8807700a6150c0e1808122ae0bd4134872d0f820c34185927d04aa0d5c1f28f5f0e72169c111822504fe1c2c382867f08a602b4190946120923e941c9841d084e0d7c01d837c81030bd4040408385ea09a47b780818e261c54383872d261d01ae03b82690b5601ac7b78081163501ae17a82690b6216cc302854300d61c7c38e8f830e2a1cac8ab830d202e020a035c6050b6616c403b80530a8602242d5806b16350226134827f01223fd49dd90870e0a09547fc867f015a114c190815d0726121420e9007160a11bc585408385ea09a438f87230e3a3e0c3c787c50e563e6c054927d061a039418540818e261c54383871d0e5a112a03fd0f9041e17b4a0240778b5601dc06a949b00cd01de2d5807f014e01da03fc2690b6216ac2d9807e802347ac00891ee80ff0bd4040949b119a1fd403f408185ea22944a1807f80d23e5a03bc9c529362fba03ac26901b60bd42d885ab0b6618142d280750a7a0aa4443806880eb036c17a85a504d216ac03a830b0e561c1c14089c5125603245d98001216d01d606d86050b6616ac2d882f50b4a009c02981c309f209a41278011061a47ac048872b03221c1c38e879f050202a44e2924b161a50cc19940698e2a1cb402ac30d00220c2a013c4f904d20bd4302808105521c5c38a87890e5a152418580550021008e13487bf0f821f1438387150e620a04a3691568003009c000400580d2059c041805b014e008c09584af02ee105c0be8b9301a603ec0028e692b3a063406481872a6d013656695fb17cd008e0008027018e008a023c001004e0272011c001004e029c0a1805b0106045c0ab80890126230c04b814702b6011c03b84a7009a04a409682732126008c0f181d72ce1008e0008117094e1424069807f2126084c01188d1037e078c03a83bf20de23144649328812f000404480270126518a044c083134d011e0698047007d020e073800080eb12dc05c84b31a9e04c406b4059abf20b0c19b814a80a303f45278110808f011c2128d6500a2276c57d92cb09d901462d0893d185a4f1c4569198805700ac070404b8b3a169428980d3031a25ec50080870196411c53c403f82ce016c022403381224eec7fa8f9f210e014401f402b8816029200fc3290b3e245200bd1d303390006053802b0066005c02c804b0292034c057816700b60ee417494c5095e000407d8b92802f0164019802b014e059c02d808902a2050c07581652972005c00f80b7024a224c01e84170712580c1de9555073e02d495d4059806601641da928e80b306c494f810b0b2900ce0b381250065011e03085a100d900ce093802b01a6029c075814f0286005c00f803302e223142768fa902ba3a1c73c8e7d0a42011a019c32900b6034c0aa843511821b7c57c8355274d00ae069802b021600cc02c81910362016c03a8639010617949ba80970dbe380c57c40978056042c03a86390106179402c81b126ea230203ac02b021642a40b3802b00b2016c294836d006611440d89673076a0ebc000837706aa0644085812701a601d40608099023a4aa416e812901ba230469b844501f2054c08a840b021101d60d881b7021601d408e944f2552046c69d88c080eb020c03a863b26f501c6038817b02450166015929f0216444414a8532806702f404b802b00664a7c0c8810b0a0214ac46d816701a6029c96583af0746000409f85a901762aec02c8a42817702ec9d284248177044c21a4097805600cc46d810b024e4b2c5b940338066029c23440338056042c093816701a600cc0538a4517d62ff402d892f176e05d439580798efa01ce9be85d121e900ce053803280b309a417a93451f3e461c541403382ce016c02c8033008a24945f38ab502ea1efc90e403380b601cc48b8aa500662eca039c02b0216049c0698073029624aa039c0590056059c039859f06522a52039c10b02fe0b0c2588073007a40f202cc0d302ce1094521810f06ba00ce62082f50ba20a22015c0a702ce016c01586450066034c05d809700f2036c07880e300b2475c9b684b92032062c71382eb175200a202cc4250206034427c805880f3025c069816700b6041c21280452bf601e2083c02b012e016c0c9953701a6191416181090326069204bc05b0056059c0698097155202345658ab71f5a27f204bc1670d32059c019802b00b6025c083859d1575041e0698645020e27fc4fb87430211025e06d8087012e018c3a180f0820f3eb4ad840bb82ce00acae9812501a6) (ReplayFast.packedGroup 6 0x3602d800d001609a400b805d01e24c642ce83552152013a00bc05b001a03c400b8705278d005e02d8609001a03c413487111f0a005c0b080db0086038c7cb80350836479c22c82f902f2116c36084c10a8a03d407b809505b5005e02d8f430c120034078826902ea12d498593190efa036c1aa8021251e005c0b980df0b46035200bc0d9018612c420384db002d00860aa808b02e1005e030859d0b3e168406880e92ac601b2006c05b1f361c1c39587051e86002c006801700424b648b382f5008a0c2c0b085c51765008602d800b001a005c7cd87070e561c343c08bd7176e05840398044802f016c7cd870d0ebe1b0c382871101c655cc8ab80f51612005c16e8141008900367cd870d0ebe1c1c39587810e0a3d0c8e980a70016059c006937d058643d42e88bfc801b2facb76804c8017016c082812102ce029c01d8021001600340128f9b0e1a1c1c3af9381008a01348e9859f0b3a16845bf8be32ac626fa012c05b04d2036c07891d308360152006c00d010e167c2ce80f306520232006c05b02ce00340228acd156a05d498585a11c061cac1338a73203e25da006c05b0242041489f80570091002e02d80210076029c0b380d3084a002c04789f913ee05740318fba8017016c0698167084a008401d8025014e009c01b80db01e2038c7dd841b0eb21d840058f850d8a09b47c080f5001a12c40ab8177007a044416e93aa806f034c0b3842502ba00dc031c7610eb61cc43be8fb1096243fc099403780b6034c09080a702ce00dc517844706aa01ac9478322806f016c212815d01c603d436086c50d861d6c3c2872f1f76058c91c895b013a287a013c05b146e290c98380a48043016c01d8025014e059c06980c1021a00dc031806514860294013802080cb016c03180370076059c069810d01820094053805b0242034c0bb802700ca036c078818b083609b4005875900ce027488380e125f6028a033c0d300a50196069806702fa01943c385a112a9019e069812123960bb4144840b00d602745104063806e034c500859f13ea167419489fc806f016c01d80c9006e015c556403780b600ec06480f102ce034c08680c1004a029c01b8bb3004e1a7201bc05b00760324078816701a60434090810527021c1c98080250b3e016c0c8812102ee16742d08037018e456c4cf403b8076009409081771182441cace402782fa04ea012c025004e00ee0c18329118900960138121014e059c069810500760094031815d00ce0acc034913f00d6558c191406b81a60cda034c05b0b3a0ca401b406780b60574069864503424ebc3c287312472019c0c1897080cf034c0908105227e02744a9406380b60114212810d096a16741948aca804b016c0b380d301b603c42118025084a018c992826900ab002c3ac402580b603c40698055011e45bc0c4802480ab016c25980f1271a3e1c3b280b300a7168403d403b80b6059c0698052804f016c053816701a6009c01d805380a6036c07880a5010e4af4030405380b6059c0698053008a0134212405380b6034c090810502ba01241598bb3227e290a024c05b01a604840828a01227e2ab201dd59d29362302013c0a7004e00ec2cf80cc8077036c0b380d3009200ec212404980b6108c0788167264a1d643ad8f850efa01249c7806304d2002a024c16701e64e34074402780b6059c0698027008a1094024810d0b3e12d454c404982ce04d2013c027014e01241d2805b01a6029c013804906ba108c2cf890511be183c13488c1251e4a341aa95c08093016c069815d00924ebc3be877f0f0a1d6c3b38731271a48e4029895313ee59fc947405380b605749d7877f0ece4e343c2873124720484082913f0b3e004a024c05b01a604840828433227e2dba013c0a70b3a009a01dc0db011e00ac0c3402782ce2e4c02d803701a6048408280270966036c493913f1481009e02d803701a6009c1ae89fd1482068c051402780b600dc01380db017e3e1c046402780b600dc0908105227e5b72010d1cb141900660ae830f21e9002601080090b56042c00c4021804200242d581b311d616a4a4d913721da42a40c88355086a0e040c28aad083a03241e24021801216ac00cc04b15a900260698019001216ac05240198012034c00c85ab06ba0084322835d021200e2010c21502c210940088af8803300242d580d312ca072c1ae814d084a30d4008c64502ba057c0844009802200ec2d586450b5201dc00880210a7a00ec00c82690b5618142d480550e261efc155800901b6009c229864c804f00442d485ab003200ec010853d00aa1efc30282690e260aac00480db09f25494382827f0a4a40447cb918901e205ac055400988de058407880270012549438293c70161009e23780f106b6037c03080491f4d002623780f1083e02b40e1805309f209a40348199004e0b8414086f30e0a08247fc94f100ce01fc00440698a4e4c0202ac011004200642d580550d121f1403480f108de05ac06d901100c101a6383826904fe066430284f90f3e3e6c0e185a30836107406d80271f1a12c406c80de80ab006400880210c0a09a415584f90f3e1c1c0e18f9b04fe066402a802701e10156237851501b5009e05680c90836107c0b440118042014c01d801909f209a42d885ab0b66181417a806922ae004402a872b0f3e114c05380748043)) (q (ReplayFast.packedGroup 5 0x4006800b000e029c00987150e5a003c26b800d019200fa007c05b01922edc55880f1021a00447d282eb001d004e02d800d0002032400580071562029c5db826901e255cc7cb8b0905d6066c007c05b021a0574159805b00520062003c05b0002003406480f1000e003c55680132d9a029c5d9401380b6003400080c901e2008c96c8009179e00141a7876b1f4e1014134887701821c4c38a87070e3a1cb413f8fa5061a0c2c08681590482058416c8bb3288e4fc409d8b06801f016c0038001001a03240788167021a16847d2815d0e5240b42ce8f432022029c00b846911b626c2003c05b0002003406480f10016054c17a8aad0336016c06480f100260432000c0a7000200340058007084a0bac060801d002a0424007801b148a0bd406d401b884a106c00d809b09724e7c20381390055006e212815d004e0acc0a38018801f0b74501808f13f2057425c805109ba0b4c3c2820f0e6248e44a940078002002c0cd801c8003059c016801b014e050c002800d001610940a285bf02120084000800f1c5e038c522800908d1000602d80010212050c71885a101de038c4ae8d5f148a02741dc8025000d00b6053801b001a002c0b3842500b60424060802102ba009c5228a2f00b2224c2cf80fe804f05740c991cb056604ec507402180b603c404d802701b5006e005801b0041009e80c80ed11090096205802b296e2882010c4251406023c0ae8885014e27e200dc14d12a61684500401982ee00b200ac05b002a28ea007c5c90b8e0062006c00d01a6003ca4d8e69008e003a00bc05b01e22aa40c98bb08023016c5db8b0923962ac2007c00d0022034c00781008023003c069800d0b3a594a007c0d3014e00340088053001a004458c8011001a0cdc007800d032600e2007c00d0016003c008c0d302ce002c006842512ca299c05285a7145600440d9400d80b600840788017001a012c00d808c8043005c00680a7004200940138acd156a45bc02585a106e6067c9388976804f05340138025014e005c00685a112e6380c025819121da25e2013c025014e003455d819b22de29e2012c05b0042029c00b800d008a016c0058aad154a181c0cd805b02a629b47ce9015040a1c147a1864b229a16a4a858aaa8043003401280a7002e00340ba8fad0e56008455d402580b62ab4009c05b00261cac0ba80568027016c0ae859f2472008400995b0804305d403c401780b60034005802502c2005c0108ab0804b016c006800b156200340058ae3002e002c0068021004a2d0c08f916f010a01bc53e4025801a002c55f402195c605d43be872b0b3e01cc69883291731005e006800b00bd) (q (ReplayFast.packedGroup 3 0x14475915f0065001e02d80070002003449e891f00162544001800501a60d7447582f521da06449dd84b1118242a41aa8371107a0104038400d800a002c0008009803e000c002800101a60d74003850f22be044a003d49b0009000e0028001000602c2002c001000a05bc02d8007095e0014069800106ba002c004807d0b3a251c065851f041e00bc0ea862c80130004462400580160004069835d12a223ac02d89430162247c17a80090182567425788c505d2224c03e8c1302ae001409e851f061a25240888c290e51002617a8f9b0e0a1c1c7a187110e564b6493e830b061a002420282410061001eace800181a6) (ReplayFast.packedGroup 0 0x24a0004005800500120004003800b12a2135c069835d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32063 : (runProg 6 (evenMask 217) (s32063,get4 s32063 0) p32063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h78 h79 h84 h91 h100 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32063 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4263,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1021 84),(R (R Z5324 u91 91) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u7 Z1995 7),Z5817,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),(R Z7192 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4599,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5433 u91 91),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6114,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3328,(R Z7446 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4835 u76 76) u120 120),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u79 Z1589 79),Z5541,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u121 Z2535 121),(R Z6538 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3550,(R Z7766 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z845 65),Z5222,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1755,Z5719,Z1755,Z1755⟩,⟨(R u84 Z2701 84),Z6903,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4335 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5364,Z1088,Z1088⟩,⟨(R u57 Z2093 57),Z5841,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7249 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z360,Z4671,Z360,Z360⟩,⟨Z1358,(R Z5462 u91 91),Z1358,Z1358⟩,⟨(R u126 Z2382 126),Z6206,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3378,(R Z7526 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z684 78),(R Z4867 u76 76),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1643,(R Z5578 u120 120),Z1643,Z1643⟩,⟨(R u54 Z2573 54),Z6650,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3595,Z7818,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z891 84),Z5259,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1845 100),Z5742,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z6961 u28 28),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4411 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),Z5384,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5868,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3209 126),Z7280,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z440,(R Z4773 u76 76),Z440,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5481 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2418,Z6350,Z2418,Z2418⟩,⟨Z3433,(R Z7596 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z4889 u76 76),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u65 Z1689 65),(R Z5614 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2625,Z6757,Z2625,Z2625⟩,Z3645⟩,⟨⟨Z917,Z5279,Z917,Z917⟩,⟨Z1882,Z5766,Z1882,Z1882⟩,⟨(R u54 Z2879 54),Z7010,(R u54 Z2879 54),(R u54 Z2879 54)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4527,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1208 u20 20),Z5410,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 Z2220 108),Z6010,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z3263 u125 125),Z7342,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z493,(R (R Z4804 u76 76) u91 91),Z493,Z493⟩,⟨(R u126 Z1541 126),(R (R Z5506 u91 91) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2485 108),Z6442,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3491,Z7717,Z3491,Z3491⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),Z5201,(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨(R Z1734 u36 36),Z5642,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2662,Z6884,Z2662,Z2662⟩,Z3715⟩,⟨⟨(R u84 Z1003 84),(R Z5300 u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u54 Z1940 54),Z5794,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2952 121),Z7102,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4283,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1046 u53 53),Z5332,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2038,Z5823,Z2038,Z2038⟩,⟨(R u57 Z3031 57),Z7204,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4611 u120 120),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1316,(R Z5437 u91 91),Z1316,Z1316⟩,⟨(R (R Z2316 u46 46) u61 61),Z6134,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3339,Z7456,Z3339,Z3339⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4851 u76 76),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1614,Z5550,Z1614,Z1614⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6558 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3566,Z7773,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z853 65),Z5228,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1763,Z5725,Z1763,Z1763⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6910,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4351 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1103,Z5368,Z1103,Z1103⟩,⟨(R u121 Z2112 121),Z5846,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u108 Z3103 108),(R Z7255 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u1 Z396 1),Z4687,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1363 u28 28),(R Z5467 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6250,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3385,Z7536,Z3385,Z3385⟩⟩,⟨⟨(R u78 Z690 78),(R Z4871 u76 76),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1651,(R Z5585 u120 120),Z1651,Z1651⟩,⟨Z2596,Z6682,Z2596,Z2596⟩,⟨Z3614,Z7826,Z3614,Z3614⟩⟩,⟨⟨Z897,Z5263,Z897,Z897⟩,⟨(R u100 Z1850 100),(R Z5751 u120 120),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2825,Z6976,Z2825,Z2825⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4431,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),Z5391,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2166 108),Z5962,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7295,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z456,(R Z4777 u76 76),Z456,Z456⟩,⟨Z1478,(R Z5486 u91 91),Z1478,Z1478⟩,⟨(R u79 Z2431 79),Z6370,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3443,Z7630,Z3443,Z3443⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z4895 u76 76) u120 120),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u65 Z1698 65),(R Z5622 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2637,Z6794,Z2637,Z2637⟩,Z3661⟩,⟨⟨(R Z940 u20 20),Z5284,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1902,(R Z5776 u120 120),Z1902,Z1902⟩,⟨Z2885,Z7024,Z2885,Z2885⟩,(R (R Z3991 u76 76) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4543 u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5418 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2225 108),Z6034,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u126 Z3302 126),(R Z7360 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4808 u76 76) u91 91),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5511,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u108 Z2491 108),Z6466,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3503,(R Z7736 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5207,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u100 Z1739 100),(R Z5650 u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2666,Z6888,Z2666,Z2666⟩,Z3722⟩,⟨⟨(R u84 Z1008 84),Z5305,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1963,Z5800,Z1963,Z1963⟩,⟨(R u121 Z2957 121),(R Z7130 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4303 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),Z5341,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2053 u36 36),(R Z5829 u120 120),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z3045 121),(R Z7217 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4627,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1328,(R Z5442 u91 91),Z1328,Z1328⟩,⟨(R Z2321 u61 61),Z6162,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3353,Z7480,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4856 u76 76) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5560,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6594,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3572,Z7780,Z3572,Z3572⟩⟩,⟨⟨Z864,Z5234,Z864,Z864⟩,⟨(R Z1789 u36 36),Z5731,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u117 Z2761 117),Z6920,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4371,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1119,Z5374,Z1119,Z1119⟩,⟨(R u121 Z2121 121),(R Z5854 u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u108 Z3116 108),Z7264,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z418 65),Z4707,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1431 84),(R Z5472 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2401,Z6298,Z2401,Z2401⟩,⟨Z3397,(R Z7578 u28 28),Z3397,Z3397⟩⟩,⟨⟨(R u78 Z695 78),(R Z4876 u76 76),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1656,Z5600,Z1656,Z1656⟩,⟨(R Z2611 u118 118),Z6713,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3619,Z7852,Z3619,Z3619⟩⟩,⟨⟨(R u84 Z903 84),Z5268,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1856 100),Z5755,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2842,Z6990,Z2842,Z2842⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4447,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1184,Z5397,Z1184,Z1184⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨Z3245,Z7332,Z3245,Z3245⟩⟩,⟨⟨(R Z465 u14 14),(R Z4783 u76 76),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R Z1496 u125 125),(R Z5493 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u79 Z2443 79),Z6398,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3469,(R Z7650 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z4902 u76 76) u120 120),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R u65 Z1704 65),Z5627,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z6839 u28 28),Z2652,Z2652⟩,Z3690⟩,⟨⟨(R u84 Z947 84),(R Z5289 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5781,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u54 Z2894 54),Z7048,(R u54 Z2894 54),(R u54 Z2894 54)⟩,(R Z4011 u76 76)⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4559,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u121 Z1268 121),(R Z5423 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 Z2271 108),Z6058,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3317,Z7383,Z3317,Z3317⟩⟩,⟨⟨Z551,(R Z4815 u76 76),Z551,Z551⟩,⟨Z1557,(R Z5518 u120 120),Z1557,Z1557⟩,⟨(R u108 Z2499 108),Z6502,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3519,(R Z7748 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z817 1),(R Z5212 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,Z5709,Z1744,Z1744⟩,⟨Z2677,Z6892,Z2677,Z2677⟩,Z3737⟩,⟨⟨(R u84 Z1013 84),(R Z5313 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1976 u118 118),Z5805,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7147,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4319 u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z5347,Z1079,Z1079⟩,⟨Z2083,(R Z5836 u120 120),Z2083,Z2083⟩,⟨(R u121 Z3056 121),Z7233,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4647,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1340,(R Z5457 u91 91),Z1340,Z1340⟩,⟨(R Z2345 u125 125),Z6182,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3372,Z7520,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z680 78),(R Z4860 u76 76),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1638,Z5572,Z1638,Z1638⟩,⟨(R u54 Z2566 54),Z6630,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3579,Z7794,Z3579,Z3579⟩⟩,⟨⟨Z884,Z5241,Z884,Z884⟩,⟨(R u100 Z1794 100),Z5737,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6931,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4391,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1128 u118 118),Z5380,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2128 121),(R Z5861 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3202 126),Z7275,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4731,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5476 u91 91),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2407,Z6318,Z2407,Z2407⟩,⟨Z3424,(R Z7591 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z701 78),(R Z4882 u76 76),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u1 Z1663 1),Z5607,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2617,Z6725,Z2617,Z2617⟩,Z3635⟩,⟨⟨Z907,(R Z5274 u120 120),Z907,Z907⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5761,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2850,Z7002,Z2850,Z2850⟩,Z3875⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4515,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1203 u20 20),(R Z5405 u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2212 u44 44),Z5994,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3257,Z7337,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z483 78),(R Z4798 u76 76),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u126 Z1533 126),(R Z5498 u91 91),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2463,Z6418,Z2463,Z2463⟩,⟨Z3475,(R Z7690 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z775,Z5197,Z775,Z775⟩,⟨Z1720,(R Z5635 u120 120),Z1720,Z1720⟩,⟨Z2658,(R Z6846 u28 28),Z2658,Z2658⟩,Z3707⟩,⟨⟨(R u84 Z999 84),Z5293,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u54 Z1930 54),Z5789,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u57 Z2947 57),Z7083,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z4579 u120 120),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u121 Z1280 121),(R (R Z5428 u91 91) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6082,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3322,(R Z7401 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4827 u76 76),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1571,Z5534,Z1571,Z1571⟩,⟨(R u57 Z2509 57),Z6522,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R Z7754 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z827 1),(R Z5216 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1751 100),Z5715,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2692 u20 20) u36 36),Z6896,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z3756⟩,⟨⟨(R u84 Z1017 84),(R Z5318 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1987 7),Z5810,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7158,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4271,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1022 84),(R Z5326 u91 91),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u7 Z1996 7),Z5818,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),Z7195,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4601,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5434 u91 91),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨Z3333,(R Z7448 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4837 u76 76),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u79 Z1595 79),Z5543,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6542 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3551,(R Z7767 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z847 65),Z5224,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1756,(R Z5722 u120 120),Z1756,Z1756⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6905,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4339 u91 91),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u54 Z1089 54),Z5365,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u57 Z2095 57),Z5842,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7250 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4675,Z387,Z387⟩,⟨Z1360,(R Z5463 u91 91),Z1360,Z1360⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6210,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3380,(R Z7528 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z686 78),(R Z4868 u76 76),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1644,Z5579,Z1644,Z1644⟩,⟨Z2576,Z6654,Z2576,Z2576⟩,⟨Z3596,Z7820,Z3596,Z3596⟩⟩,⟨⟨(R u84 Z892 84),Z5260,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5744 u120 120),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6965,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4415,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z5387 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5872 u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7284,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z443,(R Z4774 u76 76),Z443,Z443⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5482 u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2423 u15 15),Z6354,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3437,Z7600,Z3437,Z3437⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z4891 u76 76) u120 120),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u65 Z1692 65),Z5616,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2626,Z6759,Z2626,Z2626⟩,Z3647⟩,⟨⟨Z932,Z5280,Z932,Z932⟩,⟨Z1893,Z5768,Z1893,Z1893⟩,⟨(R u54 Z2881 54),Z7013,(R u54 Z2881 54),(R u54 Z2881 54)⟩,Z3885⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4529,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1219 84),Z5411,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2222 108),Z6018,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3291 126),Z7348,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z503,(R (R Z4805 u76 76) u91 91),Z503,Z503⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5507 u91 91) u120 120),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u108 Z2486 108),Z6446,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3498,(R Z7733 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5202,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1735 u36 36),(R Z5644 u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2663,Z6885,Z2663,Z2663⟩,Z3716⟩,⟨⟨(R u84 Z1004 84),Z5301,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1952,Z5796,Z1952,Z1952⟩,⟨(R u121 Z2953 121),Z7107,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4291,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1049 u53 53),Z5334,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2044,(R Z5825 u120 120),Z2044,Z2044⟩,⟨(R u57 Z3032 57),(R Z7205 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4619,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1317,(R Z5438 u91 91),Z1317,Z1317⟩,⟨(R (R Z2318 u46 46) u61 61),Z6138,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3341,Z7468,Z3341,Z3341⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4852 u76 76),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5553,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6562 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,Z7774,Z3568,Z3568⟩⟩,⟨⟨(R u65 Z854 65),Z5229,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1765,Z5726,Z1765,Z1765⟩,⟨(R u100 (R u84 Z2712 84) 100),Z6911,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4357 u91 91) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1105,(R Z5370 u120 120),Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R Z5850 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3107 108),(R Z7256 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u1 Z398 1),Z4691,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1364 u28 28),(R Z5468 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2391 126),Z6274,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3386,Z7546,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4873 u76 76) u120 120),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1653,Z5586,Z1653,Z1653⟩,⟨(R Z2607 u118 118),Z6686,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3615,Z7830,Z3615,Z3615⟩⟩,⟨⟨Z899,(R Z5265 u120 120),Z899,Z899⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5752,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2830,Z6979,Z2830,Z2830⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4435,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),Z5392,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2175 108),Z5966,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7320,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z460,(R Z4778 u76 76),Z460,Z460⟩,⟨Z1487,(R Z5488 u91 91),Z1487,Z1487⟩,⟨(R u79 Z2437 79),Z6374,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3445,Z7641,Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z4896 u76 76),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u65 Z1700 65),Z5624,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2645,Z6795,Z2645,Z2645⟩,Z3663⟩,⟨⟨(R Z941 u20 20),Z5285,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u117 Z1903 117),Z5777,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2888,Z7025,Z2888,Z2888⟩,(R Z3995 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4547,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5420 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2241,Z6046,Z2241,Z2241⟩,⟨(R u126 Z3303 126),Z7365,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z4810 u76 76) u91 91) u120 120),(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨Z1553,Z5512,Z1553,Z1553⟩,⟨(R u108 Z2493 108),Z6486,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3505,(R Z7738 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z800 78),(R Z5208 u91 91),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u100 Z1740 100),(R Z5651 u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2667,Z6889,Z2667,Z2667⟩,Z3724⟩,⟨⟨(R u84 Z1009 84),(R Z5310 u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z1971 u118 118),Z5801,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2961 121),(R Z7132 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4215⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4307,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5343,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R Z2055 u36 36),Z5830,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3046 121),Z7222,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4631,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1336,(R Z5454 u91 91),Z1336,Z1336⟩,⟨Z2336,Z6166,Z2336,Z2336⟩,⟨Z3355,Z7482,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z641 79),(R Z4857 u76 76),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1634,(R Z5563 u120 120),Z1634,Z1634⟩,⟨Z2560,Z6602,Z2560,Z2560⟩,⟨Z3574,Z7788,Z3574,Z3574⟩⟩,⟨⟨Z869,Z5236,Z869,Z869⟩,⟨(R Z1790 u36 36),Z5732,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u117 Z2764 117),Z6923,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4379,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1124 u118 118),Z5376,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2123 121),Z5855,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u108 Z3117 108),Z7267,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4721 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1433,(R Z5473 u91 91),Z1433,Z1433⟩,⟨Z2402,Z6306,Z2402,Z2402⟩,⟨Z3413,(R Z7588 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z696 78),(R Z4877 u76 76),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1657,Z5601,Z1657,Z1657⟩,⟨(R Z2612 u118 118),Z6717,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3620⟩,⟨⟨(R u84 Z904 84),Z5269,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5758 u120 120),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2843,(R Z6992 u28 28),Z2843,Z2843⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4451,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1191,(R Z5400 u120 120),Z1191,Z1191⟩,⟨Z2202,Z5982,Z2202,Z2202⟩,⟨Z3254,(R Z7333 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u78 Z472 78),(R Z4788 u76 76),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1497 u125 125),(R Z5494 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u79 Z2446 79),Z6406,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3470,Z7653,Z3470,Z3470⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5193 u91 91),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1706,(R Z5629 u120 120),Z1706,Z1706⟩,⟨Z2655,(R Z6841 u28 28),Z2655,Z2655⟩,Z3691⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z5290,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨Z1924,Z5782,Z1924,Z1924⟩,⟨Z2897,Z7063,Z2897,Z2897⟩,(R Z4017 u76 76)⟩⟩,⟨⟨⟨Z270,Z4567,Z270,Z270⟩,⟨(R u121 Z1270 121),(R Z5424 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z6062 u28 28),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3318,Z7386,Z3318,Z3318⟩⟩,⟨⟨Z557,(R Z4820 u76 76),Z557,Z557⟩,⟨Z1558,Z5519,Z1558,Z1558⟩,⟨Z2500,Z6506,Z2500,Z2500⟩,⟨Z3521,(R Z7749 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z821 1),(R Z5213 u91 91),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1746,Z5710,Z1746,Z1746⟩,⟨(R (R Z2689 u20 20) u36 36),Z6893,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3739⟩,⟨⟨(R u84 Z1014 84),(R Z5314 u91 91),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u7 Z1981 7),Z5806,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7152,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4325 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u54 Z1080 54),(R Z5349 u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u57 Z2086 57),Z5837,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),Z7241,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4655,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1352,(R Z5458 u91 91),Z1352,Z1352⟩,⟨(R Z2346 u125 125),Z6190,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,(R Z7522 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z681 78),(R Z4862 u76 76),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1640,(R Z5574 u120 120),Z1640,Z1640⟩,⟨(R u54 Z2567 54),Z6634,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3589,Z7795,Z3589,Z3589⟩⟩,⟨⟨(R Z885 u20 20),(R Z5244 u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1799 100),Z5738,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6949 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3830⟩⟩,⟨⟨⟨Z61,Z4399,Z61,Z61⟩,⟨(R u7 Z1132 7),Z5381,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2131,Z5862,Z2131,Z2131⟩,⟨(R u126 Z3203 126),Z7276,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4769 u76 76) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R (R Z5478 u91 91) u120 120),Z1447,Z1447⟩,⟨Z2409,Z6322,Z2409,Z2409⟩,⟨Z3425,(R Z7592 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z702 78),(R Z4883 u76 76),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u1 Z1666 1),Z5608,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2619,(R Z6738 u28 28),Z2619,Z2619⟩,Z3641⟩,⟨⟨Z909,Z5275,Z909,Z909⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5762,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2851 u53 53),Z7003,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3880⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4519,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1205 u20 20),Z5406,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2213 u44 44),Z5998,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3258 u125 125),Z7338,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4799 u76 76) u91 91),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u126 Z1535 126),(R (R Z5500 u91 91) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6422,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3486,(R Z7692 u28 28),Z3486,Z3486⟩⟩,⟨⟨Z776,Z5198,Z776,Z776⟩,⟨Z1729,Z5638,Z1729,Z1729⟩,⟨Z2659,Z6851,Z2659,Z2659⟩,Z3708⟩,⟨⟨(R u84 Z1000 84),(R Z5295 u120 120),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1931,Z5790,Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7084,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4039 u76 76) u120 120)⟩⟩,⟨⟨⟨Z292,Z4583,Z292,Z292⟩,⟨(R Z1282 u91 91),(R Z5429 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u108 Z2280 108),Z6094,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3323,(R Z7413 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4830 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1577 u15 15),Z5535,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u57 Z2516 57),Z6526,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3546,(R Z7760 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z833,(R (R Z5219 u91 91) u120 120),Z833,Z833⟩,⟨(R u100 Z1752 100),Z5716,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2694,Z6898,Z2694,Z2694⟩,Z3758⟩,⟨⟨(R u84 Z1018 84),(R Z5319 u91 91),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u7 Z1990 7),(R Z5814 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z7164,Z3018,Z3018⟩,Z4251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4275,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,Z5327,Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z5820 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z7197,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4603,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5435 u91 91),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2308,Z6126,Z2308,Z2308⟩,⟨Z3334,(R Z7450 u28 28),Z3334,Z3334⟩⟩,⟨⟨(R Z625 u15 15),(R Z4849 u76 76),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R (R Z1601 u87 87) u91 91),Z5545,(R (R Z1601 u87 87) u91 91),(R (R Z1601 u87 87) u91 91)⟩,⟨(R u121 Z2541 121),(R Z6546 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3563,(R Z7768 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z849 65),Z5225,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,Z5723,Z1757,Z1757⟩,⟨(R u100 Z2706 100),Z6906,(R u100 Z2706 100),(R u100 Z2706 100)⟩,Z3764⟩⟩,⟨⟨⟨Z35,(R Z4343 u91 91),Z35,Z35⟩,⟨(R u54 Z1092 54),Z5366,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u57 Z2099 57),(R Z5844 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7252 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4681 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,(R Z5464 u91 91),Z1361,Z1361⟩,⟨(R u126 Z2386 126),Z6214,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,Z7532,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z687 78),(R Z4869 u76 76),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1649,Z5580,Z1649,Z1649⟩,⟨(R u54 Z2579 54),Z6662,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3608,Z7822,Z3608,Z3608⟩⟩,⟨⟨(R u84 Z894 84),Z5261,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1847 100),Z5745,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6973,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4419,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),Z5389,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5954,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3211,Z7285,Z3211,Z3211⟩⟩,⟨⟨Z450,(R Z4775 u76 76),Z450,Z450⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5483 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2425 u15 15),Z6358,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3439,Z7602,Z3439,Z3439⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z4892 u76 76),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u65 Z1694 65),Z5617,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2629,(R Z6783 u28 28),Z2629,Z2629⟩,Z3649⟩,⟨⟨Z935,(R Z5282 u120 120),Z935,Z935⟩,⟨(R Z1894 u53 53),(R Z5771 u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u54 Z2882 54),Z7016,(R u54 Z2882 54),(R u54 Z2882 54)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4531,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u120 120),(R Z5415 u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120),(R (R (R Z1232 u72 72) u87 87) u120 120)⟩,⟨(R u108 Z2223 108),Z6022,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 Z3293 126),(R Z7356 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4806 u76 76) u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u126 Z1544 126),(R Z5508 u91 91),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2487 108),Z6450,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3500,(R Z7734 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z782 u14 14) u15 15),(R Z5205 u120 120),(R (R Z782 u14 14) u15 15),(R (R Z782 u14 14) u15 15)⟩,⟨(R Z1736 u36 36),Z5645,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2664,Z6886,Z2664,Z2664⟩,Z3718⟩,⟨⟨(R u84 Z1005 84),Z5302,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1954,Z5797,Z1954,Z1954⟩,⟨(R u121 Z2955 121),Z7113,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4295,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R Z5337 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2051 u36 36),Z5826,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u57 Z3033 57),Z7208,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4621,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1322,(R (R Z5440 u91 91) u120 120),Z1322,Z1322⟩,⟨(R (R Z2319 u46 46) u61 61),Z6142,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3351,Z7469,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z631 78),(R Z4853 u76 76),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5556 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z6566 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,Z7776,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z856 65),(R Z5232 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1787 u36 36),(R Z5729 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u117 Z2757 117),Z6912,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4359 u91 91) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1108,Z5372,Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z5851 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3114 108),Z7260,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4699 u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1365 u28 28),(R (R Z5470 u91 91) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6286,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3388,Z7551,Z3388,Z3388⟩⟩,⟨⟨(R u78 Z692 78),(R Z4874 u76 76),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1654,Z5598,Z1654,Z1654⟩,⟨(R Z2608 u118 118),Z6702,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3616,Z7831,Z3616,Z3616⟩⟩,⟨⟨(R u84 Z901 84),Z5266,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5753,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2832,Z6980,Z2832,Z2832⟩,Z3860⟩⟩,⟨⟨⟨Z87,Z4439,Z87,Z87⟩,⟨(R u7 Z1149 7),(R Z5394 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2177 108),Z5970,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7322 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4781 u76 76) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1490,(R (R Z5491 u91 91) u120 120),Z1490,Z1490⟩,⟨Z2439,Z6382,Z2439,Z2439⟩,⟨Z3446,(R Z7645 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z4897 u76 76),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u65 Z1701 65),Z5625,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2649,(R Z6808 u28 28),Z2649,Z2649⟩,Z3665⟩,⟨⟨(R Z942 u20 20),Z5286,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1905 117),Z5778,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u54 Z2890 54),Z7026,(R u54 Z2890 54),(R u54 Z2890 54)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨Z247,Z4551,Z247,Z247⟩,⟨(R u57 Z1248 57),(R Z5421 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2269 108),Z6050,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z3306 126),Z7377,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z547,(R (R Z4812 u76 76) u91 91),Z547,Z547⟩,⟨Z1554,Z5515,Z1554,Z1554⟩,⟨(R u108 Z2497 108),(R Z6494 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3506,(R Z7739 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z811,(R Z5209 u91 91),Z811,Z811⟩,⟨(R u100 Z1741 100),Z5652,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2668,Z6890,Z2668,Z2668⟩,Z3733⟩,⟨⟨(R u84 Z1010 84),(R Z5311 u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1974 u118 118),Z5802,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2962 121),(R Z7135 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4311,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z5344,Z1076,Z1076⟩,⟨(R u100 Z2067 100),Z5831,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z3047 121),Z7227,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4639 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1337,(R Z5455 u91 91),Z1337,Z1337⟩,⟨(R Z2342 u125 125),Z6174,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3357,(R Z7491 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z644,(R Z4858 u76 76),Z644,Z644⟩,⟨Z1635,Z5566,Z1635,Z1635⟩,⟨Z2563,Z6610,Z2563,Z2563⟩,⟨Z3575,Z7789,Z3575,Z3575⟩⟩,⟨⟨Z881,Z5238,Z881,Z881⟩,⟨Z1791,(R Z5735 u120 120),Z1791,Z1791⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6926,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4383,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1126 u118 118),Z5377,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2125 121),Z5856,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3119,Z7272,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z422 65),(R Z4723 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1435 84),(R Z5474 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2403,(R Z6310 u28 28),Z2403,Z2403⟩,⟨Z3415,(R Z7589 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z699 78),(R Z4878 u76 76),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1658,Z5602,Z1658,Z1658⟩,⟨Z2613,Z6719,Z2613,Z2613⟩,Z3632⟩,⟨⟨(R u84 Z905 84),Z5270,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5759,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R Z2848 u53 53),(R Z6994 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4459 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1196,Z5402,Z1196,Z1196⟩,⟨Z2207,Z5986,Z2207,Z2207⟩,⟨Z3255,Z7334,Z3255,Z3255⟩⟩,⟨⟨(R u78 Z473 78),(R Z4793 u76 76),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1498 u125 125),(R (R Z5496 u91 91) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2448 u103 103),(R Z6410 u28 28),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3471,Z7667,Z3471,Z3471⟩⟩,⟨⟨(R u79 Z754 79),Z5194,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1712,Z5632,Z1712,Z1712⟩,⟨Z2656,(R Z6843 u28 28),Z2656,Z2656⟩,Z3694⟩,⟨⟨(R u84 Z997 84),Z5291,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1925,(R Z5786 u120 120),Z1925,Z1925⟩,⟨(R u57 Z2940 57),(R Z7072 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4019 u76 76)⟩⟩,⟨⟨⟨(R Z271 u14 14),Z4571,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u121 Z1271 121),(R Z5425 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2274 108),Z6066,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3319,Z7390,Z3319,Z3319⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4823 u76 76) u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1560,Z5532,Z1560,Z1560⟩,⟨Z2504,Z6510,Z2504,Z2504⟩,⟨Z3522,(R Z7752 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z823 1),(R Z5214 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1749 100),Z5711,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6894,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3741⟩,⟨⟨(R u84 Z1015 84),(R Z5316 u91 91),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u7 Z1984 7),(R Z5808 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7153,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4241 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4327 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z5351,Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z5838,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3069 u91 91),Z7243,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4663 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1353,(R Z5459 u91 91),Z1353,Z1353⟩,⟨(R u126 Z2377 126),(R Z6194 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3375,(R Z7523 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z682 78),(R Z4863 u76 76),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1641,Z5575,Z1641,Z1641⟩,⟨Z2570,Z6642,Z2570,Z2570⟩,⟨Z3591,Z7796,Z3591,Z3591⟩⟩,⟨⟨(R Z887 u20 20),Z5246,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1805,(R Z5740 u120 120),Z1805,Z1805⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6953,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4403,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),Z5382,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z5866 u120 120),Z2136,Z2136⟩,⟨(R u126 Z3205 126),Z7277,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4770 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R Z5479 u91 91),Z1461,Z1461⟩,⟨Z2412,Z6330,Z2412,Z2412⟩,⟨Z3427,(R Z7594 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4886 u76 76) u120 120),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u1 Z1669 1),Z5609,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2620,Z6743,Z2620,Z2620⟩,Z3642⟩,⟨⟨Z910,Z5277,Z910,Z910⟩,⟨(R u100 Z1867 100),Z5763,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u117 Z2862 117),Z7006,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3881⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4521,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1206,Z5407,Z1206,Z1206⟩,⟨(R u108 Z2217 108),Z6002,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3259 u125 125),Z7340,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4800 u76 76) u91 91),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5501 u91 91),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6430,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3488,Z7712,Z3488,Z3488⟩⟩,⟨⟨Z777,Z5199,Z777,Z777⟩,⟨Z1730,(R Z5640 u120 120),Z1730,Z1730⟩,⟨Z2660,Z6853,Z2660,Z2660⟩,Z3710⟩,⟨⟨(R u84 Z1001 84),Z5297,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u54 Z1936 54),Z5791,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2949 121),Z7090,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4591,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1288,(R Z5430 u91 91),Z1288,Z1288⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6102,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3326,(R Z7444 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z599,(R Z4831 u76 76),Z599,Z599⟩,⟨(R u79 Z1582 79),Z5536,(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R u57 Z2521 57),Z6530,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3547,(R Z7761 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z840 65),(R Z5220 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1753 100),Z5717,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2695 100),Z6899,(R u100 Z2695 100),(R u100 Z2695 100)⟩,Z3759⟩,⟨⟨(R u84 Z1019 84),(R Z5321 u91 91),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u7 Z1992 7),(R Z5815 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),Z7165,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4255 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4279,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1044,Z5329,Z1044,Z1044⟩,⟨Z2030,Z5821,Z2030,Z2030⟩,⟨(R u57 Z3030 57),Z7203,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4609 u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1315,(R Z5436 u91 91),Z1315,Z1315⟩,⟨Z2310,(R Z6130 u28 28),Z2310,Z2310⟩,⟨Z3337,(R Z7451 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4850 u76 76),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1606,(R Z5548 u120 120),Z1606,Z1606⟩,⟨(R u121 Z2542 121),(R Z6550 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3564,Z7771,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z851 65),Z5227,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z5724,Z1758,Z1758⟩,⟨(R u84 Z2707 84),Z6908,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4347 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u54 Z1095 54),Z5367,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u57 Z2100 57),Z5845,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7254 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4683 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1362 u28 28),(R Z5465 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2388 126),Z6226,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3384,Z7534,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z689 78),(R Z4870 u76 76),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1650,(R Z5584 u120 120),Z1650,Z1650⟩,⟨(R Z2584 u58 58),Z6666,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3613,Z7824,Z3613,Z3613⟩⟩,⟨⟨Z895,Z5262,Z895,Z895⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5750 u120 120),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6975,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4427,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),Z5390,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5958,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3231,Z7286,Z3231,Z3231⟩⟩,⟨⟨Z454,(R Z4776 u76 76),Z454,Z454⟩,⟨(R Z1473 u61 61),(R (R Z5485 u91 91) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2430,(R Z6362 u28 28),Z2430,Z2430⟩,⟨Z3441,Z7613,Z3441,Z3441⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z4893 u76 76),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u65 Z1695 65),Z5619,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z6788,Z2632,Z2632⟩,Z3651⟩,⟨⟨(R Z938 u20 20),Z5283,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1897 u53 53),Z5774,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2884,Z7021,Z2884,Z2884⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4535,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R Z5416 u120 120),Z1235,Z1235⟩,⟨(R u108 Z2224 108),Z6026,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 Z3294 126),(R Z7357 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4807 u76 76) u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5510,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2489,(R Z6454 u28 28),Z2489,Z2489⟩,⟨Z3501,(R Z7735 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z5206,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R Z1738 u36 36),Z5646,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2665,Z6887,Z2665,Z2665⟩,Z3719⟩,⟨⟨(R u84 Z1007 84),(R Z5304 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1957,(R Z5799 u120 120),Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z7123,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4203⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4301 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1058 117),Z5339,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2052 u36 36),Z5827,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3034 57),Z7210,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4623,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1326,(R Z5441 u91 91),Z1326,Z1326⟩,⟨(R (R Z2320 u46 46) u61 61),Z6150,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3352,Z7473,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z632 78),(R Z4854 u76 76),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5558,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6582,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3570,Z7777,Z3570,Z3570⟩⟩,⟨⟨Z859,Z5233,Z859,Z859⟩,⟨(R Z1788 u36 36),Z5730,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u117 Z2758 117),Z6916,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4367 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z5373,Z1114,Z1114⟩,⟨(R u121 Z2119 121),Z5852,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3115,Z7263,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z415 65),Z4703,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1366 u28 28),(R Z5471 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6294,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3390,(R Z7568 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z693 78),(R Z4875 u76 76),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1655,Z5599,Z1655,Z1655⟩,⟨Z2610,Z6710,Z2610,Z2610⟩,⟨Z3618,Z7834,Z3618,Z3618⟩⟩,⟨⟨(R u84 Z902 84),Z5267,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5754,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2834,Z6986,Z2834,Z2834⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4443,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1182,Z5396,Z1182,Z1182⟩,⟨Z2187,Z5974,Z2187,Z2187⟩,⟨Z3243,Z7326,Z3243,Z3243⟩⟩,⟨⟨(R Z462 u14 14),(R Z4782 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1495 u125 125),(R Z5492 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u79 Z2440 79),Z6394,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3447,(R Z7647 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z4901 u76 76) u120 120),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u65 Z1703 65),Z5626,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z6818,Z2651,Z2651⟩,Z3689⟩,⟨⟨Z943,Z5287,Z943,Z943⟩,⟨(R u117 Z1914 117),(R Z5780 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u54 Z2891 54),(R Z7043 u28 28),(R u54 Z2891 54),(R u54 Z2891 54)⟩,(R Z4007 u76 76)⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4555,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u57 Z1253 57),(R Z5422 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6054,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R Z3315 u120 120),Z7378,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z548,(R Z4813 u76 76),Z548,Z548⟩,⟨Z1555,Z5516,Z1555,Z1555⟩,⟨(R u108 Z2498 108),Z6498,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3517,(R Z7743 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z814 1),(R Z5211 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5708,Z1743,Z1743⟩,⟨Z2671,(R Z6891 u28 28),Z2671,Z2671⟩,Z3735⟩,⟨⟨(R u84 Z1011 84),Z5312,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1975 u118 118),(R Z5804 u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2963 121),Z7140,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4315 u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z5346,Z1077,Z1077⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5835 u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u121 Z3055 121),Z7231,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4643,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1339,(R Z5456 u91 91),Z1339,Z1339⟩,⟨(R Z2344 u125 125),Z6178,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3359,Z7510,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z679 78),(R Z4859 u76 76),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1637,(R Z5569 u120 120),Z1637,Z1637⟩,⟨Z2564,Z6622,Z2564,Z2564⟩,⟨Z3577,Z7790,Z3577,Z3577⟩⟩,⟨⟨Z882,Z5240,Z882,Z882⟩,⟨(R u100 Z1793 100),Z5736,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6929,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4387,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1127 u118 118),(R Z5379 u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),(R Z5860 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),Z7273,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4727 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1438 84),(R Z5475 u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2404,Z6314,Z2404,Z2404⟩,⟨Z3422,(R Z7590 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4880 u76 76) u120 120),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1659,(R Z5605 u120 120),Z1659,Z1659⟩,⟨Z2616,Z6720,Z2616,Z2616⟩,Z3633⟩,⟨⟨(R u84 Z906 84),Z5271,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5760,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R Z2849 u53 53),(R Z6996 u28 28),(R Z2849 u53 53),(R Z2849 u53 53)⟩,Z3868⟩⟩,⟨⟨⟨Z141,Z4467,Z141,Z141⟩,⟨Z1197,Z5403,Z1197,Z1197⟩,⟨(R Z2210 u44 44),(R Z5990 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3256,Z7336,Z3256,Z3256⟩⟩,⟨⟨Z476,(R (R Z4796 u76 76) u120 120),Z476,Z476⟩,⟨(R u126 Z1530 126),(R Z5497 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,Z6414,Z2454,Z2454⟩,⟨Z3472,Z7668,Z3472,Z3472⟩⟩,⟨⟨Z758,Z5195,Z758,Z758⟩,⟨Z1717,Z5633,Z1717,Z1717⟩,⟨Z2657,(R Z6845 u28 28),Z2657,Z2657⟩,Z3696⟩,⟨⟨(R u84 Z998 84),Z5292,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1928,(R Z5787 u120 120),Z1928,Z1928⟩,⟨(R u57 Z2941 57),Z7077,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R Z4577 u120 120),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u121 Z1279 121),(R Z5426 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6074,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3321,Z7391,Z3321,Z3321⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4825 u76 76),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1566,Z5533,Z1566,Z1566⟩,⟨Z2507,Z6514,Z2507,Z2507⟩,⟨Z3524,(R Z7753 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z825 1),(R Z5215 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1750 100),(R Z5714 u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6895,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3754⟩,⟨⟨(R u84 Z1016 84),(R Z5317 u91 91),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u7 Z1986 7),Z5809,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7157,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4243 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4331 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u54 Z1083 54),Z5363,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u57 Z2091 57),(R Z5840 u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3071,(R Z7248 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z344 7),Z4667,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1355,(R (R Z5461 u91 91) u120 120),Z1355,Z1355⟩,⟨(R u126 Z2380 126),Z6202,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3376,(R Z7524 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4865 u76 76) u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1642,Z5576,Z1642,Z1642⟩,⟨(R u54 Z2572 54),Z6646,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3593,Z7802,Z3593,Z3593⟩⟩,⟨⟨(R Z888 u20 20),Z5258,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5741,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6957,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4409 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),Z5383,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5867 u120 120),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z7278,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,(R Z4771 u76 76),Z436,Z436⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5480 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2413,Z6342,Z2413,Z2413⟩,⟨Z3428,(R Z7595 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z704 78),(R Z4888 u76 76),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u1 Z1672 1),Z5611,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2623,(R Z6754 u28 28),Z2623,Z2623⟩,Z3644⟩,⟨⟨Z915,Z5278,Z915,Z915⟩,⟨Z1871,(R Z5765 u120 120),Z1871,Z1871⟩,⟨(R (R (R Z2876 u87 87) u103 103) u120 120),Z7007,(R (R (R Z2876 u87 87) u103 103) u120 120),(R (R (R Z2876 u87 87) u103 103) u120 120)⟩,Z3882⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4523,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1207 u20 20),(R Z5409 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2219 108),Z6006,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3260 u125 125),Z7341,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4802 u76 76) u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u126 Z1539 126),(R Z5502 u91 91),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6438,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3489,Z7713,Z3489,Z3489⟩⟩,⟨⟨Z778,Z5200,Z778,Z778⟩,⟨(R Z1733 u36 36),Z5641,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2661,Z6855,Z2661,Z2661⟩,Z3713⟩,⟨⟨(R u84 Z1002 84),Z5298,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1937,(R Z5793 u120 120),Z1937,Z1937⟩,⟨(R u121 Z2951 121),(R Z7097 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4047 u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z4595,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5432 u91 91),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6110,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3327,(R Z7445 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z618,(R Z4832 u76 76),Z618,Z618⟩,⟨Z1583,(R Z5539 u120 120),Z1583,Z1583⟩,⟨(R u57 Z2522 57),(R Z6534 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3548,(R Z7762 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z843 65),(R Z5221 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1754 100),Z5718,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u84 Z2696 84),Z6900,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3760⟩,⟨⟨(R u84 Z1020 84),(R Z5322 u91 91),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u7 Z1993 7),Z5816,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z7166,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4259⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32063 ok32063)
