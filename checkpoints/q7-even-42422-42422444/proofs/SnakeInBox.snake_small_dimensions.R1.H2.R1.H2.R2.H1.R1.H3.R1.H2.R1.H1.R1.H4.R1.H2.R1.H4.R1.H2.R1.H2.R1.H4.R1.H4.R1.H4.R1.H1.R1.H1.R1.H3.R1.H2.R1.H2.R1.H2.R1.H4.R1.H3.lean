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
private def s42796 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1720444884563509310) (lf 909828290133966874) (lf 57349)) (node (lf 53330676293649) (lf 1144008871808172043) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953575599) (lf 9150611975841031946284) (lf 12953575599) (lf 12953575599)) (node (lf 1558297154224209946) (lf 134702523826218) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 1122437) (lf 3408153) (lf 8191246172719034187814) (lf 1122437)) (node (lf 11879637157) (lf 1144019866924613643) (lf 11879637157) (lf 11879637157)) (node (lf 15369543875) (lf 8412634137495366893632) (lf 15369543875) (lf 15369543875)) (node (lf 123710025212113) (lf 828752500516749320) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 11879456909) (lf 3293511) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 1117015860944044043) (lf 3154468903) (lf 3154468903)) (node (lf 14698537163) (lf 1026938370301657174) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266394278) (lf 7453250294686092181516) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1261025489527668744) (lf 3539321) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12819308695) (lf 119854284357656) (lf 12819308695) (lf 12819308695)) (node (lf 5839151123) (lf 1103490769752735756) (lf 5839151123) (lf 5839151123)) (node (lf 7583965233) (lf 7231844335302459260950) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1335429) (lf 17249067201) (lf 7674584212968361459744) (lf 1335429)) (node (lf 2886000675) (lf 1026919677798285323) (lf 2886000675) (lf 2886000675)) (node (lf 1441187619047604256) (lf 918833287546896436) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101305045) (lf 134705074077790) (lf 15101305045) (lf 15101305045))) (node (node (lf 9887797121270128132100) (lf 3195173) (lf 8191291214212866113584) (lf 9887797121270128132100)) (node (lf 12416589961) (lf 963886877550231636) (lf 12416589961) (lf 12416589961)) (node (lf 56630687883331) (lf 9371972915721065496640) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913024067) (lf 8781650052977196253192) (lf 6913024067) (lf 6913024067))) (node (node (lf 5570224147) (lf 3490133) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 126453166243942) (lf 1450033) (lf 1450033)) (node (lf 990906280989769924) (lf 1035947768579670106) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712016103) (lf 8781541968785162420236) (lf 16712016103) (lf 16712016103))) (node (node (lf 8043618172539877081226) (lf 126452897726475) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515701) (lf 7896017206044386557996) (lf 1515701) (lf 1515701)) (node (lf 1531270608053633044) (lf 1103466581167652886) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859795) (lf 7305658333195195957270) (lf 1859795) (lf 1859795)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 936849888300892192) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 954865381221548043) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7121298999747529801888) (lf 8486529193584326639668) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 69825364418639) (lf 1103512766159634536) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 385055) (lf 3309873) (lf 936859785516154954) (lf 385055)) (node (lf 102815948431523) (lf 981902372551442443) (lf 102815948431523) (lf 102815948431523)) (node (lf 1630405) (lf 1008918474234003532) (lf 1630405) (lf 1630405)) (node (lf 7047258149) (lf 8559955859918876213260) (lf 7047258149) (lf 7047258149))) (node (node (lf 46730922074117) (lf 3440993) (lf 46730922074117) (lf 46730922074117)) (node (lf 106114751766673) (lf 1026915279751708696) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448523) (lf 9371981942711529554020) (lf 14027448523) (lf 14027448523)) (node (lf 925773) (lf 828750302298767380) (lf 925773) (lf 925773))) (node (node (lf 990895282853200020) (lf 123154362794008) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105016045559979) (lf 864785693971841068) (lf 105016045559979) (lf 105016045559979)) (node (lf 12618104419007622332438) (lf 1103509462390210586) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130791) (lf 7674737329858134196246) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 7231862348606289805445) (lf 3162383) (lf 936849888569327652) (lf 7231862348606289805445)) (node (lf 125905692565637) (lf 918839882200645643) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624729795) (lf 8043744288718243676218) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612319) (lf 7010438362724686807048) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1695903) (lf 3326271) (lf 1695903) (lf 1695903)) (node (lf 97318390292645) (lf 1035947770123173978) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712265) (lf 1026937270790029396) (lf 1712265) (lf 1712265)) (node (lf 56631493189671) (lf 8191048000041778364428) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10256524826167014998022) (lf 3309935) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1482805) (lf 1035940071326973976) (lf 1482805) (lf 1482805)) (node (lf 12396716473473078771728) (lf 1103478674856214536) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17114718439) (lf 999900282278887444) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805829783) (lf 864785690750451723) (lf 10805829783) (lf 10805829783)) (node (lf 1581245) (lf 8412679162496524402732) (lf 1581245) (lf 1581245)) (node (lf 9076798001593970114710) (lf 134702523777060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018089) (lf 828753601236353050) (lf 17249018089) (lf 17249018089))))) (node (node (node (node (lf 548869) (lf 141304358756543) (lf 7453340374375221149722) (lf 548869)) (node (lf 87046201075363972919787536) (lf 864790088797028363) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12819325087) (lf 1116987273641852972) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 1103489672657010736) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 221195) (lf 3162395) (lf 828759099868315690) (lf 221195)) (node (lf 12416589991) (lf 981896874993221643) (lf 12416589991) (lf 12416589991)) (node (lf 14295867589) (lf 8043744292016778559552) (lf 14295867589) (lf 14295867589)) (node (lf 141302345490641) (lf 8191102041038283653128) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 14026940553) (lf 3244363) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 1035953265466703883) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921925) (lf 9371981935014948159574) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870067985174806694) (lf 7453277316283856453644) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10404224882845061103626) (lf 3359103) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12819259559) (lf 123152819290136) (lf 12819259559) (lf 12819259559)) (node (lf 14295916739) (lf 1103469879568367636) (lf 14295916739) (lf 14295916739)) (node (lf 974899) (lf 8191075027137100775446) (lf 974899) (lf 974899)))) (node (node (node (lf 1335431) (lf 1157564758855778496) (lf 7231871362397781671968) (lf 1335431)) (node (lf 11476967587) (lf 98963563118599) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389105) (lf 8265105214304626065460) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810645) (lf 1103509464806129726) (lf 1810645) (lf 1810645))) (node (node (lf 11610988677) (lf 3227943) (lf 891817192172601406) (lf 11610988677)) (node (lf 828759099600830600) (lf 1026937269984591883) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027736550504384708614) (lf 1144019866925006912) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369789635) (lf 5903624713299868942348) (lf 15369789635) (lf 15369789635))) (node (node (lf 12013707411) (lf 3490135) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446929) (lf 1144040758250029158) (lf 62126769446929) (lf 62126769446929)) (node (lf 990906280989720716) (lf 9372063002007264231514) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1908965) (lf 8781559983183671934988) (lf 1908965) (lf 1908965))) (node (node (lf 14832378011) (lf 94560952975371) (lf 14832378011) (lf 14832378011)) (node (lf 2039993) (lf 810742498443296812) (lf 2039993) (lf 2039993)) (node (lf 14832803989) (lf 1103475377260806166) (lf 14832803989) (lf 14832803989)) (node (lf 2040053) (lf 8781397859094644441110) (lf 2040053) (lf 2040053)))) (node (node (node (lf 2483200005) (lf 3178761) (lf 8191210140623480274976) (lf 2483200005)) (node (lf 12148056227) (lf 981886982677020730) (lf 12148056227) (lf 12148056227)) (node (lf 9445602264933327044768) (lf 1035926877858742324) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 105785658228184424395685918) (lf 6493920521460625080328) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 1187979) (lf 3424565) (lf 1071971072872398928) (lf 1187979)) (node (lf 12550791339) (lf 1026938369496236043) (lf 12550791339) (lf 12550791339)) (node (lf 15638077639) (lf 9371972922318135263308) (lf 15638077639) (lf 15638077639)) (node (lf 128108474179749) (lf 7010438364923710062604) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10182981044251920580612) (lf 3391845) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3959857203) (lf 918833285130780696) (lf 3959857203) (lf 3959857203)) (node (lf 13893198023) (lf 1117019159479058534) (lf 13893198023) (lf 13893198023)) (node (lf 630829) (lf 8191075026037589147668) (lf 630829) (lf 630829))) (node (node (lf 1302559) (lf 126452897726488) (lf 1302559) (lf 1302559)) (node (lf 102816351084699) (lf 8412634126500250615852) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967038151) (lf 1103478676466827296) (lf 14967038151) (lf 14967038151)) (node (lf 17114783959) (lf 8560226081394077073430) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 319495) (lf 3293455) (lf 828759099599880230) (lf 319495)) (node (lf 1324083581831888902) (lf 981890280943468608) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 15235375299) (lf 981886980865081402) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161194654) (lf 8559964864919107715080) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1140957193) (lf 3440961) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 1117012563415990362) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 9150621005030519259220) (lf 1663051) (lf 1663051)) (node (lf 108203214755541699262988326) (lf 7453205258689818394636) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 10256777031044682629126) (lf 3391859) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 169328347742228) (lf 1035944469373550616) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101206735) (lf 1103490769484300296) (lf 15101206735) (lf 15101206735)) (node (lf 17114718383) (lf 8191246162823429537812) (lf 17114718383) (lf 17114718383))) (node (node (lf 12819095707) (lf 963864884028997643) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 8265123224305089069100) (lf 1564735) (lf 1564735)) (node (lf 1843415) (lf 1103509463061299236) (lf 1843415) (lf 1843415)) (node (lf 9445854497302812360888) (lf 6494019610548032061466) (lf 9445854497302812360888) (lf 9445854497302812360888))))) (node (node (node (node (lf 548875) (lf 140203773386943) (lf 8191264180520473935898) (lf 548875)) (node (lf 15100813457) (lf 954862082686615563) (lf 15100813457) (lf 15100813457)) (node (lf 17114325167) (lf 8043645206227906461748) (lf 17114325167) (lf 17114325167)) (node (lf 999920078253867210) (lf 1103503966308384816) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 1269899) (lf 3293467) (lf 1044936280029069354) (lf 1269899)) (node (lf 15637880999) (lf 1035940071326973963) (lf 15637880999) (lf 15637880999)) (node (lf 14295801989) (lf 8412697187890150195264) (lf 14295801989) (lf 14295801989)) (node (lf 17248821457) (lf 891813890416492552) (lf 17248821457) (lf 17248821457))) (node (node (lf 7674638256168252833928) (lf 3211601) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819243183) (lf 125353654616164) (lf 12819243183) (lf 12819243183)) (node (lf 5436448837) (lf 8412724223781565628506) (lf 5436448837) (lf 5436448837)) (node (lf 66528037642343) (lf 999900281742016524) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10671579283) (lf 3506559) (lf 10671579283) (lf 10671579283)) (node (lf 16577454231) (lf 1117018059967332376) (lf 16577454231) (lf 16577454231)) (node (lf 14430134419) (lf 134702523645972) (lf 14430134419) (lf 14430134419)) (node (lf 1666396739890462770) (lf 828752501456273430) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 1335443) (lf 3219847) (lf 8560036935707285307424) (lf 1335443)) (node (lf 12013854883) (lf 1116991672695062580) (lf 12013854883) (lf 12013854883)) (node (lf 141300197744801) (lf 8265123228703135580212) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690034767) (lf 1103496271203270726) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 7527046280383705464964) (lf 3162411) (lf 1044939579503476798) (lf 7527046280383705464964)) (node (lf 1044936280432230536) (lf 116555749425159) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14430036163) (lf 8265105227498765598796) (lf 14430036163) (lf 14430036163)) (node (lf 15504007331) (lf 6493920523659648335884) (lf 15504007331) (lf 15504007331))) (node (node (lf 14161207443) (lf 3490139) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491191824) (lf 136347495825419) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6376005711) (lf 9371972933313251541088) (lf 6376005711) (lf 6376005711)) (node (lf 16040681643) (lf 828744804740546580) (lf 16040681643) (lf 16040681643))) (node (node (lf 14832328845) (lf 105562176487448) (lf 14832328845) (lf 14832328845)) (node (lf 16711688377) (lf 7896044227642150830124) (lf 16711688377) (lf 16711688377)) (node (lf 52232641470535) (lf 1103490770423824406) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023543) (lf 882806692101259286) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 7674737335355692335136) (lf 10000343173)) (node (lf 125906229436579) (lf 102263641997370) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033730115) (lf 8412580091001303466042) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 8191020976244990836744) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1695889) (lf 3391803) (lf 8781541999571487998020) (lf 1695889)) (node (lf 26941055131685) (lf 117655261069323) (lf 26941055131685) (lf 26941055131685)) (node (lf 15637995657) (lf 1144026463994773580) (lf 15637995657) (lf 15637995657)) (node (lf 1099005867796758692) (lf 8559964867118130970636) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 117110136283283) (lf 3211625) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 1026922976333217816) (lf 12550840499) (lf 12550840499)) (node (lf 16040714439) (lf 1103458883646619656) (lf 16040714439) (lf 16040714439)) (node (lf 69826572574767) (lf 828753600833699860) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6375612447) (lf 9329049624) (lf 6375612447) (lf 6375612447)) (node (lf 846779546229620890) (lf 7896161321232462676012) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16577650839) (lf 1103490771094913056) (lf 16577650839) (lf 16577650839)) (node (lf 2023639) (lf 8781695096670051434518) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1368199) (lf 3227925) (lf 891813892429758502) (lf 1368199)) (node (lf 10847144907794593103878) (lf 1026926277217255488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042086981) (lf 1026922977138868282) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 7453178234893030866952) (lf 1843297) (lf 1843297))) (node (node (lf 2214731785) (lf 3178821) (lf 2214731785) (lf 2214731785)) (node (lf 846773498580123788) (lf 1026943869403299936) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12175256455500754599946) (lf 8486484176279750525014) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407277777095) (lf 7453223273088327909388) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 963857191810515078) (lf 3539315) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857885867424759972) (lf 1026938369496236056) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206673) (lf 1103509461182251016) (lf 15101206673) (lf 15101206673)) (node (lf 7584211049) (lf 8781650059574266019860) (lf 7584211049) (lf 7584211049))) (node (node (lf 14966841503) (lf 1008900883859898412) (lf 14966841503) (lf 14966841503)) (node (lf 69823350956079) (lf 9150566939844758159404) (lf 69823350956079) (lf 69823350956079)) (node (lf 16711950549) (lf 1103486373450989606) (lf 16711950549) (lf 16711950549)) (node (lf 2007261) (lf 7453250302382673575962) (lf 2007261) (lf 2007261))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1153061708313116862) (lf 6125057710773940551712) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 981883680853491723) (lf 1335331) (lf 1335331)) (node (lf 35738356162593) (lf 7822338320538517733428) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101305051) (lf 134703329247300) (lf 15101305051) (lf 15101305051))) (node (node (lf 9887652990688889487364) (lf 3244321) (lf 936849889374634032) (lf 9887652990688889487364)) (node (lf 15637815461) (lf 1117004866834595916) (lf 15637815461) (lf 15637815461)) (node (lf 125907840311429) (lf 1008911877164236864) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005126304) (lf 1071957875511640072) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 3422724115) (lf 3342673) (lf 3422724115) (lf 3422724115)) (node (lf 16040452267) (lf 1144039658738401380) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082829) (lf 8486529214475047567450) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621361844068098150) (lf 8191210129628363997196) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 14698111123) (lf 102263641554955) (lf 14698111123) (lf 14698111123)) (node (lf 1107986675349635222) (lf 136347495825432) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1744981) (lf 1103496267847827476) (lf 1744981) (lf 1744981)) (node (lf 2007219) (lf 6494001593950499291158) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1089541) (lf 3285391) (lf 855785095008075808) (lf 1089541)) (node (lf 8338730055520019054755) (lf 864793392096739386) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115288670369) (lf 8412724202890844700724) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332690001951) (lf 1103509465611436106) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 647185) (lf 3178801) (lf 936857586492899398) (lf 647185)) (node (lf 10994466657705893576714) (lf 1117009263874179083) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15503909063) (lf 8412697194487219961932) (lf 15503909063) (lf 15503909063)) (node (lf 57731139264549) (lf 7305577262904345001996) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1220629) (lf 3277151) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 1144050653250650123) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731147) (lf 1144037459111051360) (lf 7449731147) (lf 7449731147)) (node (lf 15973564586) (lf 8781325800401094754324) (lf 15973564586) (lf 15973564586))) (node (node (lf 12684796045) (lf 116557292929048) (lf 12684796045) (lf 12684796045)) (node (lf 1414164371814629418) (lf 9150422824656682041388) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 65427317907479) (lf 1103512760656707606) (lf 65427317907479) (lf 65427317907479)) (node (lf 8523800679) (lf 1044936278686892054) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 828755800930730020) (lf 13221601413)) (node (lf 12148056197) (lf 1144016568994218042) (lf 12148056197) (lf 12148056197)) (node (lf 13356277955) (lf 918836586081779770) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099727) (lf 6124994647185017716744) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1302663) (lf 3211583) (lf 8781650087062056714310) (lf 1302663)) (node (lf 3020251173) (lf 1008926172358901850) (lf 3020251173) (lf 3020251173)) (node (lf 1908933) (lf 981901274516242516) (lf 1908933) (lf 1908933)) (node (lf 61029942616135) (lf 828747003226963980) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 954862087049461892) (lf 3162479) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466531) (lf 105560632983576) (lf 1466531) (lf 1466531)) (node (lf 62128917192783) (lf 1103469878763061256) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503521126143398363182) (lf 7453250299084138692628) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 4228112407) (lf 139647037456408) (lf 4228112407) (lf 4228112407)) (node (lf 12685107373) (lf 954857686519414828) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068487) (lf 1103512761327796256) (lf 135804653068487) (lf 135804653068487)) (node (lf 25233924214) (lf 7674566195271317061658) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 9739988966106397196292) (lf 3227927) (lf 1044936279760633894) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 105562176880704) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910645915652) (lf 9150620990736868098106) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1585320401457250336) (lf 7305631303900850290696) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 5436088337) (lf 3162439) (lf 5436088337) (lf 5436088337)) (node (lf 3288719403) (lf 1035951066443415563) (lf 3288719403) (lf 3288719403)) (node (lf 13758980291) (lf 8486511197877514797142) (lf 13758980291) (lf 13758980291)) (node (lf 135805726941383) (lf 8191102043237306908684) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 18143619751945) (lf 3424633) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819308723) (lf 1144031961552699416) (lf 12819308723) (lf 12819308723)) (node (lf 6107603027) (lf 1103469879031496716) (lf 6107603027) (lf 6107603027)) (node (lf 62129856913457) (lf 6051252714582900473878) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 53328528793625) (lf 94565516541963) (lf 53328528793625) (lf 53328528793625)) (node (lf 11732696719070832476190) (lf 1008900882047959084) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1794139) (lf 1103496269055787046) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 8781415875692177211418) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 90117) (lf 1720444884026638398) (lf 936849887898239002) (lf 90117)) (node (lf 10625612834976808763408) (lf 837768495797583924) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12953575583) (lf 9371972904725949218860) (lf 12953575583) (lf 12953575583)) (node (lf 1558295504352788506) (lf 1103509463463952426) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 1187977) (lf 3424537) (lf 8781541983078813581350) (lf 1187977)) (node (lf 12416508069) (lf 954875276826345483) (lf 12416508069) (lf 12416508069)) (node (lf 117111747289283) (lf 918839884616663104) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321425) (lf 828753600028393480) (lf 15101321425) (lf 15101321425))) (node (node (lf 14026940557) (lf 3342663) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 1144037459715145824) (lf 4228243499) (lf 4228243499)) (node (lf 14698504387) (lf 9150611998930776129622) (lf 14698504387) (lf 14698504387)) (node (lf 8781695141208057757862) (lf 8191120057635816423436) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (node (lf 16577454265) (lf 1117012562409111576) (lf 16577454265) (lf 16577454265)) (node (lf 6107586627) (lf 1103496267310956556) (lf 6107586627) (lf 6107586627)) (node (lf 62129454063665) (lf 7305631311597431685142) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1597573) (lf 17249018081) (lf 8560027928508030550048) (lf 1597573)) (node (lf 3422871587) (lf 1026919680415924276) (lf 3422871587) (lf 3422871587)) (node (lf 175926222913568) (lf 8412670159695316156468) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101305037) (lf 134705745166440) (lf 15101305037) (lf 15101305037))) (node (node (lf 11611021453) (lf 3227941) (lf 8560289146082511536176) (lf 11611021453)) (node (lf 15637881009) (lf 963886874261880843) (lf 15637881009) (lf 15637881009)) (node (lf 56630687948871) (lf 1035933474928508992) (lf 56630687948871) (lf 56630687948871)) (node (lf 6913024035) (lf 8781695088973470040072) (lf 6913024035) (lf 6913024035))) (node (node (lf 3422773267) (lf 3539285) (lf 3422773267) (lf 3422773267)) (node (lf 35737416622125) (lf 1117019160485757030) (lf 35737416622125) (lf 35737416622125)) (node (lf 936861435992506508) (lf 9371981937213971415130) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712016103) (lf 7674755338759085572108) (lf 16712016103) (lf 16712016103))) (node (node (lf 10805797013) (lf 136348502523915) (lf 10805797013) (lf 10805797013)) (node (lf 16711622837) (lf 8043591158634331406380) (lf 16711622837) (lf 16711622837)) (node (lf 186922681532436) (lf 1103469879702585366) (lf 186922681532436) (lf 186922681532436)) (node (lf 1859763) (lf 7674593214670058078230) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1409392645) (lf 3449251) (lf 999900283084193824) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 963872583899070522) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9445602264933595545776) (lf 1026919678603984948) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69825364418591) (lf 5460866824533992112136) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 647199) (lf 3326257) (lf 999910180299456586) (lf 647199)) (node (lf 11611234467) (lf 1008923973335646294) (lf 11611234467) (lf 11611234467)) (node (lf 15637995717) (lf 8486529206778466173004) (lf 15637995717) (lf 15637995717)) (node (lf 57731139018789) (lf 8781316788803793485836) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 46732801155093) (lf 3490145) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460881) (lf 94565516541976) (lf 12953460881) (lf 12953460881)) (node (lf 14027448519) (lf 1117018059967430756) (lf 14027448519) (lf 14027448519)) (node (lf 925741) (lf 7231844334202947633172) (lf 925741) (lf 925741))) (node (node (lf 990895282853200012) (lf 123151744958475) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 105015911276715) (lf 7822338316140471222316) (lf 105015911276715) (lf 105015911276715)) (node (lf 12618104422856248573974) (lf 1103472079396962336) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130775) (lf 8191246163922941165590) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1105927) (lf 3211535) (lf 999900283352629284) (lf 1105927)) (node (lf 125906229436549) (lf 954868683179196480) (lf 125906229436549) (lf 125906229436549)) (node (lf 14161600707) (lf 8412679170193105797178) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579551) (lf 7305586267904576503816) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 97318390292621) (lf 1035947767908483083) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638077577) (lf 9150611997831264501844) (lf 15638077577) (lf 15638077577)) (node (lf 61029808136231) (lf 8781343810401557757964) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 84023517438318590189256710) (lf 3342703) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 29140480991253) (lf 112157702848536) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716473473078755344) (lf 134702523547656) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16040911055) (lf 1044936278552674324) (lf 16040911055) (lf 16040911055))) (node (node (lf 12819112095) (lf 918828887084204043) (lf 12819112095) (lf 12819112095)) (node (lf 12685058221) (lf 8486466138791496826924) (lf 12685058221) (lf 12685058221)) (node (lf 15101255893) (lf 1103486373316771876) (lf 15101255893) (lf 15101255893)) (node (lf 141303956185273) (lf 7305658335394219212826) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 548871) (lf 140204310388959) (lf 7674701303260138422298) (lf 548871)) (node (lf 12953329823) (lf 918833285130780683) (lf 12953329823) (lf 12953329823)) (node (lf 17114325179) (lf 1144008871808729132) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066907) (lf 1103490772168654896) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 352267) (lf 3195163) (lf 909828291207708714) (lf 352267)) (node (lf 11879637129) (lf 1008918475777507404) (lf 11879637129) (lf 11879637129)) (node (lf 15369609413) (lf 8412679173491640680512) (lf 15369609413) (lf 15369609413)) (node (lf 123710025113761) (lf 8560036922513145774088) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 11879587985) (lf 3260747) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 1035953267949748324) (lf 7449600047) (lf 7449600047)) (node (lf 5436448843) (lf 1117010363386036310) (lf 5436448843) (lf 5436448843)) (node (lf 1908841) (lf 882806691430170636) (lf 1908841) (lf 1908841))) (node (node (lf 10404368998033136959498) (lf 3383707) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819259543) (lf 1144037459110920216) (lf 12819259543) (lf 12819259543)) (node (lf 14295916691) (lf 1103472078591655956) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 8560009908611962896406) (lf 811091) (lf 811091)))) (node (node (node (lf 1597575) (lf 3162371) (lf 7305658338692754096160) (lf 1597575)) (node (lf 12013838499) (lf 98965107114036) (lf 12013838499) (lf 12013838499)) (node (lf 106115691389089) (lf 8412679166894570913844) (lf 106115691389089) (lf 106115691389089)) (node (lf 1810637) (lf 1103490773510832196) (lf 1810637) (lf 1810637))) (node (node (lf 13758472325) (lf 3260711) (lf 909831590682116158) (lf 13758472325)) (node (lf 1044936280432230564) (lf 1026937272601968724) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 12027736550504854511622) (lf 8265096220299510841420) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15369789603) (lf 6051198665889813790732) (lf 15369789603) (lf 15369789603))) (node (node (lf 14161191059) (lf 3359067) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 1144040757645852683) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1695823) (lf 8486529217773582450784) (lf 1695823) (lf 1695823)) (node (lf 2040041) (lf 5903633724897170210836) (lf 2040041) (lf 2040041))) (node (node (lf 10403094669) (lf 98965106622488) (lf 10403094669) (lf 10403094669)) (node (lf 12953526453) (lf 9150395803058917769260) (lf 12953526453) (lf 12953526453)) (node (lf 14295802005) (lf 1103478675795738646) (lf 14295802005) (lf 14295802005)) (node (lf 2007269) (lf 7305703369191469744150) (lf 2007269) (lf 2007269)))) (node (node (node (lf 4630683653) (lf 3211529) (lf 7305793446681575456800) (lf 4630683653)) (node (lf 15369281699) (lf 1008908580172857402) (lf 15369281699) (lf 15369281699)) (node (lf 9445602263833815416992) (lf 9150620987438333214772) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123710025195735) (lf 828743704423596040) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1187975) (lf 3506485) (lf 1044957171689521246) (lf 1187975)) (node (lf 12550758563) (lf 1035945571099918422) (lf 12550758563) (lf 12550758563)) (node (lf 14027382921) (lf 1035940071998275660) (lf 14027382921) (lf 14027382921)) (node (lf 1099005867797004484) (lf 7305586270103599759372) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 10182981059645083369476) (lf 3359079) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3557187619) (lf 1026919677798285336) (lf 3557187619) (lf 3557187619)) (node (lf 14966972619) (lf 1144040757645934694) (lf 14966972619) (lf 14966972619)) (node (lf 1957999) (lf 8560009907512451268628) (lf 1957999) (lf 1957999))) (node (node (lf 2214846491) (lf 126450682494987) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844221098) (lf 8486421102795223040044) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967038103) (lf 134702523744288) (lf 14967038103) (lf 14967038103)) (node (lf 2089207) (lf 8781587010278994346006) (lf 2089207) (lf 2089207)))) (node (node (node (lf 581639) (lf 3326223) (lf 7305703377987562766374) (lf 581639)) (node (lf 10847144907794593103878) (lf 981890277923356683) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8338874188302428700867) (lf 8412724206189379584058) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371954918371161129118) (lf 8781325793804024987656) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 2214731789) (lf 3506497) (lf 2214731789) (lf 2214731789)) (node (lf 103915460010125) (lf 1117012562409111563) (lf 103915460010125) (lf 103915460010125)) (node (lf 99739700883462732043010058) (lf 1117009263874408532) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777123) (lf 7674566187574735667212) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10671546515) (lf 3424627) (lf 10671546515) (lf 10671546515)) (node (lf 101716973740181) (lf 116555749425176) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101206733) (lf 1103492968507588616) (lf 15101206733) (lf 15101206733)) (node (lf 140203773452495) (lf 8560181044298291658772) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14966579355) (lf 981879282806915083) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244527) (lf 8412697176895033917484) (lf 35738356244527) (lf 35738356244527)) (node (lf 16711950551) (lf 1103475378334548006) (lf 16711950551) (lf 16711950551)) (node (lf 2105589) (lf 828755800259641370) (lf 2105589) (lf 2105589))))) (node (node (node (node (lf 286739) (lf 1153061708850118878) (lf 8560199061995336056858) (lf 286739)) (node (lf 15101075617) (lf 963869285364187188) (lf 15101075617) (lf 15101075617)) (node (lf 17114325151) (lf 8412580087702768582708) (lf 17114325151) (lf 17114325151)) (node (lf 999920078253867162) (lf 1103509463866605616) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 1400971) (lf 3326235) (lf 882806693846089776) (lf 1400971)) (node (lf 15637733513) (lf 112157702848519) (lf 15637733513) (lf 15637733513)) (node (lf 15369543813) (lf 981890279399964736) (lf 15369543813) (lf 15369543813)) (node (lf 15101206689) (lf 936849886690279432) (lf 15101206689) (lf 15101206689))) (node (node (lf 1204243) (lf 3244369) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 1117018060974129252) (lf 16040468655) (lf 16040468655)) (node (lf 44535388872717) (lf 8486511200076538052698) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642341) (lf 1044936278015803404) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12550660251) (lf 3539327) (lf 12550660251) (lf 12550660251)) (node (lf 855785096216887446) (lf 1144039658134208536) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14698569923) (lf 1103486372243030036) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 7305649325995941199894) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1597587) (lf 3227907) (lf 828755800662294560) (lf 1597587)) (node (lf 15235080355) (lf 1116991671687872523) (lf 15235080355) (lf 15235080355)) (node (lf 106115557171377) (lf 8412697181293080428596) (lf 106115557171377) (lf 106115557171377)) (node (lf 69825498701915) (lf 1103503967784779846) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 139275) (lf 3195179) (lf 936856486981271620) (lf 139275)) (node (lf 1044936280432214152) (lf 116557293158484) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15503777987) (lf 8412679180088710447180) (lf 15503777987) (lf 15503777987)) (node (lf 1859779) (lf 828743704692031500) (lf 1859779) (lf 1859779))) (node (node (lf 12013756563) (lf 3539291) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 136348770959472) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449747535) (lf 1035951067114553440) (lf 7449747535) (lf 7449747535)) (node (lf 15235375275) (lf 7305586274501646270484) (lf 15235375275) (lf 15235375275))) (node (node (lf 10805747853) (lf 105557411430411) (lf 10805747853) (lf 10805747853)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 1103492969447112726) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523817079) (lf 891813891356016662) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221568645) (lf 3326217) (lf 8191246169420499304480) (lf 13221568645)) (node (lf 12148121765) (lf 102262098051083) (lf 12148121765) (lf 12148121765)) (node (lf 5033746499) (lf 7822338323837052616762) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862871) (lf 8559955857719852957704) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 1302667) (lf 3440955) (lf 8191291226307494019142) (lf 1302667)) (node (lf 26941055131661) (lf 1117010364392734806) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712325) (lf 9372062994310682837068) (lf 1712325) (lf 1712325)) (node (lf 1892455) (lf 8781325796003048243212) (lf 1892455) (lf 1892455))) (node (node (lf 12147925125) (lf 3228009) (lf 12147925125) (lf 12147925125)) (node (lf 12148170915) (lf 102262098051096) (lf 12148170915) (lf 12148170915)) (node (lf 16040845519) (lf 1103463281693196296) (lf 16040845519) (lf 16040845519)) (node (lf 69826438291535) (lf 7305658332095684329492) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2080595991) (lf 136348502523928) (lf 2080595991) (lf 2080595991)) (node (lf 855786745484361882) (lf 8043735273822407524396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122609976631495) (lf 1103492970118201376) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 6272613645666841002010) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1630343) (lf 3277077) (lf 909828290939273254) (lf 1630343)) (node (lf 1368227) (lf 1026926274868150283) (lf 1368227) (lf 1368227)) (node (lf 46734412128261) (lf 9150611983537613340730) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332689952801) (lf 6125039683181291503624) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 3288473609) (lf 3195205) (lf 3288473609) (lf 3288473609)) (node (lf 846771849111306380) (lf 1026943867054456843) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410416455883) (lf 981902374027870294) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805324288199) (lf 828753600296828940) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 18143619768341) (lf 3252619) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857885867424759956) (lf 1035945568885194776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008921229322190992) (lf 1103512759717183496) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584211025) (lf 6272586621870053474326) (lf 7584211025) (lf 7584211025))) (node (node (lf 8191210140627843104918) (lf 1026915279751708683) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823350956063) (lf 9371927868729675431980) (lf 69823350956063) (lf 69823350956063)) (node (lf 2040021) (lf 1103489671985922086) (lf 2040021) (lf 2040021)) (node (lf 2007229) (lf 7674611231267590848538) (lf 2007229) (lf 2007229))))) (node (node (node (node (lf 1106053) (lf 1148553160883421374) (lf 828752502127362080) (lf 1106053)) (node (lf 2617548835) (lf 981883684142137396) (lf 2617548835) (lf 2617548835)) (node (lf 175926223028272) (lf 8043699249423435006004) (lf 175926223028272) (lf 175926223028272)) (node (lf 14832853205) (lf 134703463465030) (lf 14832853205) (lf 14832853205))) (node (node (lf 9887797105876965343236) (lf 3277089) (lf 999900284157935664) (lf 9887797105876965343236)) (node (lf 12416491657) (lf 1117004865827602443) (lf 12416491657) (lf 12416491657)) (node (lf 125908377182341) (lf 8486529200181396406336) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 7674737322161552801800) (lf 1859683) (lf 1859683))) (node (node (lf 5570207763) (lf 3375445) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 1144039658134208523) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 1026940569324912730) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835916005) (lf 7453367388276404027404) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14698373275) (lf 105562176487435) (lf 14698373275) (lf 14698373275)) (node (lf 1107989974287171734) (lf 139646433361944) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 186922681647172) (lf 1103503964429336596) (lf 186922681647172) (lf 186922681647172)) (node (lf 2023651) (lf 828753600967917590) (lf 2023651) (lf 2023651)))) (node (node (node (lf 872488965) (lf 3293443) (lf 882806692772347936) (lf 872488965)) (node (lf 1351717) (lf 864793387331960843) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 1008905280094470196) (lf 141300197695665) (lf 141300197695665)) (node (lf 69825498701855) (lf 1103509466014089296) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 253963) (lf 3211569) (lf 999907981276201030) (lf 253963)) (node (lf 10994520702000933650442) (lf 1144030862645379156) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 127008023044291) (lf 981896876469731404) (lf 127008023044291) (lf 127008023044291)) (node (lf 6778806309) (lf 7453151215494289850380) (lf 6778806309) (lf 6778806309))) (node (node (lf 29138736029715) (lf 3318163) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953460911) (lf 837764092583575576) (lf 12953460911) (lf 12953460911)) (node (lf 6375989319) (lf 9372063005305799114848) (lf 6375989319) (lf 6375989319)) (node (lf 15168258218) (lf 7453178241490100633620) (lf 15168258218) (lf 15168258218))) (node (node (lf 14832279693) (lf 117656804573208) (lf 14832279693) (lf 14832279693)) (node (lf 1414164371814629402) (lf 7527136367765052981292) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 65426780905495) (lf 1103469879971020826) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800663) (lf 1071957876451164182) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 11074183301) (lf 3260685) (lf 7453250307880231714852) (lf 11074183301)) (node (lf 15369412773) (lf 1144016568389681163) (lf 15369412773) (lf 15369412773)) (node (lf 13624713411) (lf 8412670162993851039802) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 6272568599774962565128) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1433735) (lf 3244351) (lf 8781695123058330501190) (lf 1433735)) (node (lf 26941055082509) (lf 1008926169741606923) (lf 26941055082509) (lf 26941055082509)) (node (lf 1613961) (lf 8412724220483030745172) (lf 1613961) (lf 1613961)) (node (lf 61029942616103) (lf 7010456379322219577356) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1237015) (lf 3244399) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 1144019866924613656) (lf 1466515) (lf 1466515)) (node (lf 62128917192781) (lf 1103472077786349576) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584177088541343790) (lf 8191147083631627206676) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 6375596055) (lf 810742494416699403) (lf 6375596055) (lf 6375596055)) (node (lf 1548475) (lf 9150539918246993887276) (lf 1548475) (lf 1548475)) (node (lf 122609976533143) (lf 1103473179177041956) (lf 122609976533143) (lf 122609976533143)) (node (lf 25233924200) (lf 828752501724708890) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 1188959098322862084) (lf 3277079) (lf 1071957877524906022) (lf 1188959098322862084)) (node (lf 1892519) (lf 105560632983563) (lf 1892519) (lf 1892519)) (node (lf 11953940565911115702276) (lf 9371981919621785370682) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1585320401457250336) (lf 7674566185375712411656) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 5436219409) (lf 3211591) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 123154362925152) (lf 3288719399) (lf 3288719399)) (node (lf 14698520779) (lf 1008923971792142422) (lf 14698520779) (lf 14698520779)) (node (lf 131407143297191) (lf 828755799320117260) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1261025489527685140) (lf 3449251) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12416606375) (lf 1008926169741606936) (lf 12416606375) (lf 12416606375)) (node (lf 5704933443) (lf 1103473177566429196) (lf 5704933443) (lf 5704933443)) (node (lf 62129856716849) (lf 6125039690877872898070) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 35736342700049) (lf 94567329038380) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953575611) (lf 9371954890327439704108) (lf 12953575611) (lf 12953575611)) (node (lf 52232909840411) (lf 1103509463195516966) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826438225983) (lf 7453277323980437848090) (lf 69826438225983) (lf 69826438225983)))))) (node (node (node (node (node (lf 155653) (lf 141304358953183) (lf 999900282681540634) (lf 155653)) (node (lf 10625756950164884619280) (lf 837768490630152203) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 17114341567) (lf 1035922479812231212) (lf 17114341567) (lf 17114341567)) (node (lf 12765570287405265141786) (lf 134702523875376) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 1138699) (lf 3490073) (lf 8191264187117543702566) (lf 1138699)) (node (lf 11208532105) (lf 963882479503720524) (lf 11208532105) (lf 11208532105)) (node (lf 125907840311491) (lf 8412670166292385923136) (lf 125907840311491) (lf 125907840311491)) (node (lf 17248821471) (lf 7305658325498614562824) (lf 17248821471) (lf 17248821471))) (node (node (lf 10805715081) (lf 3162443) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 1144037459110920203) (lf 7449468971) (lf 7449468971)) (node (lf 8043708269824413548682) (lf 9371972927815693402198) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076843046387410583718) (lf 8560054939110678544396) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 50031738740763) (lf 3219847) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416508055) (lf 1144034160575987736) (lf 12416508055) (lf 12416508055)) (node (lf 14430150867) (lf 1103509461450686476) (lf 14430150867) (lf 14430150867)) (node (lf 974947) (lf 7453205264187376533526) (lf 974947) (lf 974947)))) (node (node (node (lf 1138823) (lf 17249018049) (lf 6494001599448057430048) (lf 1138823)) (node (lf 6644097059) (lf 1035926879402246196) (lf 6644097059) (lf 6644097059)) (node (lf 106115691421873) (lf 954862084565925940) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843421) (lf 134706147819630) (lf 1843421) (lf 1843421))) (node (node (lf 13758505101) (lf 3162407) (lf 8781695110963702595632) (lf 13758505101)) (node (lf 15637815433) (lf 981901273039798283) (lf 15637815433) (lf 15637815433)) (node (lf 12027664488512300269574) (lf 9150620994035402981440) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15504023779) (lf 5534689831825006821388) (lf 15504023779) (lf 15504023779))) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446959) (lf 1117019159478976523) (lf 62126769446959) (lf 62126769446959)) (node (lf 990906280989769868) (lf 1117012562409291866) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1908967) (lf 8191264172823892541452) (lf 1908967) (lf 1908967))) (node (node (lf 10805797005) (lf 139647037456395) (lf 10805797005) (lf 10805797005)) (node (lf 1581241) (lf 8264952087519248678956) (lf 1581241) (lf 1581241)) (node (lf 14295916693) (lf 1103472078725873686) (lf 14295916693) (lf 14295916693)) (node (lf 1728691) (lf 8191102048734865047574) (lf 1728691) (lf 1728691)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 1044936279357980704) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 963872580610506763) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 9445602264933595545760) (lf 9150611980239078457396) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 105784551419033653416149022) (lf 7453115184498247565320) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 647215) (lf 3375413) (lf 999913478834339920) (lf 647215)) (node (lf 12550774955) (lf 1008923970718318603) (lf 12550774955) (lf 12550774955)) (node (lf 13356277897) (lf 1026932872743518284) (lf 13356277897) (lf 13356277897)) (node (lf 6778560549) (lf 5903633720499123699724) (lf 6778560549) (lf 6778560549))) (node (node (lf 46732801122309) (lf 3514795) (lf 46732801122309) (lf 46732801122309)) (node (lf 864788446912544912) (lf 1116987273641295896) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966989007) (lf 1144039658134306916) (lf 14966989007) (lf 14966989007)) (node (lf 827469) (lf 7305631310497920057364) (lf 827469) (lf 827469))) (node (node (lf 990895282450497676) (lf 125353386082328) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 105015911276699) (lf 7896125292435443646508) (lf 105015911276699) (lf 105015911276699)) (node (lf 14430134471) (lf 1103473178908606496) (lf 14430134471) (lf 14430134471)) (node (lf 2040055) (lf 8560181045397803286550) (lf 2040055) (lf 2040055)))) (node (node (node (lf 73735) (lf 3244303) (lf 1071957877390688292) (lf 73735)) (node (lf 8412526040113556504708) (lf 963875882433953856) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235342531) (lf 963872582355566650) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161194702) (lf 7674521149379438624776) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 7600842271574581133446) (lf 3375425) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915460059301) (lf 119854284357643) (lf 103915460059301) (lf 103915460059301)) (node (lf 1908873) (lf 9371972926716181774420) (lf 1908873) (lf 1908873)) (node (lf 108203214782563847118798918) (lf 6125039685380314759180) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10256777027746147745798) (lf 3482023) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 169328347856932) (lf 1117004865827602456) (lf 169328347856932) (lf 169328347856932)) (node (lf 14027448525) (lf 1103486371437723656) (lf 14027448525) (lf 14027448525)) (node (lf 16040911023) (lf 7305793440084505690132) (lf 16040911023) (lf 16040911023))) (node (node (lf 14966595743) (lf 954857684640038923) (lf 14966595743) (lf 14966595743)) (node (lf 1548469) (lf 963864885774172204) (lf 1548469) (lf 1548469)) (node (lf 1761493) (lf 1103489671851704356) (lf 1761493) (lf 1761493)) (node (lf 17249018041) (lf 7453232287984164061210) (lf 17249018041) (lf 17249018041))))) (node (node (node (node (lf 155659) (lf 140204310388927) (lf 7453376403172240179226) (lf 155659)) (node (lf 15100813471) (lf 918833289358835764) (lf 15100813471) (lf 15100813471)) (node (lf 140200551866543) (lf 8412553066105004310580) (lf 140200551866543) (lf 140200551866543)) (node (lf 122610245001371) (lf 1103492971191943216) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 614411) (lf 3244315) (lf 936849888971980842) (lf 614411)) (node (lf 15637815463) (lf 1008918473160097803) (lf 15637815463) (lf 15637815463)) (node (lf 13758931077) (lf 963875880890449984) (lf 13758931077) (lf 13758931077)) (node (lf 141302345490593) (lf 855785093397463048) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 14027071633) (lf 3342667) (lf 14027071633) (lf 14027071633)) (node (lf 11879702699) (lf 125353386180708) (lf 11879702699) (lf 11879702699)) (node (lf 44535388921869) (lf 1144031961552912470) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243941) (lf 909828289194442764) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10404369013426501148682) (lf 3408255) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819161239) (lf 1035953265466703896) (lf 12819161239) (lf 12819161239)) (node (lf 14698602707) (lf 1103473178103300116) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 8781370837496880168982) (lf 811059) (lf 811059)))) (node (node (node (lf 1204363) (lf 3187075) (lf 7674593220167616217120) (lf 1204363)) (node (lf 15235063971) (lf 98963563118603) (lf 15235063971) (lf 15235063971)) (node (lf 106115691323553) (lf 963869283820683316) (lf 106115691323553) (lf 106115691323553)) (node (lf 1826911) (lf 1103496271069052996) (lf 1826911) (lf 1826911))) (node (node (lf 112711552835717) (lf 3309863) (lf 936853188446388286) (lf 112711552835717)) (node (lf 1044931881714614408) (lf 1035944471588290644) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 98531217821735768159698950) (lf 8412670172889455689804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892579) (lf 6124985642184786214924) (lf 1892579) (lf 1892579))) (node (node (lf 10403111059) (lf 3391835) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678124) (lf 136347495825415) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5436465227) (lf 1026943867859796064) (lf 5436465227) (lf 5436465227)) (node (lf 16040878283) (lf 6124994653782087483412) (lf 16040878283) (lf 16040878283))) (node (node (lf 12684845205) (lf 102263641554968) (lf 12684845205) (lf 12684845205)) (node (lf 136902151184565) (lf 7527109346167288709164) (lf 136902151184565) (lf 136902151184565)) (node (lf 9003002017000365523092) (lf 134702523662358) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007253) (lf 7674638250666331865110) (lf 2007253) (lf 2007253)))) (node (node (node (lf 4630814725) (lf 3227913) (lf 7674728328156437577760) (lf 4630814725)) (node (lf 99517413499043) (lf 1026922976333217803) (lf 99517413499043) (lf 99517413499043)) (node (lf 1597507) (lf 1116991671688364084) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 7010429355525432049672) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1302673) (lf 3522869) (lf 1071978769453793374) (lf 1302673)) (node (lf 6862972516324592599178) (lf 1035945568885194763) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1908935) (lf 9150621000632472748108) (lf 1908935) (lf 1908935)) (node (lf 1099005867797004452) (lf 7453160222693544607756) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 12147925139) (lf 3457383) (lf 12147925139) (lf 12147925139)) (node (lf 3557187603) (lf 98963563118616) (lf 3557187603) (lf 3557187603)) (node (lf 16040714443) (lf 9372063008604333998182) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574823) (lf 7305649324896429572116) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214846487) (lf 9060614168) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844221082) (lf 918828889500385324) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16577650887) (lf 1103486373048336416) (lf 16577650887) (lf 16577650887)) (node (lf 16577781975) (lf 8560289131788860375062) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1122439) (lf 3178773) (lf 855785095410728998) (lf 1122439)) (node (lf 1324114368157466630) (lf 1008911878707740736) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1613893) (lf 1008908578629353530) (lf 1613893) (lf 1613893)) (node (lf 9371954918370892693662) (lf 6272586614173472079880) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 3288473613) (lf 3522881) (lf 3288473613) (lf 3288473613)) (node (lf 846773498580123812) (lf 1144034161180262490) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12175202411205714526218) (lf 1144030862041284692) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108608643271) (lf 6272631652368769122316) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 14429642899) (lf 3473779) (lf 14429642899) (lf 14429642899)) (node (lf 99517816152213) (lf 981902372551442456) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432081) (lf 1103496267042521096) (lf 14027432081) (lf 14027432081)) (node (lf 140203773452463) (lf 8781541973183208931348) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12819095703) (lf 981879286095626284) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244511) (lf 8486484153190006341676) (lf 35738356244511) (lf 35738356244511)) (node (lf 2040023) (lf 1103478676869480486) (lf 2040023) (lf 2040023)) (node (lf 2105565) (lf 7010528444612839030810) (lf 2105565) (lf 2105565))))) (node (node (node (node (lf 548883) (lf 1153061708850118846) (lf 8560226083593100328986) (lf 548883)) (node (lf 123708011454609) (lf 963869282075574283) (lf 123708011454609) (lf 123708011454609)) (node (lf 9371810785588751483038) (lf 864790092018352180) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 999920078253801626) (lf 1103512762401538096) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 1663115) (lf 3178785) (lf 891813893100847152) (lf 1663115)) (node (lf 12416589989) (lf 112157702848523) (lf 12416589989) (lf 12416589989)) (node (lf 125908377247941) (lf 9371927879724791709760) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248821409) (lf 999900281473581064) (lf 17248821409) (lf 17248821409))) (node (node (lf 1543675923) (lf 3260753) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 1117018059967332363) (lf 11745452199) (lf 11745452199)) (node (lf 5436448781) (lf 1008926170815397978) (lf 5436448781) (lf 5436448781)) (node (lf 1621357445551800420) (lf 7305766414088694906892) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 14698143899) (lf 9059893259) (lf 14698143899) (lf 14698143899)) (node (lf 1107989974287270054) (lf 126451354222616) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 14698569875) (lf 1103489670777962516) (lf 14698569875) (lf 14698569875)) (node (lf 2007267) (lf 7674584207470803320854) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1597603) (lf 3252619) (lf 7305676353091263610912) (lf 1597603)) (node (lf 12013887651) (lf 1144013270459334708) (lf 12013887651) (lf 12013887651)) (node (lf 106115557171361) (lf 981883682330198068) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332690001999) (lf 1103509465343000646) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 253969) (lf 3244331) (lf 999906881764573252) (lf 253969)) (node (lf 1400875) (lf 116555749425163) (lf 1400875) (lf 1400875)) (node (lf 14430101703) (lf 963882477960216652) (lf 14430101703) (lf 14430101703)) (node (lf 1859747) (lf 7010429357724455305228) (lf 1859747) (lf 1859747))) (node (node (lf 14161240211) (lf 3162463) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333661712) (lf 139646433361931) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5302214727) (lf 9371981940512506298464) (lf 5302214727) (lf 5302214727)) (node (lf 15973761226) (lf 8191029990041315360788) (lf 15973761226) (lf 15973761226))) (node (node (lf 12684894349) (lf 112159246352408) (lf 12684894349) (lf 12684894349)) (node (lf 34638576115739) (lf 8412553061706957799468) (lf 34638576115739) (lf 34638576115739)) (node (lf 65427317907527) (lf 1103496267982045206) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147495) (lf 936849887629803542) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 7674755349754201849888) (lf 10000375941)) (node (lf 11611185285) (lf 1116994971229945914) (lf 11611185285) (lf 11611185285)) (node (lf 5570617411) (lf 8043699252721969889338) (lf 5570617411) (lf 5570617411)) (node (lf 140202833862863) (lf 8781316786604770230280) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1433739) (lf 3506491) (lf 8781587036667273412678) (lf 1433739)) (node (lf 3288703019) (lf 1144031962157006934) (lf 3288703019) (lf 3288703019)) (node (lf 15638077637) (lf 8412679184486756958292) (lf 15638077637) (lf 15638077637)) (node (lf 57731273482311) (lf 6125012663782550487052) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 14295408773) (lf 3309929) (lf 14295408773) (lf 14295408773)) (node (lf 12148170899) (lf 981890277923356696) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125297862) (lf 1103464381204840456) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438291503) (lf 8191102047635353419796) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 4228112411) (lf 136347495104523) (lf 4228112411) (lf 4228112411)) (node (lf 12953559227) (lf 8265096202707324796972) (lf 12953559227) (lf 12953559227)) (node (lf 122609976631447) (lf 1103496268653133856) (lf 122609976631447) (lf 122609976631447)) (node (lf 206716307161192) (lf 7305631313796454940698) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1122313) (lf 3162391) (lf 936849888703545382) (lf 1122313)) (node (lf 15503515811) (lf 1035933476472012864) (lf 15503515811) (lf 15503515811)) (node (lf 11953868503918561476612) (lf 9371972912422530613306) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 193520556818512) (lf 828750301493461000) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 5435957257) (lf 3227973) (lf 5435957257) (lf 5435957257)) (node (lf 846773498580074636) (lf 1026943869671735392) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 13893214411) (lf 9150566962934502342742) (lf 13893214411) (lf 13893214411)) (node (lf 131407143526599) (lf 7305658327697637818380) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 13745439023113) (lf 3375481) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002857884217955877012) (lf 117655261069336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728595) (lf 1103463281961631756) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 828747003898052630) (lf 7584210993) (lf 7584210993))) (node (node (lf 1318945) (lf 1035922479140667403) (lf 1318945) (lf 1318945)) (node (lf 11732417495893935505438) (lf 8412724198492798189612) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 2040033) (lf 1103490771497566246) (lf 2040033) (lf 2040033)) (node (lf 1810621) (lf 8191120065332397817882) (lf 1810621) (lf 1810621))))) (node (node (node (node (lf 1138821) (lf 17249067257) (lf 7231862355198526914592) (lf 1138821)) (node (lf 2885984291) (lf 1008905281637974068) (lf 2885984291) (lf 2885984291)) (node (lf 175926223028256) (lf 8265060178308352278580) (lf 175926223028256) (lf 175926223028256)) (node (lf 14832853197) (lf 134703731900490) (lf 14832853197) (lf 14832853197))) (node (node (lf 81000834017446539126980612) (lf 3326241) (lf 1044936280431722544) (lf 81000834017446539126980612)) (node (lf 15637880997) (lf 1144026464598868044) (lf 15637880997) (lf 15637880997)) (node (lf 8412670172895966150788) (lf 1026926275673751616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913040483) (lf 8191246156226359771144) (lf 6913040483) (lf 6913040483))) (node (node (lf 1812127763) (lf 3391829) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 126452897808486) (lf 16040452263) (lf 16040452263)) (node (lf 121509793849485) (lf 9150612001129799385178) (lf 121509793849485) (lf 121509793849485)) (node (lf 15638257893) (lf 8191237151226128269324) (lf 15638257893) (lf 15638257893))) (node (node (lf 120409073901723) (lf 116557292929035) (lf 120409073901723) (lf 120409073901723)) (node (lf 1107989973884518550) (lf 7527082324569524437036) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 186922681647124) (lf 1103509461987557396) (lf 186922681647124) (lf 186922681647124)) (node (lf 2023635) (lf 7010510428015306260502) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 891813892027105312) (lf 1409359877)) (node (lf 55528894275619) (lf 918836583665713163) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197695649) (lf 9150593965840568942644) (lf 141300197695649) (lf 141300197695649)) (node (lf 52232909938767) (lf 1103512764549021776) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 385035) (lf 3244337) (lf 1044943977549987910) (lf 385035)) (node (lf 102816082665643) (lf 1144030862041055243) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486466157489704943750) (lf 9150566957436944203852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 55531981545509) (lf 7674512144379207122956) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 46730922074131) (lf 3375457) (lf 46730922074131) (lf 46730922074131)) (node (lf 12953460909) (lf 918828887084204056) (lf 12953460909) (lf 12953460909)) (node (lf 7449731143) (lf 1035953266137808996) (lf 7449731143) (lf 7449731143)) (node (lf 130857051963562) (lf 6125039689778361270292) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 846764701211852940) (lf 119855827861528) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1414164371814563866) (lf 7896071249239915102252) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12618104422856248672326) (lf 1103478676064174106) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986798679) (lf 7674728322658879438870) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 13221666949) (lf 3293453) (lf 828759099465662500) (lf 13221666949)) (node (lf 15369281669) (lf 918839882200645639) (lf 15369281669) (lf 15369281669)) (node (lf 14161584323) (lf 954865383100809274) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 6493929528659879837704) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1695879) (lf 3277119) (lf 8560289163674697580624) (lf 1695879)) (node (lf 3288703013) (lf 1026940568519524363) (lf 3288703013) (lf 3288703013)) (node (lf 15637979273) (lf 1008922872280514644) (lf 15637979273) (lf 15637979273)) (node (lf 57731273252903) (lf 7305604284502109274124) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 47830433718291) (lf 3260783) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550824099) (lf 963882476215304216) (lf 12550824099) (lf 12550824099)) (node (lf 12396644407632502292496) (lf 1103473177297993736) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 110621361578709332299202606) (lf 891813891221798932) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 6375858207) (lf 837764092583575563) (lf 6375858207) (lf 6375858207)) (node (lf 12953559221) (lf 9371900847131911159852) (lf 12953559221) (lf 12953559221)) (node (lf 135804653068439) (lf 1103475378200330276) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249018103) (lf 7453223280784909303834) (lf 17249018103) (lf 17249018103)))) (node (node (node (lf 1188963496369373188) (lf 3293463) (lf 7453376409769309945894) (lf 1188963496369373188)) (node (lf 15503515811) (lf 1116998269764829248) (lf 15503515811) (lf 15503515811)) (node (lf 13758931139) (lf 1116994970223247418) (lf 13758931139) (lf 13758931139)) (node (lf 193520556703776) (lf 8191075019440519381000) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 9731940489) (lf 3227975) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 123152819290123) (lf 4228259887) (lf 4228259887)) (node (lf 120410416439491) (lf 9150593984532266614870) (lf 120410416439491) (lf 120410416439491)) (node (lf 135805189808295) (lf 7010528436916257636364) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1261021641035644936) (lf 3473785) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416606359) (lf 1026940568519524376) (lf 12416606359) (lf 12416606359)) (node (lf 6107619411) (lf 1103478675124649996) (lf 6107619411) (lf 6107619411)) (node (lf 7584161873) (lf 6493974572352735019030) (lf 7584161873) (lf 7584161873))) (node (node (lf 53328528744465) (lf 1116987274648551468) (lf 53328528744465) (lf 53328528744465)) (node (lf 106115691405487) (lf 8486529189186280128556) (lf 106115691405487) (lf 106115691405487)) (node (lf 1558297154224275530) (lf 1103512761730449446) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1720444884563640414) (lf 7674638252865355120666) (lf 1720444884563640414) (lf 1720444884563640414)))))) (node (node (node (node (node (lf 286725) (lf 141304358887647) (lf 1044936278955327514) (lf 286725)) (node (lf 10625756967207516225552) (lf 864790093561856052) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12819325103) (lf 9150620983040286703660) (lf 12819325103) (lf 12819325103)) (node (lf 122610379350219) (lf 1103486374122078256) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 106507) (lf 3522841) (lf 8191291208715307974694) (lf 106507)) (node (lf 15637733541) (lf 963882476215304203) (lf 15637733541) (lf 15637733541)) (node (lf 125908377182403) (lf 954868681635692608) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321377) (lf 7674593206973476683784) (lf 15101321377) (lf 15101321377))) (node (node (lf 11879456905) (lf 3195211) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 1035953267681312868) (lf 4228243495) (lf 4228243495)) (node (lf 1679437) (lf 1035945569556414550) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 8781415867995595816972) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 50031738707987) (lf 3416479) (lf 50031738707987) (lf 50031738707987)) (node (lf 16577405095) (lf 1026943867054456856) (lf 16577405095) (lf 16577405095)) (node (lf 14698586323) (lf 1103464382010146836) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 7674566193072293806102) (lf 974931) (lf 974931)))) (node (node (node (lf 1204359) (lf 17248821441) (lf 828753601639006240) (lf 1204359)) (node (lf 11208532131) (lf 1035926877187244043) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 8043744285419708792884) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832804045) (lf 1103496270666399806) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 3211559) (lf 882809992917844030) (lf 112711552868493)) (node (lf 15637880969) (lf 1008922873824018516) (lf 15637880969) (lf 15637880969)) (node (lf 12027736546106338197510) (lf 1116998268758130752) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876195) (lf 5682263784414951669772) (lf 1876195) (lf 1876195))) (node (node (lf 10403094675) (lf 3424599) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 1117019160754192486) (lf 62126769446957) (lf 62126769446957)) (node (lf 990904631520952460) (lf 1144034160576168026) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712016101) (lf 8560199054298754662412) (lf 16712016101) (lf 16712016101))) (node (node (lf 12684894363) (lf 94567060045848) (lf 12684894363) (lf 12684894363)) (node (lf 16711688377) (lf 8412526040109193527340) (lf 16711688377) (lf 16711688377)) (node (lf 117112149942421) (lf 1103473178237517846) (lf 117112149942421) (lf 117112149942421)) (node (lf 1108019663920054450) (lf 8560036930209727168534) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 4630618117) (lf 3383707) (lf 1071957877122252832) (lf 4630618117)) (node (lf 11611185315) (lf 981886979388424203) (lf 11611185315) (lf 11611185315)) (node (lf 9445602264933595480224) (lf 9371972909123995729972) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 105785658228184424664121374) (lf 6124985639985762959368) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 81605370723245044590002182) (lf 3391797) (lf 1044949475108126800) (lf 81605370723245044590002182)) (node (lf 11745452195) (lf 1026938371845161046) (lf 11745452195) (lf 11745452195)) (node (lf 1712327) (lf 9150611993433217990732) (lf 1712327) (lf 1712327)) (node (lf 13134550210374361710628) (lf 6272568601973985820684) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 10182836929063844724740) (lf 3539297) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1466419) (lf 1144008871808172056) (lf 1466419) (lf 1466419)) (node (lf 16040730831) (lf 9372063007504822370404) (lf 16040730831) (lf 16040730831)) (node (lf 827437) (lf 7674566191972782178324) (lf 827437) (lf 827437))) (node (node (lf 990895282853150860) (lf 125351036649483) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 105015911211163) (lf 8265060173910305767468) (lf 105015911211163) (lf 105015911211163)) (node (lf 14430134423) (lf 1103475377931894816) (lf 14430134423) (lf 14430134423)) (node (lf 17114783975) (lf 8191291199919214952470) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 188423) (lf 3260687) (lf 828755801064947750) (lf 188423)) (node (lf 1368103) (lf 963875879145439243) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 8412697184591615311930) (lf 14161633475) (lf 14161633475)) (node (lf 8265145767599913156766) (lf 8191029983444245594120) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1187857) (lf 3408193) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 119856096477274) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044949476048404616) (lf 1035944470044786772) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 108203214782563847118798886) (lf 7305631306099873546252) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10256777031044749778950) (lf 3359091) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 169328347856916) (lf 1026937269984591896) (lf 169328347856916) (lf 169328347856916)) (node (lf 123709085573325) (lf 1103489669972656136) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718415) (lf 7674737328758622568468) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671579287) (lf 963864887317676076) (lf 10671579287) (lf 10671579287)) (node (lf 1548461) (lf 9150548925446248644652) (lf 1548461) (lf 1548461)) (node (lf 16711868629) (lf 1103496268921569316) (lf 16711868629) (lf 16711868629)) (node (lf 16712016057) (lf 8191102050933888303130) (lf 16712016057) (lf 16712016057))))) (node (node (node (node (lf 286731) (lf 140204310257855) (lf 7674755346455666966554) (lf 286731)) (node (lf 12953329809) (lf 954862086109429812) (lf 12953329809) (lf 12953329809)) (node (lf 140200551866527) (lf 837768494254080052) (lf 140200551866527) (lf 140200551866527)) (node (lf 120410684874907) (lf 1103496269726875696) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1155211) (lf 3277083) (lf 999900283755282474) (lf 1155211)) (node (lf 12416508041) (lf 1026932871938015243) (lf 12416508041) (lf 12416508041)) (node (lf 15369674949) (lf 8265123235300205346880) (lf 15369674949) (lf 15369674949)) (node (lf 15101305041) (lf 882806691161735176) (lf 15101305041) (lf 15101305041))) (node (node (lf 14027202705) (lf 3178833) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 125351842578443) (lf 11879702695) (lf 11879702695)) (node (lf 42336231399437) (lf 9372062999808240975958) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500755045) (lf 936849886958714892) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 85232590957989897410068490) (lf 3441023) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16577454247) (lf 125351842578456) (lf 16577454247) (lf 16577454247)) (node (lf 14430134467) (lf 1103478675661520916) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 6125057705276382412822) (lf 679987) (lf 679987)))) (node (node (node (lf 1597579) (lf 3195139) (lf 8191102054232423186464) (lf 1597579)) (node (lf 11476983971) (lf 98965375549492) (lf 11476983971) (lf 11476983971)) (node (lf 141300197744817) (lf 9371909858729212428340) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690034775) (lf 1103509465208782916) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 13758734477) (lf 3326247) (lf 999903583229689918) (lf 13758734477)) (node (lf 1044936279761125512) (lf 1035944469373550603) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13893165251) (lf 954875278705459276) (lf 13893165251) (lf 13893165251)) (node (lf 15504007363) (lf 6272559594774731063308) (lf 15504007363) (lf 15504007363))) (node (node (lf 12013723795) (lf 3440987) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 136348502524016) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465223) (lf 9150612004428334268512) (lf 5436465223) (lf 5436465223)) (node (lf 16040878251) (lf 6493929535256949604372) (lf 16040878251) (lf 16040878251))) (node (node (lf 12684845197) (lf 102258473893899) (lf 12684845197) (lf 12684845197)) (node (lf 16711622837) (lf 7822257251347178405932) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 1103489670912180246) (lf 1761367) (lf 1761367)) (node (lf 2007221) (lf 855785094336987158) (lf 2007221) (lf 2007221)))) (node (node (node (lf 9463472261) (lf 3260681) (lf 8191237162221244547104) (lf 9463472261)) (node (lf 125905692565667) (lf 1035930175722176523) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 1144013269855240244) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 7305577260705321746440) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1433745) (lf 3359035) (lf 1071984267011932264) (lf 1433745)) (node (lf 1417261) (lf 117656804786262) (lf 1417261) (lf 1417261)) (node (lf 1630345) (lf 1117004865827897420) (lf 1630345) (lf 1630345)) (node (lf 1099004218327990436) (lf 7674521151578461880332) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14295408787) (lf 3178857) (lf 14295408787) (lf 14295408787)) (node (lf 1482931) (lf 918836583665713176) (lf 1482931) (lf 1482931)) (node (lf 14966972615) (lf 1144050653250650224) (lf 14966972615) (lf 14966972615)) (node (lf 62129856897071) (lf 8191093040436098662420) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 4228128799) (lf 7516389387) (lf 4228128799) (lf 4228128799)) (node (lf 855787295844155546) (lf 9150503889449974857772) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14430036119) (lf 1103489671583268896) (lf 14430036119) (lf 14430036119)) (node (lf 2023655) (lf 8781650060673777647638) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1237127) (lf 3195157) (lf 882806693175001126) (lf 1237127)) (node (lf 1324114368627269638) (lf 1008911876090232843) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 55531042021443) (lf 8486529196882861523002) (lf 55531042021443) (lf 55531042021443)) (node (lf 9371950412022486253726) (lf 828747002958528520) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 5435957261) (lf 3547567) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 1144034160575987723) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12175256455500821782538) (lf 8412697199984778100822) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 135805726957799) (lf 828752500785184780) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14429708439) (lf 3506547) (lf 14429708439) (lf 14429708439)) (node (lf 101716973625493) (lf 1008923970718318616) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 1103503963624030216) (lf 123709085556881) (lf 123709085556881)) (node (lf 1144045712428351662) (lf 8560289130689348747284) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14966579351) (lf 1008900880973791243) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956091) (lf 981879284283686956) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843413) (lf 134702523793446) (lf 1843413) (lf 1843413)) (node (lf 2105533) (lf 7305676349792728727578) (lf 2105533) (lf 2105533))))) (node (node (node (node (lf 548899) (lf 1153061708849987774) (lf 8781587012478017601562) (lf 548899)) (node (lf 1008911880453079184) (lf 981883683873701940) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1581121) (lf 9371810779537410097204) (lf 1581121) (lf 1581121)) (node (lf 990912328639266970) (lf 134702926594110) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 1155085) (lf 3211553) (lf 909828291610361904) (lf 1155085)) (node (lf 11879620745) (lf 112159515082828) (lf 11879620745) (lf 11879620745)) (node (lf 117111747289221) (lf 8412724209487914467392) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345375905) (lf 1044936277747367944) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1812111379) (lf 3293521) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 1117018061242564708) (lf 12819226795) (lf 12819226795)) (node (lf 114912724082885) (lf 9150593986731289870426) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361843598311524) (lf 7453340366678639755276) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 12550627475) (lf 98965106622475) (lf 12550627475) (lf 12550627475)) (node (lf 1107989974287270038) (lf 1144040757645852696) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8043744303020015894674) (lf 1103490770289606676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007251) (lf 8560027923010472411158) (lf 2007251) (lf 2007251)))) (node (node (node (lf 7158066364012550996100) (lf 3260675) (lf 828759099197227040) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 1144013269854748683) (lf 15235113123) (lf 15235113123)) (node (lf 106115557105825) (lf 9371927873127721943092) (lf 106115557105825) (lf 106115557105825)) (node (lf 69825498701911) (lf 1103512763877933126) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 385041) (lf 3309867) (lf 1071964475802632260) (lf 385041)) (node (lf 90067113590792198824411146) (lf 1117009264881107028) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15503843527) (lf 9150548943038434689100) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069))) (node (node (lf 7748434236364146507923) (lf 3244383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702701) (lf 1144050653854679160) (lf 11879702701) (lf 11879702701)) (node (lf 6375989323) (lf 1117015860944175200) (lf 6375989323) (lf 6375989323)) (node (lf 15973761194) (lf 8559964871516177481748) (lf 15973761194) (lf 15973761194))) (node (node (lf 14832377997) (lf 112155286503435) (lf 14832377997) (lf 14832377997)) (node (lf 34638576050203) (lf 837764096207568940) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232641372183) (lf 1103509462121775126) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 999900282413105174) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 828753601907441700) (lf 11074117765)) (node (lf 15369347237) (lf 1116994970222805003) (lf 15369347237) (lf 15369347237)) (node (lf 6644359235) (lf 8412634134196832010298) (lf 6644359235) (lf 6644359235)) (node (lf 140202833862815) (lf 5903633718300100444168) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 1695883) (lf 3522875) (lf 8560289158177139441734) (lf 1695883)) (node (lf 24741897609229) (lf 1144031961552699403) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027366537) (lf 963886876006727764) (lf 14027366537) (lf 14027366537)) (node (lf 57731273482279) (lf 6272586616372495335436) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 14295670933) (lf 3342697) (lf 14295670933) (lf 14295670933)) (node (lf 1532083) (lf 1026926274868150296) (lf 1532083) (lf 1532083)) (node (lf 1712209) (lf 1103466580228128776) (lf 1712209) (lf 1712209)) (node (lf 13503584177088541540430) (lf 828755799856988180) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 6375596059) (lf 136348770959384) (lf 6375596059) (lf 6375596059)) (node (lf 12685107381) (lf 8412670155297269645356) (lf 12685107381) (lf 12685107381)) (node (lf 118211661586583) (lf 1103509462792863776) (lf 118211661586583) (lf 118211661586583)) (node (lf 206716307161192) (lf 7453205266386399789082) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 9739988966106397196292) (lf 3211543) (lf 999900283486847014) (lf 9739988966106397196292)) (node (lf 1433767) (lf 1035933474257109003) (lf 1433767) (lf 1433767)) (node (lf 11953940561512599404548) (lf 1035930176393625658) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 193520556818464) (lf 7231844327605877866504) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 3288604689) (lf 3342661) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 1035951068658057312) (lf 1433647) (lf 1433647)) (node (lf 120410282221763) (lf 8412724221582542372950) (lf 120410282221763) (lf 120410282221763)) (node (lf 127008828350631) (lf 7453232280287582666764) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 18143619768329) (lf 3408249) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857885867424645268) (lf 1117010363385823256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5839167571) (lf 1103464381473275916) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913489) (lf 7674539171474529533974) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 35736342749209) (lf 94565516541959) (lf 35736342749209) (lf 35736342749209)) (node (lf 11732696719620923834398) (lf 8486511174787770613804) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 136354475983060) (lf 1103492970520854566) (lf 136354475983060) (lf 136354475983060)) (node (lf 140753864720572) (lf 8560054946807259938842) (lf 140753864720572) (lf 140753864720572))))) (node (node (node (node (lf 1204357) (lf 17249067233) (lf 7305649331493499338784) (lf 1204357)) (node (lf 3422855203) (lf 1026919680147488820) (lf 3422855203) (lf 3422855203)) (node (lf 1441187619047604256) (lf 8412634130898297126964) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1810651) (lf 134704134553680) (lf 1810651) (lf 1810651))) (node (node (lf 9887797121270329483274) (lf 3178789) (lf 1071957878195994672) (lf 9887797121270329483274)) (node (lf 15637717129) (lf 1144026463994478603) (lf 15637717129) (lf 15637717129)) (node (lf 1630279) (lf 9150611986836148224064) (lf 1630279) (lf 1630279)) (node (lf 6778806339) (lf 8781541966586139164680) (lf 6778806339) (lf 6778806339))) (node (node (lf 3422740499) (lf 3424597) (lf 3422740499) (lf 3422740499)) (node (lf 16040583343) (lf 126451354222603) (lf 16040583343) (lf 16040583343)) (node (lf 114912724033677) (lf 9371972930014716657754) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638257893) (lf 7453376395475658784780) (lf 15638257893) (lf 15638257893))) (node (node (lf 120409073868947) (lf 123154362793995) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526453) (lf 7822230229749414133804) (lf 12953526453) (lf 12953526453)) (node (lf 1531270608053633044) (lf 1103512760522489876) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023603) (lf 7231871356900223533078) (lf 2023603) (lf 2023603)))) (node (node (node (lf 2483101701) (lf 3326211) (lf 909828290536620064) (lf 2483101701)) (node (lf 55528894341157) (lf 954865384644313146) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197630113) (lf 9371954894725486215220) (lf 141300197630113) (lf 141300197630113)) (node (lf 69825364451415) (lf 1103509466953613406) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 647179) (lf 3260721) (lf 1071965575314260038) (lf 647179)) (node (lf 11745468587) (lf 981902375571374166) (lf 11745468587) (lf 11745468587)) (node (lf 14027382981) (lf 8412724216084984234060) (lf 14027382981) (lf 14027382981)) (node (lf 7047258181) (lf 8191020978444014092300) (lf 7047258181) (lf 7047258181))) (node (node (lf 29138736029701) (lf 3408225) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879686289) (lf 981879282806915096) (lf 11879686289) (lf 11879686289)) (node (lf 7449862223) (lf 9150621013826612281444) (lf 7449862223) (lf 7449862223)) (node (lf 925797) (lf 6493974571253223391252) (lf 925797) (lf 925797))) (node (node (lf 990879889287708812) (lf 119852807421963) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1414162721943142426) (lf 8412580083304722071596) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12618104422856248672278) (lf 134702523695130) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114800375) (lf 8781532967083465801750) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 13221798021) (lf 3326221) (lf 855785095276511268) (lf 13221798021)) (node (lf 99517413499013) (lf 918839886160166976) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235326147) (lf 9371900854828492554298) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612367) (lf 828744803935240200) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1433759) (lf 3309887) (lf 8781695136252470034526) (lf 1433759)) (node (lf 3020201997) (lf 1026940571136852058) (lf 3020201997) (lf 3020201997)) (node (lf 1908945) (lf 8486529211176512684116) (lf 1908945) (lf 1908945)) (node (lf 61029808365639) (lf 7453178237092054122508) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 47830836387863) (lf 3285391) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824083) (lf 1026932871938015256) (lf 12550824083) (lf 12550824083)) (node (lf 12396716465226540220432) (lf 1103475376321282056) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13503584176538181550126) (lf 936849887495585812) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10805829787) (lf 864785695515344940) (lf 10805829787) (lf 10805829787)) (node (lf 12953559213) (lf 8043744281021662281772) (lf 12953559213) (lf 12953559213)) (node (lf 135804116066455) (lf 1103478676735262756) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130745) (lf 6272640667264605274138) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1188963496839159814) (lf 3326231) (lf 7674737338654227218470) (lf 1188963496839159814)) (node (lf 15503581351) (lf 1144019867529101376) (lf 15503581351) (lf 15503581351)) (node (lf 14295802051) (lf 1144016568390123578) (lf 14295802051) (lf 14295802051)) (node (lf 15101321437) (lf 8560009900915381501960) (lf 15101321437) (lf 15101321437))) (node (node (lf 10805715085) (lf 3260743) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 1117015861950873696) (lf 7449485359) (lf 7449485359)) (node (lf 13893198019) (lf 8486529212276024311894) (lf 13893198019) (lf 13893198019)) (node (lf 9076870068535266394310) (lf 7305676342096147333132) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1261025489527685128) (lf 3506553) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12819308711) (lf 1035947767908483096) (lf 12819308711) (lf 12819308711)) (node (lf 5839151171) (lf 134702523580428) (lf 5839151171) (lf 5839151171)) (node (lf 7584161841) (lf 828750302432985110) (lf 7584161841) (lf 7584161841))) (node (node (lf 53330676293657) (lf 1116987273641295883) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691405471) (lf 1026915280557473836) (lf 106115691405471) (lf 106115691405471)) (node (lf 1558297154224275482) (lf 1103478677137915946) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1720444884563640382) (lf 891813891624452122) (lf 1720444884563640382) (lf 1720444884563640382)))))))
set_option maxRecDepth 524288 in
private def p42796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23f492984a4a4af040492ac071061e0392928c1d501124942929c00900f5494608e91daa49f00ec04e524d81e614d441a524b8666448c8ca52498a5a019422984a6a48f0194253524581e614ec36e8834a487243c2af486b90d6031a920c7fb07f148fe06388611306212403d523d80ca05dc0b1523b8ce6441291cd1df122520d60328834a40b05dc902522390c2031a8c8d191066532563fd84190bf632528cbd19704d5261e91180c692d3261c4b48790a46301949185237876e0fd291ad1df117948ce078807f80ca01fa918c03f00ed48be0bb80f105f64682916c673158948ae032918ea45301940208078a44f106419952258ce615828d0c065237a24ec45682690026001c8d051bd80ca214443e91bca36346c4137522390ce23764af88dc906300640638831105d22de49d88b6a44301bc0f785cb02e148760ea8089243923d64b988f4a43f08a4178490391c6240a90ec3f50312237c49d8890914b2294063486390c6031a41cc3b7018e20e40c45105818e1584882886090df00f403280f100f221bc0a3521ba3fa108a90cd1e10405485e03280e9013201e490ad1df10b10ade1db82b6a42715f431785fea42318bc698520f83d248361888414a417022c15b520987de106a903c98d11a3261c468520580ca03c40e6820302c2480e43c8898a4032464471885ea3ff22dc49d885ca3fb25e4474483b927620ea8fdc579230d21164228920a3f344bc33b51f78f661f5a8aec98d125b261c496497992f625e2434c869018d24a64948945132124764c3891ca2430d241b348b19162448419548cfa2ba233a8fac281072947ce8bc8364a3e31eec31b8800a3df0d241b251ed919a23bc4c087d89313262c4c4917c90df21bc4c2884aa3d7151c07251e98aa619aa8ecc34923b1479e0638831116547964c188b084e308843718270a3c725cc45451e19132477e4b9884ca3bb05dc10151db80ce031c8d98168a3b30d9411983baa3af262c46751d586ca45e43eb51d3916646e4197517ba2f61f5a42bc98510ad464e8c9832ea3a3229c8e7c985116546c68d888a8a39b084c22551c380d2470a8d5c1cb018e026c452c86113062152420c04f00a2071241ec903018e2104435482d914a22b4416883d109224048d551cb90ca031a41ac0c710c221944168835109223f48d5d1ab00f5472606384a710ca471e4b988fca38b22b449d8900a387088413551c188a616dc25651bf821a1a4c10b51bd80ee00140b051ada35a031a8ddc0990656215c8dcc985117546de04a91b58a8203928d7d1af018d21e64b98878a36721e48d8c97310c946be43386f302c146b64348331118320f446051ab8012129a43ac98310e9463e03b80c7231e2122447c95f111d46768ce88a4a353074c0b051a793062292445c985111523e64c188f89217062c0638839911620c64c288628017062c445888f106220e4431890b018e002c27551a5885a10528d1c895040921ee43d895f115546860b08077233f21d48cec9831091466e4c2886ea1df43bc8755199907a22b28cbc8ad018e20f443441a1812206828cac22104d1068609681a0a327031c8c8c8b9231f260c430518da1de1f528c5c5570a41449e12d9126a31302440d050f38f6643ca8a4c0e1082908ce8a488ce846308c411987a6a30f16748c2c9210fb22116422897ea3071ecc8be8847908e26228c0c0a50a5145fe4908349108a232c1b3517d8f66200289fd13f119d45ee1b3917992ee231e4c388c6a2ef25dc3ec516f8f5e45ba421c979108623a420d4847908e25d43ec51758642106a8b9c5770b3945c61f287f6a2df0d3c1b9516d83e210548b5c0e30cd945a609c8366a2cf262442388c506cd45963c78366a2c71ecc3ec5161845a00da8afc1ff0ced457642388e4a2b719dc2bb894122b3247c2ce5157908a250c33b515591d610728a9c5790bfd4546472914f83fe10728a6c91d130e24fa8a5c57d0bfd45264c588c4a28f18743fb491f92f6247a8a2c7bf102922164228884a28724c44a288d4a283246c495c98b125544fe4c5897492d71e44497897b12d524964c58924919325ec464513d8c56029410881c2a1f71e5487d513b87c21fda89cc31705990ca619481fb084544de31384950a4144d630e84fb0a4144ce3ea91318cea44be4bc897b12811b2e3d586caa25b20743f4512b8aee166a172c22905ca0b32894c5db0ba604da340c4610d01449e3d783ab07ba0dc2661ccc3224e1c343898ccca24f333c3878cca9987331c6628711198544961979123914a44864c188b8a23f0f641e8511d90420f7c3fb511b91fe1bce4af887a8ddb1bb437987a6a2330f5c1a88370a22f035c06e8036845b08ac11687a6a22b1efc3e18664a227154c07251118c461492887c545221b079433346798c6619e249ac9831269442e3118528a213042c1a251078aba23e4882c983121d1a26189876e8d0302542a485048cd31a2434087f68a2f025422d85168ccb19a40708664a207079434585450cd5145e28b85410a0944061318251006d43fe31590fd87ce1fda87dc3e121f318ac3fb50f7845e0b324a4c987129143d63d2879d03ce07a41cb4571825604d40e045698ad215c407250f38fae43c63ff90ef92ea43b64c58988a1d71edc3ec50e98b12162c01b50e78fb243963c48364a1c718bc870c57d0bf9) (q (ReplayFast.packedGroup 6 0x4c868e183b7263f0aec453531d86220d12231c46508c61e9a98dc08b0606464443580172633240c252531781160c0c41c437187ca0dc28c8c08b06060edc8c842bba39e0aea98ad19d04d510fe0578344886f10fc21b87f6a627056431481c2a62304942f48170a61f15e42fe530d81321d2404d530b843648c4984d19d04d147168e2826ca60f0d3c1b853058a9e12f2981c53112894c0603781ed01c94bfe1888429068910ce21987f6a5fb1f2440f8653102d4bee01d851300f24be690a809aa5ef0c4c1a252f58d4e1b2a972c41507b64b9293ac06f24e94bce074803b00f14bc618291caa5df208440a52ed8c4e1fda8f2c3b7060622248f292e900260aea975c10105d20d12974c3b703aa0622973d1df00f94b961ab83d0a5c707c488948a3843a0ae44518242a5c31dbc96fc6ad0e754b7622784a4a43307b40379218a5b7113c41752d984d6005c25352cf8aa64b3a96bc39107161e9a96ac2fb0db61de43ac5113863e444a969c6a70e7547168e284aaa5a31ab438251e1a3c20812967c81125754b361a483b8a59747bc11983b8a593144c04d52c7909201ea41bc6f3106d4aae4a292aaa58b235449885fc85d70bac3fb52c38a5e494a960c00909494afe3d487f6a24b0bec36d8779224a09aa95ec5b702d1468e4a291a2a487251492152bb863e1dba95cc03104c94ade0a68249006d4ad640487f6a567141c2af52b192761d6a957c73b0d4e1ad413252ad88b212f2955c84900fd4aa62fc818aa54f16bc36984bca54b0ecc0c452a3845a0992950c07b233a497a364c6c905614a7e34a87f6a53b240c253529b8dba48f48e15299882e085a94bc6dd252b113c25352938e7e2d02948c31f251f154407251d385f2474c15c528d806204bc1b98264a517122c87d86caa35321d48d45289a3be01fa458c08b05a20874458525180764942943c8ed0839117e22f845d0f4d4a160eb8944a50701e48cf91a8a4f703cc17c803f05a2087415c922f1169228e45188b4a4e3250c33a51bb81da011416d91baa4d70e6c0b8526190ae0262928c099245e2162927c177235149361349247a332214403d439b8fa20e521c9c3930f3e0e6a922c26f247b4714253522fa3be01ea005c08d001522c617c88b0a377021c8dd5227810e49aa8cbc069232d46c603491b0a35703ac8d5522581f6499a911c08d2499485e17d9244a4070bec901482d80d620b215bc08b056d470607a855c931714c4912498585fa489a4c1c08d24c125ee183925084e301ac13849738a6e4702437c11710dd25c6043921692df073493d496580e649c24b1c1cd247925860e6922e92bf14bc9234959810e493a03dc06500f501f6032807c80f3019403c418981120622134c06904d10276043809c8143021c05042b981160ae20c5c0890315063e044818e895301ac25444a780d6129a04cc087013113b604684ec894b01ac25244ad80d612b2255c06b095509b6034826c84df01a4137416980ce05a20b1c06702c50596033816482cf019c0b3416180ce0582275c08d09d513be04684ee8137021c04d409f810e027a15dc08b057513c604684f0924f25ec493488392f6220a419c9731065254e4b98952914725cc451487192e621c24a2c983244520ae4c1882a920b260c4ac48ef93062412476c8ef11d9235e47788d6919b23bc466488791de221a4a1c945128524c64a2893092432514490494d92ca253241fc98b107d252e4c5894a91c7238c4b1495791c6255a48cc8e3123123de47188f6927724ec4b049559276255249cc95f1271226e4af889a905f261441748f3930a23ca450c98511411e464b8879092db25bc3c8496792da1e4241fc9670f21006641f8018906f20dc00c483390660062417c82f003120ae415801880ef03c40328076a5030edc0ea830307e9497e034925ea353047403391a8909b072c4265139812644e2896c7a922590b9604982e48a0b025428240b1811e02c2366c7ab0d990dd63d78374859b024c16650f7812643da0b8c06f02e11b463d586d08d9f1eac36745ad8f5a16b21b9c7af06e50dde3d7837686e31ebc1b847e98f521fa288cc7af223149fe40f87f6a4330c7c8f548b191620ae203bd21900ed2136044811703111fd63598036840721344b988bd06561d0c19941bf9132080a0dec1bf0fea06f28dcc2fd01ee106419548b3a37222ca887c68b221d261e31f863d130e0fe20c6c089031912f603984bca4fb19ac33692378b1a185a8cad1bd11bf24ec46f4449860e01a40ea923708924652454c7ed0fea110a224c8a912e6236a220c4490fde1102486c8e3121922264c18888915b021c07682db008a026241dc019107622b293dc11502e6058293cc033093949de04881eb24dd49d60f080e4a3cf00d424e5191a3ce0aea063c0c70ef64642939c6c31a7909ae034826a90cf219c0635271821e150c072526f821e49b62a280e4a4d7229404e526986760392439c95f10e5499e3bd855ea36701cc8d952658832080a931c08b23b5492e47c8848a40701949254209a4060822930c45309e146c68d880c6a4bf0c048ca525d821e496292dc8fb120f2614483525981260c3407251b38b9e05c2430c065018e21844c1884900f6001c8cb48fd818e46cc0b14865818e2184432898312e6212447e807900121292929c0c710c221944c189731092) (ReplayFast.packedGroup 6 0x125436745a1827245dc57c864b15c64f4c51385a1149e4f049d9c8d3119244822d0c62513420214044808701160f6c2d08aaf0f5a1fdc58f87410e861cfc54889f527662c222d0c80516561ecc044808d26ce15e449788c912f2247c1b487d70b4208ec38586c108da1b4458453d38c962b8c09c815727762aba9e8c2c5223d4e8631686128c9745dc57c8139100a2cac3d9864b0aea161c557859d1236248487691d712fe1f549e08a4f279a1ffc3b88b1e8c9745dc57c86190272192c308938d163d192e30c880516561ecc316864b159a4e844c6880127a2293c1f78a77104e44ec044808b0f5e1eb45138aaf069215dc1df859d123e234a9e8c805165618b43d993a1131a4f3440053cf8d4e1cd29e6c3e9278f0f6c0cd835707994e8632686510c32231c46893c1149e066c9d053c1900a2cac044808b077e0ef41a483e907de289c53b839f07ca209c9d7c21308894e864d0808507b64ebc1e683d1062e03949ca913d03862a4405193a0a75f0d1c1a893aea74b0fa41e65177a7822abc09c937f027245dc9e08aaf278e4eec57186750c5a4edc4bb88d1123a16743c793a4a797187427d8610a74b022404593a4a793187c9df53c7a7762b8c4028b2b0aea16342ce8acd123a18dc9e253c1a2ee201459593c10b0e4e74571892d0c664f1649f8674a78345dc09c880516561ecc3148157144e1f644bb897f118e250c8908675149e18b43198ae3277f066c309512f8cfa44bc3ec5177a2ee2abc09c880516561ecc044808d277e1f544bb8975118e24b487693c10c02200457183e902ae289c8908a4f07b6066c1e693c3868e0d9a9e0d177155e24b49ce88c702722014595862d0c662b8c30d861302ae066c5139121149d4efe8bb8aaf100a2cac9df86370bca2b329dfc80516561ecc3ec897521da1ff43bb8b1ea77318cc300539d811202342ba8587273945de2ab813927762b8c8bb893f123a168c2368511226a2a428bbc13927762b8c8bb93b8a777022404693670af245668ac892ea2ef04e49dd8a4f100a2cac3d991770112022c468891d0b3a4ef63c783bea777187c33981f5100a2cac3d983db0336070c02a87d90272201459587b3134202144bb8975123a43b42ce85a3100215d41f48617079a04a41ae803709ee144454853b9827220145958089011619dc31686330c6e2b8c566858d276e25dc468891d0b3a1e3c9d2c61f077e4e9430953b7900a458c59553b5891614a29d6c31708294dfe49f8941123a25e42ce87870fb14df60ff867c900b2c7c9c5937f16124df458f87ed13420214044808d010e1d0c4fa80af100a2b8c27d92d30a4e3b7c16184850932066401b4805a6fe2c249be880511aa24c446988c90fda022404693ad0c064d9c3c78aaf092a16b409c8157275d4ece35380af0fde0b1439d82f31dae13e4130824f032e00da9d8d3b106cd20169bf880516114ebe1b38a26a74f05542d653778d561aa401b4805a6fa207c57c937712fe250c9d3880515c618b458f86750aae156c548848b22694dde9be881d164a4e9c4028ae30cb643ac5664805a6fa4e9c4028807163e1fac044808b275a1d0c39f89f516121a9c3d38737068e0b149bb53a7811202349d38ae327662abc9b3892f12f24eba9d9d3a715c64ecc4bb93aea7674eb49be881f15f22c7c3f687eb13420214044808d011624b430192130e821d0c39f878f159a2a444fa8b09015e0efc3e484950d4e293c36785270f4e0d7c1ae826109f200da9d7d3a715c64eb49be881d164a1fbc3f587cb275e1e9c9d98a4f0816206c39783caa767022404583bf27631e243ec53af8112022c1a3835726ed4eb69be881f15f22c7c3f787ed011202342ba8603125e24b448f893f0e821d0c39f8a9113ea2c2405793a9155e161424a8acd0a5218bc9d5c5570ce94ea62ce859b027211b40e3852903ea155c33e53a7a6fa1fb44d08085274e1e849c18a9109f6185439d873506321d9c0ca80e5014a15b429253a7a6fa2c7c3f6938d0c214e960cd8a4ea747161c30853718112022c1ec83e326e14e863a489f4a73f0f643fb539d8c062b8a9cdc7b727331f649cbd1fd08394e56108820d01c94e4e0ab8374a72315f4302538f8f5643f29c6c4fb27171d0454853898112023430c862127114df69be862b27094e265719367155d4e1e1f4841ca70b2a449c1c741163d4e061628736a6fb4df4584937f8e7e2c7a9bec7ab0fee4dee1f3937993ea1d0c58f5377877e293a9bac6a70d994dce16283caa6e3293c513936f86920efa9b6c33d08854dae909892f26d325e43ec53678af2180a9b2c7c910354d8e0348901238e46648e5800f04d54d8604780ff01c94d7e30e861692cf1b9c4a68966a6bb0edc1fc535b90ae23ea9acc45326af129c9aad24b00f54d4e2a781df0ba6182c1088666a6a30794086926c92e7019c2db8973223605a29a7c2fd08320fd29a6c041269703cc03d53498d5a1cd29a3c625038d4d1602084a72687492c03c53419e521b8c78f46598cb21634308533f81a21ab495d533d8eee1b643ac533b83b2058299cc0ef008e144c04e51d385a208748e9533783c210b410b533583c6085a999c1b50fed1fd635a87f4a66300fc03d5329a652262a997c033025204ac25e932d8dea1be43d3532b8ac24ca63a0855ca64f1eb421b53258c521fda991c4bd09cd))) (q (ReplayFast.packedGroup 6 0xd9aa5ac3e521f152ce4d591ef135952c630f87f6a95f01c4037840b06ae0e72a56c7bf0e5644b2a55c07300de01b47d98e9102ee40f2a54c07100de0d3c1cc54a780e601c4a52c6a50e09528e038806f080a0e4aa50c14322e5527e42788ff094a002403c534f839e4d3aa4ec2fb232d20b6416826aa937079c8d95499861209aaa4bc55d292b48bc489549391ea2422a48c0e101a2085aa47c7630d5a1bfaa46c51b2917116c28254898f962052a43c2ff01da472a905c60b231122461db82d311220624002801324152246448888f116e216c15b800701315216058948387b643e2a40c5fb031d49060ee830b2481482e17c920aa8ff074c08e8168a8fb019c0ed8868a8f7163ca3cc4690f4d51de3068680a8eb01742d5849ca8e707640b4547183fe4e5c3ed546d87ce070c9a3812723114b162f4881f0f6a1edc3d88d07258a33cc3279470a58b1ed43db8d0728da0fa42058c6528e618b440886ad0f121e1c9625473903e1ec4a38c761102551be9ca9460a58b4d2439b84e9056a4b141dc546d8f6e1ec43da8d07103e1d8440a4acd87aa2b32a35c06f02e200b4072546987aa1fdaa33c7b50fa951962c294638fa21e9aa1ac7870f1250d2a30c6250d3150b63e5840528590ec61d89456a8bf13ec29354538d4a514a0a8c35502a20dd2a2ec6330bf9516e1f380af05e151660528524892712042498036a4f3007c93c52df812a024c96f5457904a1fa298ad31500f5515648d89250b7d514e38e86caa57f209495f5451812a024430f8614906f20dc4b75449812a023ca244af58e8e2bd2a27c62b0a49513604a809325a5510630c9440a89725dc4639120a89315ac2925447a3da0d9aa1fc3e1011e0244a1f54458eba24ec434544392ee231c8f75441812a02443278614a87f189410981c2a87b15e42ce543b812a024430d9430a87324848b954378af2050ca1ac59d28670d9c4668922a627023c016801d01224c4c0de54318b0e185aa17c3e1011e024c179542d9042205a375c6eb0f4d4d6629a9358a2ef1ebc8bb542b8c6617faa14c83d0949509e8cf8160a84b016405847858f0a1e2c2de5423846a08dc3d35421925a24fc33b541f8a6a114c256925b09e15076343866ca837043c2b9541980d2086c41554178a72114c37184aca82b0c1c0ee91caa827086c120541180aa503e08082e3016150363dc87fea817042ca04c1e301c9501e085940583ca0392170c30d05c2500e11482cca803107447388e9118e25e487353ff8e8e30224c4c98912e94efe2c693bea7fb4f9c072809107a14fee28685091d6d4d0e9a184a4a2bb45742ff53f9821a03fc75e53f78a5e4d5425553f58076143404d53f38bf613aa905c2d324154fc602d8158a41702648ff920aa7df208c3fb53ed911e216c04d53eb83a604740c453e9a472157a9f3c093062e03929f2c115023a3a9a9f1c13323114f86417884a91fb019c47e538d80be00da9c5c81f10254e1635787cf0f4d22ce17c832b1166482a9bdc2f9043a0b4415c4b2b8a7a1b642534b25869e0f941b94b1f878e44e257cc10101612b8e46488e8959b0fec1ab83ca955f18ac05781c694ef246c87687fc949f07d433b49a18aee2682513c6771397250c4c849a1a3e2167448f898e900b18843fb45a18b1a184a20fc48b0d950eb620f8ae30b422c944028b2b011202344d08a7707c220941d68af90c664ee4498892d132224fc33b81f513962abc2f38acd23e20fa41d38444939720145958633011a02249dc892d127e19dc49789270b422c942bc93bb139617b456649cb900a2cac3dd85bf02e6272a1d6c5a1164a107c57189a114ee20941f088051656022404682130bd617c44e58acd155e1eec31f9367277624c40a18991144e20041d683e9088926862d08b25100a2cac044808d13422be42f585f113962b3455787bb0aee18fc9b393bb125e24c40a189271322289c2df880102b60fa41f78a4f0f8a0d5c4fac3a3072d26864028b2b0112023431993b9125a24fc4d08676883f1684592861f26f61ea43fb882514ee208c57c880516560224045841f149e0fbc1de88d111ce10744d0c1ff1395107e0cd937b163e107c044808d010e4e149c68ede883f2c7c30f85a1164a1ea44028b2b13420214044808d010e022c3fb8823104a1d0c9c58af914ee27d40e281c7032a066c0cc81f5149e0fbc1de88d711a2264c47391f1083e2b3419087c30b1a0bd41788255045a0afc01b84150a063c5a9c5c74313ea02bc9c553858c3e06ac4028089011a022c9c284fb0c2e18547f887a10e6a0c649efc5530edd4f760818572a76f02bc17a539d820602c29c4c7a30d9d4e0e319867696130d441e845a1963e168439f8b08a6e318fc3024a918aee24742cd45a18b42201459593b712ee25d448e892d21da4dc457c938927062a449ee8ae3273a2abc35393c109f615d4969873506321dbc2a3859b08da44d29ced39d27ad4f76044808d26ce180c557857527ad4f662c385aca6f30fbc1de5371a70a4de404693b712ee24b404485a127b22abc9b38ae30c3a25fc4a1891d11a2022c9b880af27b64ea49de8a4ea7b71874057819b03894f0630e87b30d4e13ec30893c10e694f664028b2b011202349ce93b915c6186c24785aca7af12542d653d58fa217829e9c7d1072d4f063a5862d0ff945de1ee87f68c97) (q (ReplayFast.packedGroup 6 0x1052aa3d54708454f1649693c4ac27060c9b756118066008c0ac560fa7521f6ab06c78f0c05582e2b680e4a7df1ea49f75609a4361f62b03c14323f54ea6315897712fe24744a193a8ac0b04340e1423384664b3289fc3ef23ee44fc9665603a2864d9ab00d12122f247daaffc7c70e1157f611b82290d99571e38895f32b8e263aafdc71128cd57e62459452abeb1a94afa55f78e9a1c4487955ad8fb225dc463891d2b594506871914122e557d638f86fea3e747cc3ed55258e365492af9c7b90e9a1ff2af8c7c10dfd57be84c90370ce6426aaf6c70712ed57ae01b835f2bd316443d355e78af24d9c8a0859aabcb18fc67c55e38c662622af0cae30845577e07d9242abbb24ac49e55db8f261fda8c3c577230d57661a082f4abaf037c10b55d5a6de08cc8f755d387de31caae8c33d05e9573e0ad85bea30f1edc8c355cd891a14a2ae5c4992b93098436755c792f247da6c9cd9b1b261fec6cf55c58e9a5032ae1c1df01c9570636e918cab7f095c36755bd87de4762addc2570da156e612b86ccab6f0cf42204f419ebe3d043398f60943f287c39f8a2aab6b1c9438155b38f7e205aad8c33f05e956be6eb8e3f0ce638eaad6d1650b39525e07a9496a8db1894a36489185fa224295bc259256d4c5e0ea9316a32307548c8528d824a4a32a8fc7b92a3d527e07a949ea90f021ca43541580d250529fbc0f527ed25ce0ed8972a6bb0c0c9ae533d8a7a4cf2997c551265d48962999224a40703cc90155758f6e55d2889c08f22254cde0859336aa4f0114a93553580d254d2a40c1d72901517e30e945ea8cb1eb4a32541d807e504a964c0ef2591502e188940aa7b70794a0e53718afa4dc297dc3db27b5262e07792fa856f0c0c15b498581f2262a4c1c0f713090c1629a898284e30c14138486f82f221baad0c61f2b41564630d9590aacb14b4ab2555f83d6557a21ec695087954ce0219532a9e718aca7954498c465122ad5c1e102e1526e096949aa77f187c9df496f80ce25ba4acc0e912b156a637183acab1b2084ac6520b83d6482a172c31705c9451640e9144a1ef0c5487b55a780ae0992ad2d59b1499568e371882cab43066c30a559f8336567630987a507a1566e044808b26dd56662a9959786320392acac55b0ce946163db918529410ec639583b0ab27084ca305591833655a2ac7c35707295636202948890cb2194001801126854bbe3e492eeab17251400884a4ab134d5c13655878f461c12ac2c1772a05560e079882cab031e941cc557f86a20f5c1e6557d889e12a2abdc2d1237120b69ab882caaf3154c0f888110cd5168632d85a0aaef207c40b4c6f8e261c4463755758aee1702ab9c7bd0f6e1eec6a655718fa2176c1cc4971807625c2ab7c9d921e6274a905c1352415444e03680fd222555b610d956b860e09a2ab4c5870c25559e3588036a31b1ecc8c687fcaacb114428484eaaac704d43079188aac301343618476aabf152c306866aaabb1acc27c8734aab70b14176510585fa03ec3c191049063022408e81d31061542e34e870f2a1552663719498aab318ac0e3555791de13b2aaac6270b59554e3cb87930bc155462bc859aaa9f1cfc4e64847908e1ff221ec43d2a01553642187daaa971a0c2fc866685cb0f041725549839a03dc47e5547928623aaaa2c1db2a8716dc0b1553f84360beca9f88592a83478c134553f85b60262a9ec1db02c154ee1938422aa730764a815537903a1fdaa94c61d0a491a460e680f12a511a3e3478690aa6b022c110882eaa6703ac04d55318d9654be3d085acaa5b1dbc74c46918d221fdaa95c06d004e006c3d787ad02b2354aa94c17723c201e2a93c2db0139549635286caaa4724742cf443b920e13b2219c43b0865548610d8268aa3f1d34372551d80e601bc3d0879b0bc1546e3d2879f0bc154661109196a3870c048e1551787ce0d12a8acb2f064e29f24c4c98923ed544e013801b0f5e1eb40ac54af8f9652ba8f6d1ed224154468f09230a9bb537457d550f8d4e1b3a112c225044620faa86c6e12a171f5441f8974aa1323fc8e386f3239600340b155078d4a1b32a5ac7af296946ae04491aaaa0b241c4535503860e4682383c8c706d11c0e383879b0e05540606c80cb042d463e01d918ea9ff146c0de54fd8fb62116422912aa9f705d47a254f98b0a4f5e31393d6a9ef1ecc3fe54f589f61cd2a79c0af0a5153c62c38666a9df10ac10b549d84365272a76d1f90fb553ae1f7917ca9d30f6c20a54e788a613aaa25d44b0fb553960b98676a9c703640658217299552fe39594bea6af005c0039356a8af515c896c7bf225952e61ed94b8a9c311dca6fc8f31095537639f8af0a99701bc03694caa9b70f8499254d9909223e425254d7a6b6026aa6ac72b29a71f141d85345889e4d1291ad235065d53461f4839ca99f23cc23a54cba98e532c725806f00da53360b98e5ea99701bca63806d1ce95326013801b07ca0562a63d4c702ee05e479854c79e8205d47bf54c584d621ec0b454c382ee410a86fc0d901960f8410b4e5180de01b47338e7d02e6394286bd0df21ae1b6c86c50df8dba1b8c86f54c180e642eaa5fd4ad0752515a938d2711321515e06d80d900e201bc1c987c50732515c1ab8414a97b106ca5dc8ed132552b61d494ac955f0f9c55754b98c3e066c0e054b7918e) (ReplayFast.packedGroup 6 0x5461f2848702a141ae1ac906aaecf01c406d973486fb0df43d357658ba2171c3d357638b1a5cfa38fc71f0e6d41ae1ad80369f3341ac2db8f98a1e31ecc87848478f66211a0a8c15702a15d0eba1969caec341dc74a909b1f6e25848214cf58c6e33d2bafc1990c2d481e1f78801240e0ef20a8c15106ea0d4c01b50ada1921fec856575d96062bb43178ad4aeb71f442c8835b0f4d5a3e463968eaeb318b48c65757815e513abaac7a507295bde1f783b896f75bdc5bd863f16dd5d4e5c297518c5e2de2432c06b10c95d3e0ca8616ae9b1f14ba44c538e82314aba5c12902561e9a8adc14322b54ed631593b4ae930d6c1ca574783ca19b2ba2c1e308295d0e0f281c0ae8318ac293573f8c3e1842119d1ef07de08cab9eca4b0c6e290ab9dd44323ed1c7e353873b0a9a095c38f519184424642b9bc3ef2b895cd603780d9082a0e4aa36d39501ca028ca3655bf8b2a184aacec7b51a111c7e1f386cd05da1c7c34443fd87ce1a9c162873707fa56fc0cd861f2b3a0f3c18f881103e24b92adfd5bf058a5a2e1f380af04ae0bca1fec6a7058a1cdc39d854d012a5cd41fe879f2e6e5a2ab9cca990e822cbab45d5bf0f560b14353873b0e6e1534b9a83fd0f3e025431595cb28b613e488e96a32d161a22b9bd73507ce066c30f959d079e4b8c967968b8e3a529aadfc2c50d4e1cec39b854d2b7e14121fec09507ce447c1e5819303360ff4072802b0a0a5a2c217945aae6b0f9c051834105e15cce2749110ae4f00b4b9357318f661edc686572f8e1e1c4c624572d8336185ab95c27307315ca62849496a9a31eeca685177904e45dab93c01d02b25a82b92cc09047e3132b91c7bb12521ff2b90c90712215c7e068866eae3b0f6c207819307994fbe31293eeaccb15e4b32571b8ade159c072571983ea47e2b8bc74518355c5608b921cae27136415655678d5e559a13ac6b104e9534649290ed0afa18fc2df880102b65342b88c19b07994e9631f93a4ae1f120c2d64929925216fa9d2c97712ea24b487693a50bfd5c3639f8cd8ac3f47c4b0f898eae17092412c8036ae131f3c13d86af09661c12b83c4b70e09163e2c79384ae0b48042ae485591de2152b81c0fb0ef60bfc8c9567f8afa59fc2ff515d8f7615f431f915d10015c0631f8cb0adff060c0e04a27944e200295cc05b25715086a1090e2adfb04e40bd56fb8f0e17fab7cc6330c6e33cab7bc6330c6e2db2b7ad14f2de72b8c1b356f1895e11aab77c02100620562b76c157038d59feb3f85beadd7152c333560b8aca582a947c073251d4e1e0ff9386a86318a40cd9430add3066cb5656e78c5e19dab72c463097950ce0a19432adc707040e196e180aa0562a2ac57728a95b7e068866ca1e343c43ec536b8f6e4daab6ec58f22015b6e08682172db303842b956d78b1e58c28c5c4e923155b562c784b108d55b4e2c787a6a85718cc3d99369125e263ca15917d03060fa4abf56d18c6e57cab67d6b92d9b01640e256cb89261b2ab64c2830e095b1e0a18368ad8b25f44a686e6ad87155c3168674ad0b060cb4256c1828650f213ac2750e0958d625c9634ad7f18b440b56bd8f9e12e438256bb83fe108a898d1310fb15ae60e081c501fe02c2a15c57928555ade12e86d0890b121436756b58a8a13cc29056b38a9619b2012c091004a5aa2b58d6a307955abe0869180abbb05c41c953c5a42618bc9e24c378a961534b214c2f8cea57743004c27984e30dc3178c2e984f18dc3198c26ad5b0f6cb4e83cd2d57078c0e056a9879a0f3c04996a2ad4f024404983cea6270324069821726255a960688666ad470d741af8036ad43024404781c4ad3f085c0e15515aa2a27f2b4ec1c1038a03fc10b569b88d600dab4cc72f0f4d5a5e39486caad2b1ecca2356938c5e4f1487156918c6e49c4a7b51698aea1e3c8b4568f868e0d92a5ed4bd0ffd59f61fd83572cf95a3631f94f6ad171eaca4156898c6e4632a29c48f28a545a68b485acad0f060c301568583ea0702b41c35708160f32b40c35708160f2ab3fc927125d590e40e9642a2f345e41b456258c665892b3ec171073933f631f863319f959ee31380ab092e14a2b3cc1392c5159de1ab9464aceb18fc67b56738f460f2ab38d1f90fb159be355824b0d990b0616082f2acdb186c2c3805f2cd7016c2d653a5a2fa060c9d256698f520d5cb33c7c50f4d59962be8bd0acc7210c3eb566186ae0f4ab23c3212c8d46063159180abcf11c4af3562fac5e1f52b2fc1430b3958ee13d963aacbb050ca1a565b8f261e5437f5659a866168a4aac9551201595e31b87fcacab1f141d383949297252c4ba565383ea4e1ab28c3e922e9593e1ab964d8f9e0e62b25c7cf2b59592657183689247248c4438180ac8f07d4211564587521fa2b21c7bf1025567e30f83db2b3d51e62339478ac831e5c3fb563f8a9a0392b1ec3d506ae0fec1e6563b8f9e563aa33c70f28cd56b613d8704a86b50d4ad6563988161f2c40b515b8c6e456ab1bc471225558d63e686fea50f4a1c4c955bf88b656fab19c7b30f7234fab18c7c90f4d58be4bb892d21c558b63e68708ac57438c5be55d187be5742b14d5ed0fb145e68bc87daac4f1e1c40056258c6e33bab11c627092e4e9ab10c8d32c3f1ecc9b4561d874a0e4ab0dc81d2b65586617382e30551585e18b961583d2)))) (q (q (ReplayFast.packedGroup 6 0x1c403780dd01b219b47d2806d1d1226ac0bb8676a9bb284c51a8637108e1f3c36c8a24a94f46343e78a24a58f1d2c423518d8dc657028b2d4bf14613e7631b8a349d471cfc5894b038f621ff437187cf16452a9e5538affa97e1f442fb4af78c3e4afa56cc21f2eba18dc3198abe9587276431b89ba954f17cc1d287d1043e037406d80d9165e1f2c3368b3714561f3c591876f0e9a4332515cb370c6e2b4a50ec74516252706af98a2a843f087c50e89c08f171f24039806f0b1a1e2a10fc21f158629b63e88a6c943b087c2f28ac293832a9c50e94bf15fe59744e0478b8cb6178210fc78b15ee087c50e87cf14db0e84a54421f8f162bdc3e7821f297e2bfc3db807300e21c9438197b32fd21d2c7e283e913820e9453687d915b22604a2388ed02e6107257dc7250ec21c0a525c07300e241c42db90768f173e74a5f8aff138243ac4bb88c7074a29b41d08a1d0196036410b878b0da6087c3db80dd01b601c40368afb0e22437c8bc91210476292c15694af06422c0c3b796090e9a05dc75150df82ea05cc73f4f9d8f1652fc57f87b700e201bc03682b107260c841f48f9d14da2bec38896629f8b01c40378fab8f461e6c1cc4f9d80e201bc1c983e9297e2bfca518b032bee2bea578c349107d087e10f870b297e2bfc7ce8af70f9e2bc27ced4bf15fe087c3888afa95e3529c578871315f5108607980f108413e6601f9419258d2a2e26c85ac8f171ca4a6e421f80e601c410f8af70e4a170635697b2843f52fc2d785f715fe1edc3ea897712ea087c7cc85c10dc21b8c3c58a8b074228744b48ad9a97e2bfc038806f068e0d241ce8a4b07d252bc8788b02951701c40378399068e20fa3c5c21f0b821b8c369807100de16c43c583931f6e4b3c7dd478ba97e2bfc2be8ad90c361edc3ea8977118e0e8450e9169091e2a2c57845c1a97e2bfc3db87d512ea24944be894d00e601bc7e28fb30b820a8c26f878b1f563f0457d877b0dc93e664e094bf15fe1edc3ea8975124a25dc463821f01b2032c039806f00da1f2c5818f9907420e9450e82171f3a398c7c185c102f245927ced4bf15fe087c3e58b031f320e9453680dd0b5e036433685f70dc643cc8c683ef0c7e292cac88ad89f3301cc038806f1f660e4c3719790933f1c94382421f80de01b40388e591b4e52fc57f87b70b5e037406c89c10bee3e6c10f899f02f23e947bd8667087a437c30d87f6933f01bc03980711f4214ec2d794bf15fe27042fb806d1cb21edc4cf8063043e00f40bc8f7b2a0210ac21c8f9d1f32077407982fd247d087e038806f00e63e840368e591e5a16ac7cf844f0082087c0ab8a1c843f2704037806d00e23964a5f8aff133e03640658063074a29b410b8f7b2c52511c0fd821f069a4f869f0807aafdb01cc03685b702ee393abf5c5b726852a2e48e846d0e8a2a2c8958489154d5fa6039807100de1f3cbd987a307394dce1ec9372afcf1f3ca5457e5a7020b14b3957e388da155c273483b843620ecab6549f8a5e527a9aec1d526b95f7e0b997deae8302bcba0572d8c3e5cb2b84c7252e11564e4139592a22707c4889555b87b2556aa93c0ed2a4d56ce40e95b2ab7f187cadf578b87ae5e2abf0c1252b5554fe074953ea637075498d51af80ce46baa88c0f12a2154260339508a47b1b8c91e9498afbf0734bc3534382ee527c3798963002a00149a155e1abc2448219cc34106720392be9c81f0c325f4aa19d4a1069250caad9c7bf10260c7cad957dd87ce4fba3b6c7c70eda2052bedc6cb2cde124abecc10d23d55f5e3bf8422900b207c40257d58626501abe9c64f0d315bceb79977eabb3028caec569f8122023cb4f57d1811e025429357cf82da0e62be6c39705060e72be5c5370bf6539abe4d06b2bd15f1e1c187a6af8b1e743cf8136804b0f6c048809301a603549728024af8703f405844878d52121c365489181da224232cc61f0cb15f060bc81731cb95efe144839caf7b1e8c3cd8396af7709cc11c57b99116212abdbc3e104264d1abdac1f108291966b9f86170cb207ac07257b38f9e1c120a8c49b02a15ec62c3858b23115ebe9d681e303d2070abd6c6ab049e1b32bd5c0cf2bad5dc60ef91889a2f071c0e1812727e133f602e815899eb33f467a8d16ad5300dc0cb96a8ada70244aced18901b200daab9c7d12da55336ab9959ca98f47f4210538584c65dc273ac34f2709392ea638e75299a392abd4c4870b1216b2bd3c1e32ed2085abd2c09101260f42bd1c7ef038d5a7e06480d32d3d238604a88e0af4319acaaf979f83e20f32bced06b28c548de91b86152f37151433655bf833256faa31c58d28c55e6693e8614af2f04e48bc5795861a0c4c39b5793861a0b32bc8c3e921e55e3e0f38170af1b017c36552c9808e4b22bc5c35106e55e260f4918891c3116c01b475b8eb6238c4705787822a058a233c4670a095e161cc83952f0707b40b8471f8d4e1c7ab6ec7ab2ef61eacaf496dcae3f0334b8f571586065c52bb8c3e52ee15e06b598616ae2b0edcb8a577f87de1072bbec34f24d55dee1a79462a4d749ac1c95779832a184abbbc6290336161c30994650cd95dd60cb96acaee344041a99770aee71f3c83587a6aee305341b9576f807a01e2bb6c3992ed704c43d35769819e033420a55e98fa257a21aac14d006d0d4e1a98355006d) (q (ReplayFast.packedGroup 6 0x36433683a52a021d4c4ec8b2914fe07fc392841d07d25fa23a9c7b700e601c40368637108e1d2c5538a752eba272236fc74b154d16068758975124a43b44bb88c70f6e01cc038806f0c6e47c442383e90e960c2c3a9839d068e1b7c37190d71d3a3f0c2de84df03b2160486980f51e9205d41b34f49932a46ba79ac84f00f11b7e039807100de42047d286df0b6620fa553c07300e256d252ccaa7043e1edc3e980d900e201bc0138f350bee59f41cc8a590f4a47b454ec1390c522a7279ad0eb12ea43b4038806f23e22b661f48392954f036c038806f154e5cd2561ca1d0696284c561813915b22b543d980d900e2009c8f6967d14852c0e356938095b32b5410f807100de29944dd969522c60d1c4c0839d11da4e1a561ca1d15aa037406c866d1586087c4dd8e512e32458a561c7d315b217dc2c3861b150928ae013801b0be6056250eca1d297e2b4a50ed1651f3a287406e80d90cda0d2c10f806f297e28ac8248ac316060e947db4b0380da05d41d28e949587394459b87bb00e601c40378f691eaa2b0c2158b03073939460378e5122a23d240bb8f34a2a305d40bc8f88a093087c06c80cb00de085c53e8e5103fe3d240ba8f889f3b087c013801b02b23e742f98a2a9f3b009c00d8a1d02b204e406e80d90cda0d2c10f807300e201bca5f8b3714621eec7ce8a552242231487691f10ffa0fa43a5839d0f461c2459195f3165d3e7606c807100de009cac8967d06ae2ba453e839d29a20fa48a84b0380e601c43d1835714aa448446290ed0ffa1d2c371870916452b0e5188b3700e201bc1c9839907d20d1c8b391f0954f0d5c1cc4a1da97e274a4d2c489091e287454c48378e8a29c23efd4bb2efd0d2e3e5834b154e26943ef8ac301ba16bc06c866d297e3e7410f8073106e414c0ff89d2906f2a9ca80434b954e26943ef8ac301ba16bc06c866d297e3e7410f80cb00e20d2c4e9821703fe40ba1a5cac30fbe52fc4d28b371462087c5818ab70aee268c3d880630f9e2c8c25086e30dc21ff4b91898d132224744b4894322e65fd41a58677028a20da581caa7134a1f7c56180dd0b5e036433694bf166e3e7451889a3043e032c037806d00c6274c10b81ff1cfa3e248218175160605747a4898d0f9e0e0c2d588c71646412482783690942010441d4ac3934a52fcb7447df934a45e4b7487c30f7e2a9c10f80d90196009c00d85f30fbe056410b94cb15855ba63e88ad2a2f3269410f85af0f8a1f2c5154f9da97e29f24d2caa71f3a26943e88a64934b2a9c7ce89a5043e18dc3e58a7e9f3b26947ce87d10f962b627cec61f043e3e744d2862d0f3a184c0c196e903fe087c31687b10fb225dc46891790c6e1f2c4ec51798f3a1f448bc97f12e795ba64d296e91f3945e63ce87d122f20fbcb9ed3c914855ba63d8821f0fb22604476842312fe250c33e87810f62087c3ec897f128619f43ce862d0c26060c3ce862d0f621f644c088ed083a108c17e81dd0a6203ec031897711a25fe443388dd118e1e7431693c905fa07743e896e907f247bc8e9936eadd30fbcb9e4f9d934a087c3e887cb1f3a284aae0c98111da25fc4a182010cf6530e07d8422a43b04542c085be934b087c55387b101ba0364065807300e201b410b89a50ff25ba490e87d114ca19b4bae54a79f6e530c74a521d8b5e03744d287f901b219b4bff96e9154e032c10b821f0f621e6c3cf879d00e61f644bf8943243a281cae081ff294e414a90ec21f0fb225dc4689183108e0c2c3a580dd0ff203642d7866d00e601c4036975d243a18a453486132eee060c51c8737056a4dbabaed183108e0c2c0ff902f20a639f4b04853d231a560ab74c9a50ff2087c553879d01ba03644d8918307de26b43e889bb0cda601c9e489bc934b26948bcc7d10f962b524d2caa70196036410b821f0f620374039807100de01b42d787cf0f962ca453f866d146a26944ec81ff1f1240bc8298e7d2c12057436e84a102ea03cc7cc9178a983187cb74523d83362bfe1ed83cc95db14f410d923c954f1ec410f87d1154e5304bae87cb15fe601456a8aed13b215f4875936b12ee25d44bf8183118e24944a185bf0cee05ccb1e912114b14876875897f128625d44928977118e15f49b586770b7e05740b991212439601e3d8879b0fb2211c4bb874b125a438cbc8c4e90e692bfe06e87d101b21f2c33694c1154e1e7457f861b300a2b548758977118e5e42c02d75d154e01c4037961d30070fa48c1580191a25fc2bffc7d30bed5ff6567873f158d5fee27d935e9d3b01cc0368e9d0dc63a82bfcd59b27922662bfbc61f22755fd609081150b395fce4da848f0e8a2712bf8c34907752a162d68489091e2a143a28ac6afdf25fcafd575d8c5a530410f8aa70fa21e743e58ad92eba18dc56190eb12ee247446394a11576186cbc8d79102722a762d68489091e2a743a28b18af2344849e48a58a53b231c1a491ef224225a401f813b0dc2115c94e8018aebb1f4455394c10f962b5456c862d043e1ec43ce87d912ee231c4688ac327925cf4890814315422b5456c862d00e201bc30d86130306066cb9e834907760fa4b0e54dd8e222b3aa60c7cb2981287e3948a1ea983087c3e88a1301ba03643368a350c6e53741d294c0a9bb087c3e88a13146a18dc55394a729ba47dc4bf89432b83087c5098a350c6e) (ReplayFast.packedGroup 6 0x500622985fb09e13dbe7b785b71ed54f76a119138a70f114c29a84a69c932ea48908bb692db25b4be08e48a667022c0448ed6818f0bfc06348b3843a0b4445948b19d623aac4588eae934b269439c4209839a4b6c1048160a5b705cc75952bd91ee217a94ec10503c2085a936d69d03c2070291fc12d2f1d48be0288158a42f041410b51f98a92118425e51b5a6c6129c8d2c01122f3005c8cb47598e861d628b7c53f0a6619d23afc53f0ebd459e0a194b6a2cb03cc91a807aa2af017c8f38264a2a314b42af50d780be0992357c3d706e912ee35784bb0e09414e0ab8b249247248c2d1504f8a96141273ac7af1ce9412e3138528a0931ab438050358c82219a7eac40308813dfe1ee8f7e9f3b140c3084f89873e45ba7bfc39f260d3d2602f88e09e5f14649ee4ee78cb65d8a422c84522c53b162fd8fe09d3b1b8c36d90bc9ccf0becac14e6583be024408691b495ef06dc9994ac383c6469254ec065247d2a1607d832f0abe24644614a59807a045c0788a2b83165ee403c4a1d821201b40f8926c938314d422984a4934b0b3411b8734884f10c421387f69333076c95e496d82f205dc79748eb8e524dd2441c7290d4e56e23a9c6a70e6d18e6c0088e68777186cab4434d869a0eec39497fc8b031eb499243bb869a26eca5f8ad3142616041a580dd01b201c403783bb104218e420288170cce0e74bf4834715961ed4a2381431542187c3a948378912509231cc5811042009c00d81592a26536a1ddc21f069a26eca5f8ad3142616041a58a65295e290c1a483bb027247b4b7a87b50c710eeea578a43069229944dd821f03fe032c06c8ad301b601c403685f70c521d4c1f4841d2802239c11d88d1055a0eec0c195172d391d4e038806f073a1e94542463987d25fa4565463581b2032ca7745bb87c22bda2dac4d9055d115e1f496be887f20841f6c7ad29b50d362da80d901ba0d34333862d297e087c2c0843f0bee161c30d834b295e115c5038a7d14721edc1f68489091e20dc52f445783fe115c51885b9a3f243aa22bc1ff00e201bc03685b914aa26942d6813908ad16e60ff90eb0f6e25dc4c09609118e23b4190914f07d20e741a3836706ca04e411d97130b5916d606c80dd069a199ca5f85810bee186c4d594af0b7626b222bd12122ae232a21fc581074a528a1a6c581285a16041a68753043e18bc1a580d9019601bc036821711d610fc33981ff14d2187ca578a392866298c2f98a7d0f6e21cc1f6817902e6134c732443f843e0d2c2c0834d0ea6032c06c821711d610fca578a390b6a115c2f9943314c516d6039806f00da395c2db8e7888af266c10f862f14d2032c06c8217133218d4039806f00c617dc53e861b21d61edc43983ed12ee05d424788c71f0629c48f785b1047a4a7221fc34d0196036410b8999043e0d2c2c0875311d618bc31c807300da009c00d843f0b7216dc0ae8e7902ea3d140ac85ab2096010451594af08ae03ccb0495e114a9115e039806d1cf2036c014807b1092212c44491a710ae062c92f8fd5206a06ac1668ee7059e026221fc34d0196036410b807300de3e0c2d885b500da395c7bf821f069616043a988eb133218d4031843f229e23a44728883044a05ec09f813b08ae01ec42491a704d209b405e84a127c1115e037822500da395c0398f8300c602dc05980f304d23df44538295105e3de422b8363107d10fe036806f0196036410b8e5700e63e0c2c0834b01ba036c03883e9060e586c40b85f70fda0e743d2834712da20b407a80f301d23e1c7be8ec5087e15ca4b6c6dd0dc23e2c4b684d9110a5bf42d648eb8c6a18e4039807100de01b44cb8a07295e07fc501899913823dfc7c18e5711d616d42d8841d08460fa41f5921701e6586c1ce882d14620d1ca8649c183fe265c31a863900e601b40318027003616dc73c94ab02ea23ac7a2841d084605642d583eb01e6412c8e58041245d2666039807100de3dec2db902a91d701cc03688e711d223ac48e8979128643ac51885f30fce283c89597e30cf921ce3db91ec8ea7087c2c094af135a0d3431789bd1356187c2dd881d0f521fdc1f3867b934e1d0c4e645bb93a617dc3db83ed09125fca1f6c7d323da17dc09c93d8869b160410f80d9019601bc03694bf069a274c4d587b721d650b4a57897712ea085c4d889ad118e2494ae091ed23de487402485f70b320524436887310ea213c03c8e7d12de399a1a6d4bf0b02087c06c80cb00e601c4037806d00c617dc1f6834d134650b4a578a7d042e412452a81ff027216acaf08f891cfa40bc829904f224203cc2d9815d0b76010422788c5044a4f821a6c3ed21d61edc4bb88c7043e0364065807300e201b4a1694af042e394409c85ab23da28e44cc81ff2b820d9c1b48e7d205e414c827834d089e3e621f6c21f297e0364065807300e201bc03680631462265c87587b7285a52bc4ba897f1302281c10b8a03128623b40ff8e512c1210747c4867b1cfa40bc82985ab05fa03cc1f685b302ba14bc8278863044a010496d45818696087c039807100de287456190eb12ea43b42c08a350c6e47c442383e90e960e743d18709138228922c0ca1d15860d2c52c8753043e1f4c06e80d90cda17dc2c090eb130223b43db807100de27641d28a7f229e0fa41ce87a5068e2a74a234753843e43ac4c088ed01ba))) (q (ReplayFast.packedGroup 6 0x466413458cf88a6139425386dd1d81622e75880fb007e01ec42491a731163ab4c66c2fb2a41622e75880fb007e01ec42488f90a56628476185530a9a3afc75d808d138216bc2db8ea5247e0e347538eb503aa622ac65c10527f2390cc64c03f318d287629d8a1d1d7d631e07a807a8e2b1c5425358c589b63adc2278ec30eb21ddc758829730dd630e75898c185423acac5fc0fb0f061582c5ec2d1065d62ee1c28eb2b0df1b64c378b2b0e2b255438a58b9adca3ae2c5bc1df1d5162d61bf8eb2a32f01a44359197121a005c278551981165462c57d8af316703ecc58c3092b45287629a852f1d763af404a8a1cb0ff1b6c98a987eb15f390cc56c29b1d6562ae1c08eb28deb3af436982fb262a2c2c03a83211aea218429785330a623ae47618ebf00e6629c754811125c63ad44b08ea503de1bd298ac003001e4c52c53c1e50a9e01cc3788ec116161d94c5380e4b15302342968860b14f041472186fb1d5a1b4cc538eb509823adcb8c919d26991bd625984b916161bd436980732e32469c424807b007205c40989772b14f12e42a798a590224f6a99ec1c91aea4b3c75a81d503b23a9c752860d025a46241089483100e557a4a9c7f90cd91d663bd82ff01f64cf419786d90a5e254c4ad875892a71dec17f80fb267a0cbc36c89530e8e1c5299ec2ff267a22e2c50ceb105fe03ecad18ead3142628e1418eb2b1433ac4c508ec105fe03ec755803f00f6212499ec9052679628617f80fb2b463ab4c4fc2911d6562762e58ebeb137526475c5899854e3acac4bc6e3089e14f425655d3a7665fc245fd1b90ddf10640e788be87830f041f391388dd71bbc375503387ce028c0e34b418ce640ca59ecb3d16821d245af4b3d8e8e1d1459e45cdaba6327a2e2c5cd0b8a1e9ac4acda505ae35da8eec0f123b9447e1ec911eb1271d145e758918bbe1e9ac47c62b0a515de630f9778b11b18ac290588b85fa2a72a4ac0f5292a4542c44c17702cd621e07b91d2b10b113c59558839c8238d43718dfab103017c24e582d80b21eac3d6845b305945462849150a3cf1eac3d6802123cd61fe18488609beb37d436d86dd1c6d37d66fe86d91be94806900855eb0fb23f4a84987b802a129288fd11f03d20f2a8acc57922b217f206bc66b01ae039221ac683021a10d40f28216aa8f07fcaa386769643055c5904b0ba89a2c2ac2fc27b05612c861f286292d412c2e96f985f16422c443888b0a96432c84c2f58798c4e1254be857998c4a49fa590c70f0e262c8206bc0d701a602540489798af4b1fb43f7969ea4970f54bd250398076492cb5f4b3396661cfca268b169f5f40e40bb8faeade70d24b79587781aa034c3f7881d2f4a1052c3ac3572f4961ce049809106ae447ac2fd44d30bd61c61478704ab0f1e7cac3586f9d561b0c75b586d8cda61ae30c8616acc3024c048840b2cc1617ec3492df30da617c385986ab0db1c2c593986b903a5912c34d2df01aa035c3b7809501261ce2c33c893121a13c2c32c09501261ceac31c7cf04f61c143d1839496130f541e743d7812602441eb8b08b0c31ab43d3585f962e1c34599585da5c21ce2c2dc72b2c8954be31384952a5e192ac2cc3d905c60c441e881e901c9572624184f70a4d126e24d95c88d571aac127864ab0af0fbc31c977eb0ab153495d580f8f521eb43d78c4d301e33aac29c62d279556b63ca8793097256b2c28d72f18821c446214163822a076c0b1584f8c1a4432c26c0f501e6383ac25d2550e01059608a81648447086c1118364b093086c13658478a96154c39a5845833658f2c21c07d24962702c20cb91307f1cfc5cc583d8e7e339ac1dc2c5159960e639f8b4cb06f1d1c66a583584360bec13558339ae260c614e8d62b05f492c03e4cbfb05e32fc3a08d2cb05f1d1439f8cc0b05b146c24e582b81de270428694d6b0531fc43d587f30f5a116ca45849d0c1a5b32c13c1d92f0d609666e873f19b5608e08582f4b04303d4914581f8e821582c0ec2291e9132ce39f87411965606e2869496b0331eac3d487ad19d1605e3888b8e99d3338c675870d19d1605639f8d3eb0271eac3d698130e221c4c66f58138f561eb4670870f19cd604609c87f10fe65a82c07c14317315d4e08081c696f72decba98b8a818f03ec063580d8f9e0e72c05c6ad0e6d60263b08736b00f13a49a453258f5a0f9c99252cb86924b2ac02c41302e14db641083df080a4db2c00c7612b195f26be48036afab154cbea56458f8a5912ad0c4fb2b41198e3e48663102d5e7e0f5979eafff1f1c3b08700affb163423357f98f562bdabfac5ef09395fce07980f701f639eabf1c1d30396395abe1c673040d5f0603280f305f2219a8ddc41905fa46eaa7bc63329ed44ce3db862f226524a63dd892910015ee62bb87bb23e218dc494578f808603ac04c87492a65524e22884ed292611dabbbc04f2f855d7631485acaeab0e84983573d81260c64bec57358fe61fc40e05719860e09bab7ec79d2ea95bee17d96f58dba46d2b74c6dd060e49127fbc08b01123fdaad1c53d2b45538602084510a1e5384b5fc0e900f55a561d2827b055559f631990ed12565bec3fe52d1a5a21dba45fc207113622faae0c03b0131560e08e8162aad304740c5551787c2070aa11d423059954362a5860d291553be2fc854b2915536e0e6817700ed) (q (ReplayFast.packedGroup 6 0x57a440896990ec23afc09899011d4a5fac75c4209804e3ab492e8ebd06023abc17d8eb1060e3ad41848ec3016e0bdc08980131aea154c75f990d30ce2b0c20a835b1d52105c214872f0ce65db41c882091d49619e1848ec30a9a3aec2a88eb908a6154c75f83011d5e0c1c75a80c502260ecc1e38ea70bf6619ca40590d86121d9c761525d86123b0c009854724b95a664069698b20b07741c08eb4a477074491d58ff8db60c2413588af1232238cc8258f1861216dc37198f0b1a314cc29e85391d7a3ae475d809512c9236e3fc8ea9039a039c0648eb1002601d40bb81111d660dfc75a98ff08320fdc46d91df05066432c60c5330616472aac2c6dd054e3b02aa1c31323d5542645791a712062124253800900f94a6ea8484a4a32b46648e14013aa863af4c5b91950a623afc00995851c85004e009929aa32b550c75e9195316f03d407c98b6a32b004c75c9195099e390a9f2c7311d5d46f62ae843b122146569f291951d5a0c1c75a9921324646f29f2c0131d72465475681c9099a13047608eb730fe01047618a9d252f022c04699171d5d004e8ca8ead00263a940f68eb5060e550c75e81e11d5203e494b8e430a5e20b43718ec32a863af40098ea503c23aa407c852f03ce3a9c04481c9232a3ab403481ed1d6a0c1c4a2890f03de3afc33992971c86157428388671272038406f86d30ede1fe432385f90bf63aec54e948b00823ada94bd5431d7a14bc0098ea503ce3a9c04481c9232a3ab403481e11d5203e40f68eb5060e472c8e392968027550c75e852f232a3ab403481c900263aa407c98c10b6e3afc0f881eb1d6a3a9c9f283070112472c8d791c702ee390c94bc4e509b63b0494b8eb6b183550c75e80131d5203e429791951d5a01a40e499251d6a07a4753808931a263048e591c7095563068ca8ead05f63ac4aa18ebd00263aa429780f926866302c68d5431d7a004c754852f01f24d0c721919531a23ab2c92d5431d7a004c754852f01f24d0c72191951d5a0c1ca6298d18dba6342009d5431d7a14bc8ca8ead0026077c0f281e31c863a9c75f8eb501ea16dc4bd58c1b182390aaa1d54309c2390ac8ed8991c85550eaa196e989be3b02aa1d1951d5a6474aa180f11d52078475281e51d7e078c75a99150dba16dcb7480172389550ec8e91951d5a07242638eb90dba46d41838eb53242550cc91d19f00fd64860f181ed1d5205dc752587f861261fac8fc6ad0e621c02c8ec0b92b0a647c75f5585a32a3ab40e481ef03e2079475295851d69645e3988ebaab0b561475451958392465475498f503be07940f18e431d4e3afc75a80891d660a241418eb11d5603cc17e803f322e6472c8fc53b322946568ca9908b23b3af42638eb90a762a728cad195323705dcc6a590781ee03ccc5bcea931ea390aaa1c1c903da07a40f88ea527ca550c75f534f85fe641a941c0f300fd4656c518eab269e6314721803f01e601e44248875237a3acc14883851d823a949419195316e3a9a8dec1e303da07a475491bd1d496466c5a8eb4b22f14c454e5915898e3ae2c89d8e91d7164462db84aab21f05dcc84d8c51c854d3ec858eb0a32b642c8ca51bda49e3a9a8cad90f1d86390c0788eb50392038406f8eb105fa10648ca91bd0ff2237c460934f23720ecc16790f70ede3abc37d83b71d7222c4753990903d63afac87ce4301e23ad4c858eb10ef2260c45e98a323be64369188eaab2170a24759519581e210648ca83f6b21303c40e485b70a76219417e82811d61641e3bc8332a5ab01042608eb6a52301cc58580e527ce0bdc18d83111d5e3ab47588221252209ac45788e325a96416184852b0a9e150c2a4875d1d7e3af475d80f5315218ec2b0590381ea2a72c80c551097963fe17e830b1d623b0c087854724a9562636e9588b1fb042c93a58fb8a5a114427644d189a23b02c37ceb7089e61bac7cc28b05263ac43ac8ec0b1ef0a2c22058f5802663161478eb28027004c94dc4cf1d71004e94d8ebf09b63adcc628ead31323b04585810500da1b74227853b094e24048e391991226470c757831900263a940f092752fb2153475e8ebb31823ac4136c0fb0f064542009cead31323b0436e84db1d6e113c94d8ebf0a76129c480919911fe1bcc136801313316316c4c8ec109c2133c75e98c51d7162f61518eb292ab255438c529196161b7436d8eb925223b0aa62c1d900ce53148e591db23c6004c13554c5801a003ca6251238ef603ec17b831b062e3ab475798af1d56470c89198bcb1e70bdc1878ead044263c6135887b28fd577e3bd95deb1df63bc752576b825e5daac77c38d1d6949360838e43007e043c75e80e7018a14b429785310a663aec75c8ebf1d86176c8fc86fb249a3ab2c76d2cf1d8563ae2ed8ebea47714c491d58e9898e3af2c73c1f110221cc4c36866eb1cb62b475558e3ab126386369876eb1bf01b408380e4b1bb073c17e8944b1b7022c18191cab14f14bc29685310a663ae475d8ebf1d8602548fc97d5314e3ac28ced19d04dd497617d83011d62497475758d98a8e2044341866cb1af09a48ce807ea71b117c9c658d59d660e14752529b80da041426d81e51d6e133c2708eb91d7a113c29784e51d822c2cc62855301ca0bdc18c831d1d5e4a6c75658d383de05c2c68d8991d81633e10d82fb0a9a3aec29798cf1202) (ReplayFast.packedGroup 6 0x21ec75a88b3016a030c0ed81cd03a63afc7548ea7026604d42ee8ead0b9212f4471932d1d7a4fe476184c925223b02471c4cb1d62082401980131aea12f4369932d04de3b0c457877b1232238c2b0875d0ce2254a2eec31b0bb922ce43d8eb504f23a9410481130066009c0b481610b5e133c25e8e430da605dc2638ea91d663af4c5b98a70dda0dfc756487b84f23a9410481130066009c0ec947302c216bc25e86d3099e390c0bb84c71d523af4c5398b70dda09ec75646eda62a46c2265c2791d4a019c104811300661bb41878311061a3ab475a8eaf03b2022c26591cb316e63a237bc87b23851bb613c8ea50412044c013802d00260394c6f80e70216390c7548177039a05848d786f300063cd22eec02d004e004c07282791d4a00cc6ba81db039a074c75f8ea91d4e4d4c09986f70b9212f22edd90b1d59138e2968ec324ba3aea268c10b1d5205dc8d044cb90f2478c0b492a723850aee44691e3044209a213cc5dd04f23b0c18e8ead05760f4e18c925f1d5d0aee2ee82791d860c74756812d1d4e0c7c75a83191d5e0edc1108209263d09e62ee82791d620c341878eaf1d5a0aec45383d30da6470a1e9c2bb114e177413c8eb1061e3ab41868eaf0442626c2ee82791d620c3c756806922f204b4753808904120aecc8b8863316e3af41888eb5061a3abc1db812f07a61d2c0718033097a44a49b284c91d7e3b043fd86db18f50aee0968ea70bba09e475883111d6a0c3475783b7061e3ab41108209057509e62688eb909963ab42ee80e3006609e42e784bc89a3132c75684d11c8601940968ea70bba0c6c75a83151d5e641c089853d262d13460968ea70bba132c756831b1d6a0c5475783b71d6a63d47548419320e22cc1428eaa8997641c8bc812d1d4e02242658ebf0a7e138c72186ed1d72176c36d84d08bb7641c2ed46edb20e1b8c2edd49d31c9138e8bc812d1d4e0224104919122f204b4753808904122a74c3f80411d82130c75b44cb8412138c299853d322e3af475c86d3097e132c75b8e43233a4d32271c069320e45e42ee812d1d4e0224098812f041200cc43488c123321bb475a85db1c8663d475489830ef21dec76084e31d79176e8bc812d1d4e022410485dd01c600cc2ed91919d72218637191b08bb7176c25e86d310c11bb607180cf062e3abc11094990dda3ae28bcc5dd01c6033c0968ea7026204bc1048033004e00b405a80c303ae072c0ea8ebf1d523ad497198f506363b0c7218ead0dda568c75c46ed802635d494885db1d821bb425e495db1ea568c72145dd8bba1d7ec558eb48bbf14ac2a885530a9a3ae475f94011d751776c5d8ead00d204b47538089041207543af893b0bba14ac2a885530a9a21ac75c8ebf1d762434a0045dd8ebe24ec0968ea703aa62ec7568089026204bc10480131aea177c369932d1d72257475785dd0e623afc75d853b0bf6465a4aec20904424c822eec72f0e621d843d387cd30da17722efc75f127604b475398bb1d5a04c4097803322f2177cc308eba8bbf00cc3af85df27ca3ae449d812d1d4e022410481d531763ab4034812f026245e4435890d08a601a40098d7509e217e42ee87a70e5e46422eec80b0bba19ba2efc75f127604b4753808904120754c5d8ead00d200cc097813122f221ac486895d111e044c6ba8ebf31223aec2fd9481076e3abc39787a709e2114c75c85df32016246753986180d21cc48c8d1911d5d45e66ba91791d7e14ec29b8eb91d7664043969890a2f335d49f28eb922f214d475d53e58bb664024aec75f127604b475381d531763ab40348089026204bc1048d7510ce257475f93e50a5e14b475c8ebb0bb64cb48fc53e5825e04c43af812d1d4e0754044820931763ab4034893b10ce14ac4ae8ebf115635d4c748eb90a6a3aec8bc86d323864f928bcc76f0e5a202c3d3495d8a6214ecc89493b804e00b400980e7316e03942a38ebc8ebf04b475381d531763ab41048113004e00b40098ec31276039cc5b80e51d7a150c2a28eb91d7e1b8c3fd917912ba1d7a8bcd8b71d7a151475f85411d7617ec447818a92773b0c0968ea703aa62ec756806901120824c3099172396471c49d85af0b9e3ae43719179095924ee0968ea7011208240ea98bb1d5a01a4c8b886b121a21a449d99211d7e648c37186db1d723b048fc84c91d76130c75e85fb2aca3adac91c7fb04121d7ac90d91700664c1475c98bb1d5a1b8c0968ea7011208240ea91b0b22f04bc096853f0a7a14e475f8eb91d7644a48fc58618f9e04c40978d7530c11bf629e98f91c86628414688350db23b0237bc6f70dfa1e9ac87c90709e16436a0398a0b0cf004c4cc816102d23afc2d7866d0d0e643c75455eb9d7a4fe40848ea91c8605dc03f42098412642c75882fd3231497601986fb0e5a0d6caf4990089df0f1c753434182d2446c4e042099d5a0c0475783071d6a0d041e38033005a009c00f96a304120c247618031002635d439784ef1d7e49742c895eb0bba04da92ec81131ce165433744ef9d5a0c0475783091d861cc475d83071d6a0d041e38ea70766009c92e8ebd018a044c2fd94811126243427884ef08a64fec214c4c11d710d0675682fb1d62004c01682f70412637c72183071d6a009ca058ea901ca497475e83011d5e0c2476180c5016e00cc0188d7522721cbc1a093ad06b6))))) (q (q (q (ReplayFast.packedGroup 6 0x67c75682bb1d7e063c75384cb1d72004c071826f011602347578ebb06321834761866f0e661b8caff83ac84df067c75682791d4a019c10491cb23c609bc1e98ec284df132c75c82090dc609ba0cfc2bb1d7e067c18a8eaf011608241878eb1320e09e4752806706363ad40ec886b121a0c1443488df239621e4071811300261bdc754841907ee23f44b192db051e390a1fbc1d90b5e19bc3fc83f6860b063c75384cb1d7217e430683051d751bdec7a8e43033e0c3c18d831d1d86038c06782bb1d7e063c75384cb1d72004c34398a10332085c75e910325de199a0cfc2bb1d7e09e47528209022613c40cf86f71d864a5c8ed81d932311bde37b88351c86132c75c990b3141067e37b82bb1d7e13c40c78ea709963ae413c8ea5041216bc0cf815f10ca3b0c41a8e4302ee3aa434388391d76023437e486584f23a940cf815f0dee155c15d8ebf09e2063c753813309963ae403382090226009c0168013252e154c4a2886701ca2124379986710221f2cbe683971d560a2414798cb0221067e37b82bb1d7e13c413c8ea50412044c0cf8e4331ea3aa40e688351d864a5c8d74835899663e475c419f89963ae413c8ea50b5e1bdc15d8ebf09e2063c7538209022620d48d781cd03b23aa475a868710c23b0c43280d1127619940cf8ac3314124ee15d8ebf0d0e004cac6821690cb16bc2658eb910c23b0c013802d321921862a998a49073152cc27483585763afc0c78ea70066004c04680031d7601e42a5860d0a0a214c3338507123219c42ae46f785763afc278818f1d4e09e475280670412009c01680131d7a4d442a28ea901ca07340848e4302ee1bdc2d786830cce183475d808d128a2124af546f789963ae4104886489e3009c016801301ce62dc07285451d790aee15d8ead09e20c6c13c8ea503b6132c75c85b7031e3a9c09a81330412044c6ba86f723b6022c0468eaf1d761ccc1c787a68def132c75c9907127625cc75886f71d8513c615d8ead09963ae4013802d002613c407398b7320e3af47589543061e3b0c4b986f78db20a3476044f19d6a13c42658eb9022609e475281db0b6e063c75381330412476c94b8ec3072e4f4c3e587fb15ad13c62658eb9022609e4752899910fe240c15d8ead03b616dc10482891d621294c83801123b50aee2788eb109963ae441a8ec30dc61bdc4b982ba8def132c75c82791d4a044c1868eaf0dee266241ac4f11d6209e475281db09963ae42db820902260c4c49d929723b513c6c8382bb84f23a940ed84cb1d7216dc10482710dc63b0c94b82791d4a08240ed84cb1d7216dc08991da84e34d8c8d284ac831f13c475a802d04e23ac40c780270026641c43080e5106a3ab413c84cb1d723a9441c852f143a0aea41cc089106a3ab413c8ea503a609c4758990710721b4c10491b089e309c42788eb084e309c476182791d4a074c04484cb1d7208240898027005a004c189893b10c20394c6f810b021e390c7548ebd02ee14bc8d7486184e23b0c13c8ea503a602242658eb900ce0824295854d0aa621ac75d8ebf1206114c2db84a490733ac40c788351d5a132c75c82791d4a009c016801309e23ad441c852b0a5e287415d80e490733ac42788eb5320e09c476182791d4a074c04484cb1d72082408991db0b6e177e9678ebe89e3063cc8382711d8620d475682791d4a074c04484cb1d72019c1048027005a004c430886310d225ec41c890711be16bc2db8eaf1d7e177c07287311d76114c27885f92e3e199c3fc868707ee1064754486189963ae413c8ea5004e00b4009852b0a5e039475e810905774fe472189611d51063ec8382711d8620d475682791d4a074c2658eb90412044c009831f06323ad475783b7057620e40c7853b0a5e17e475f8ebd0ed21a0c8f4427184e23ac4c83886084e344a407184cb1d7220d475686e304f23a940e9811300260c341888eaf1d6a0884c7983b731e216bc13888611d7e229cc5b888b1d7a552c0c7486189963ae429e82791d4a074c1048089106a2184756512989963ae429e88351d5a1b8c13c8ea503a6022410491b112e7132c75c82791d4a044c013802d0026039cc5b80e51d7a15142a08ebf12e63aea41ac4cb1d7209e47528113004e00b4009883501ce62dcc838ebd1d620c3c92a954324de15047618ebf051a3aec76086d912e520d60c1912904f23a940e9808909963ae410491791d863acc148828f1d82390c36c8834a2f3022413c8ea503a6082403381832252219c379886911be5f142658eb90226004c1ad91db133204dc2d78ebf0b2a154cc3386670ff220443438eb5072e3aa41fb828908323ac2894c4cb1d7209e47528027005a004c295853d0a7614bc7618ebf1d7a0c74bec926f01ca0d6c08481371c8616542c888db2e3d20e613c8ea50112074c089820900ce20e279ad8c51d5931ee3bd98ec92a70104c5b94950abe3aec28394768bbb213c03f44e3878e3aba265c2791d4a019c10484cb0a56153c2a485430aa23afc75d8ebd1d86076c04698b710d6246426084cd1d6e3b043bb915089971774379884f099e390c4a98ead09963ac4260934d1d6d132e01680131aea132c187896531a2138c75e4953899e390c2ee86f3109e21f48cc82091166254c75880b90995254e10488e390f601ea459d34b10f7001c13445dd84f23a9401980131aea) (q (ReplayFast.packedGroup 6 0x4c0ec8ea504d222bc8d38849269600240b885af26310d061a083151d5e0c747618279320e627c76087793146474c755434180e2004c1a08ebd236e3aec2a187591d71150e1a08ebd00e2004c2a180e516161324760475986823af403880130eb23afc2a280e516165ba241ac50709d91d661a08ebd00e25ba413c84d71c86004c58580e50a8e3b0c36c82ff2446132e2658eb2868301c413c832109ae390c009989f1d822c2c07288351d721d6476185530a9a3afc75d886131aa16dc1a089c1000a240c42998c6899764140ed8ea485770104a4a42799d62132c2ed82791616004c36d86dd1d863ae4189928e84f30aec26b8e4300e23ab413c88db1d560a5475948dbb09222c601f92468577176c4588ec309ae390c009830911b6496475782bb2386469c42488fd1d7214f441648fd89ae390c96a807a91b70c2458584d71c86004c071852b11b620b475c89650a9e152475e8ebf1d761ddcc5498ff03ae07741108ea71d6a3abc1e382e104363aaa46dc4d7057522c658584d71c86004c13783131d7a0394c5b852b0aa2153475c8ebb249224048cc9359007e3aac1408ead09ae5624721486585fe472a26bd8c3315a626476088b11d862c2c03688651d7a042400984d70a8603947558f3531323b043bc82f7320e63d475486db043609ac89291e305a222f47578983062e3ad2458d8991d822c2c03688651d7a042400984d70a860394c83832131ea3aa418c831f1d6a1064c5688b089af219475e810931323b0458598f51d5201b40098eb911b6135c761854701ca0c7418c831f1d5a3abc75a91c323c622f4abd98e489af3ae44328ebd31323b043bc98ad09ae61ba46dc10931323b04585806d00261b7436c8ead1d860c748f548659e6a6264760818f0026236c752886511c646cc75c48e385f614bc36e98bf1226471c8f192d891b70becc8398991d8263d475481cd099e3ae429796f490cf153418998de90cb63d4754818f0ce60fde9108ebe87a714bc94a429f9d723ab414f8eab10ca3b0cc59875907a50a7e17d806b316e14acc578ec30a9a154c75d8ebf011a0fdc8da8869128a1b748cc88491d82238c14f43f783a2076c7548ea531ea0fdc72189c11202240c8cc885311c5219619098cf3116390a41aceb10f06641c41a8227045e3aac8e98eae906b152475d854f1d7e15447619907031e218441a990890c3076c0ee98ee906b019404682ff0a56577c54e93fb0072116488b46fd8982172475b91f9099a010475d8ec132163ac43c194948def039c03d46f58aae0becc8380650da64c544a286f50a66145e76086f11d8513c6398808d1d750df60b885c70ba20df2265d8bd1d810fde0c78013060b16bc0b842bb9c8609e60788ea9320e3ac4c5b8ebd00263acc21c91be84df043caa1419f9d52390c0bb80b9018603140cf807123423ab20cfc26f0026067c189926e84df02545858ebb1d8214d42648eb8833f3aa47218eb1033e14ac00980e512c23ab41378eb511b61a0c75484191c86067c061852b002635d4336866b04f216bc753988910fa237c9408eaf0e5e518c1bd8eb284f314acaaf8ebb0a6a3ae437d876e84df3aa47218961041362d4756419f863a2584756418f9aea132c75c818f1d4e04cc09a819f0a7a14ec29a852f1d863afc75d8ebd0e5a1e9c40586832abd067e0c78ea704f23a941048113004e00b400982bb1d7e09bc18283f71d864a5c2a980e5033e3af49fc927702123aa47588e4302ee55220cfc30505763afc1fb8ec3252e13c4137819f1d5a132c75c82791d4a082408985171d5207349a1827111fa390cac292da8a2f0fdc76182bb1d7e067c7568209004e00b4c7a97d51c863ac428b89011206466442988b28a2f132c75c819f1d5a00b401383f71d860aec75f97d51d6263d47218e670da609e4752820900ce09bc18284f1252e494c009855301ca063c753803313823aec306933d0a090fde18282bb1d7e132c75c819f1d5a1b8c278826f04f23a941048271039a2574754430584de067c75684cb1d7209e47528209060a1bdc1fb8ec30dc6531475a8311062e3ac4757912323863af44578903282e625c75d85171d6d1bde137819f1d5a132c75c82791d4a044c05a99071d620c4c18681691d863abc43e86e323290fde13782791d4a0824089831f06323ad475781d924c50c1613782bb1d7e063c75382791d4a0824089860d1d76023418283f71d860c7c75a81d923b50fde0c78ea705763afc3068ebb0bf209bc0cf8ead09963ae4371941e860b09bc15d8ebf04f23a9408980b502d221dc483830484df067c75682bb1d7e132c75c80130b5e09bcc5b990709e23af475880e30d060c4c18686671d863abc37191c32a0a0c12137c4cb1d7209e475285af033e3ab415d8ebf031e3a9c013802d04de07340ec8ea91d6a63d434388611c863b0c1fb93511d7a62cc7589407085a52421fbc68701c6066488643d3b23a3b02137c6f71d6a16bc15d8ebf04de0f4c76192970aa62044c7083f68def132c75c82791d4a16bc0cf8ead00ce08241e98ec3252e472c8ef91e307ee1b74760956d11c60a7c75543f78412067c8d88eac853f0a7c72143d384de067c75684cb1d72082437191b109963ae40cf8ead0dc61d2c15d8ebf031e3a9c013802d0026022c04683ad1d5e3aec2a5860d01ca5c7c39995fe84df) (ReplayFast.packedGroup 6 0x5dc75493f905ca212413484d71c86001cc6342e5853e135c72182711d4a080c75981771d5210ac13c80e700ca35d48d38333128a074c0ed925f1d4e3afc75782e5078e06a495a97688667003c134420384f2039c2148eb10666105c10184a8866710a4758829f04e23a9413c80cf09ae390c00984350666074c0ed81cd1d4e3afc75493f90952212442991a71232132c75c98b31d86204420a925f09c5132e13c82711d4a073475493f903b63afc0e98ea7053e034406580c909ae390c0c78d7526a6132c75b89530f061dec28b8c7a8997017c22c8037043208b413585d90da64ab2254c27901ce135c03f8e4286670ccc13c443584e23a9413c80e709ae390c05d91a0885309c4752827901ce135c721810b1d5207348d0433381ce135c721806525550a7e1388ea51d6a076413c80e70196135c721818f053e3ab4214808b011a00347578ebb045e0ccc75b8f491d5610d49fc8ea902ee0dea21ac08d1d7609e40448ea7001a000c1388ea509ae155cc858111086a212443a94730b5e130475c89991d7e1a1c41c443589ae390c1c3c6f704f10dee0b0919f24610cce214800d000609c475281d904f2039c26b8e4306663ac40858ea902ee509c03c43338852023475d808b1d5e00341388ea504f2135c721833327f23aa420c9204866709e407380d11aea3acc1bd8387086a214442988c112320a447608783317e0ccc2af832f0ce2105c28382cf21ee530439984670f4d10d626b86071c8510a61388ea503b209e407384d71c8601944a28849112a10d421486071d6d10d61388ea503b209e426b8e431d7a4fe40878ea91d6210648ee442984e23a940ec84d71c8609e407380cb0192063c6ba8eb306f60e1c1a08eab007e2a721a0c22727190a7e1388ea51d6a076413c80e709ae390ca8182711d4a3ad40ec827901ce135c72181771d52042c75885df0006003c984934a84e309e407384d71c86019431a85af053e042c754827111f210a41a0991b1d663ab41c085cf1d6a3ae40e783072b150d062148271234e09e414f863501ce034406784d71c8635d43e898bb1d5a0d0c92f83411d5e0d5c21a8309060e3b0c75a872f08161e9cc7185d71d7110d6c5d8ead04e2469c92f8eaf04f20a7c1a183410c6a1f44214810b1d52039c26b8e4300ca4c2c1348eab001e0a544a2958f039613ba214c279053e043c75e86350a5e14c4c758eb8868362ec7568271234e497c757893504f20a7c0858ea9021e3af431a85af01ce135c72182e11d56086c985956d249a03041848eb51d865da440887f91d7e0c16339864884e30a7c2ed884904f20a7c0858ea9021e3af431a85af0b9e172c75c8ebf0a5e074413883070ebd0a7e31a84351d6262ec75682fb0c6a16bc14f884911f2469c18284f104d6005c25443058c6a16bc14f884911f23ac4c5d8ead05f6469c75e852f094a005c134429f9d6262ec75686350b5e627417d84d71c8609e429d827103a23aa49fc98c71166002498c88ae84e309e407384d71c86019413884f11d7a494c00198c684f30a7c75c842904f2153c2658ebe84f310a42a18ebd053e3ae403983411d5a09e426b8e4300260c1475281d903a6076c0e68eb51d4e3afc75493e701224b8c7578ec30ef6480c34392988c6b063c0098170886b173c75c44298a863af421a827906823ab417d84d71c86641c2148eb70082181c54e8849001e469c13444298c6a3abc0498435053e3ae4039827906823ab417d84d71c86641c03280130852472c0468ebb0a92039418c8ec30dea1b4c98a46f5853e3ae41a08ead09860eb436d8ec08c6b10d413c83411d5a0bec26b8e43320e019404591cb0853135c72185431d7a477c3038eb7053e10a2303c041318d150e14f9914886b0a7c75c84351d7e14c4c744435853e3ae426085c91d6e63a426b8e430082030c14f8eb904f20d04756852d318e3aec42486f523f10c1614f8eb9031e004c8d9429f831e004c14f80c306090a7e14f8ebd09ae390c13c990706823ab417d84f110590fde0c780130b5e057c3ac430587ee0c141fb806f0a8614d421a8eba8a870a7c75e827906823ab417d990704e213c636e96e8886b0a7c75e8013236e0a7c75e827906823ab417d84d71c86641cad18ec32dd20c6436e8eaf238622bc8d38903109212a4004934a87ef0a7c75e827906823ab417d84d71c86641c7528eb307ee1b4c2788ec32dd22c2c41692230a763aec75f819f0d1610d42a18eb50c6a4b8a2a1d7191156469c379884928e600149a54435853e3af434585af221e20e43038435038913c626b8e4304f20d0475682fb320e568a1fbc27906823ab417d990707ee3b0c371853d075a46c21fbc29f1d7a09e41a08ead05f6135c72196e90dba488c75d87311d5e470c8d38849269a134c75b429f893e09e41a08ead05f6135c7219907002662cc14f852f1d8620b436983f71d5e024c18c80e500de3a942a184f10bbf01948e58a9d23c621ea2a1c1d90bbe3ad21fbc3411d5a135c721827905f614bcc83882d0da662cc761849f053e063c2a18eb5063e236c2ef8ea52602024475381d707ed177e0ed85de91b70d047568221011614bc26b8e4304f20becc83806510c1150e1a08ead0442022c29784d71c8609e417d990700ca150c430d54123951d660b88ea48a8714bc26b8e4304f20d0475682fb031e))) (q (ReplayFast.packedGroup 6 0x9f411c8eb70ba93dc629793429e6b073410245d58fa20d5c408831f0aa60e64ab892d10baa05643d786ea9ceb119c2828e752c213b0e0e1951729d13b0630f86252af13afe40881f1063e154c97193e701224b94a8b943f0c3e47a252cc17914b13af63d1835b06b25b2a3c8c69d0f7a1e423b5c7c70caa1dac4094ebb8e1e1ed48ea4eb99042111422197d510293ade1b793f09d6b209ca3444ad8a7616dc2564eb38d8601f4a6f84789d6315042824eaf8a6e4fca756d8c70a5e5362755c1c300aa0702754c05b00ae0712753d35513813a9639d82f31d431534a464d3b99ea34ea328c6512ef1390e01a82cd063255726bac6b509dd20f6c42853d1079344e02380eb27da062a678c3c7241532c616283d905e50b960a982e498f70e941cb4493afb659bc9bb84932d6d0f8e1f1835306e930be9c4912697f71fb42944b8587ce070225cc4b916db09ecada497b8e7e349a41cc7db02f622144bf45d987c6094cbaa45d787ba0d3c7bf839f23ea110a172c25f05c912c604a8071063a58fa1c1c0950a96501213cc62f284108c62b5910a845f12c4118875f11fa50b441c94d30bee1eb413c818309d22194bde8b252eba18a42ec84db0912123c1c1948b045e15340cb85d6905b3ed47af81751d25175e72581f5086e1cdc15a85d7105a25ec324c64921ba1de4850497b90f61804499892d11ae24fc33b8c6d26de30ea43dccbb0e8a346a324c7770ef6428a2ebc87b12f6258c32485d7143b18bc686497b8ee61e043be90a490f721ec4b189658e821cfc65c487b8c92175c9e28cb31a19192631f86330c9112c6118839327a6224c0ef98f7070508c604a88650726049c1f0875f034606ac22287eb1042557c25887d127a64f5411883570d021184ace805d12c912c60d184b10ebe0f8422288210726110418781271072534c04a80710bee05542d5827b04e60d0c8fc887b006d25ce67886371a25258e68a96f91a4d09e63af827892770f54222427984f220e4a6983e1034606ac22288211276055402e955f12c61a044b2c4c7311d258e43293d50bed24ee1f0827903461114410839308820c3c258812710720254038827b04e60d0c01b88e108c221ee27385410ae61dbcaae44b18726068cc7b427984f202541c980712f7a0f84c7b81df041e06941458277050a03942a682f510f6065c11742798ebe0e0c44993d3072e1f2c5bd84e91072534c3af838311260e5c3e787b110ca4f4c2fb86290b5a12242478279030612c49c8893b170108be41c94d30ebe224c9e985f70c5208ba49dc83929a62e0c49d8383012a0e4c0388b7f04ee57ec4ba90ed2be62e14a16854b01ca0f841a1844292770e0c3af883929a6060c04a84e9072601c443297bd0fd61fb4410822f003e00cc1ad95e92ee60e5c2fb8b7b0f6216b4244848f096209e49c8893a84f309e44aecb9912a71d045b2493b96fa243639f8b8084f324bc4bc87d504f224063a08cc289632db45b78b7516ba156c617422f8ebe20e4a69839300e221948c48357159a4f4c11785f70b5a124447043838ebe20e4a6980e103be0f8422287ed012a0e4c0388865085252342d685f707064f4c2588681015641aa47ec1eb2dd5236e0f5918891270d5c9f1483990720e4c03897bd03be09dc1398293050e025410781a5034603942a695d110f6065c27f803709b2018243dd0f70e6d21963ce87a5072d20e61c9828d088120b67e78ea102ea3dc23afc82707c24eba3acc82529a6595414684428dfb1accab9434180e20d0237ac3012a311abe2be93a48c9332c43a28cf68c6b0f949c945df8a061cd22c0c3db0b01176e23688448bb3134cbae4581a7921604b9645d79a621cfc69c4581af3e5aca2a1c74717f5145e0f8866c89e30b1439d44ef89f61cea160c24d0581138e1ed858089af1e8c3cd839489a314c40ee894489970c7ca0444a981ee219221ac53101de14342fd818b1126223c486885b09d6002404d44298fda5e8a1fbc0f926050e1e1ee8f8887073cbc273429f80b2238213ccb951732519c5c742718ede153439d419f811e0f6c0cf420381e25faa0cfc0ab2d51063e27a934882cf146ca12401382ce3ab41388ea509ae390c1018ea902ee067c13c80e7031e004c14f8eb105f20bf47578eb5045e01fc104884923523a9a14fc1670bb508261e38b1f2312187c81941679d66067c17d8eb105463b041388ea509ae390c1018ea902ee09e407382091d5648c442491a710ea0c1c75a80c5018203446ba838306f2059cc2495890b5e1b4cc5c4209833e0bec14a8eb08407067c13c810b1d620bf475a82fb0411067e10180c304e23a9413c80e709ae390c14f8ead09a2080c14f8ead070e14c475f8557033e3ae413c80cb09ae04442e498a6870f09c4752827909ae390c75e93f9021e3aa44b08eb0853f067c75c98e9033e3ae426b8e430a6214cc75f8ec30df61bf20cfc2711d4a09e426b852f0a7a14ec75e93f91d86067c75f420384063ab4c5a829e85cb0d443574269839a4772101c2031d56086c98482031d56135c721803f070d080e1388ea504f2032c26b8e43031e080c0bb8ea927f20b9442486071d6e09a445791e312060fdc045808d1d5e607475d43f789ae390c13c82711d4a05dc75493f90c0e3adc073806523960fdc2608eb92582631a134c27904e23a9426b8e430406) (q (ReplayFast.packedGroup 6 0x3312b2ac7350e760c64a115531892a189ca98563f8066009ca8c92b72ea9570e28689588407432c85e853b217a41148638fb904063a5a618c7ef038130a604895c2984f309c6148c30818f14cc06356278fd61fcc22556219a3a18cc697529bb0fa004494d503781f603e481b4edf810e023476f55ff8c12152c23355fb81a60f5c20a55eb8a7a12aa3aec53305fe1dec3ae55e990ee23cc23b5573a1d216b29aed5732f9146be0e6811502e6273c8d751c980d614f48e448d983aa4d741db88d9111606323b6c81f0ed9577e3d395d98b2a164c01b51ad883246b2930d26111f5573e299877b0ac1509e3539427232d57263939644ab8313c42a69380ab7731c464e94eb1a8956d66968d010c6e3512a02c2ad05660e14a0255ad8d6a0b0c39b55a387b20b14178518f82ea463aaccc595026d4d6e99e935b26714a160499598a46b0224942490b8112242a61fc0f3246a4d32614cc3f0c7e30a2aced6751a61565e89a96c32795510ea2187d4a5db1eb49764e9da19e3a7483c558b98021cfc60455898a0255c2ac2c5332bbd560e6a68d4f0e1a351aac0d06b2f8d55e66038c090e1a3002ab8c6190c9a1852ab6c5352181559e40a97d5102d552e88d9294aa9300f4078817900f1550e04582f92395550696e8041305d3bfe04580871dfd496e9a1925b13813ae6a168405073e3ae2a8cc3a116494a1e94395c4aa171e7c3d18700aa0b54146638749180154163a39892aa0708ec8f754e985861ad4bdd54e78f96193cabb430183060c02a6fc7b90c662002a6ccd1d0e7e34928a1d1432771534e39f887aa99b1cfc62e54b7884658244738789296d53162278eaca98313a415a92d2a977321439f8c8688af24fc47381ff08ae453a31cc82b113e090a22bc4570ced0c0631c841c84430c0411082b8a92b15342825481ac4e17fa177c08f05dd51ce18f841499931d0439f8cc8a8c71e8c3d0944582da04da62bcc5718b21d146384c578e7e1d0462b54278eca4d22a10c86506364972a0fc73f1145505e1238255006d502648e943ca763107447388e9118e25e49d8517fa2fe50f2a02d06b026d3ec67dc8f910d863ec2a00cf4b21be3e2a7b9c73f184139b67f48fd31fbe3dcc4b08e6ca75f58849d753fb8d4e1c9cadc53f9851e0e729f9cb5f0e7e2d8a9f6c7330f4d0c0e183830320cd4f9611d95bca78b1d146a253a183064e829d7c3ef2fe14ea62be863f0b7934a667a8d2881d7072c07551b3821a46ca9d2c1ff23f930be12d8c2e94b3072c52c53a383e263629c9c53b32214e460e69888a7131eecb2b536d8e4a56b29b1c61b2b914d6604597c0a6a70f84aec489183aa22429a1c53529cd4cfe28498faa67b14bc96e4867812a219a999c1e1237d4c86313970ea63f2094c3b5257811e495a98dc3a526d94c6635697fea62b1a9cb4b530bb0266062981c03b2d7d2b0e1888ac289771f3425d4f2f8a823cba012c02f00494a9e3e992a68ed7207c3b553018c364e8a977c087266506860f381a0a5b701ac98d52d98a965e8296ac3db2d5119662c68658a5830d6cbb652bd8a665c0a418c06710614ad63da950aa51b007c9464025803a0092955c7af2ef54a9e3d994cca5331874b5a52978e6a1cec2a8959691fb183447e516180b64582075c0eb04094a560e99582a52314dc28486732aca5c848e0528f85a65702940c06703b221a237ec06f012608a4092805b006e44e40f683c30dfa05c2937c1e927cd498e212842f0fed46c618491b0a4bb1e74ac0525583ba1feca22525382aa053cab346238c4615ac2458520a3fb5dfc8fe9162a49b19d42fe855709d26232923c7b50fb149162bb93a8a46306bca945223874a440a90ec3e10686083c22551039042440a0dfc5770f6e1f64b38897712ea25fc48e8925128645cc89585bf243a19d402581cd02e6051c07c8871037d48162ba95cf10c909f613e8238a4071eec1f7920929762002249c729092547d6311927ea3e315e4a1e85ff02725bfa8f5c74d21e547a624591dd8e5256ea8eac27b2c39474e68b82f4a3872484bf751b38a8e132a375c0f70dd53ebe7d78e8c9d33411c7dd81771d31463e043806501d2463a8d8c53d0dc649128d2c6590a02039432ec65d2ef146863e58395300a0e628cbc73b0e6a465618c876ea323042c10b5179859608e2894c72729a5449e8138f9b02ee3a0a892c3a3260d448e3f087f68baf10142eb51039d72205a86ec34f2db9429632d90a38b1a4f2a850c52f0abd3f3e0238475257a026a761c06700ca05fa760d44322c520f6035883c9d7f135c3804e7587de47c2377c5cb247d1bae37789828bab1bac3f58e751d7e17541f083a51d851bae4088ec10baa0f842a986eb0a2e209c3fb4ec38686112a375c31f03e220447608ec30baa0f840e3812707f65e2473a8ebf01221f4437592cf267e518c1c4837909765e74028805b055d1bae18f81f110223b0476185d507c2071c09383fb2f1218349058e751d7e0244967933f0de21bacbbd83591f1248bc26f834302213e260aa85ab2d3539d69678725259e01cc0388811063e154c3e792d08bab0c7c0f888111d823b0c2a9841507b6066c0cb81c70cde55e42ea801b0bc629b40ac45d5a59e0c7c0f888111d823b0c20a819b2af2154c33783db038e0f1c0cb835701221ab4a32873b1cea5c6c294805d11c2) (ReplayFast.packedGroup 6 0x17bc36784211372179410f86cf0dbe274c1a6836113bd108636786df13a6203c36783b900e201bc4d889ab14e22b6410f85e9137643ac4c088ed12ea43b44bb892d123a4e6c4ca807100de018c31283e514f229944ec917d21e2281c32186410842468c1848a4a94f31894316918313b2193c8f889bc94e31b3c4d8821f077207d4538939b0bd226ea53ac1a32afd277e037807107260fa47e2925d13564aaca5489bb0f96587c4ec49b19f8a01bc038925d0ce2203c2cc86cf0dbe26ac95585f6901f1b3c36f83b9101e277c4d84a5f8e7e11da4dac2e3068926c61b0821f00e601c403789d3069a297c31689b10f661ed44ec89c907263f14408962c936344c43ec897712fe24744968943136227643c589bd0af255442368511249a26d24efc14500e201bc33885e913a626ec3db90eb0aee260447689df0c5a281c53c8a751497292c7cd4a7580f2213c44d899514ea030c1028a71083929e607880f32c1129d603c884f23be226ca0a841d14c707441024a0780e601bc0368e5f0b6e3a424efd0eb130223b44ba89250f6e19c42df8a71083a106c0e680f7040a226443c896e936301c40378ad92305203e36786df286a274a367c6df077201cc037806d004e006c367880f0b32056472594e30d0e17a44d88a3115a6050c7988f5d0b6e3d824d8c5e92cba01b4037801b004e16640ac8e4b03ea01c44ef480f8d9e0ee4038806f00da009c00d880f140e056472594e303ea17a44d88aa0940f1b3c3b949df942626c61c990eb07d24e5a407c6cf0dbe2adc3b9c5e50bde0d32367c07100de01b44ef89b1224e52ac503880f0d9e2aec038806f07265f9c1f487731559203e0378071072629d44d8806d00de298ca53880f295129d64d8806d00de298ca538a07295601c48938a711f5e460cbf38b290dc64b3c74c4a7180e201bc56c4a6986a25c42531ca630c5a281c4d894cb027252ac037807100da449c06e839324ba52a4bf397670f624aec9e491fb1d321b8c5704a6393be26c4a6586df14c617dc31294c914cb1ebc93f4a638c5a297e039807100de49749ea4a078dbe281c52f825b1625297e39f8b2e940f277c4d894cb29924c1a4d8c6df01b2032c10b89b1140e17a45694a078dbe277c4d88ab7164a04e40fa83b900e201bc1c983e9287245524d8c1f5077201c403789b093bf036406589df0bde085a4efc157299526c61c994a907d21ec49cc47738dc643c2372c15707ca5d743d283728dbf1caca2b46cf8f9652a21dcca7913be29e41dc80db019601c403686cf05620d1412b96b48d9f0ee4038806d055d194e34e96c4877329e436f8a7f07721b9441c8a7d0d9e1dcc3c5865314d2087c2f287db1362298c4bb897f123a24b44a1943d2d82454caca8139140e060c52f83e50c565d0a3b9c6df14fe20e453e86cf14ca1edc3eb897f12861b941dc8a750c9e29c42c3861b043e56541a68a5f09121dca53aca650f6e037406c8a690cce17bc4d88a632c0e47ec50381392a3128e6247931493bf1ca4b5a46cf8e2229d43e386ce8dcb0ee436f8a7f297e29f43728a650f92277c3888afa8dcb16bc36f8a7f0dca087c2f789b114c652bc1d08a39140e050c43946e58fa60ee433895010dc92bee3678a748dcb19c44d886e5069a055c7284a71843e29f453287b70fae25fc4a1959514be25dc48e8a63225644c423685572269277e36f8a7f0f1629a42f495010bca26c43ed8e5114c625dc09c940887730ee453e88398bda0ebc2fa834c87730ee453a87251071266e039807115f520e61dc8a750dbe29fc03893188d9f01cc038870b0e26529453843b98c5a1b7c53f83b90e961b3c10f881f0f96204a367c3b90e961ed438887d712ee24743e986710c5a1b3c532862f14d21b942c393cb13351dce0ab85ac8dcb19c42fb46cf81b2032c10b877287731ed438887d712ee24b448e86df14fe03641dc8a650f16179453485e914c626c4aa8943d2c0e087c09c804b140e1d0431883e514be18acb4e873f0306524c9b343b98b5e1ed438887d712fa25344bb891d11a218b436f8a7f0056009c367821f136220e42db86e50d361e3434e94af0f9629c451c95770f560fa41bc87a707720ad439d85ef0b2e1d0427d8a5e907320e42f78a6290731b7c53f881f0c4a20e452f963714e252843d58a0707ca49fa41cc6250ad61a64a5a81f5140e050c41c46cf8c5a1d043178a5f14d24f2c27d87a10b0e1cec531912b08da517c3a1873f13be29c417386ce93371d0452f47738dbe29fc06c80270f924d943c585e52a3a204c5348a630fda1fbca1e8139038246241e387368dbf01cc0378a790dbe087c3b98a65133618b43198a690b1a4f524cdca790dbe1dcc53285ed14fa1ecc3ec897521da5b0c4234773843e1eec31b94bf14fa211c3b991308dbf1b7c2f48a648dbf29e42fa8a7d0f661f644ba90ed2d6e29e42fa8a7d0f661f644ba90ed13363a7c53a8fa90dbe1ffa7d4c3e90e4a5fa274fc6410c861fe406e80db00e201bc03686d30e9a1c44afb876f1d3e16dc7e88fa91cd6136426f83071f7e5b2c7e54e9f80e601c4036908321b63a7c18384d909be434486a96cb8082640ab5bd5f32d6e1ff2b61d5f32d6f1d2c5538a74ad6b1cfc53856b389125552b54c7a52bb25a6e16583d0aceb0174b66542386ae4f421e4c7a70792508ab2bcbff0e92)))) (q (q (ReplayFast.packedGroup 6 0x5ee2f7807300e201bc7d084df09a63e9c7cf871125ba45cc559414b848204f43da87d912fe2214038806f00da046472c80731f4203640658f7b02f6085c8df803d0ce220e47d1413d80e201bc03681191cb201cc7d085c101b2032c03183ad02960f047bd897712fe085c8df8687123a22142f485ef1f463e940bd8acb155a03d429785b1007a04f49ab93e1089e166a0a5c07100de01b408c8e5907721084013801b03fe05e410f8f2d0bde292a08cc3b90482170408c8333029607fc10f85e90bde2b2c55690eb0f6e15dc4ba89252aea14ec2df414b866602e4062814b02320f044bf888502f600f48ce807a8783170412080d9019601bc013801b21d62b2c2f285e914da2ab410b8159144a050c795433382960464120842101b2032c039806f06660f0410b8f831cce3df414a8f79043611bc87591c488df486c1dc43c18232052c19985c1077209042f485ef15962ab487587b712ea2494aba8e672c110cce1dc82410b8207fc0fd81f7043e1bb42f4830705f62b2c42190ea829704641dc82410b8201cc037806d1cc60ccc0ff821f0bd217bc5658aad21d61edc2bb898112ea221c492817d0b7e04e429d814a866709042e080d9019601bc036817f1cae221c10b89810bd243ac565414b80de01b40398e6302320ee406d80cb005207d40ff81fb03ee087c8da86f5060e0bec72d8e611cba0f044da934682330ee412085c10842037406d807300de01b43da87d912fe221408c81f503fe087c0a58e6302fa1b8c36e81391cd639a426f82a312da1dbc20c881f1cc24b3ca30414b877204640ff821f0bde17a40fb81fb03ea108412087b50fb225dc4a4807300de009c0bc83330c7a11bc01f804102963ccc75b8f92829717a403786e10dba14bc25186d70d8e052c4f38257158d11be10f85ef0bd20904037807b1096214c42b88a1123220fc986846f0ac6218429d84a3231a2b5455f864f2fa6137c7e64861884201cc037802700363ccc75b81591f260d84a094563843e17a4065807300de006c16780b10a0e15ac36b8fc10e86158a31ec7b50fb225d449291fb1542128c31e85c2907f0904210807300de009c00d870f0dba3ccc0ac83611d6e3e4c10d82448daf128c3a18ace88df01cc0378ecb0dba14bc76884df1d9d0cce12083b90f6a1f644c088ed0666000c003846f00c62182199c07b1092469c36b833315391b5e12083b90f6a1f644c088ed08df0c1c17d841a82973e5426f8f96823309043da87d912fe221406c80cb00e601bc0bd817f007a04647c18217237e1a1c3388fc11f8603d429886d68233108412083b90f6a1f644bf888502f605fc01e898111da0364065807300de01b4015801b0dc61b8436e814b08de085c8df843d0ce204647e484e701ea14bcc6394971096214c2838857123212742b097f92a760264768411981b2032c21082410f6a1f644bf888502fe05ec01e86e30dba1b840a5846f042e1a1c8df897512ee01bc03184d9107e3f1c7de853b089e0a8c7d682fb269603cc42488f9246a4b747bb85b1034a08944b48ecf0232021c415483f81b2032c12087b50fb225fc442817f02f600f437186dd0dc2052c23782170ce220e607a852f0daf631ca4b88531232607a237c2410fa6170406e80db00de00ac7c68f8b09be13647c38f810a5e113c75685af0bee19c4a4b85070a123e143b797d30a09052e01e813904821f644ba80d9019601bc2cc85ef0ee6085c1b08f8b09be13647c3975d318e15d4425883f233604640a54241884209041b5c3a10ee5090621085c106d611bc4e98241156e050c1d08a3088df20e4210436b90722c8a120c421107209040fa85c108420ee4039807100de01b4013801b13a607fc10f85e915a60dac0bb83a102b25fb47238e4f1ca21b8c36e8e551ca60a8c4b692cf083239321b5c3b90482274c0ff821f06d615acb9c436b956e0ee412089d303fe087c2f48ad30aee1ef40fa85c10842037406d806f004e006c237891b21da24942df862d28c22cbc40f8b370ede18fc3a69737281a2ba479c8a5507d205641b5923c88df17a48b98ad28483090410f89470d0e108406c91bf0bd217d45698ab713a617040398071004e006c1d081591462277c440817b0302057c0ae846f1ea616dc7aa446f874228c42bb87bd1346037406d807300da281c7b38f6901ea14c423784e71ed611b4c3f86d70b3e3db448d883f06922954a57876e88df268c039872909b20a745898f651e9a11bc7cc4a0789421b747b785b705463d6c0798f99053a3d3a4efc91d2941251e120821f0bea10840398071004e006c1d081591e7a3d1436e8a06848310841dc80d90196009c00d8671042e277c2f68ab7048219f449f8947123a23b4a1e8ae90f162cdcbbf8a5529720f6c75b975502b1277e4ef8420848303640658671042e1084039807100da009c00d85af14ca40ac79e8e731d6e056480c8361007e631c756884b002e22841208a718e8e0912532c0d9019619c410b842100e6009c00d8a6514963d12532c5ed01b2032c33882170842009c00d86dd140e292e1d08158940f10847a582a30e520a7479f8b132a2a1d1436f8a98934f096c12989c50e8e269a4efc34d075e17da2e0c72500e201cc2e049b184b623aa4cac711160d203e7518b2e8dbf0f9c9db46cf89164c52321c0b500f1108636784211372) (q (ReplayFast.packedGroup 6 0x23b44bb88d108364b3416e82f9283e273206cc0d9019617a410b821f0482170403189c90f6a1f644ba90ed00e201bc08c8139297226f409e834b06ae52bc1ce89d907d2537a09ec3db00c60d444d383748233018c2f289b908420904a1a83a11355018e12085c1084204640a585e90bde07ec4bb88c7123a018c0fa8173027a2a84a1e8abf0742009c00d8a1302b24484a5c8a42827b0464031817702e6052c2f7813d04821704210807300da009c00d815d155a05041d0887302b228fc72797ed295e463455d415d848217040a585e903f625dc48e811900c605cc8b941418742283a031c4210b8209040a585e903f625fc4428977118e17bc0a083a1141e018c09f8181007e0da2031c13d077210842e08241029617a40fd898111da17bc0a08119069a0e84507841d12ee231c111956b234e2124457891911562374453842305f62674556815d02be1edc4ba892512fa253433880d900e601b4031934b105e15fc25086a11cf216f44b491bf06923a6c1fc80fb0a6262fca8f8560828310841d083b9048217040a585e903f62604476841d048204f42e0814b0bd207ec4ba8977123a0d3408c91730286265c51281410aee05740af87b7124a24b403183e9060e0f0450b9551044a55ac45388ab105e237425084510d424ea49b38969076a0fe21e0c24107724f1c50191fd29ce28d21a6c5c104820ee40a585e903f625dc46385ef15962a840bd87b51426050cb03912106ce4ec455f8a43068e0fa491e4333a34e21249a541fb8fb243ac3da8aca829704f408c83b90482170406c80cb043e085c0ff814b0aae07ec2f28333027219f44a0937f12f2491c5564333866619f449f8941123a25e43ed91630dba2ca4556878b14da2b84b608a24866701cc03694fb1cf1052e0a581fb869a05ee1d084208297052c1dc821f03fe03640658217027a1704039806d0bca05ec73c8e7709b239fc36e8aad1246050c5368a2482f716bc0a583b9043e07fc06c80cb042e046406e807302ea07ec0bd889f114223e4444884b26060ccc7a39051209a3bac4e081ab20aa3f64a4681d3023a4aa2199c5e50b5e10840398027318e002401f82451e8a3adc80f42458a5e12920fdc11902ea17942d783b9043e07fc06c80cb042e04f4120807300da018c013801b06c205649d894b7286a3d147a381d9060e5fcc4ce92c282f704640ba85e50b5e0ee410f81ff01b2032c10b813d0842009c0fd817b002e001c10d8ead1e8e3adc810417b827a087c06c80cb042e0ee40ff814b0bca04640ba81fb0842009c0bd83331d6e3d1c7a1852f09b2091436e8f4a866740842978245203a1b7426c9022848b16bc8e2417b82f604f20fdc42100e6009c7a28eb7203e086c0bdc03f14e250720a5c3b9043e07fc06c80cb042e04f408c82410fa61084039806d004e11b4273870b0fb62604476814b1cf241440ba86071e8a21240fd91a70bca3adc80f821b2ad610720a5c3b9048201b4039846d09ce1c2c3ed897f1286221410f81ff01b2032c10b81190fa6052c73d8181027204540bd933d11fe1bcc4cc915e82f7037406c806d0b5e16dc2fb8e7d29e25d720a5c44f08da0ee410f81ff01b2032c10b811904821f4c06e81750082052c2fb81fb2eba3d1c2c38ead0cce16dc728414b8082113c1dc824100da01cc23684e70e161f6c4bf8943043e07fc2d78ead0cf904f608c82410fa60ee406c80cb00e601c4036813d043e085c0ff902b1ce605d479e814b205a05ec8148041089e3ab42d781fb8bee055c1a6417b81b2032c10b807100da39cc039902b04821f4c210802709b216ac67e90310bee3adc1b085af203200fcc6493f71d5a212c3878017114209120a5c0d90196085c03880732056087c120855709a640a40a5884911f205ec3da912e82f755f49c985b882970364065821700e2134c814806d1ce6037406d9303269a3b9481285731e5e5d041a2413d823209042e080d900e601c42f4813d09be46fc341814b02ee40ac199902e829701cc038806d1d0a3a2c74485b729ba2b2a09ec119027a17bc2f48671048217041dc807300e201b40a5817303ee05dc742817b0b6e2b2c5508acf238607ea0bdc06d00e204640a581770bde05cc72394c92a5618942378e888297046409e86250bde01c40bd8333078205d40a58f3d205e3714a64846f8d0a1fda0a5c67101ba01c40158687210e3d540d181b31fce3be40e9811d00764c0ca4b88490a0e1434444814b210910f62fc8504878301c40368e730d0e3a22199c119027a18942f785e90ce209042e0842100e201b40ed85b715962a843da87d912ee24740fd8175028639cc6ae8a13087a45c20fdd43d0c8a24dc8e392dd094a15ec2cf417b8ce20374039807100da00ac83f8e85205605d43438f532102068c0d981db1fc63bd408e803b260610d4a4b884920fa141c444814ba552141209ec07300e201b409e814b0a5e14c4742908102ee1a1c815414b80e601c40368e8720fe05dc29d902d0d0e421a09ec0d900e601c48df8683027a05dc815853b205d04f6039807100da3a2429d8e8482330ee4039807100de04647d0814b03fe087c09e853b0a5e3e943418fa2827b01c4037806d0232396421083b9029607ec01381ff043e17bc0bc8f2d1d6e3e3c01f807b10a6246442488f9048204f43da87d912ee24740bd932b1f45) (ReplayFast.packedGroup 6 0x2bb68b18ca095a70d3c1c38ad3024a0e62574d2c12f092b8613d96bc8ee31df43b8969095b318dc4234ad58e86300a569c80f1efd2b3e3a18bd6959711b4acb4ac79a5a1d0c5fa4abf8e862ff255dccb31a012ade3858d2d0e220dac6954ab387b25f92556c1392eb91126315844880373aac00d4aa787ce2a86057862b03850f7631583dc95331d8c3b280e494ff1d8ca478549269116d6b1c840b0b6a1bbcabf4a7d87d251c253cc7b714e31dfcb044a6d866e0cfc072433983260ce2532c5fb24b52766410842d13b1295617c906680df01bc0e24a5187c20ee2525d1892a2d290e27d9430947f08ec51ac139144928c6208876c944b2abcb2386de86f70f9c1bd4a1fa47e49b250bc1e92d55251e1a189468037006cb544a13803655ca507c01b2509281e00d8c289407006caef49fd803657624fac01b26b9279e00d940493bf006c8b049d98036559a4e9c01b282d273600d95809393006c94b49c58036494a4dec01b234926ee00d91b29373006c93749b58036440a4d6c01b1f1126ae00d8ebc87c7006c1f1438380360e0a4d3c01b28dd067e00d819e9347006c8db429f80360a7a4cec01b2719266e00d8f4884df006c13744cb8036132a4cbc01b30b1265600d977292db006c9bb40d78036035a4a3c01b24d1250600d973c9247006cb58433980360ce2470c01b2fb1237600d8e64915f006cbea44938036124a455c01b25a9196600d8658914f006c470489f80365e72443c01b270921ce00d90dc86a7006c1a9415180360542430c01b2e35210e00d906a907f006ca3648398036582a407c01b2e15201600d96a28feb006c92c478b8036501a3b9c01b27cd1c2600d93fc8dcb006ca0546e180364d8236bc01b27291b1600d93508d43006c95b467b80364b8a31ec01b24ed18d600d910081cb006c0724569803615a201bc01b006d175e00d90e88b83102c97e45b586a21efc20589f48af71accb6b4563a47e0e5a251c0db270111beb7389410f6e4da2224c01b015e2abca7997411cca0712219c41b056a0c84a2d43b98f960ee2210d55108da49321eec3e7015e5d040e284e92d0d0f061f0862b257d0ee600d840524450ed63e585d686f702bc179436b84f64c621aac3dd00361f2c75c434d8ece590a15bc6ad0ec21cf2112c2c52ce613c210fd79502020d120aec15d078e5fea0b3c55324f9057627d84ef0e721ab49674119803657647ce803681bb1e9c06dc01b0fe9032e327938a80e7006c124970b0d66577a038c0a32b4501bebb881c680db03cc1bd4063808a0b5c10e809923fe0ada015c01b02a60d52014c12502e1009ebb58170803752fc06d807300360dac0158027093a18ac0149513043e498c031402780c6006c1b58027005205641d5807100da096c39482ae805301cc1b5821f0056006c0378295005223ac24e402980de00a4031821f0c5610ca037c06f00c6087c19e94cb0cf501be031806f043e10b40388439072500a6039821f00c60cf4038806d003600a43d787ab04ca032c21c85b48197087c031833d005201cc3f8879507c2032cb9a81c702ce036c58f873a81b7018c038806f2c3901ce03183a5043e01cc038806f02ba0ed41a683b9053204647d98f9b1f721b74112899b154e01cc038836b00c6037406d92d10f9a0dd42fb4225844a2c8a08cc07300da057406e80db00e20f047478e911d06113c8d881192fce54b21e0c34d00c6057461783b5077205dc10f829900c601c4037961d2fce10b4407822520890ee603183e1043e0cf420b80db00e201bc036802906ee44647c890571d020b340bb9059203610b40d1905f08923f6a1dac15d00c608ec7bf439f808253121bac62522ed05760ae821f00360dac013815900c601c403794cb085a0e4a0aec15d00c50dae3b9806302ae0e1a0aed4a31f8a05721a6c21f00c60cf433d415d80c601c4037961d07d201cc0ae87cf0e125ecc3a5870b2add0d2e22784748483113c576422584b60904112899504831c3c3898b1c844b096c586421f843e01c403682b1074a018a10fc4df044a087c03183ab03f5089610f822509b2018c038806d07560ac2112c22500c6087c1d586e4844b17dc536821f80c6087c1d2807100da287c158421f843e0894031807100de01b41d2961d26360ac415483e907f61c2c3948725047609045868b1923d62c1a120c73f14a22c741a48eba844b018c1d2807100da006c01482b105521ca4132421f901e01cc038806d0e52139c156848b04ae2a643a489fc83f7209c1f091cc82f7050c8f6415d93a627344ec95f71391052e0ab86350f4a5d720a0c17702e6354a09ec7ad10090466031839f2945036630d93d880c709043e9806301b2046409c813d0bee05044d6954f138a0f6c31280cb00361eac98a888309161fdc05886950851051611d88ea8283018c0bd89ab01b226ec09e89b90aee09042e089c90f6a1f644bb88c723de0d2411d89690d3a23ac4e2413d86d6108208cc4210742018c1208773135650d44dc40d980c609042f289b914da0364a1a89aa81b317a410f80630bca26e41dc82410b8227243da80d9135a1f644bf894312ee24b448e88c700e601c40378a6d0fa226aca59814502320fa41f7839d13b21e943c593d5137a18b42bc95510cea17f436285110a5a524a08cc063077209042e089c90f6a03644d687d91302))) (q (ReplayFast.packedGroup 6 0x1f3c18883131d7d0d568f78ae324110ca60398b0b065229441aa8d01258a32741f88d1b07e6310ca8c83a120a604e48fd8ce087e72c2c5288c9d00e60fc468d8b8f258a581c2f78ce087e31f2c1f8435586aa1c4467f87b700e60ca41f98d19171a112c62095190742414c09c91fb19bd112e3888cff0f6e581c2f78cde87e71c4464d87cb16160fc6327957707d210442df90eb03ea4e5a194c35500e62c2c95383291a0234f46a283f107c2209c10983a5088a0fa420084030ad2564c31690ef22f90fc66a2807307e2346c31f90eb108e25d436c892527510fc65c790eb12ee24741f88c432a320e84829813922e633821f8d0eb12ea43b46a286252cba33842c38a7086534a9c3888cff1a820ca41f0882704260e94225833d157d0ca638883ad19362b5468c863f171a43ac53c9183108e25dc4ba898118de0fa41f883f3125a2494476835715fe4ea40c193710652114c8e44ad58e22326c53c8b1d279a31ba1aac35515aa2e3a538ca7127924f1c316980295ab12ec62180730bde59746704a71993a351463895bb27424eba1aac70b06d60d522dfc64f2fa655dc209856886ab01cc5858a6900e60d542df85ef190916fe039835504f61f3c2df8ad90bde29e462d45bf80e60d546728cc9091215aca798ad486ab01cc585835514d212ec2df8c13230a322a2dfc4bb04f61f3c53885bf15b32adc1f48b1c956f0d5c2e18afe8b7f29e48b1898111da25fc4428975124a25dc48e87b3149a3034631814322ce15dc58e83292c52167c1a383e907e20fcc026839d02b616fc0be8641153929e61f78b1c94e35974623435580e62c2c1aa8a69874a1d7c0fd831108060d0c0728569096e564c33d8b6c86ab2d5c13d87cf17262dc43d987d9163a25d41f483ef16a20d5c9e394d116f901ce0398d2d0e2234ac25d8c3906aa179466d965d170d0d560398d2d0e2234ac25d8c392e121f3c13d8b0b0e1633dc3db8355192e0f841d283b9161a34c46358b87069243ac0bd94471d8225d466d813904761dc41578d110102210ca6846a186ae0f6cb41840b0b8748fc1ce435580e634b467b8355156e34c225cc40b278d0d563888d2b21d625d43e7827b163a0fa41f78c6b06ae4f1ca688d1080e72c2c25c85c30f5e0d3c1f28b8f14f234f4a8c963f2eaa1ed409c81530d42055c6708ad90fa229c464e83551a8a01cc63883fb285629a468d40738bb22ffc1d980731a3618cc8ac84e90e92331406d8e430e7501ce3e8834f0f5e01ca538ca7123f6351468d947b1dcd2b6625c85c32a32055c6708139230e340253cc4bb0b8529c60ff87b3274a59c4638862d0c664efc68d49e78332566225dc7cf07ca0d3c585870b2a3258fc1d0975504f61a841ca839909765e0a3b8c7ad0b0e5d74248847f0cf31ab44ca45c38972310c33c8b8f0b8659742f28ce08b8712e469e87b5171e1f644ba892512ee24745858d010ee252846388ce123da04e44f38c9d07c20e941dc8d452b6a587c56c83e90db248142e1975d02ea130426d8e9093cf34f43da87d912ee231c3b88c7123de08ec8f68139123a5284670897f12862c2c38581ff2c125b9c1908d1b0b0e5d74248847f09b60ab413980370332279a3b8c35707b61dc4b418aff1a8a0fa4b0f47718306066c9b58d1a8cf309ec25c8c4316161c2c33c83e1074a0ee45868d4518e21ecc5c7817b15da33842f28d008cf312e43858c9d171e19e41b58d448cf307fc9d2916318e225fc4c0894311da4e0c8a793cd1a3512e625c83e50e222c2ca8c85d92eaa1a84b848abe897329c41f084b90e222c2c1dc867918de31046a08b8d0f6605ec66f85e50ee233fa33cc6790e162bea33cca71097209ec1f08b0b07720e943858a7916e234146158c630f6647b4760867902f604e411d8cef19aa0abc2c384db2eb929e61f08b0b077229e43b88c4695db1f3c5764a7984f61f3c1f08b0b07720e943858a7918ea2bb631b884723061d2c1f48ebe94f31edcb84827b0f9e0f8458583b9074a1c2c3ec8977118e47bc11d9695055e0cf40408843072a0fa4b0f8ad494e312e43888a7118de310464d8b8d03fe29e467f8aed2242050c5914aed83fe231c47397d694e31c2c1b58a7082ff43ac4bf88850f6e5c2413d8b0b0e1607fcb048321055a01d4040817f1086056cc064a7189722c1c3d991630cf225fc4a18a7118a2304c5ab8c9102f647b464281390bca161cbae8c8b091218dcaca8c8094e31ecc57683ef14e22d42583c70b19422e4c0ff8a7915f63412474c3ef21e112e625c83fb278e0f6c3888b0b07722c346a08d190cf31ecc31988470eee44c225cc3db0e2212e46208c9b171a19e46a0840b2d064f1c0c18d1926d659745918cfe89731c2c1b584b90fa620a44744a7183fe29c2474c27b06ae2c1c6238b9311d20fa457f980d247e4db4a418cc891d307fc9d8841d028623a4672897921d617946824b0784f60d5c3858aed07d22bfcc068afb247d2bb658c81ff162512e6385836b04f60d5c6508aed160e25d41f493c715fe60346488183247e12e4b3e4b238bca337a33cc1ff0e221ecc8b18b1d2c1225fc1f4878312864f1c33c8d18963b458c4c088ed21e21de420d4b19a1e2458c3bc94c696272e4cb0f90f116e212e63a584b8960f32845838ca12c3e322a586c3fb074a58ea583c4b90e9643c257dc6ad15c1) (q (ReplayFast.packedGroup 6 0x7a41044e5f8aa6639a72ec2ff2b09265e0478996937b16344de4e5b80823a9a459c2fb1165396607b98dc87ef07441fb430583a20c1245fc0f7117d10d60eb84349caf0744be14e558a9660a2491d6a71245221e44383769ca344ac5d8415196420542727c0a72b6107ce0f985689c9b017424e4e478dae070268cc0ab00c1203e06a95fa8b1f0d3c3e783a104f60e643d7816d0b1e203a384c54709cd1036207840d0e113436392987109cd33be10986252f6e049ca8b4ce78fea0f2a66dc46d07b9098e3f782ec84a335143878d4a8297055c0a5975d04c6094266ac1c52922281a57cc2e915f1006600c88f708f132ce24791dc99530bec8b24c99ac4a2b8a643c1930592039263fc19713a506760ce8c7f0c2a1e94bcf4c7f833a185a637c70f16e125ce4b986332bc931961bb825904920dca1bbc3e506e20ddc0a9835286e70f94015835306e5314629f92548277125409d425184a2175a597cd1f0c5e3412501d5511869176e09298d280e7176c3e580730f562c2c38586a726ea4bd4adc966f04ba2cbc019835b0f4e280c09897cd081644e43a992d30ece122c2824b2f8d4e1eac597489391260e72617d23f2f9930a6c8093051025300e098839697ff015c02d81c697cb0acc1bf82ac91d3303c62788e91829176e2ed80730da31c2c3684bcb8e164bd2368c48f25e904ee314870b2a621b440a7813a966f1d2461045db8bb62ffc039870b25ea1a9cadc871109161d0c3a08bca8bb701cc38592f50d4e56e42ed8bd909161d2465745db80e61c2c35395b925ea2cdc60180730e164bd435395b909162f942ed92f49807302c245874919a12f965f2874919692ffe039870b17fb4bd43e7827b098252925fbc625104e44ea5fac25b2ea92db619e81fa966f01cc3e887ab16161c2c353937525ea2c64adc966f165f2ca44cd899d08ba0d5cb2a4b2984ba092c01b4b2388020e4a365c12b19f9121e06780e30ae504ee38584870f562c2c36587a10f3604ea58ec02b2a312c663d586a72eb521ce0cc81368d5307a4a3946358c6a1aa44394b138c5a4b1a583c62f1a6925a694c866c8caf1f2c2098657102d1ae609c86b88f0b15dc57846b98d724f1a36ac969124e1b543c24afb8e8e2fda576c01f01612b8eace8d1095b35f841c94ad59d5602c4a8b465d8b1a1972569c505006a0b3255fc20b08892ade26985ac95630334b6f427f8f9e0e541cb827f02d651aa548c7ad0b0e1e9a534ca91131928c630887f10f4d271620880e4927751d42734845880e1024072476b87ce0bca350c34f070205c409283728c8319b42dfc1eb0c2d16e67da81771d25167e2e79586897700ac0e3413f8f6618cc898413b93be16b2039c13f00e604ec38787130976179467344bb8e261c3c5ca965d138905ee23f8036827f1c2c57d813b80e61c3c389813b138a01cc389813b0e1e05ec6838b95027e17bc673444b872a0e640f686ad004d05fe31f94ea827704ec0bd8b0b14d104ee0bd807302761c4c5ba84bb185a07dc0bf85ef19ad05fe0a1817e83ef4b14b98417f8fb258a4a2389770d861e3ca91413b82f604ec2f7807309761c4c385893b0e26112c612413b82f601cc25d827b0bde1c4c09d8b59190e04fe2bb81430f6e43ac4bb891d0b3d04ee3db87cf0e262c2c875897712ea260446388ed02fe04ec20e83e9156e31748fe8ced0ed628c436b85be82771c4c3e7817f156a2ac45b590eb12ee231c4ba86250f6e07d42df8ced027631741ab83db156e53441f48cd92306066c31695bf2dc504ee0fb90eb130223b44ba90ed12ee231c3db91ed23de53ac1f792090b7204fc09d823d0c821ffc254857f106516fe3e78b0b14621a842df8c5d19b215f42dc46b9aca652e22cfc59f2c5105fe8758977123a05fa2dcd1ef0d722bc2225c6bf108905ee039870f0e2605ec6838d3316162e542258ca314a2352c31b83a52c3e0fa42dc874703ea56dc602444b80e61c4c38790eb12ee2474225972f2a3204e40ab917319cd112e039870f0e2607fc875897f12865b9c690898111da25dc463914f07d24f1c2258c7694e350b42a9958c938b5cbc2ec8747180924ee1b58c4e837f18dc0df417f8d7e44aa0bdc07302fe24ec389817a932b18a43d2884309224e9a0bdc3e116160e943e7827b2e122b4c586870b02f61eb431489c50e9643c41f491d52dfa135c91f8995004e082c755417b8f6629c45768c3b19ba2e240bd8c6c94e3335c6168b7502f6319249dc17f097601cc389827b0f9e458c4ba90ed14e227143a5893b19324e2464649c584f61f3c585870b16da1c043d089c509825d72538c0730e26458c4bf894314e2305461d8c2d169a18dc8af4a7180e61c4c8b18977123a29c45ac8c8d2942321a538c0730e261f3c385893b0e9641222cfc6c30b3d24ee878884707d20fbc55b8c6d0c6e31923b8c23b2cf105fe0398713161612ec0bf8a51161a5cc46278c7f0fb225dc463844b8d8247ba0bfc44b00e61c4c385836b0f5a5c243e78b0b1a7234345cd8ca921d607fc4bf8981128623b4b73914f1a4e0fa42c3877102fe24960a789de889701cc38984bb04f61f3c385844b16d633746768cd7184a321c87586a112ee260462e88c711da47bc8a7823b07d205fa225c36b189e0ca6b2e8b9a80e70ca42f48072842b08541d2834308810fce1fd893a87e3) (ReplayFast.packedGroup 6 0x2ea25cec7410e862e7260ec741183933567428c248eb30f641628758995707ac0724c6599761d245f7487da56221f25e2c70b26e92eb63a28bc48897112c5d68741176d2fd606696d89787028cb024bc18f4e08e42eb4af9882627124d8c68310c21044abb480f819a5a92110d25f23a208823e6d1f932021ce2384c52309e603922eccea92d7116d63b4876701c90f8e1f180368b1f015c57c445f88be32bc3a48bd888bf1d0c3a08bc288971d243a18c5887af0efca609366875f13ec30e97fb0c2a1e8440394f487431d1465742b799ba1d0465542599e9a2f3c3a08c08829b15ac75840d587420d3c06a827b029a1f341ca8259075e024c04a82b7101d0ebe06a83a10b1e30ba1a8c1252f09053606a87cf069e0e8413d87af0895035606a85ed01aa0ebc3d785d907ae0d4488c978b0f8a16d4632814d08be118ca3c87088bb303541d78bf507ca17641a79519224a05347b28bc084a7218488841538b1a58c206ac0d517ea3d9c12980af196103560a983a10bb203545fa415397ea0f940a987af23ea33544d84e4f8c5627f427b935f2e7e5d3c0d5979b289d335612c862b07ca5a7c1298e4f19a926c64d88d3a9ecf26c40a98d3a8e131f14bc28285050e1acc8cb87090e692fd61f285d917ea2cba7b2c7c510461fa414397849ebb0a141c945cd8b9a351a7adc27304ee3b2a667cd0322e6338a5b4cb69199d3d562a688129a6b34d401b4f538e761cd43b4940290335e248c481eb10313d3e39b87390d6614127a6c7490e86333a0a9c5d902a5335605786df06f60cdc1618cd5005613e423e974099ab18ac66a95589e5b4f440d58cb09c871984bbc41539362054a669ccd3079934d64fe8d34985f0d3c1b84b1d81b6390c01b45df9d3e024c06d85df006d2a4615584e505511a863db87b519fd0926a1d8a9082a70d3c1d082590f5e54641f2837102a61f3c13d964d072a07b435086ad0dfa163cc04880e82a70d3c1d0837104920f943e982590f5e054c1eb8b1d1e5a1f2cb41840b0af630ba0a9c3a11e9a2cbc06ac34f06e20924a8c8153029a2f04a2480d51c862c727a6c3a1165e0f943d791f517813d0e54c87369dd7154c8cb4c718e4a1c025e0c3e504b218acb4f8eea976b2ed439f8747176d2ed65da874318e12efe5df87431e852efe5e0873f177d2f1e3a28747178d3d2e31584fb28b226f27a4c58d30a52eee3a2874717752a4606d8a909e8f12248254f458e86301a7a1c74719393cfec0a8d4897bb1d1c5ee4f2d9e5a20a4a418b2e9e7b0f2c0f483d099f71cc467d4e699cd2300275fc74319d539a63a18d429ca73afc7348e52968f2d1c5c94f39958e1d1c39f8bf89e6f392c4cf4f338d6a035606a80da9e6351444fe86129e5b2cbc23e84f90ad66232795c73f17252d165cc87431689164e0cd861f0b26140c30b4b478e8e2d1a77cd49127b51196232873499f71e9467d4ef58e4657c2663c4b3198d3bae6328ee78d66390e7218d229dcb033c068876e9dbf1f544bf888502f934d6281846a998f1184257919681ab024c06a8d34972f1cec752873486e70dcc9498b4284a30944ac14ae38e1a2e6253acb970e821cfc663499fa7e61d043a28b8e876b037c066834484b3096441083b484a3094438887131a810ffe9088d1e870f2b8c4b1437583b6401212cc37504b20e1a1d5c7a30f3e267a12ccf7f0756053412c83fb07fe29d4140977c84b3055ca6a82590bed2b6656c844084b33dfc1248259029a3b7c2008ae104a644e469a913908023a9a570c6ad15c13b7e1d58f7f0fa20db41ca825304f609dc87b8397029a096412487af2eca34d63598e9f222e1dba691c4f90e751cf6359873c9a13136c26c82b097935e043094a7594ea11025cbcccf0e8a350a5b4c47119d519665cb8b7313422da21ffc19307fd13f632e84fd0cb12cbe59787430e821cfc5e44b2facae1d143a38bcc87ff0ffcabf4ae395c634243869625165d34264b98d230c5e3422571cd350e1a2b8a69ac9731a693b4613789a30e693b3e1708ea69a77562c694c7431a1f1d1c6a14cf599ea34ec694862f1a1d3b2e1668ea686ef151ca0d43738e861d1c5c7425f86ee093412f83729d7f50040bc81771e6d39a686f8e689d7b58f41fd8cd3a47e0e4a27ec4fd01c932de65b8cd30c7e32f275dc6270a4d3ae6c818a9d01d23c3a759ceb30db61b7485f4eb3a0e21b6483d4ea784e21cda752c31905993a8e74f868904e21acc88b4e9f8e6e1ce404a80da9d37415c77982d720cd3a6617e918e9a73340c68e863f1a8d28762db90be92c728744b14cfb8f4611aa4b1ccfb1a7218fc4b14a1dadf228744b1494b92961f5a745c19b07b61894b96957113fa1b5c7554e898f96032a743c48901b11aaea9784950d5609845094e85a87a30d273fd43d1cfb554473dc13919b539e607a807887c709341f1433590a2230419a4e778c5e49325decbbd0e863232739c74116bd2f8e0aa814f12d90fc6a7988a72ead096e5f187431a0d052e12d814a861f0c3c1f84ae18e4a2b822dac81d0b69395e07d95ce964303a494743058a620c12365c0f91cad05460788f7082970544590814a8b4f169c365422587b2089232bc81f0cad39ae0448ede9ccf162499049ad8b4a26b23accea50e6d0e9e1d38758907701a441d4e6580ca4f82731c03b2a7d398601f8eb28413)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9dc1ef8865200e0acc12a85ad08fe13044e98843026e069410789e701ca19942958f63070e3a548578fb721363d8478881d91d313d8e858909d1d2e42f48658f131f723d8c17e853b03ba463a803c287151606ccae85005874a110445483df10ca09cc88082b315165ef40d1963d1eb50f7ea6a85f7074a22a491f844103c205c40988bc90cca007cbf08273082e16b426c82b304ca0f7c0e282e7200e0e1c84790af200a5c547b05007a16242447b19715200d454e018801f04c9453e838853b20ed45261c982af251a05c289dd3ad241a0bc269accc71a6944be1f391d2a03b508480e512583be464285fc7d1217d447e3d4911e9807300c3d3511f903a43fa2c8c35b0b21446641195c8936326c4be94eb58e52209c31281fb0ebe48749458abf1d6a0cec7b34eb58f563ad2888c6a72a1e13ec7a94bab97561d0c6264ecba62a23ac58c848116512c8e7ad8b231d9526d61f089b499f31edc3da8cf8a2133b9c01b8b2909331264a8751038d4e53d24e5c675139657ca38dcc1303fe2d2a352c7c50e365494a8386a50f5209eca5292c108b22ca22b1c3570ac60f32880c26521ae59aa87dc14319c143d60d0802903813a8ebca8ea286a31f3c1a850ef88da517a874d0f52f61406624494f32e82155c80c50df8aea614a86ec5c725ad01c61ab937320964f4420390d11ef60cfc03850db8052287a868c6b3032e036c4e980a91961414e13d80d520a64fc491782aea17f0d6cbe7508788a63ab2842d2c1006d0e9e1ab83fb07aa0e9a841c4db0b5941261ac9048952312443d68f7f1521420631481552cea5d7283fc33d1a7541f627a988c89230554248975c9eeb13fc23f96f09ed35d34aee464d904e1932727d23f17911c2624485e50b0e393c13983930802100c41c8bc91ed206ac7ba870890c3209c0fd8abf21f60cec4a3886109ea3f1cac9464d83f62afc19d864d128d41ae24680ab28bd2afe1f08403157d2ba63d087a515d13d9691f8f650c35393e06c85872c46053c7278036a0bf033c05284fb04a54156392827b0f9e007c04084912f0a0abc3d2966aa0a70d6c092902ea0a331343868c4a94d329a49c4504d86ae4dca80cc4e92d250ba617482ae9a331f2c80c461b8c363462825c35708164dca824c24729d140c6392985e9a33161c5e4465f8cbe0392538c4971a311da69e584fb1dd5193632685692b2508562028a710cae08543b480e4a05f09ecb26502b80b60992814c4f513490d461a8964c9edf0d5c7b750259d3e1cec2a684caa0470d1488497529fab0b0c7d642ef85de0f7c17a80a90bae136cbae84cf029e3f5401b45918b2251124d8c6570f9626c2037c0a900dd4086c05873b0ec6119a80fc03b22c9407620a88649597163456550198816563a7f3c3fb2b1d3f5619e83e701b657449a982ed08d606cc27f8fd50ee61102177c09305dd01860548255010212440aa80609fc700c41ac82732f093f6e1ed967b15da3f6624184f931193f4691c807e9f47512406a94f32eae13d47d0820d1f453e8605783e70c562abc7d081c29f9b1ab454c96349f9718ac05595cc9f471b5c5368fa29f93099411492ae9f8f444439a873b014a283a7e2c19707a13f0e3d080db03325fea775ceeb0e693f0626997409f7f26b47dec4f9006d3ece90a930282cf3ebc1ed8f950f42059a7d7c62b07b63ebcb208f949f5f066c1d74fad8c3e56fc08c4fa989f211f435996d49f4f15b48c04f9d815e574431583e11f3a345a7d2c4f50a8e62327d1c2bf28b53e3e2eb80dc9eab0e0c7aa4f7581063e3a1bacfa306ea3dd27d1c1d303ae3eda7d0c12719f93e7e67e945e9f3b083c105833d28b60afc07284f50aca5d5a19cc3392b453e5eaae8737059600da7cac4fb2e593e3e05283430ada04420b3c62b09f653d4ad0819b033a059a79ec1252dc5006e0cd861f00364f22576cf8f11552b5635b8b2e92d32b545769188924711b4363440d8bde25a2056c3d9058a32c405680a71a46023c40289231e7a10342da84f50e713e4e39f8c349f2332c47c380ad10093e3e16589229f1b1cfc3a38ba89ee31d2c5814225a9ee3dc4a2e415d89f613c411287a102b925a627d85870bca122498097fb03d625a27c5c58729ea4f2c3a597589c8f0d747234f8986ae3e1a4e2c81f0cab195c3e585b51026522432a89c49f0f4dccb28955a86d71c941b54f858bf21a027c1c74317453e0606a8f319ee63cc23b4c7692b193cc66218741183d13f601784fc9c8f1ad48bc46b18c3e3cc2224c3e7089109f6358827c9a471acc691427f86b609fa4d6c14f135912ee3128e4687cb0f9425d4f7f81aa4a8a628c30b18a13de607c923a82333de408c415d82ba56827bec0e3284d344e0e58d12932f04044cb4b09acba32b2559c4f12b82141219cc2c5044a2c24559854d06713dee1629381223e2a647534f738e8a3dca7bcc091012a18527bbc3db2d01170e1ab85c307993dc63a597909edf09cc8bc4f6d8afa2bc27b5c0e322913da62c380d903462f225f1c7a117c65d727b3c0e515aa15a4ac9864d1ecd224e0d0889299a71f44669406f8c52007c0aa806e9ecf5e24576caed14952b56109862507c22b5213ec35904f933beba498d30725292e109862519de292a7b2c1ef07753a161058fd4936b10143e589b4973b065cb674a039406309259bcb9d166e) (q (ReplayFast.packedGroup 6 0x60c9f243f190723f2c1f84f6590725d5a7b1c7ab17ed3d8636f874119993d167a28d489e7f33343a08d489e230f5479f4edf81aa312a767c0f1234528768668a1d1f753b2e96f8a989d7b30cc73d85e9185539ee2bc90eb12ee247449691731cf644aa75ac63724e24e2274cc60d209d2156228850f1d5e215404d41378f421e8c09b45c58b5633f2231c5c508c5194e8288c44802f1ed43299466800f14f437195092932005c003982f094d3a3e04592f09d0b444c2ea4cd38cf6023c2ea4acd8eee157a3adc5f90cc90feea268eca87ab513406a8ecb04150d0e01b88432e5508be96e84ab216e1b8c83741a981aa50fc2f4820a833f06a41ab924b01aa2b3416482cb2c7a0fec0c9822f041620e47d4819f289d08beb1e819706ae492cc1d8493165d06a6566963d308a06a43f58733074a0d5c92580d507f6082cbb2822e83532b341ea8731074a0b24b1e83fb088a110c46e834307060f541d283fb08861114b1e83b30352334ca34828d1c4a388470f8e171c461ddc185853f24821fec3ad4cd387f60f541ab8cd31fcd01b608a806c9d0305542eb4d35a79e1a04afa496d87c21eac41090f8890b0f6c20596832d02065c24c82cb12da121445546058e961fec9e784e90c0933be0ff915a88af050c22b8c99918e247464c47df8fbe39d264cc3670f1e597a617c81d2b9130a6130824f006d309e08a953c96db18dc9014b478f361e8cbdf97bc913f227c0b84b238f4e08b4099899a961b01ac046853523952ba6386847695b330bc67e4abf838e070c093922e87ff0ffc64c8d04956f3aa4548c22901aa0992534cfaf09f65d048884669a7a21e8c278419d87b6187c27d8f952b4206743cb87a10cd23f1a493d2d31efa500a2ecc1830bb116f624586a72bf2465c7d293ce894315dc3dc8637271229a4b91898d131e264448e8927128645cc2de8677009625bc25095e8951718dc2bb93892e4626344c8891d128653948b94a718a26441c1e94a4b92ee25d449690ed0449279e0769542936b14b428491c092d303ec8c99243059e141cbbb4861878a4f8a41bc87511f216dc29d987b2a89209e0208079304203c4816470985d617621ffcc9907fd19360f181e52c3512bea488ee52bae1dba231c4631851124615f82f288ff071c89281c4885f51e4282442581ca49d40f18864880714fc29e90ba880340ac15443f385ea2cba1d5c1d915390d0674086c31d1d0cee0aa8a7084ab151c3b7420b83f6082c12a82ef874a2db212ac3a51d69082e51c820a842b1f2c2028cef2859082e89485f683f70e940bd882704160bbc75e81fb07c219343128213157e43d452596e106b6576c1cc41fb874a0bbc75e817b042a020c12a840303f60cf4326886112d109561d2875f02f508561d282ef1d7a05ec10a94d504aa0fa420084030ad20cec19e842d084a1934312959321ea18b4725984100e626245a3433b82f607ee1d281fa85df05ec41383a504ee2db4109875f157e48741f988611ecd09561d2875e841717bc0bdd4d502f617da101c61f179105ee1d289b502f602041d2820b2e1209ec42183510c52080a105c7ad02f653541d286290406082c19e828b04aa498c1c94255852e04e403a815b247e5f840148f65024a634ca8b80e12eee1a2424484cf04aa33d45bd8387254e3b7a12ad07720c6433485d82412169082e1d2817b010618a4101814f04161eb445484e505562b6420180291f56100407282551eea274a12ac20b074a05eca6a86290f5a22a427282ab0476080c56c8403005204e454887b104aa0e943328d3b00e61f5c55b90ca84170e940bd862904061eb404082730bae082c1c4838f029e037212ac709165d082e1428273074a1104bf097bd05de068cb1e8b2284071eb4040820304e622a4841420389b6284a0bdca5129aa0e940bd87cf04f62c3481887251fc60cf419d82af059a09942fb801f20aa59b4bc286270756542c25b868125c105eea6a85f7074a05ec75e82030f5a22a41058255085e0fb212ac139074a3af419d833d29aa0e4c26b97e100523d9407081ef0d12095476782ae84ab1c2c266825519ea309ca258bb484ab3a548219077219a42ec07898b084170d0c19e83a507c218a41a08a8b085a082c8a4417ba9aa17dc0bd8203051a09cc23f963d07f6064c12a447f8f5a05ec101828d04e60cf487b862924c605540a7825501c21a2474f425582aa16ac0a7803706760d0c1d28947005212bcbde89ad1346139a0bdd4d50bee09cc1d282552c7a0fec1ea85630f3a065cbae849102f50956101833d06860e941f08255068318a40e081c721d220dc2d642558c524c9a101d4d50bee53541d2820305621c2c154823b04aa100c3d688a913ce04e4014805b1f56053c314847f06821c2459782471a1234d44e943418cca0d04bb092a70fae2adeaf68c2693cf18a454548a98f3a2ba2101d4d50bee09541c7838904e61eb41018155029e3e3a1a0c66519ea529cc20420384aa0e9445487ad07f60e341c7838929aa392c1f08629038243a45458ab72eba0acc260834113ce61043328073040522a612a847f88620fb212ad4d5074a110445482552dfa0e4c15897e1151617da1efc73f18b50956a6a85f7074a3a1480283a507be5ef4432827704e622a422090070566095423f820f029e03947ba911688ff40141d284411152) (ReplayFast.packedGroup 6 0xbe47bc8ee58f06136483c480d80b241cc07f9027020241a407e8e83021241d4406895f05ce1b263648a9092bf3a0cc649056901b114c046806b021241d429880cd1bde212447c8e592492129483686d30b5e16dc7728f9b101a1cbc01344c58e6241ea233c0ff204e0744080906900d6042483a853101ce1314c5f8e5720f241ec39890672a86257c8e3846692bf113c49cc4d920dd119e0849075020241a472b907b0a62039c2ae85070e5a03fc81381d101fa3a0c0688def12be1b4c3988ee520ce1fe49ac89390c8e17e423387cb0f4d131607f902701fa3a0c035810920ea14c40738913121e471c79f83f71e8a48d400891271fc21294261c5af247d054e83b84c3098a41cc0a98ef31e7f040479f4153a0ee130c262907302a63a0c0838f3fa0d20bfc17c816d82da41ea0a9c4c520e6030408490750a62039c0a990690216409c79f8f5102f23dd68f092f282a7054c4898f67a3be4c0a79fc10920ea14c407386fd10a6246479f46fd80ea033437e92f2898b042483a8531019a3d9c489891123be215c26290690202042c0838ef3204e3a0c286953325e63d4437ed1270b9e00a2262c10920ea0bf417c906d0dfa3bcc964906f2606131474146fda0ce042483a8def01fa03fc741902725066324aa4912720ae3d4417386fc9ecf042483a80e70aba14342848ef320de04047b390688987042483a90770a62367477980fd020203fc74190691eea62fc0a9907920e6130c4da906e9eeb3a0c0329027021241d429880e7121e3d1491a912729363f820a9c10920ea039c2ae850702a53d160328913121e477c1fb800300f1054e340810920ea37bc72b98bf20f641e4378872d23f2054c7724d9d821241d483b853101ce021c6ce8f9b00ce076c4a28f449b3b042483a90770a62039c06880cf01923674813810531fa3a0c834803b00f6525c4298513123241bc7b3d8bf098641e27b0ce830076042483a853130353676043810920ea41dc2988f611b3a0fda7b0c10920ea039c7a2c90f1e7f1574788c5131dbf13048374d9d80ca020c74146f780ce3e6a1b6c8ef267d05b639890668213040c0848ef31d060db4979816d20f6043481381031de62c846ce8f51098e1bda6cec84b10ae5e3a590c1d1039e073483b906d1f36172c9d146f7a0e2213c44d884910ea0db40b6907b02123a0c032810d204e040c779810f20d2039c06686f70a6a453c83986831b3a16bc2e58f9b252a3f84aaf8811164136769d18b21a4ca41b237bc84911f2477c0438e5913ce41b483386f70b5e4e8c83b883700523e6a37bc9c10adb1cc4839436d82123a0c03281031de600ec043810d204e043c83480cd019237bc89381791ea200a409285af0b9e172c838914f20ee074437b884923be23e472c89e725ba1294836906720de113486e823700ba00da0b6c1091d06040c779803b021a409c073816d20ee0db403c8539a24e05e42e585db1ea10db626390710a7a05b483b810f20d20bfc0848e8300ca040c7798087021a409c073884906da25140e58fe082db05b4837810f20d20424741806502063bcc08690270a7e0744a4391df269908be741902725e6449c0bc8f51005216bc2e7822f20e10db64258857109205b4837810f20d20bfc0848e8300ca040c779803b010e043481380e706da39644a2906d039a3e6c04d850f20e618340d08b21078e419a1b6c53d0a7241c4839856d28ed05b625f90710a7a043c83482ff02123a0c03281031de600ec043810d204e039c066816d06da521c8ef922b2a92449c456c0291ea10db6086902703a2072c0e690771fc21bbc7cd416d821a409c0b681d1039a41dc2e58f9a82db12fc838853d021e41a417f81091d0601940818ef30076021c086902701ce03246f7948710c6477c42b922b2a92449c4568f510b8e17440b690570b5608b44ce836d19f93536a998f509a9336743fb4d3f89f653d43b48eeb232e1e5c30a854724621fda666c4fb124d32963d590f8886702bca2f89f509f653d4ad687390f421e8c3ca879b057e5fec219899d05e931e60e282b52c25312e0cd942286ab0d243ed944b23e60d544c04c0781aa308a593d121118a475c1a483e706f61b7c15a8321077e57840c181f5154128d64fe975f006d27d60cc85952ff523261238fac8c7b0f9c17a82ed01523f521cdc843073510ce31597570c7a184216ac2d518f235243a18c070e7e0ff469f4355847623b451a43018fda0f9c051982320650b6616c81392242231446391d711ce10cc96642d98c5602bc1f38aaf038a07d418042d585aa0fa47a280d518963c446528d4905b21cfc3a082b51a7e333496688d311a223244738257146a448216ac2d51a9a0d54a44881f0fde1fb43f587cb10363d14ad68d49164e1cfc3a08d3f199a1a9cae593cf2aba13d48818843006e27d43d3910d0ae10d566a48f450e7e1d0416c8d3f199a1cc4245974085b33d146a4873f0e8234fcb458ccc85ab3b7c7888ca505b247bc11988c711ce0b5216cc2d91e2232941aa8c07064e35221aacd4905b208ec1908f6085b33c4465283ef08360d54473823b11a24b3415a82d9180e0dec79f42d59e223294904832106c20ad416a8c0707ce3d9c1769503199a3c4465283ef0ff2312c46288c723ae239c9669209056a0b543a28c070e3e34fa7b3d77f241207d41908aa10dbe))) (q (ReplayFast.packedGroup 6 0x1d721cfc0d1019e03343708ef3020a3a0c08490751316033406780d10dc23bcc0828e8301921e2c834815302221e8c3cf87a51bde009c7cd81750d0e3d444078129073e0b3c16d82d320ae419c11589df0b260b321cfc10920ea144c275420f82221e8c3cf87a5019e37bc16782d30789054e1cf81530b9241c20a9c20f20de03f47798047021241d428985af267a23ec42b8152873f16bc107906f021241d474185c9073e41c2107c10920ea083c297880b898241c21e2c3c920cd0eae9198e82841f16bc088810920ea03341d585c90b9641c47cd880b09b63a0c31d949f204e1bcc34392951fc20f14430820f0cb65e9a405c1111016041445b9026901704447418175113d1b26741803b010e039c54e43aba0da032406880cf1016409c3c5906905fa1b2477981051d0600ec04380e70b960eac7cd480ba0da16bc08880e7039e202c741810720d20bf42e485cb20e23e6c94d88b782e6227e7a880d502521712405c1090c7641d2364c10920ea03f407f8e83204e18ee2e4863b20e114e6084851520e9054e07e875d1de50446084907501ce044483885391de6054c08390690d9241bc289804709ca41e43c190a11222215c3ae46c989b6054e29c8ef3021241d408890710a5e054c06880cf01923a0c18290270f1641a440586c91272042483a852f01ce113c44f9302915b16bc99e489f8076212c42988f3123211dc39f855e9017054c29c8ef3021241d4289906f01920344067811120e20c14813878b1a110c167798e8300760c1442c880a90c73f84a8690729017042483a85150ebb039c04d45618e86157a29cc15301fa03fc7419027057648cc084907502a6044483880fd1d0603fc813863b057605b4837810120d214bc07380d11092214442989051182246429c85610ce2136483c898320da145c3fc881120f63acc3ae463b8b5e172c0a88f9a8a73054c08880fd01fe0aec0b6906f020241a40848ee520e905b607f9027020241a407e8e83021241d4838852f00d6039c020934500f21b4c424885323be23bc48c816d0ef641ec967906d039e636c99f856d20cd05b6084907511f24cf42d780ff204e0404834852f00d6039c8a8856120e619c447e8fe10112072c254954302d90aee81385391d05044626681111de603f408082b0822337bc0688153099a41e4260906f0b92042483a80e70a260444834810b020e3a0c31d86fd20f60aecb72880b0d111bf62998acc857741bc08490750a26025c0a980e71bde4cb415d90730a5a15743388761156118ee81389131222477c42b86fd1a990aee30495ff2216203a088c153098241bc08490750a26025c6f780d1099a41e42e483210f06133c74181110d921a1c88682bb0a6641cc83d91f90c124cb20a9c10920ea034406680cf20ee14c40a98673204e0414370810b1d063bcc834846720e218ec26686c9821241d4073907926061e0c9f4463b82a6119c83880cd019e0344084907520ee19cc81386e11e223bca233c0cd019e0344084907520ee19cc81386e11de60414741803b021641a423390730c76156c431907b05fe459483a851320de41a416782db05a6415c833805f0d9118ee2339073019a033c068810920ea19cc81386e11de6021c0828e8300ca042c8348531113e0b4c833873120f60bfc3bd8e5d244a18ec9588916913f033406780d1021241d433990270dc23bcc0828e8309d73ecc4ac4467821241d43399027019a033c06886e11de60414741853108a6042483a850d09da3d9c4844153a0ee054c83884671de613ac8138105045e3d84839422f820a3a0c01d822f021241d4298949710c7042c83481051d06021c035810920ea14c407380d1019a03246f785070a261cc4396906f20ce116ca4582f9115a22d48e788b723be218ca3e895f03ae3e6c02f8fe1025a227a456c2d305f201ac15c937b0432415c4cd8f6713ce075c0ed8fe1025a3e6a275c08700d6042483a853101ce07442758f7907ee472c48783050aba3a0c289810720de41a43c184dd20f113ae117810920ea14c44068e83020e41a417e82f920da419c45689131222471c483873120e6114c28689c11d5e13ac2db8fe10bf23e6c1e381a0915b042483a80e70aba14342b6480d821241d429880e7060a244c28a855c860b01d40fa810920ea03340648def238e477c979912702f23d4409280290b5e1f442e3933d048a41bc22685ab13be2b62117c10920ea14c4073822f20e6114c28691bc845f41ec4069069020e3a0c085902700d6042483a80cd045e29c44c28913121e477c79f893525e61d54182912702f216bc4564a71901a41a4085902703a2041c741810920ea14c407380d10e9e1d44538906f1e7e244c49b855d0c8e141c2fc948a9e7f03348e391df2bd64e4c97985af1f3605e4456422fa04e074483d8087021241d429880e7019a3de41fb91cb0eee21248e3907909b208ba406c08700d6042483a853101ce03446f782ff0ef6395c7bc89131222243c81391df10ae25142689235020a257c0ed906d1fc23a0c7b08f9b007641cc096809b0a0e144c91f906f07225ff4116899a88cf054c838806b20ee042483a810101fe41a4813846720e60234406907b05fe1dec7bc480da0e603f4741810920ea41dc79f880d20dd3cfe29880412e512036839808d01fe409c080906900d6042483a880d20ce) (q (ReplayFast.packedGroup 6 0xec06090730122171483789c10a1e535a048c5af0fa202448388def06e208b402d8635133a3dfc83782cf24c24b72060d23f0b8e1f4404881251bde51e44ef8371010e48fc2d781e7024a019400085c520de4b7447d91c710ae472c96482f7134641d2031c07503ea0aec83b81d102f23d44893812501e201940008def0f4a1e7c3d180c11de6021c01d838b06ae0d641a7906d0b8a41bc0319071229e08240a98fe1012206840f3923f2ec613f44d185af031a277c83a8e9b26b5054e01d907703a203c442a815320e5082606f82f7004e472c2d791c725b9054e04a818320da00ec83b806502a60634084d067060604220c6c087059a1cc4167907b01320c2c4524063824a37bc2e78171247e034c7f0885520e611848fc89df18e2415c398806320cd05b606a815882a73f8483b812f20de01742d5815906a6113422d84a520e623ec2fd990e825f113c81c84a48223214c98140c180ea07d415d907703a205e47a8912701e2019406081e71fc202240f6906d01be0154047907703a20d5c1ac884302de113435880c920ce0c0c1db810918c217ec839846120e2453ca144109876e02244c383b70112063446c888f20690326b0c82cc8183015404787a30f3e0aec89381251bde009c1c58359069e0e6c2d785cf20da06ac0ac844d20e2453c7f089ad011212948e398db2396419c18584c4808b477c91940018222000477980fd1d060404834810920ea032483b85310182409c0e8804511364d648338235019e0d5c05182cc808b00047798153020241a406490770182409c084907502221b2c20c839e8003032483b80c1204e042483a86730a62039c04385390aba2444487891510ae226c365809b0002011401d83f720ae3a0c14b90690646027a060c0c920ee044406880cd019e1b840858ef320d205b47a8812f111a030416782d3041e419c7f081d7046a0b3408b92a4818304bc42c80cd019e03443708ef3020a3a0c01d80c1021241d407393392b86027483790730a0e522a097c16d1ea2033406780d10dc23bcc0828e83019241dc08891c723be4bcc0ba8f9b025e56ac1e285af20e2119c4e0822e82db032483b81a31fc2075c088816d0456033406780d10dc23bcc04381051d0600ec0859069021241d406490770a624c0c75c884b05fa0bfc17c885720da41ec83383c3059a1cc416795c320e505b606680cf01a21b847798087020a3a0c01d810b20d2042483a80c920ee14c482b93031d720b6c42582ff05f2215c83d90672b8615b2060c5f9019204440b68ef30412409c0828e830182119c83883ab078a3e6c275956909863f82275cf671119130e0859069020a3a0c10781a312e20f260ba8f50878b04bc2e795aa8757032483b811103b607741e2439f871641b2060c209204e04140b68ef3019241dc1cf80c11b3a3d84838822f845e41ca1cfc0e7021241d406490770a6205b47798209204e0414741810b20d20eac198906f022219141cf8f9b071641b417e86c887573d9c49b420982da3bcc0849075019241dc298811101ce19cc0e8820920da0e2c7cd833120de0e7c322893710f25f7c44f439f819241dc2db880a8663144cb8292c88413032483b81d1021241d433981f502da3bcc08880e7019a082410286cb083241a40838e83224e04bc0b885cf101a41c2104c0c920ee074408490750ce6021c29880e7112a227449a89190c8e15743fd850d20f641cc39883031b3a2514035907082db042483a80c920ee14c408880e701fa040407f8e8320d2409c032867303a2054c1c5906d08320bf43658895126a48d432284c31fc1054e0849075019241dc07f90270ce603f40738f9b224e3cd444c91df07550326104906f0192409c084907502da3f840a9810701fa41a477980470a264b248c0885f1232489483d8e8520da110420c82fd14ba46ac2978207899e41c20a9c16d1fc20824837811102a6032481384eb021241d40738e83073e209c020898b1092213c03b8ef31112226c080820520d219c420c880f20da17e41c5818b023a3e6a0b6c20920de0444064902709d61e8c3cf87a5021241d407380cf1bde081c741839f00ca209c4c591df1de604040b680a3014a41a41e4947720ce41cc2969542840f0824837811102a6032481384eb0f461e7c084907501ce03346f7810701fa41a477980470a264b24107885b10ba217c44d88c11232489483d8e8520da106417e82070662156401386f7244d0826104875d89b63a0a275c1cf039a0f16836838b1f350c1652c8fe08413032481383c51f36073403a839f00ca0444084907501ce1304838852f060a0404834923323be550c83382350412023404490731fc204cc14f4209822201d40649027098241c4182810120d201941e28f9b039a042483a852f01ce0e7c91991df2a86419c11a81530f4a13ac83684a920f6397c09981ab041113ae03a80c9204e13048388305020241a408490750a5e0e7c0328e5910920eaa1e2c11102a604bcc69439f8192054c08887a30f3e03346f78027224d03260a981110f461e7c06880cd1bde0414741839f20de03240138f9b02ea4f6c3438f510b5617dc26c912c81930e7c83780c901a2033c3c59069019a1b8477981051d06042483a83c50a1a41cc22d89710222033c06482cf05b60b4c82b90670456017c40282cc878b4bcc42588570076) (ReplayFast.packedGroup 6 0x3f8404481b5036e06cc3858783045610c483681d505fa25a2115c2ab20d203ec7a88fe1022e37bc22187092226141c83b81d702a508660319027003a06d40db8def253e4a72107d071138212ac8398ea11d650446267801d00c6409c08881b31ea1044674184c120de03d4031902702ea3e6c2e795ab247e00cc7f084cd20f2044498291f9320241dc839907b0bf61424ab297210df9044603190271d0605d47cd85cf2b56133400e808f000212dc13f80538dca0ac200ec01d20de130400e906f09b23bcc0319027041e077c7f081e520ee41c40298f9b0b6e08ac83981e320da044406980c100ce03bc0439079043241b47f0873125b6419a116c4db20dd08ae2868a64843341ec759877718a1083e0888053003a41bc7cd8def1f56035410787cb2582136c2e283c91d05083e1c98063204e10b456183db23221894048cdef253d014e00e906f09b63a0c1078063204e014c779811103c205c4016801d20de000426c907900e60244839821d1d661c0c16a85f5266e3da2048c50d0121083e00e8ede80a716bc088801d20de3bcc03190270fa242fc1078f510086086483c8b0b00e608ac37293370bd6173c838805304ea60ac16a90730a9a3aca115c2191de600748378111041e3d4402190bf0b5e018c81381e124d60d641e28053a0f22c2c0009071305641cc45380531d064fdc759821d8626153493a4219803a24e2107c01d20de082606a818d824a17120bec0ef2402026a088c01d1a1241ba048c03b318e212c42b80ef013500767798513008e11b42ab809102fa04440c6809520e6148c228847501aa1664016801d141a05640a18f50831b3a0c28980ef00c6409c06086071096214c42b89190ac22562088c0911d063bcc47b811082fb024474190691de63d9c28988591212244c4ac922505a641ec833873131f641ca04ed5ab1f350246272907901223bcc14b90570a26027447a9561089e081a04ec513008e03bc42c82df01390306299853120f622bc83b4091a0f23bcc289846d01de41a43c180c11fc205f4048855e82fb155c297852d0a6241c4839907708c2623c74c40c18f062c2c28980ef00c6409c000809104da48942af907320f614ac29884cb20ee41b41c183191122419a048c91110ae4b22031c0631d0602447cd81731ea2133c26d805109c241c48379075089e14bc27280d501f241e40978fe1023a0634779851306624b240608d1302fa19cc42f915920d22464136418d81223e6c0b98f5100c63a0c02884db20de138483a84cf20e2113c06a80f9025e3f8408e808909ca14bc0e680670032054c0bec0631d06136c83784e120ea133c838844f01f2139483c852f052e415cab088f512261df42af4019a0f2000428380b1059e05f414b940f0032415c833847108e6087431c417da0f241a4155878312d20b9c52a4019852e503c82b9067009a1b0c10e801882a7022483c906905561e0c4b4855f05fa0be4488906d20ce222c11482e7254a44e2097c12702b206ac2cc8ef30183144c7e7409180c63a0c04884e520f1024604880631d060304064c4e120e9030607c923f0b5e079ca4d84db0dde41c48379077229e4cf433991c7122662fc4c2855d20d21ddc284907b10ce41ca048c0631d063f840488f51022e136c83780c9005a138427284cf20ea41e483880f90a5e113c091907701820372091d07100d614bc00081ef00e6042433d8a0f20da4c5c8334109a0e241ec7598b2b0eee255206ec0c9003e133c838806b09c241d429780f909ca41e406a8131006600b401884db20de3f847a88117039602240fa8def20ee19cc1988ef301ba41b41c892d704160424834878312d20be417f90670e5e41ea084c00109b61394bae931d170a1fb431287e90bed037604483e9220a4c5c8349067061a0b8c45582cc8193136c8378fe11ea2045c0e58089244241dc27084e5099e41d483c9071229e03e43398b0b00d60cc477980d5018205c410581ed20da441498b906920ce0b8c1da40c18ce603e42d7933d238e244c994409180c63a0c09280d5245e02442f298d28123018c74180d5024a48bc83b83bb024a018c74180d5245e04e40ad85e50be613942f7907909c201cc0be907519ea220433991a1118e4f0c61e406383ea01d40bc91271ea2049415d907700c602442e78171247e0d440708fe1255a47e48379073098e17ec94890748123018c03a81f5057605e47a891270122054c06a81ed15fe03840698fe120ee049407885c520de010406e91a12dfa0e54bbc87b10f8a0304b0896e10bee3bcc11888550a0a41ca060d071089e01040f6906d01c2037c7f0914f20ee0744078806503ea16642d480c11de6070c09788551f9e0f9c08490730a0e2b4a060c59903da41b406f907103a203c40328075018216c408480c9089e01040f6906d01c202240e880f100ca06342538123109601ea091c22920ae086401a844f20da02240fa88f3105e0d2c23c81230a0e1af436185052822259c8399069088232520c6c8fb238e23cc8e5834b05fa141ca089068818341c402080f101810376837914f20e204946f785af0b8e17440978ef300aa03720a9c07503ea0aec8a7907102f23d44893812501e205c42d780d50b8a41bc02080c1a6aa4b72048c07503ea0aec8a7806320ee07440bc8f51224e03c40d58ef3247e171c2d79071024a)))) (q (q (ReplayFast.packedGroup 6 0x153c8fc860d099a4c64337401d803a19c400580eb1de601540d981ab204e3f8404481cb008a41bc097907501f2081444c91df30423a0c267806320e213947cd806b089e14bc08e8208825f03ac77981b9069d01160758ef3037200740b6875d01d63bcc0d9902703563f840e5801d0ce2002c83a80f9040a011444c40eb803a19c4186906f045a3a0c1a5902701d641d4074800b25e604bc42790771136298a075c0eb1fc206b41a7c01d02db37bc34740eb8696409c1168e83003a19c4005816d01d50d2e116801d03463f841a58f9b0bd25f821a5c3251d06002c42492f2864b002c8d4422d845a0c3618680ef01d2024483a430d803a19c41868f9b064a1384267907520e214bc19843258ce2002c741898b20ea1a4c813816d1e690c3600e867100160494910907700c63a0c4c590750d26409c0e88f7482db226409dd1df25e5018e2f78050803b002c031813b20de00740b685070a323bcc023827f812208be97980e925f105b6031822f003b04ec837801d02da0144741804120e6002c13f8ef325e603a428792f884ff05b4092801d01aa5b820b6cf9b20e604ec8378063001613842638e8320e214d4aa08063098e41c42db816d20ed06ee2a2804120e22c2c033800b000203c40e694db24524d144248eb3111225149d182f720da03941f581eb27d63f820b6c0630a8a131c8388535027641bc2708e8300821144000816d109223bc41a857282db3a0c005807c8277134c031412f81f2002c01d92f31096213c42b889b01364fd4075850710c5042607c800b1fa10146092805102d901de741800b2511018e83a801d0016000403b902701f204ec83780631d06133c02884e520e241e406a844f161648bc09781251fc23e6c0dd907704d216bc2fb87d3021219ecba64269aa964cf2104c0f900163cd4198889d1de6246400c855c837703e43398837112a3cd2031c00b027641bcc1088531232213c44d8849111221d403a902701f2007409c898b1de606e40d581bb1fc202240e582050ce641dc31d85db0bee3e6c94a956900c62dac8a891408277409c09d82091f3504ee260907109b63a0c26c80f9003a002c0a885af0b6e17dc83b912d0bba19942fc81cd003a223c44d956904d23f8420b812703d6066c8b6977d19f901de83a807720de136c26084d920f22c2c83a8e8301ea41c400581b303463bcc7f0803b25e62124425888910ae026c9fa850720e6116ca3a88870b8a06340898f9b03a620dc0c594ef20ed01de03b8e83099e13948389079089e14bc0d98ef3008e144c964817d05be21641e988f515d101de00581b313163bca031c0f9001637bc74180650082608403b8849109e105c44d82050ab2251417b832520d24bac89182ae803b007483a8599001616ac2d2906f0bca17cc031850704fe3a0c26784e520e241e409d82df05760f4a16fc44f11f6471c47989132ac2415c14b906901f61e0c85042bb8576605c5c842bb8e1e2b8a13fc00b1bde03d402098211096214c4798919069611d423d9071089a1144266907320f202548fc86fd0d8641ec82b932f0df2277a031c0630b5641bc00e9075001617942888b5c80c716ac837801d20ea166400585af04fe41c422782bb05be3a0c020806330410b7e00585f316ca13940399078857716ac288906e84ff17cc2d5906f0b4a16640058def099e1334741907900826084585884b11e609fc28985091de641cc02a84610cf247e213fc00b16ca11ec3898b6280c7533c425401d8b5641bc13f907308a200742cc800b09c216942d485e509be17cc74190791cc2415c03192f520f241cc98c8cc30562143c2c78ef280c709d4031930084ff0074117c001045d09d6005866516f641da117c5410ae508662a2857280c716fcbcd401d8a0e0074031902681932dcc6378b7680c7166427085ab1d0641bc07880410016131c03c9071109623cc1a5401d8c4e141c2cc800b0912179483797d12fc23e6c27084df098e3a0c83c907100820d2c47888f711f220dc429988520ee4a0c83d88af20d1002e0319027003a41d4349800b1de60324741803b01d2134c83784df098e4c0c83c82b120e22124425844f11f2215c595809b20f6141c1bb411181aa082a005c01d20ea002c048c4e11d05002e00e90750222146483985070122018c81381a51fc206cc7a88117036e37bc0ba8f9b26660aec13f8427086e41dc83690690a6e17ec17e80f300150446064801d20ea137c088858f055d044600e907500c6409c0d98f5101923a0c263907109a641bc22784df20f206dc0ba8f9b01224ccc13f914f034a3f8415d81e1007a022408b808f20d203cc7328a9d26ae0bdc4708eb28193032400ec11120e214bc00e8063204e00040d981a5036e3d447f082191d0605d401e8f9b03c208bc10b82bb04e909fe0f092210b9604c410a827e8577018c813800103c2085c0eb81d520ee41b491085cb080a04c413fce4f0cc909d674180891bde109c21b906d20d20bf4c81422f803a02460319027036a06dc0484219803a018c81381b5036e37bc94f811120e20074031902703663d4411782191f36136c83781a51fc2045c0da81b72e8641dc2db933d11fe1bcc4cc422f803a018c81381b7022237bc2728437045741e4813841720e214bc035906901f61e0c115907b1d664d3c461895700e61c62115d069034a) (q (ReplayFast.packedGroup 6 0x3e4283855d099e04247414045818241c400c902700a6146483a80f9003a3d442e48045099e13348fc8fe11d0629642fc81ad0ce24c6433240458b9207ac02240c1803a3d4400c902702463f840e5808901d60374029851920ea141c0a8906f012a000409782f701ca07c4060906c825f14bc227806b01f2012c4a2924311e2297a091c0eb01ba014c28c90750a5e006481380f90a3a025400580011bde07ac07282f7035e1fdc34288fd0b5e172c7cd81cd253503ae029851920ea0064075902681bb014c28c90750032409c07c800b01b9014e00c90270016014c83a80f9024603762a580dc8247014c83a8019204e0544837801d1ea2048c09785af0b92172c8388f9b0a5e4b740a9d11b2fbd04be0918019204e00747a8812f20e21a04a3b85f9099e3f8452c8e82825f048c6f7812f1d065ddc1f381530d0a19fc3fb4153825e3a0cbbb82cf009e014c83a852f00d6048c00c902701f200747a888fd1fc22e1404481170396187c33381f120da4c5c8338731281e41ec834830b0ef646b2097c05320ea14bc0a8906f089e01ac091862d0032409c07c801d1ea2012c274800b30424d1442488f911124cf43de812f0ce223f47f08089022e072c437818b109a20ac870857d06921a8c4b5412f8016014c83a815120de6084427889b0a5e01ac0918019204e03e404a8001025e039417b81531fc223f43068e990d0a19bc019802308d216d440c93810161054e04481cb1d9d048e00c902700a641d4075c0f90016037683b81d10ce608140a8906f001622648ef98211d06081c44a816300160544837889923be608474191c720ee0064813801d267a05b441b80b581ba3e6a029c0190412409a00cc001061a3bcc00c85410a3208b200cc15120de0254005800120ea0064741806501ea608442480b520e2152402980e50706281c0f190771fc241b4298923501830c2c262830280a70004005809520ea09a400c80b520e215248fc84cd01d63e6c0a8906f1d0660848ef80df20ea3a0c07a80650002014c83681d9056203043fa98db20cd03ae0759274816b002c0a8906f00323a0cc1088531232212447c91df01ea0194134830d1de600041e980b51f3656ac1a881e1003e3f84044812303ae075483b906d0a960e0c20893da824714bc04a800123960bdc072854d20f63a3c3a782ff20ce42848348507281d02d62978269013a002c0a8906f00323a0cc10884910ea477c07a80650002551483b868711fa0e0c7f082f70112074c8e5409d803a3d440898115013900661868ef302a241bc04a8001099e1394838907900d6113c297801905be0d3c2538eb30a9a132c05a906d10ea048c83480fb034a3f840ea8152824702540058001043a22bc7cd954520ed02d6227801d1ea2012c478890f2ac211dc82b870d052e428407d906880330c34779804f099e41c4297815120de113c03584e520f2025400e8f51034a3f840448117003202d40eb81d320ee048c7cd438b8002013c00e8f5120de012c005933d05be141c0d280b11fc2477408b8b7108e20522134c15120de002c0b18849304209a474141638b5e054483788f910ea4cf483885c902c641da134c5af061a3bcc0a8906f003a3d44005804f099e1394838907900d6113c99e852f05be06947f08089022e09a400c8f9b03ae0dde2e5907686e31384021430d803a05447a8804309c23a0c837804b001608bc283830c86a755142db887f12064b720a8c1511de6134c0214351825a56aa0a8c45b003a3d4400581510a36016426d8e83007a134c83a80f500f2212c8cd8351093a16640a48115022e3e6c91f8fe086a31364000851b284a5eb414f8353291a187c1a8435386a61364269907509b6054426090711d0603d403b895b0a5e41e42a5854d20ee56fc83d8eb30e061ddc4b9875686a31364000851b284a5eb414f800b003a3d4426d8e83007a134c83a80f500f2212402c948d2b7e06641a8435389b2134c83a84db098241c474180f500ee244c297907900b2000428d942508b619c431297f5317e4e3c834881f281e1c7a1a8c3e72bfe152c7f08095003a00046f78b850fee0e0c0f2868d057e419c8f2906d0cf6202439b8e9f1e9e518c5e443058d1615ca0d6c54f08c21a04283809500024c14182812f03d607940f88897112a22747f0902720da215c48c81ad23ca41d483387310aba14cc83d43058d5a0394333866f1e861dcc3b6420f803a3d440f081e7060a409a021c3511d0641d400e8f510086002c107435189b641d4837800b13163a0c00e8f510086081c964885911ea144c1a5844f14bd0d3e00e8f51022a045c7cd8fe1293648fc4569070869714bc289817c841f14541174163803a3d4400585af0b9e058c7cd4151898241c402c851b0002509422d85af003a3d4400584db09a613642f28e8320ea41e424e803d01ea14bcbd6807900ee0a7c4248913022623e40a8820f1f36172cadf41518016527c379852f012a00747a8800102a24a54c139545204e3f84836907707063a6433d83110a0e41ec9339068861b3a0c005800120de262c83a8541045b1a4c2b94209812203c4104884f113615040008573001619c4341820503a241da104c01d2a923d420d6c01d1ea2141c28c95331de505b62d785b7247e3e6a097c00b03de07947cd8f35204d03ae18782b080c7608491c89b4808b) (ReplayFast.packedGroup 6 0x3ae40f8c3b01d61794616410980e63132075c821182a03ac0ff8b4c81d728bc2378c350b0e588c9e588071f8653d2065cf8d188503069d589f509f654a4bab8f4b0156036c58e82c709dd024639f874300f2024406a8ba6812301e40488f80816b18acb50843316264f2a04ec5791cfd024606a809100f21cfc6118c4722c625dc496891d0f66288c1f380af013a30cc219945f0e9611b442390df0b3502768fd85791cf9024639f807901aa308c7988743174e024409c80af013a30cc8fd87b51882600439f807901aa308c79880910e862e9c057809d186615e41f3813926fe3af461c871b0cfa1df4b07409d93ea3e7a048c73f00f203547988a2318461d0c5d3862b07ce02bc55781c503ea077c0488f9d182502463a1873f01aa2e9c5118f3100e61f6c4bf8981128623b421187810cfa30e44e2905f1d7901e639f80b5013a01e48258090813b02d439f809d01960244060813901d62e4cb2e8ce481d73b048b1823b12ee234405840cb816a0b1439f809d019633943d9837b0ee21cfc555809d016a0b1469183d90c5602bc1bd8c7f0389032eb2e9435172604e40ae916316fa25dc2bc891d125a336c2cd4079818204e403c40c180e6512a03cc09d016a0d2439f807904760d944668981016f01cc3ed4079955e07d4315836107ce5c9c05886df11a62344190897911ce108c3ec80790f62276205ac73f0e860dccb2e8bd6816318ac1f380af18f20dea04ec7410e7e2c244cf409196a2597462d408f8f6a252c373407998263214b2e8b5680ef00d4011826480c7614432940538816170a021d825056e010c8f48bd480871d0c66e402d8dae006632780cb063e55da005c0cf0626612a000c02d1d06000400c90730016131c2609075018241ba016c4cf000300042708e83003a3d4401e802d003241cc838800b308500060169071003241cc00e8f51001641d44e0890310a60004741803d1cf100060218ef300c6409c000801920e600b483889c111f6466c83a85e909b613941c590788003018c81380431de606dc83a80531bde000407a80fb1d0641a421b929c80030064839802d20e22704481885300c6409c0218ef3036a06dc0d2808f20ea014c00e8f5100160004bb78e8310824a7408880770a0e1424058906f067a1374115407780c6409c029801920e600b483889c100863bcc47d8907034a3f84be58376805b16bc031902700a6078400c9073003a3d44005802d1d0600f4ad5809d06a204c47f080770d0e1a4c83b907503ae17ec07a8a2a80ef018c8138001042e08541018274805b16bc031902700a6078400c801d1bde48fc0b888a9164a3f84016820b253a17d4c358063204e0064839800b0d0e139483b90790bf601cc5c14053a0e2018c81380011f36014c03b85af0b6e41dc0f28687042e01e4047811080f30dc4779407780ee0064839907108a614d403c8f9b003a3d44005816480a73e6c838801920e600747a8800b1d0600f402980b5138101e621d887680a702dc74180771f3641c42d785b720ee00747a8803d003241cc83884530a6a002c048907501ea014c03c4091a0e2018c813801920e6002c88780910bf2147c9a18ef30276242205bc01d1ea23a0c01e80771f36045400c907320e214d40319027001641bc1a980b720ee16bc0759075221e17e49a192e7121103ae00c907300160306c10836d1091024603190270d0e000410c4077803a3d447cd8115003241cc838853500c6409c00580010a0e01dc83a809120de0d4c83b8545060902de02592dd016b23fc48186f310a6190cbc340919f3601dc269907480ef00648398063204e14342848ef320de06947f0807701ea1d7203bc01d1ea2002c26d8e83007a01e4192884880c7030404890750ce60064839800b016a41c403b906f00c6133c74140b5816a01dc83740b5803241cc22980c1012241d433980f90a6e002c28480630aba3a0c48980b5238e091203bc091018241d433980f903a2002c26d807711320812048c0c103a20064839801d1ea2002c269906f0096024427084c71d0641c4078807923be2c32048c0b7012102d62d780c10c5a00740b685b7016902de05b801d1ea2134c837804b003241cc0608537001601e442484c720e24d1441b8f9b09be03ac084907920d22c2c1378eb28213006483981e71d8a083a075c00105fa0be417f906d20ce41ec04992188183030483b40dd9306396445c40c181ba41c400c9073003a3d4407580c10b5e172c4e081531f3503ae00c907301ba41c4229853500d600747a8800b0002134c26d84d920ea3a0c83c80f9007a01e45858077109223e443a84a71d6619ec83681cf31b6419c50781eb03de3f847cd811702c1030600c907301ba41c429a806b011a002c000906f0182151427084df1d0641e4078934524522c2c75988491642251417b80e503de06ec7cd40c1a0de006483980dd20e2114c29a800b20ea142407584e5018103ae837907120f2139c00c907320ea142400e8f51009614d408480eb20ae1b0ca4941098a12012c229891311ea1afc23b40eb803241cc136829720d1037600c9073001613048378451098e41d42968509099e0306741982100a7555c42440458c82199200cc0451de60064813801d1ea2010c0a8906f0096002c104850704fd0116029851920ea0064813804520ee19cc29880c120e2))) (q (ReplayFast.packedGroup 6 0x6ee1a387a6836f06ec60e91e9036d06ee39f8c38836f2e943a18c3a836b1fbc3f69022835b211467341a782da31ac35388eb2d2e095c245844a830f189c355416d8e7e31b2016cd4f07de329a00cc02d2fa6510432b87cb003215a2016d4410f9600b4744864f103e18642a6816c830b03bc198416d8c2a18440d3879729610596039806302960b540a182ba829701cc67441118b6a128a064c5f301922e644a980c90be6275c244811117222f8cb4b41118be660fc064c185019217945ba816502da2e3c368848f07b6052c0a988eb04765e5c4e888eb0c520364bae97a91702162c088936b185217620c2c0c9030a05b45c7418581922d4c2f28b750f6e1b440a5815302ff0514a21416d8d6e03243a28b6306e612242f280c916ea059480c974109f62e020b2c5ef1712032606485ef14721cfc5c340c98bca17cc0b6816502fe28e406a80c912ee231c0a991ef0e7e2d44825837282ff17cc0b685e5047623ac0bf80c98fb643ac064417f847625dc39f88eb02da2e3438885e516e224b40bf899f0c4e058c5be91332316438a0bfc4891ce505960b28a391e5505b6a29816506d63caa0b2c16d091e1ecc0b287d512ea43b43a092f50e3a05fc35396892da21d2c5b094f502222dfa0bfc7f90bde17945ae8b73081a2decae3416d8e7e1ecc0b287d512ea43b44bb892d0ff21d042f28b5f16e25a24b68874b171a4d2420684e92c5505963fc87410f66179438887130da22d7c5c6840d0d5a2df43ec8a4b0afa2dc20a9c15302ca2d220a9d8391696141c0a941658e822d320b1d45f0b0e03640d597fa82a71b3c5a44151af1a1b320a3ceb31d3904be15e83f08213263436a898e81d72a6458140cba8aa528204ed777157d012e5148a2d019630940848c350af203ac6078151182a04bc61d80b712ee25fc4c0891d125a250c4768a0319aa054c04e8163009618c42fe852d0ce9012e0c381850096472c4a28871121e051c0ff867d0a22157a0b1c201298619f204ec09d0212032c0a880b712ee2474501846d2a1e2f2c0758c15181e0facaa6832304ae2ea20a9c09d0212032c0978c3b016e25dc48e8a0308da543c496897901d61a9c0a98c0f186a1eac6128a2f02c64d9c9b5834709d230b42bd8b1918523d4a097c153258a027406581090f5628bc3ec89772f3224741f38a03166e11b409789c482a302740a8815312da2cda0b1c92f11a60f5a0a9c0eb189e303c04e815302c60fbc7b18c1482c7313c0a9809d01d6054460780cb021230d43d58a2f00e643c48c191f70e9618fc59b897713021d4c9e78c2d1dce234447682b516320ef40c18bf7182a5dfc0fa8b292a1e12640ac94fe81d703ac1fe809c81d702741ed816301d6329459b40eb81d62cda0b1c3db013a1eac62781530c4a1fdc35380cb184a042461a8a2f22c625dc59b891d125a280c66a846d0272543c097869507b62ffc0e08183032e064c9b38f971d9613a47d2919682a702743538109186a032c6128c3b0276458a084c09d016a042447541519106027205ac09d0f56032c612861d0d4e13ec0a8815301d6429488e8a6928d230b47a980b482a713ec2de809c82a3054404e91030e96054c0b388e882a7032c04e8c25214a30b48758977123a44ac2368a6882a3027488186a709de0c64517815113621d9c36b415182a20274881874b033a23a20a8cf63013902d62368bc529f9027605a8c43013a30b40658c2521d625dc48e9637184244ac27d846d2e823e3205acc43013a30b40658c2521d625dc48e9637184230d43a38e7b1751027604e85e91875027657080cb184a310c62494670e8a25dc4bf8c21123a250c04e81390b462b2c66a409d82a2310c3a28c211892519c4bb892d123a1d1c5d4809d2636313a04ec3e7019602742368a030b1a02d20a8cc431892519c4bb892d123a032c3a28c210ce21f4c0a888290e8e2ea41f3809d08da280c2c687690f2a451a04ec0cb013a30920a8c0cb184a1d146108c4928ce25dc496891d214a280c23687471752027604e80af28be30d209dc5791495042612b8b368197032c59b81091106310a084cf730197042407593250276032a084c13b188628bc62781091876054c1f0819f00e647dc0a8897512fe30d48768943027e53dc9c187470aae1d2c0fa8ba91fb259ec55095ad155e049cb694153989e042409d8c430fa620a49928f8c8213178c51787d30f5a2fdc0848151186a47dc4ba90ed182a30b40bf863f0ad6303c4c483e91fb505462c389f51f16588c06d413b827630ec24a8bcb145e1f6c4ba90ed02a2313c0a98c350b0e4f020a9c49517961f6c4ba90ed12ee24b45f1864b23d2089409f863329ee15d42ab89890e9655541f48737029e3f6c114910882a328bc24a8be30c9647a409d8c3b0f5a03ac53484e3186a3b9c0888c2d0b0a53e43e48924827704ec62784951796178c0fb87d512ea43b44bb892d145e2f8c32591e9185a189c7b18c1502a20f6c5218c350afa18fcb4689890e960fa4302955d15da060c7544151989e303c666817f186904ee24a812f145e03ac32a412f8ade4602088c7b7092a2f2c899962f0aae13a489b40eb81d60444091c977016d04460888c35184a24b448e8a0308da02745d48747262a310a088c81f184a30ec3f78a2f00e61f6c85284fb075e30b40ca9245014a02ac2da8fc30e69) (q (ReplayFast.packedGroup 6 0x2a0a1cfc39f0e8a282a1cfc93311ae566c3a28a3c822300d4075881d01aa022404693fb149a2b74510959b11aa4c944989367155100d60758035014602a41f3808527a20b141af83cf081e04421c3c089011a022c5378adb034e010cb01937881d700d405780eb073e0e1c1e183d307830224046808b0e820f0453043c387ce00d4075839f014602a405783c307a71d0454643c3810a022404593d10cd20b143d1835f1e5e3a7c7f983cf204a19ec7e986731fe90e7e57e9423079103ae01a80eb015e187c1e183d3166a29ec044808b1896294c9bc88d7132639d41cf43d3814602bc044808b189604cc1e983ed1fe6402c17382e3062e5ed431e43ed810a0224045855b153e28f49bc88d7132639d4ae28a87075a19743908fcc87a702bc1e9855b07d72a7c1f78a3c87a70f9c3d48089011a022c8078ff305c61cc4a588ffd202e1de480187e320290f0e7978bf5246d04ce3a08a6081d702bc09940358786207401a80eb032a066405180a904021cd439d82c3141e3eb2075c3c3103a02bc044808d011603ac09983c90e82298454f83c1947a0f0454443c9811202340458a7b166a294c57283c1a2864de2182c0890116475c1828a6b15de4de45234305a3ae24ac044808d01164ee430193bd14b504ce546874115f903ae01a83c3103a02a40cb820109e100d601a83c3103a557c05488c902660f0c40e803505ce1c7c05780eb060a0e1e59a8741153d0c1640e955f064a02241828a73149a2b7456483ef22b90c960d086810f521f0ca8d85e1085e0384ab143058d020b9c79787a9060a0eb43e086ad2042602c59187630eca20743f092d1050a139a182c7b90112022c1e087450c6e29849038a3c81d7028c05480850326065c07584a330aa4132131c7450e7e2a52099c3c3103a00d4173871f015e32fa01ac3c3103a02bc04283c9006a04cc65f4035814602a40578c4b0326065c162955b01d600d41008ea2826702141e183c9103a557c0d281ab015202bc1c3813304c6483c1928fad03422d1c1824387903a557c79780330d66080c28184ff231206841e982e3103a1cc410185ed0a061acc05980bf017a1cac77a87e5078257bc7a08a1d070e3edc8218649235d0e1e4b183870ef6431a1e9c0df103a3a7c75387c104f61c8c9684325814602bc19295ad032a14047658688826706940d880a907ce1ea41618733006e15c4099966687931f849ba43c383621ea487e439bafba0e6a1e0cac90e7e2b421cdc0d507350eae4f98743161d0e6e41185f127de0f6c1d5839b14210eae1d5838b8716276a1d5c3ab02860f5c1d7c9dd0e86294a1d5c9a90e86273a1cdc0890116279452095d5047e57245544339867217d419c8f6307350ce61d583c3078227541e183ab07822bac0428089011a021c04580d514660ebc55c83c903ea10fc59c93b90c6624cc49888d71322566c52b8b310e821d0caf98a9b13fe0eb40578b03058a0ce42ea8f0287930eac1e183c115d6035451983af15720f0c1d583c115d60f2421f8b388793022404693b9125a24fc9c143c181aa0f4c1e083eb07da17cc2f683c887db24cc46b959b0be60e9c52043eb8be628421e0c3eb07da0f0450543ed811a0224af3912914410fae046808926ce24cc46b892f123e20943d496c12b3626bca4189b70e82273a1e9c3d30bda2b021ebd3b32b350f4e50c89bf07a62a9441283ec87a750cc1d38a4687930224046936721c62a8a1e1c3ab16022b6c2f68ac50afa022404680d50c0606dc49988d72b360e9c0d343af82864eea1d5c5bb07210e7e2f68ad087230e441cdcb150e7e2cc21c8cb31072247a43a08a9a872327fc3a18b3087171d0c516438383fe4e0a1bbc7a10b16161c2c48035156601bc01b436da6d60db487143718c7a0afc05186610cbd0db60c184e90cd10d4e1f3861f0c7a2ffc7d6435187b6161c2c9819b0b024204402422b845603621a7c73f040d0d2e6cc8d8f0ef6367a199c153224208ba181c155029e06ac1818331a43e0bd201ac035064b1ad4192409381260c12192c2c306090c8e81d90450d86406a18cc2a307290c4e14d8f5c861b02547de43058e6e525439d4303a62600da17bd0952152106481e42df8fda1fbc75442c7aeca4f4a15ecd910fed0aee57d8d2a856f1d0c5d0427f8c6e1d344e5855b0e7e128213ccd0518c60fbc645417b81aa081a0a5c07302720adc09c827501aa018c0a1814b00e6179416a8b0b04f21c340bd8c9f04fe179416a870d1a0609d415d8e8712010aee6978d1d0c5e1dfcaa3427984ea04e406a806302860aec039814b0bca342c13f8d37057a0364692827909d229d4ba08d3a857b122453a417b81aa084c0bd42bb827201cc0fa82b79a762abc53a427f8bde052a13ac2bb172a2e3438982d484df193490b426da3de069a134c0d5157d091603987d6845f08bc5a8824523d22cec3a18b52848b2d3c3a08b52845f1cfc5a9422d8aa60112115c3db0c52066c0b394232d9d08960ff87de843b00ec11740ef81de4fd210cc7b72c5d01be1f3806e842b1ad47b7420f87ce2f0a104c1d32ad106760ce8166830f61e40c3420780963132102c1e910c1063e3b1818e84071acc66342018d5a3cca0fbc0470695075e01f833331990546393966f07521f143d586a7289a4fec9ba92f502a21a947ad892708b642120dbc1b71875) (ReplayFast.packedGroup 6 0x1dccaff8609014a199c76a8ee30ba658b4ad48edc806b003c3df800d0f5200d43989643228a33c49ee4035808a021c04583a91df5003e40e87a9001e00d402e800d011202340458ff1062e2694046808901163fc4006805d227208dc11a90f71fca1d8480083ad103a1efc3d48089011a118c3f3900d0dba404a02ec00d001e207406a87a901120234045914500ba3fc48048ea50e5e08a457b821f1fba3f5c7fd841913c2282411f8a730e4e57f202ec00f008b20743d48035835e06c43fb400f810e0234088400d8f520234043808b006a0114075822d00ba3c04735800d2c36590cbc48205026a5a62006c06f006a01747358087011a022c78080eb001a3c5cbb489b8801b023402e8087006a003c79480b3008a03ac73581a11d9a08b4792800d017e02ec05e824d0ff616bc54f81690e8221f2007c5ed006a021c046805d01d639ac3548f1700de01140d08ecd045a3c940e385b71e3e130478d8119001e54941ff4119810e023404591951e01003e043808d01163c0400780bd0da61bec3788ef71e4e1b0c1358ef1234e0b844248f09269a133c72240b380ba00d43158fc10a4901be02280eb006a0174116808501c603841a68f65010e02340458f0101c639ac0709189026a4f8c0d08ecd1e4a1ea4b0a8f1700de15443978f1f0f4e16dc3e181c680df02340438f251e524f3c3fd8b1b0e8a2a7a02ec0eb008a1ea402e80e301c230dc2a68415016601bc9f195630e66599a02ec22d01d6011401a87a900ba4bbc05981190f7e447cb0d8205085d04669778087011602143548efd02660deca2d8a6d03220462099c08b010e4bbc0d08ec71e061a041928eff0b6e071a08cc4f913a502ce01a92ef045a03ac1f396430166483c17840b3810e00d40458f07045a590c78192ef01d6011477e8157049a0c948f48b1b0e7e02ca02ec7c5045a03ac02287312c861ea402e93ad00de4f8cab193ec80df08b4b2180eb008a00d4044808d010e3b847718edb049a1fec2f38a5b15de2af49b3893311ae3b64acd83a3146d017611680eb0e62590c01a83e7010a022404395ad0e660464315955d2f5e01747708ee3038a3b6c3fd8139005604ca02ec62b07ce5574ad6822d2c8603ac0228035010a06840ef81912ab20f9401b813900de017409994f3070e155c1e484c72c863bd41d685ed13960c041794119845a590c0758045006a1ea4043868129161414217803304be0684bc4832505e60c0478e8303023229ba181c305127a19d41818511153d0c0e1e083c88603071c043824d1e4216dc76942f3810e3c6478a8ec90b6e2b1456b86331581097e116964301d6011401a8089010e3b8477185ed049a3b6c1bc8ed8849b1fec0e38b050c5e2bba116c045006a0224043808b045a07ac0f88e6b1dae1cc48a285ed0cc908b6022911501d600d43d48089010e022c116824d0a96413c335803328f2236c76b8ed90e620de48a2424da22a1ea473593e324161e9c12686670cd6179c06a881d073e1a9c5798a7314422aa422b89c6849b021c04685530a9e1ab47948f1f075a4d0436c8ef71e4e0a44786422da23e19ac2a58545289d080623f86de82af021c0458f071e061fec77e411187523c32075c03501d6021416295c121a24bba075c0852b460b14977819314d90116625861f006a0f9c0428045223e47a407585e726c6161c0889623033200dc198832108fe04e40ab81330402294c39f8a4c84030f5c0db8a0916da2852099ca5b07ae28da075c0d5008a00d4075819507ce02140468087011613eca2f8433289e3c044a08fa081d713ec73540b3816629ea022c3e70f52011440e94b0808b187c01a83e70112021c04580eb008a3b5cbd78edb01661d041f540b3966a0fbc52940458166011208ccb0507de069a075c13314f502ce30680350c3e1ea487e808d010e1f94786404581660664022861f006a0214bb18503023226f415f80ea823302ccbb185030c3e00d43d490fd0332011404280eb0586093410040b38332011430f8035010a046455880b30f421accb9f873301d502ce08c8ab101a2187c0cc8045006a0214059973f0a0603ac161822d049b068c19f8352845b140c042861f0f5243f4100c9d3060103ae1f382f305e203ac23f40b387ce00d40ca913b0c3e0234043860f1e2e3c9439a9197038e436c36980b3017e02ec05e808d010e3b342db8f1f0df6133c77b86ed1c89071e5338ad707de291208cc035032a02140468087011604643d0860b0c1e3c0479289c90e6a0afc78f8ecb04aa3c8c91f82171d9a3ba42db922c823306640ca80450c3e00d41f380851c9e085c0e3826904024fc45ff80eb049a04642ef850304590806042808d010e124407293fb0a023b347748e4502ee267a075d3f106de097a022c61f006a0f9c04285e70b0e03ac088819503320114b9f85030a02080410b96ed060508062c385e7008a5cfc3d4861f21fa0f9c0888199019e0804bae847f06020cc44cd42018b0e5cfc281861f07ce1ea40aa811904020b0c1798ea70f82277a181c3e7042e03940e3815506060804bca404587ce04440cc81950b0e187c55888fd008a154c10b95ad038e05542ef41118c3e070c1dd81e50c3503ae3d49536806b0f9c3d480eb103a52c401a80eb103a03540578111264a0e7e1e1839f0e8a2a221cfc089011a0e7c9b343c38e8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d144f1415788da08ec0ab848f0165055e00188c706ca1e344a480730d8d02ce4f98749151d015e0078489001e231c02b823b06d204e473383650f1e021431380350b5a03642c58b29016502d627a8fa50e69015e0078627006a231c02b84972a1e45a405a84fb016724b4044808d016502d631388c7092e45a44968089011a3aec02a80d9016700443a380878c0627aa02bc00f0c4e015c2c484f90d66120c23584c70a41015e042800f0c4e015c04382cb0166122450940b3810a021c16580b4810f1e340438085016602d60a78036810f1e343138085010e02d428d80b3142502d6046808b20b60d8c7ac4087810e022c7768363002502ce0018073010a00c472386b504fa3e5c13383ad0e96023a02bc00f010a015c10a85d680af003c463836702725aca01ac00d130223b44638085058a00d46918f91001a08ec1b4836502720d1c9b983e9083a07d4557403598960034007898111da231c01a823b1f0e1e941a387a306ce1d645564035918e0ff449683650f1e098c008c089011a180c56e400f91a202cc01a800f15060044520815d00ad0046acd801080af003c0598035130223b45528011125a231c044808d02ae08ecb068364801f02cc01a898111da000c043808b001e015c0b480b501aa02ac1628073015e516c78282a31df502d611d818701aa02d20c3c15d09f62344463894900060d841b280bd0f1a5d04039892282d30234044892d26ce23440b4417bab36312c51e4057811a0224496936711a2015c0b4ca89189628f4acd80d51415015e496813302ae035402b4157801a0d847c480aa8267000c046808709f602bc36f80731e4e0a8c78640b58006288439f80b4801f00d446891e901aa1adc505959b001d00d600f88eb017e00d4088c743152a092c12e808d011224b49b386a7010a2b9427d89fd2e5a2e5a05fc9e50e862ad200fc3ab003e0eac3a3803593c600d40468089125a4d9c4f588d12b3606744ee40b3930223b43a280b3017e044447581198e9227ca088c08d011224b49b388d1118e003411d874913d603544ed959b06d21ae44ee40bf811a022449680b326ce234405f80fd91d62b7462580eb81aa02f205fc0bf01aa24b4468800d010a02240458a2100ae1eac3538261049e0ff44fe8a0526f228dc1df87cb037502fe059808d011224b49b388d106c2566c3a080bf15ba312c05e40bf87fa294a059c8d115521d244f280d51422566c1fe8a40803f1d1c4f2400d800602dc006897711a2007c05940bdab4a2882055c92d11a202240468057017a566c05540bd925a2344520959b00ad02ce00187d3033e294cacd817a81574d9c52340578112023402b406f8ffe57143a5980b0759017651e81871481015e50893671431007e006873f003d013e1cc831b072d01162f281fa803f25dc1ea88d101aa2884acd819f1499003653d804f14f6000c02b897521da007c5408045209a0fa487895c50019011602b897711a2011200fc05712ee234406a904b003d015e05b8002809f1d0c4f0404581aa007a01ac0d513b5007e504959b1475004606a8a10801f28f41fe8a8e8007000c1c8400d9ee20eb2001c3390736007c3d4800f06ae1f1400694790be601bc02287332cd2165c00183c707520b1a006c08d010e0444022800f00060f1c02b82c900ba00341ed87a9011a06c40d287f7036a0ea4855903f0832425a001c089011a00d402b800f06ae1f1403783db0f52000c0e281bd0c5652442174003803e1ea400783570f8a51e42f9806f008a1cccb3485970596021401b804f01561a0475883a90b5e004400180891cde3ffc7569002803f015c007804505920d5c3e2806f001a0f6c3d48085003e00cc0cb859115da5a0c2048665032e0214044808d2d5a1fb431580b3085e039479d8e6b202203f407f8b7b1ce205e47eb40b3832e007c0689491290a06f202bc057075202240468087200206ac7864057801e011416583570f8a01bc3d480850112021ca3c87332cd25d2c74080370b2e01541d48ed9078e0b1a022c00f001a01bc06a83a906ae0f6c1e881971eee1f143d4808d010e022c8458efb28f24b640d581a5211e011482c805701560164758950f01662bcc4f7823f036d015e04587a906ae1f14046908b28f2021410a8036808b022c7ab808d2116021c77d8057008a02cc58281b715b618fc56285e7138602ee0a1804280df003c006819d00de278c3a089f880df1d0c3a48a94806b0ea4800400f801e003404480d500ba00d44ee89db0176615a02ec00d00dd00d60068035001e003405e88e700ba294c19396bb135d02f6044808b11a21d0c9bc8a5280bb0fbc02e40bb93de27840ff89a880bb022404583bd11a2239cbbf841b03fe0172059cb412119003e007800d14021d0c59a405d935226cc19389ce808b14649ce403593de1d0c57e400f801e30dc01a80452c36590cad9873108260214072808901164bbc7f586e101fa04041c0837f1cd9011601a800f001a20743d4804500ba451404580891fda4bbc3968af7043e3f4c7f4841900df27843a18a7a80bb003c0068035008a204404580891ff2017439b808901161ab41d691f91fde1b8c36c8fdf1fee0a447f5405d808a4bbc61b881d0f52021432d87371e9e1ad431587f701562c740dc85cb026d011661b87bf0f52022404390f70e661cc48a281f127ba) (q (ReplayFast.packedGroup 6 0x4482100c20117b21d1c67042018e7e2b3a05ec7d301aa0db406a80dd019e05ec05e823b0c5650d409c825307ce02bc10040bd816e25dc463826d016e25dc46391ef00e62ed41b283e7015e02f20bdc0b712ee231c06a817b04760bcc79891ef18ad0bce06a823b016e25dc463888305e505ee0bd88eb01aa3cc41bed65d133d05ee06a817a86e30f9c176837105e905ee05b8977118e1f4c0bd837d23de08ec4758387195e1cfc65643878e8a1d04670437d98a631720bdc2070e823062067c0d5019e0f9c0bd86252e4d05ee8258657003205ec4e2437981aa3e0a129d65d06e506f6c1b8bd0819f207c00c80b712ee24b406785c12c720f6cb41862d030606f43a182530bfe452c2bc8cd684a7006409e41bd8ff20444b3285fe819f033c06a81bd289a27142b780a5276906f605b8977118e23ac11d82f2819f035405b8977125a231c32b881f00322cbc1828bb52892271489080cf01a208442b780a50272269c12981bd0c5a024427481830c02055a1b7c11902ad0db6048820686cf1d1c5d643638c4a43f21aac0d500950ade1ee82b686a71ca4adc4013ab4e40ac00940dd87aa0372017c02f0066124a06ec0b712fe250ca16862d080a0f84410931b074a0ee4222875f149e03721a7c94703de31ea179c2f3166d0d36a48927486731ef43c2426d84da06da12dc25b0672220c67f43398e7e341a0ddc0fb0a6206ea192c3db15d90c6ea5d86a70e52220c20f845e86030c045d98bb108da39da18bc0d5166e097424c43059f1a2e9c3a1804a860709ec91f980c860339445d742f3a3de112a16bc3f911be06ea163c5431a61037657a89f08007000c06e427d800625a2135c0032501098e001883c84c3000c254425f8006134212bc0032455093e00198c0849b000c7bc40c78006031a122c003107508de0018a9c846b000c7cc422d80064af2114c0032831087e0019414842b000c9214205800620aa0fdc00310d507c60018944838f000c8e541bb800621a20dcc003106506c600191da835f000c8c941918e3a2ff20c3cd0b0e862f9a0bfd80b05a904f63fc811181b2044409e8d250bea1efc1d88d15103a1efc06a8c35192617cc66c8457170105a601d8ca8827b04f45738a50827b04f465d887b0e9223ac12b8bee827b04f40bf80d5186a31a4649816902ad05fe09e80d5186a31a4afc848b1a422f2c3da817e828b05148f7413da096055c367813d18c9055e5f787471a3504f61fe887a8223055c44180d902ae044409e417b819e034441f4111a636044439f8c912096319c0b48741197105a60398354827b0364a568157110604f20b1c0b1119e28920abc0d902ae52b409641578e860364088873f17d6055c3888bcb17da122c3e387611a69055e475825d049608ec0ab87d712ee231c1b48b3f027227b40a18bd3091e18a450941578f6e1ed45ef8ae117d904f639f8d1c82671cfc5f5412d8e862fc2091c73f02331d0c5f5411181aa1cfc07ec74118664c542458c1a81d7035439f8c3281b303644bd88831a3d0366693874317e502fe0a18c98817b1e3cb0740b3816614fc29890d48167434c29990d8815b02b416b82db1bfd02b66ee82d31bbd02ae75b87ad13bd02360f0894081173adc1b792b8811304b40f3837d247e173c705404581aa0112043c087213e1e0c86440878eee1de484c4085a1961b7485d406f8a8a32aa02ec0030dba14bca4e401fa3de08ba008d83f172225748f48b44801f04e4058400da5da02bc68b40038006048c06a8011001a000c007823b003e01748259163048a2af43db85e515ad0176007823b003e00344688003048a1edc02e959b14821794522405d9422179450a400f801e004400688c70006412c8b1824521ca28da007c00d0006003c122401f811a0224496936700220034001805d0266007c8b18aee80bb0234044892d26ce004446880fd0e8a282c0bd8a88803f166400880ad026602aa008c00d0006017406a808500221d2400f80bf022201ba042c003047602145e2800d0fb5021602e801f0e8a0462037cbc50fb5017606a805d001a2344001806f010a276c4fc89f32b361c4ca3389dd0fae0eb43db86ad2cee27a2042c743145a08fc587406f80ba00443a18747161d017600688c7000623ac11d80d500221d0c8738a2c80230034463800321ce276a007c8d1118e02240458789077e0d94502400d81aa0034008838a801b0034008800f12ea43b4496800301aa01740db85e5189628541b68a1880bb0f6416280030fa6178c09e8a15040e28dc3db806f006b0fa4826400d81aa00d4008800f0f5a234400680850112022c5029379077e28dc1a387cb00ba03ac35388eb09361e9c12785d680bb004400180578fa60d3a01ac01101aa0e2a008c8d12b3600441d7803500220d8400788d100ae08ec02e80bd092a543a02ec01111a2566c39f8a5280af141c468959b00060d842cc892d118e2524044808d06d20d9409c878d0f1e017403980bd0d8e11b40b18603148d00d600888d12b360d8451e874913ba1d1444180bc8023003c49688c70112023401a80570166004411d836906ca04e43c780d9010e1d243018a88810f02240468086802302cc02b8035001e24b446388eb0c5245a40ab81690021055e1ed808501b2066c2c98155029e2014b4d80368167015c01a800f02ae23ac05981698e8e) (ReplayFast.packedGroup 6 0x5b8c0e18031031203d46ea84c702de3742083c6dd020d062608e81d3007e4cc4424888903120ecc9508dc705c65e4a087c01d0f521eb42fb87af2c2200fc10d87f10fd6049c0d585c51af208c46e7930301d21b0ca7088491096374c8d388571d3255ac04c86991b9a0b3c08792fe859b1fc43f98d89038205d491f8da28043034400582f3003a1fc43f9817702f200840e0923f1b0d0086068800b05e605dc07882a106120a54144801d0fe61ea43d687af2c220c5c6d285f7007e4cc4424884b1112215c1668127035617140ac8d771b5e008404c86c32592538416798951b6a36cc6d48683029a006cbc942cd9b4e03c43f887930f321fcc3d687af2dc6070c6d080310226072c0c483b3073a4a841888da905c60b3218bc7f10fe61eb43d78316861300743f887f30fd61eb43d78dd71ae20c240bc8db71a920c5e91f8f3c85e70a8400e836d05e6375c6b8835d0ce200fc34895111b6e072c91f8dc0801703443d48e2300160cac19b81e79ac6372c3f887f30fd61eb43d7831702f2079c79e82bc86db1ea419bc07300210cae3d48e230f2a1e4c1458001099e386c0b7c6dd0e0a041e03982d480171ea471180d1003a002c19b820d020e0a2c000836d05aa0cac0b7436d80e6388a19bc7ab0f5209d2005c0d1003a1eac3c9800b041a29fc53683728017002c3ca879305165c1cc6f420d9b961fc43f987eb1ac60c5c0bc802905790346106821101a10cae36e86db1c361544712416f82de0392108c7930f32078c0f0839681a31e54bca87a90f5e0834711810b003a1fc43d587930fe61fac3d680e514fe0cdc068832b0296388470f82bd0366068cbf096111afe36fc6d6811d00e610d470e84f51eaa32dc72685131c31083608587950f261e64144843906da0834bca89c504221b5a1b6c10b0f261e648c897ab069a078c1ce421194fe0d147538f7b275a08421aec7a90f5a17da109c2130bed0cfe3f887f30fd61ebc6b88dd702f205dc6a4818d1b6d034607080d101c61e5476843378f2a611a195c7950f261e643cb850114610c6648181fa862f0cdc6d6430982ee0a846b8400b8f2a1e4c071800a803b4db400e416f8f2a5e5200ec01d054a0a8c14c85af1bc2358c01f813b89be13642668e1b1c3e531470c401d8f561ea409d907f0b5e1e5418b801d1c460bcc1508d71007e5e540b7868904aa15442a68e3b1c6a421c71c416f8f2a00741798e23054235c41448dfb0bd2390439a830906560d7479780e91b0900763d4831702761e6418c8011070e00740b7836d1b5a4f4c14581e3066f358c0bb8dca803b1eac3d487af0f5a1fcc0a587eb0fe20af4b088337067e04ec16a830114da12d470d86dd0db2007471284b105160954bab893a870f1eac3d48319066e0c5c09d82d506021fc43ca828906da29b425a8df504e209542a682e30a4a29d21b6c7a902761eac18c831705aa03843448df5098e1304a798a7486331eac3d4813b1a750c5e2f487a90f5a04ec3d587930fd61ebc18c817b188a34bc18b8c9e86331ea43d6813b0f261fac3d7873f19d6081c69b8ca7062f115c008413b862e0c642f487ad307a02dc3d6801f0fe21e543f5873f1a9634cc3a2813b199634fc6904319862e1eb43d580911a790c5e03987950f5a007cbca8ea7062e1cc472083191bf61b8c71a84c70e623904184832b865638ea1aec21b26124cc2195ce2305e60a84a908d71234e00fc42498c686330a2471143178f5a007c3ca97950b5e465c71c87350a5609542a88e3b1c6a114c18b88fb120e142c2764317938238d2181d2f900f50c063ca986485e737a414a8e22842361a43cc93730f2a1e4c3d687af0f2e0844b08830106060bcc144827b01c219441cb919703422a9c28243038f324dcc3ca97950fe21e4c3f987ad0f5e0e7409296e3067e079c18143018f261e6410682f326220e72179c7930f320a249888396842361a43cc93730f2a5e543f887ab0fe61fac3d487ad0f5e0bcc10682110dae0c0475382e3038a0c0c144828d057a059471143038f261e641ce8893137a48fa180c7930f3209ec18c8a7e85e71e54bca87f10f321fcc9a381c105c63a9c2f48302856f187c05784f708fa149a0b1c13902c502a605180a9209a0d5c42293d12b82065c06d426d8af218cc21040ed81da0b6c195417b803e52b46714145816e25dc463830523de2ed2067c25d11d5015e06a8056817b0d74b4d401f81aa007c82580bd060a094c10040bd9eee0b2c1ed9683032e59841ab87cb0f5623ac4ce92f5050e0a7468c40a58d4e1eac7bb82cb07b65a0c0cb83572e3a59843e580d50c5612144ce80b501ca0294b578d16803f02f4475817b017a47a4773944d016e25dc463823b003e0d1c4218365062d007e00f80d502f602f405b8977019e08ec35391e91ea613ec3a18145118e09b4773944d0f5625fc4a1892d123a1f2c3d385750b3a166c09c846d05e647bc5d18e77056e2c6459442f38e8647a41fd8300803f05ec05e91e9028a035405b8977118e012cb2e88eb0476007a0a2c0d501ba033c05b898111da25dc4638043063605140258bd918ba47bc16e96bb16d5051606a80b712ee231c1798743028a2e7a179c743175d02f60bd80dd016e2604476897701aa02f418d820106da0f7c463873f05e6308a1b6c0b7130223b44bb88c700963174179d1ef147e))) (q (ReplayFast.packedGroup 6 0x1a743f887f30ff25a0463e91ef23b223140c181d3023a24ac19c8d0b036216842968531261e0442046ce010f2a1e4c3cc87f30fd61ea41e597cd1c2e31f41db802d1b7e205c0d0860d0e7500a601482831ac500a613d808d1ae201cc3d487ab001635840038d6d0f06350c59687af00c603ec3f982b31ab600a4b92823f05ea60b46b58be5070a14b46b28d5505fa07640d740d183b2071a04acde70506387a037c6c31b8500a66ad86c31acd001e04a806f01a209ec18e80290e16001c00587930fd60954159837f102d034603784c7012a00a4585870b000e002c3d587950f261fcc3f587a90f5a1ebc3cb86ff1026094415980d101da0bd45f28165070a364c9ea81ab0bee06cc0f940ed800e00a426380950e161e4c3ca86ff01a2002c3d487ab056601bc3f5881304a22c2c3cc87f30f5a1ebc3cb87370e6a43dc5f28165070a0f346c993d511ba58442fb801b029903463ca80ec80df0254014870b000e002c341806f01a20aca076c3150e6d03461bf87930f2a1e643f987eb102a034439b873521ee557c1e640d180161e543f982f51e5e1cd2037c683012a1ea43d6831d00de17da04ac0290e16001c076406f805201bc2a287eb012a198c5708254812b002c3f980291616001c3d580e51072040c1f9406f961619ec4dd81030ba900a6003800b00de131c26984df01a238bc6b88e131c6a4d2c42488f9005216bcabe92dd0da614ec29e8e3f259e3902014c4df1ae2001c26980d10016384c9a5884911f201bc3d487ad00521a0c2fb4029898e137c71a84d31c5e113c3f887f30fd61ea43d68e3f0a76129c25285b71b6e07b40148d49012a0c7cc0885690bed02561c6802080df01bc26f8d70811b0a446b1406f811a1b4c00587950f2603d426384d309be1c1471a965b1c5e384c18e844f01e64cc4424885111f2230425393870a7638e471f80950d8a01bc6eb40f5800e137c6f4408d800e023426f8d711bd200fc71486931bae131c07a408d8fd61e4c0468817000e04ec243825509be002c6b88e131bd238a471f8e4101e600fc17e81dd0a7e08da09dc7950fd61e4c04688170aca465c7978507000e002c26f8d711c2637a46c28fb32a4d043e6b38d691ab609046ae4107801638247058ddf048237b2076c00b055902363ca98650a8a18b4003800b011a034426f8e2f1ae2384c6f48e2901e60bf4076810d0d1615cc283807b1092212c8ef88f911de215ca938d851e5e38e42638e35161a396c9c3934303b207543de967e81db002c26f8e131ae2001c6f480f3011a03446eb807b10a22304156806f8016384c714841905fa1e643f9957b237203b470182cf1b0a0c5487b810300de0f3207ac1cf0016384c17e80f31c6a01ec11b88510a7a14d44608e411c7255ec3988e0281a300746b3804d1ab5023625f84d5000e002c6b88e131bd238a471a80f3007e0234362868b090e01ec283851f1096361442b9526811b35c401f800b1c260bf46eb81cf011a14d471c982d23763612046cd710016384c079833f04ad001e2698006804337d4c414007800e1c2c01087950f26131cb648021000e131c06887a90f5a0a0c03982d501323adc092808c81a31c2c3d587a9020e052a04ccd970dba3632046c07316161c2c3f887ab0f2a1e4c3cc87a90f5a0a0c75b808b0e0a0e74093820f05aa37d42a392bb063e104c0724007898e00843f887f30fd6034407a8e2f1c6a010422780991a92001c6db82830016384c0798e350f2a1e4c3828dfb3162390404692a11c0502362a387a90f5a4654046801f1bae05e400840998016384c07987ab0f5a0a0c0458dfb1d6e0b3c9a58113109654d442b8e0301320b9c6c240079c6a041c00382831bf5001e0ba800b1c2603ccbb78849106e38fc43a8115000e4cec72092cf1c51041e3ca87932d9103d614e802081a3008414e8d70804300842698e1880630bec8ce934a804300840058e051ac638940188e23269a212447c9885098e386a018cd6300420a1c00084c9001638140798e253162386a010c00b0042137c15840218f561e543d78287044e0084ad382e70e763cbc2f486931c4600c41b64021850e002c01087311c0a358c7118d7f1c020b4c17c877f187d008623687f10a4e1eac3d4827b1c4635fc70e850f19850076020803f1bc9002e18080210216002c00e82a501a20a8c14682990422358c0008de101ea085a080c091002103d601f84cd09be1364343813b1c36387c70c8e210b6e03d42278dad046a044cad540d1803a1ea43d682128043002c385801d0f520a8c392828d054a0a646e580011ac63784078821b007e4cc442491a700420044018c1e7041900866b18dcb003a0c843f887f30fd61eb400f92a700620af418b80208063372c00e83210fe21fcc09c81c1247e00866d694db2ad6598a005c0d100160a841798309051200743f887eb0f521eb43d780211ab2040491f8d550282049c0d585f70b8a354411886710062359c2738d6d0d320614a3b852d1ad5040600582a1051200846ae80d105e60c2400e87f10f2a1e4c3cc87f30fd61ea43d687af2e6a070cb088317020217dc0188699020e1c0433d839c820f1ea498281071ad100c66ae87950f261ea4263816f1ad10086068800b05420bcc1848295051200743f887950f261fcc3d487ad0f5e00846e18dc5059a0c5c6d1810f1b76) (q (ReplayFast.packedGroup 6 0x454c03b87a9040e0a743f887930fe61fac3d687970e8e338458880ab171e050c6a4405f8f521eac687405b8016000c0448029055200043d487af040e1fc43d587f30fd61eb402d82bd007a32a43a390fb171d016e3d587ad0f5e016c0ac915303660b3c0b48d7e8007023c6a9808d00be359c04480291aba0bec03480071ada03ec3d687af2c2202546b780031ae614cc04f85070a12144c6b58d51209e3a64b7081b30bf2355c08981252fc6242a001c0a3000e35b40148d5d00d2022417d805f1ace02340478d53012a35bc6b187950f2635a4686852f03ee4b3c6a88d650366000c6ac40a3800e35b40148d5d00d2022417d805f1ace02340478d530f5a1ebc04a8d6f1ac6002c3f887ab0f5213342e482ad0bee022c3388687059e44bc0518d59117e334c6b2409f9ac6023c6a9808d011200a46ae82fb000e35b407d87ab0f5a2a142af82cf1226022c8f198cd1ab50256298824d1ab206cc6a88513008e05f2047c7a90f5e023410380890052357417d8069000e35b407d87ad301e007c04a808f0a62027c87881dd042a1d240d7409f9ac6017c01487ab0f2a1e4c3d4874b18e2027a047c7ad011a1ea43d78207301e007c04a8d6300be00a43d5808f108e027e0a58d71099a0a7408740959736050c676408f811a603c39280731ae1023604480070f0235b202fc0071ada022402f8783012a35c202fc089011a017c0478d51015a00a46ae82fb000e35b407d87ab0f5a0cbc45d8857013e091c07685070a1a49e44cd8d6a81db1fcc005808f000e35b404480fb011a354402f80ad0052357417d832f1176215c4618919013e0bc454292250a5a35cc3988d6a813f1ebc3d587ad22ae141c04f40ad8f560b3c1698a911abd023e0469833011e001c6b6982d1ad614b404680890052357417d80fb0f561eb43c18a85065e141c45e9881238e11646b486dd270d0256c18808c811f60b4046805f0f561ebc1678fc8811b00a400597128113001c0058e0f1ac26134046884b10ae21240148ded011e022404a8ddf055a00fc00587ad0f5e13642668e091c164b242278d7d0452044cb7040958f5200440058e05053a01cc7094089800e002c7078d61005237b4c26808f0112002c6be808d1096215c8ef87f10f561fcc3d681c512e2262c10e80ef059e38242838e0d08b6479c72a98811c2202b4298821f163e381a044c00b000e383c6b080291bda6134047800b1b1e0234427889b1092222443a91df00ca02246d595391c0e025494a97df1b7a06946e4409580161eb43d48011003e38142d787b70bee19c479a8dc92c120694215868716b636f4708863f041102260058e050112002c7028d8f111236f4b9a811701fe07841c08e07060e075412f92e9049e38446ff8a0f1c29023e046884b10ae477c424806500161fc43f98e05011e363c0bc81751b9236ac04483811c0e0c1c12f8e110d0e0e94936408980161e541c080890dde381c297821f1c21023e00587ab0f5a1ebcb08808f1afa00ec964809b1c12141c726408f8f5a1ebc00596e1036604946e481771b55023600587ab0f5a1ebc3038e0926624c0c03d8ddf1afa00f46c78e05011658440578e4c80db00a4003800b1ada37e47078de7309a22c4c1a402984f6001c00587ab0f521ebc0368e0f011a38ec0318073011e0254014823f1a860c9c1d28c9e8053002c0038029309a09ec3d587a900da023471d808f012a4cc442888c10506383c3f987ad0f5e03b417a8be502ca389c6cc91b903663752047c00700da387a046c2911c3d01b6005802904f61fc43cc87f30fd60234047829101e60b3c07a90f7074a2f941c283cd0206384c6f48e291b6e0b6c0ec8d85035606946a48e5300d9040e00587ab0f521eb43d7807302ca09d40818dab1b1e05dc0d18dc882071eac3d487af0f06350c65397251bc6362c20c81a31b8503d616782910f561ea407a80731a7503d60058e131bd20b4470140f3811e0e940478291011a002c014827b0f561fcc3d487ad0f5e03cc5f2838501ea01cc076816504ea0bd409d87830206329c6c58de3083206cc6e1413b8016363c6d581b302ee3722081c7ab0f521e0c3608d4281eb002c003984d00ca384c6f48e291b6e00fc17e81d9045a39043988e390a5a08da079c08f0522002c13d87f3011a0bb40768e131c0600a493d8de881db1eac3d480732af1023e046800b000e00a4c26827b05661c2c133800b04ee38146f080ed05ba1eb400f933110a6246442588a1109223e401f800b1c0a1eac0479165018a0bfc17e855f21e64f12047c7ad003e00fc0058e050f2a1dec7128271232a1cc42a88e1d1c36492404780170d46090a076cde100163814076800b0f023812076d33110a6246401f87ab0f521ebc1038d43047e459406287450abd0236014827b000e002c1418e0505060a1c711807304ee089c005984d0f0603cc16780f52636023407682e71c2e35fc17e901e81eb0b3c3d787ab0f52018c11d879504a23a9c16282b505ce31f46bf8233066a4c0a079c7a90f56350c3f887ad0f5e435cad38e190a522da2076c2b50f5e1ea43d5806304760fa4076840b259631f2076c2b50f52329c3d58d430f5e018c11d8251046631f416293fe811b0a0c1438e230f061ea403982d526161ebc3d5806304ee08ec3ca8e0105f202341f4838d1b5a3a9c3d487ab1a86) (ReplayFast.packedGroup 6 0xc006800b09c2136c3d487ad0bee16bc01481f5020a079410b80411c8236dc7098e3b1c6a38bc711806705fe03ec297933d0856471c0688e2880831ea400180750f561ebc0a5930b00c609d402e81808053001cb2d800b00061fc43f987ad0f5e00a402d80411c5a38246d78dcf1c561dec29782ff00ce073413e8abe80b7001c001800b1c2a38f46dc8e251bb238dc07d852f039a0a3cb7d8dfc8083000c00580411c0a0a3c14d810680831ea43d5827505fe1de401f80f7006236c436c826303f234ca01fc0031baa37446e5852f089e1b6414d806f0e2900c6033877905fe000c3f887f30f5a03dc0e682631c6214cc13e82688053001c0058e411b6e384c71d8e351c5e375c17f853300ce03ec99e81cd063100662678002801b0034001801909ca001c005800309b6133c7158e351c1638dc6d88e331c6202cc3bc82ff00ce076c07d82150a2609f46c04019893e554c3d487ad0bee000c26d801d0fd61fc434c8019093e001cb2d95530f261fac40980030f520a3c01082d504b64a9c3ec897f110a01046db85b71c7d0066003800b1c4a36b47108e1f1c46386470282ff03b603ec13140078006006414d800309ca002c27080310f561ea400c879509b61e4c2678d0d0296384c0148007301d00c600e8019007e1ebc00187ad245e049c028828f0016138426784db006238bc7098de91c7637ec6db8dc11c6a013407d82fb0436113c297883080631e5401480190f26000c27084db099e343400e803f0f5e1eb402887a900221eac985806300b617dcaa9805f0061016e3ca802900321e4c00184e109b6133c686801d007e1ebc3d587a900c64c2c3d680510022016c02fc04100bb02fc440405b8fd600c4a30403f8006006414780290fe21e543c987f30fd61ea46a484e1099e136c686809905a900a60398003003200a402d828f054e00fc3d6801f0fe21eac3ca87930fe61ebc71f805d099e38a471a8705063e0e0421592bb2e4e554c6db97450b6e01c426d80b506ce341202dc0190e96211c878805b00bb0774001829b00160a9c1478e131bd237ec27082fd00d238ec0dd91992a41016e00c916312fe221401480418006136c00181f500ea1eac3ca87930f5213842678d0d0296060413a403f8e9618b4423800b0fe600640018029053604140f28a0f05da154c31681f50f5a007c3f887ab0f2a1ea434393db01ae0b1c18e84e529da5af412840298fe21fcc014803f027207043778030807f00a400187ad0f5e139401f922f024a00c201fc7eb0fe21fcc0398d488063006400187930f323a149fc40298032000c00587f10fe61fac3d487ad005200c427084cf09ca17dcaa9829b051e01446c58d8d1b1e36246cd8d991b2e352407b81d100b900c63f980290f5a0064001800b0f561e543c987eb0f52138426784db09ca17dcaa98d0d0702052c2238e291c26375cad784190dd61cfc64b402980061fc43f584e10d310066001800b0f521eb47028019003a388c27084cf09b6387c70d8e1901f61e0c2fb85af267a471c48985112141007627280028033000c00c84e51c4500660058e05001a387c33880030f561ea43c184cf09b6386c70c88e300020a146f086c300e6350a006c4e10005001e3c08e3a80070034003800301121eac3d487ad003a00643c08dd502f2040200cc01d003200340038003011200a43d687af00620a7401f8df91baa36649f8812512c236d201fc7f10fe61fac3d687af0f06375c6a48dfb27e204944b08db6806300340038003011200a43c080411bf1007600c8003011200a4003801d1bf200c46cc803f0366379c7318d82806300c40448007005200746fc801900061eac3d4814b1c760a74020c1d71bcd00c60038029003a37e400c800301121b4c036803f0062366201fc00b309a1eac3d6808b03660b3c9288d82806300f4018401d81121e040064019800e022400687811c3d0036005800700060224014801d001a0aa4158823b0e4a000400596271c3e372c00c87af0f52081c3d68ca706362d6465181430f6a58a2006c3a50112001c0148003003a00fc17d87a90f5e081c3d681d70082003400c8ca706362d6405b81432bd900363f887ab0fe61fac3d687af1b860a746eb8073301e3624b08808b059e003461f98811b9d00663d487af040e075c17d80650f5a09344b084190032007c8c1832919d900663d487af040e1fc43f987ad19d60044c0781ff06d234dc46288cb125624842f491f11a1634942bb80191252353a020c7a91baa379c4b0829d1b6a38ec1c080731c4e1064653403f801661346e2803f00f6212442888751182260c6f887a90f5e081c1c08da7039a05dc4b79391002205843db811f288d00fe3d587ad0f5e00e401e8041007600fc6c68df31af6376c0ac81ab01162a9c93c401d8016001c001984d011200a402d82ad00be007403d8ca922ca214c6fc80c505fe0be448c855f1bfa37ac398850b1bed007626c801c80bf002cc26807700be0bec3d487af040e1eac3d680b70e8e25dc67088c70446075cb6398d680ef0b746ed405b80b600a43d587ad053a01dc6fd808d059e022c039980f1b19023602d829d005201dc6fd80070016000cc268073301e36340d992511af501de00580070006613404482fb00ee0cbc45e91df23c622ca03bc05b0f521eac03b80731a5101de3d587af059e)))) (q (q (ReplayFast.packedGroup 6 0x2a400381832b46029c8ba40c583fe2e4201acd3b082e1fe401a85cc814f239c472892d21da5202028ca75193e065c6a18625162e02bc03a881f1a8e00d416295a31a46014419080a7188a0b94062802b07c5035e338862d0c6e58849df8d02814f0b1458b841b297a239c3c49633118e0d94053818f04760d5c82689970ed5034616c8a74819f035462240cba09639a2053c18f209a568c0538844818b0f6416040bf818a02fa007d1ef224208ec00740c591062ef205fcc8b0e7e3232001c0031f1d02d600190fc8167000c60140b1800622a2056c0032fed02ae00197988147000c7bf40278006009a04fc00325ad026600189cc812b000c4ce408f800643fa046c0032581022e001974a8113000cb7240778006520a03ac003273d01be00182ea80db000c21b406980061fda032c0030f4d018e2ff96850ced015631384892fa2015482480612e82284c0a7830c80ab035424485e50c4e5f44105806300aa15ac2ab8a39016e25fc4a180c91e724df45df40558bde03542f2862709125f44a79852109ea3e9c02e80651472018c05b8977118e25d402a81b719f20aec0d3916915e21a7456340559472018c24494f301aa179431397d10416148427a8fa700ba59ec27c8f4700aa019489a800709d202dc4bb88c712ea01cc10c825b0f6a01a40369169176a47bc57886bb019207fc645406d97421d1c615406981aa02dc03984e9043228e44bf894312ee231c4ba8677270618b403481390b5a284c2ba879d0f4209cc5da830523de2bc411d86bb047234143988af9103501a606a830522422ed202ac7a510860154aaa40658006189c06a84892fa21c943e7827b0a42647c35684f909ea28e40318fa700ba53cc7e58995178208ec0a24063891228e42f9806329e634ea031c4c70c4e1224be885f3147201940348063142501a651c80611a7501960a7815501b63efc031d0491a750106392964a807f187400340318e7e0e8200cc7c50fd1001e00385ed000e17d406a8019000e00c4a6a8b548063044400c803f008200c431b8c8e808300640208006807f0064003803f00835354644403f822200640038031191e304401f85f3063500fe3dd8a8b2942032c0a19433123a057c4d0893f061619dc8b783f503fa237c1354031a9aa001a00cc0d5003230d400c80fd003200c2017c1ff144d0066017874700c600bc00c8d150e7e00ba00cc0190bca5c3402081ff0222018c01f841706c20f9c98981432de61cfc0388c6880bf02a46584019805e006439f8cf2803301040178019022233bc00385f32e19006602f80630032344201fc05f007d018e0318bef00c6017c09940638006001c411836280bf1adc0174041921a00be003802f223200bc00380412fba2faa017c05f1a36017c017800680bf010402f806300ca4fec003406581b2001c5f485f3167e2f4c67783fb17bd018e02f8c2f000d017e020800717d6017c88f896480bf03640208beb00be319c1f782d912c9017e56f807080831d0c0038d1b005f1c9c68d802f027a105c00395c90fda59bc0a880031a362b9c00387c506ae1a9c97a93752cd2267409a812b2d5900be003882330b500861a48028800f00bc003815701aa001c61a805f19260084573802f1a3602dc038897718d2231c1a48365047601043a28cba800f1cfc032802f01aa017c6488c33000e018c633812300822592031c0d920960462003c02f01aa30cc56f805f1922018c0108123000e01c4633400787de001c89f406584760194010802f0e7e2b7c05b8977118e47bc63380710231019601780ea80c701cc010402f91d6008401780b712ee231c44180d5186a033ca26823b23de0da4634813900c633640a18b8080c70f6c12586290bae5ea450993d7173a2ca2017c00300421a9c067944d00c623ac11d824b005e007c2eb80b70f9625dcb4787a6805f23ac11d806301b21d0c01080cf289a220c039973b176606445f695f707d200bc192406391060de202fc02101ba03641ea819f00be319c0318d1b01aa30cc0108073004247dcb00973b12ee04e411d88d101622592031c3d506de017e3a3805f0e7e2fba02fc06301aa017c1ea971701aa0192031c05f004201cc0cf83d501aa037406c806304765cec3a28c5500cb01147ce4063867a1b7c1ea94d280bf0084039819f01aa037406c8a1b14921d1cb9d89ed047650ba02ec3db06ae21141e58c8715fd016e2b2907c80a31d2c3a6817e8083058c593403f82462fba018c0d51f2500a64c088ed12ee2344bbf9209310e5bda010d4d91a4a04b48f48cbd0e82349200ec3ef21e229e43ba954c80331cfc68a400d817e24fa005c0d5188d001e3d990f32c025cecb31875100920b444514003803a003400180070536002a003c0070006133cb2d87f10f561fcc3f587a90f5a388c0a580510579002e00184cf09b6001c00580191c81002e0038003099e596c26d84e100161eac3d487ad02960a3c02880210696362c9398d948033000c71a8e2f1bd20a3c1208dfa801b0034003800300320074b2d84e109b600a433886870082016c02e8779006200fc6e7405d80161ea470580730db20b52018c05b000600c46d68db11b6a0a3c4718da680631ea4039803105aa1b647154041800e002c7208db71c2638ec71a8dd700ce073417f8e5701f614bc48c81fa8053007400c80072cb6) (q (ReplayFast.packedGroup 6 0x2d60bd8ce481270f6c04940b38f7a0422029c7cb00a5011e0238854815b0d6c05940aba3d2002a039c073040e02a639f88830015029e32d800681270d7c7e240358332001a005c00b006902460058ebe80f3002c0c3401180160042016c00b005901de0058b3280e7002c5d5407180163d32036c00b04b101a60058a7480c7002c69d406180161c5a02bc00b1a1501460058ca68097002c5e7404980162f6a022c00b181100de0058d4e8063002c5dc402b801631f200fc00b19d500761e39616802f56fc003400f86ae0192005c00b0bde003c005801f003a18a405a87d31052002c00f806120923eb402a801d07ce18a405a80170bca390c40390db0bbe053c1ad8872801f002c00f85e5001e32cc02a8629016a001c0648073016e25fc4a1803106d632fc350802b0c5e2aea018c01d0fa620a2015c00b00aa00740078677226207fc64080bf0a16086200fc00b00aa2cbc51c800a803b002c2f280dd01aa61a4105400b803a220c007800b01222e3a005c00b2cba002c007807919c1007600f80b712ee2474463801d001600ac11d83650f1e166c2369314805723ac00e401f803a1b3c22f401d84020074005814306e50076a1a800b8016220c06a8b370d9e002e00f80d50096003c603800b144600dc0db801d082e0f840df8c2b00623cc4315802b000e3d248b1897f12860302015d16312fe250c4bb892d123a00aa018c00f01aa06dc20b81bf1856458c4bf894312ee24b448e8045183e06740184045a2c625fc4a1855b2b2a04fc3168050803b003c00580d50fa6012c414801d00ee3cc200ec00f01aa304c00e8c0c806f007c007800b01aa012c01b8c0d008a0074609404581aa0bbc182403781aa003c5118071060900c61368006805750f431985790272018a014d0a3000d0096ad196512099005e2c385890f42024c1bb400f8e8a1cfc0188017001e1adc54b80451905005e014800f18b200948258016804b00940078cd0805300940078cd1002e0d541a48073001e00c42f2859907ce02ac5498a97196a33043db90eb22f6510c4ba8981009208ec11e88ed06d6332c34e92b5005615fc08d8007040a0dc443683212d760522012c073004a0d548fb834900525cea012c025001e3162012c073001e00c400b85e5209a0fa48c18037004a001caf19700804b61cc01240378c5a0f643108069196a1a5431f80d501b2001a018c031001e035435b837d1ee500c6018800f80ae02dc4bb8017001e0d5c01b81390e0e08ec796403786ae0f9c02a83610c565c9c05780b7130223b44bb892d155e071497d81830326001c01b810b00da02a40d6821726ce159cb9940378326065c05783e728b60cc4097400f802e015402b80b712ee2344463800f07ce0d843159727015e2604476892d045e029c01b87070272050c55781c50306077c054945b06620afc1f88f65107227d42748fa3000e4ee40b640a983ea0c840368423063500de05b8977002e015402b88d1118e003c05387b3045e0f9c1b0862b2e4e08ec1bd94cd2c0e001c83582b7058627d401b40a780ae02dc4bb88d1118e005c007822f00aa007c1f383610c565c9c48e8c5f028650f4003906b056e13ec51a82c31ae90266c398070803702b400340178e8e006c06e873f18161ecc4fb89fb0fa6035410383a5016e25f44a6897711a2231c4ba8073082e06a40cf8bf9176e39248f780490e8a08f45e6809904ce43dc13b827b1eb6301434d87a30f36005c3748af10e961d5408d84550e7240a410281b909f622e445a8007065a0ae431995e32112423c1f4834e81330124000822126de4b340c1811707d20914b7e869f2ff62bc42c1800680eb184400340218776001a00dc7470d6e2efc010801a80571edc7b64021814e007a00dc0b70d6e035400d873f028a2ed47c68021181500961ab822b09720d440a781550fa2092200dc73f00361d1c5fc86b706e6009400380b7130223b44bf8943110a01cc35b83b3177e4df4a3896bb03fe0e0c07d82fd29da3b0c0ee863105ad009600d80730d6e059c9e38bc7177629f459e401b8e7e035400d87d3040e1d1c5a1965d0bc62f6200dc0a7003e009435b801b01aa001c05b835707b61adc01581bd0d5e01d2015c6b704a63e3200dc35707b618940cd819d278e006c2c99589017a0f4420386d709763a2c75581c30056182439994112eee019404c838f0801029e02a8ad480eb007c5ee401b833656241ed959f00360b2436b4051a77e001a01ac0cf018a00d40cf8c9e806b033c06883610196351c20b8b1707b600d405386251a7617940288a75015e2a9c03a81c50d2e2fecb08848d100a4f4201ac0cb01ae351c6818d390f7602a460080351002264c476841b064e350a01ac0cb006a351a054c0cb1a8e00d40658d471a061eec06b8d391002264c476841b0642034458b80a92b45034663980cb082e17340688d3a819703ac0658c7281d7035462283b30189036e2be914b0f7a25aa06bc0d5188a035c06240d987b6066c30f95bf2b225b8a06bcd3b02ba29d2062ca751a7631cc1a48b91015e031489088cb1242035c2f28ce3286e5964877800681af29d402a8cce818b2e440a1805519c5029e01a8d2f162e035c05395051a5e035c01a819d000e031420e88e711ca24b4876880310021d2c3c39633300e17f2062c0c51a5d029e1ab8c4b27a2) (ReplayFast.packedGroup 6 0xc01685f50bda1cac896801301aa008400b80c12dc6001c3f7879d0fd100b600185f50e5644b4820802d0bda19b40f781eb0a2e03543e285f330b65ef43f687ef015a5b8a016c0030bea17b4395912d00260384c2d87ed006a3ed40b88131247e00b400340358006005426790b900d6136c859844f006a3d7c29580e30e5644b40e6811512de013443f88792132240c13084a5094e43242db86d327be431201ac003002a17d42f6872b225a004c06a80030be6616c91787ed006a031400b802d8a96035a00ac0030bea17b4395912d0026035400490c716163a4c2f9985b0fda1fbc00a8017092600ec82096e301e20324065807f109221d401685c5006e018c4cf403b800601b400a85f50bda1cac8968013218a005c7498009292256ac7da80371ebe00f4613919f00f900de00185f30e5617b406a90532c2217149914015800601b4395912d0bea17b400a8ef920810056001872b225a17d42f6802b0be63a4c863800901aa03c403f884911f221d401690532c22176c9ef93051f6a432485c81cd02c20054595402d800601b4c2d87ef0fda17d42f68f5f143e25bc7da4013801200dc016400980da000c06a80131d2617b439585f5225a431c585800900a25244ba3804b218a01847da882d03b6068c0d990031e1e17cc260811d0076584485996bf097a011c42487c1218222243f4818b17f63e12030c06d00065eaca4898fd0f8a617c1e2808880a3000c2f680d500263a4c82081790b723d7c91f85f330b604943f687ef2dc50026001872b01aa004c74984e7001241040bc85b9031a3d7a004c06d000642e439590c700121b6486486d30bea44b4257404b80da004c74980e701d203c47879041017a06cc4164009800601b42fa80130e5642e427390c716163a4c02586b7091601844a7895711f2214c02884a700125afc03d8f0f01ce03c4a12904109260d4c05e81b3034a04da028c0030e56431c2fa801300961adc030895710a6254444584e7091642e489685ed1d26030c05c853b0a6a01ec86290c1000a1d6ca86818b2005012e001806d00261cac27380d5218e2c2c89685f50bda3a4c0258fb5031a3d7c0bc904129225eac9ed95ab31fa431400b985f00d1012e00180130e5617cc06a8e9302b605dc41690410366584449d8f0f0a0e03a401d83028027000c06a8087208202447da80ed039a3d7c022872b0bea136c2f984cf225a431c859922f2c225bbc85c844f0226049c801804b012e3c3c026909901ee014414280010dba0bec04c82630d6e4324009806f05ce1f74846808b0dea1cb4ab640518006400c227872b218e44b42fa906105561b0c04c86d30db2432418e876f27be15340288016813301844a8894f111623e410484ad00590136001844f0e56431c14b828b20c20004361804d0dba08a44a78060812f000c06a80450e5617d4043809101da3d7c2f99611099e42e491781270096025c55f87ef30b5012e00190c7225a1fb4060862b0fd21d6c3e090c500a201a402586d92191024600185ed000601b406a80911ebe056c0439041247e400c0e580570e5617d426d84cf225a431c02f90b3217207fc0fe831b017e050c60b97b91d6a0c2c1314091800604942f9922e810f000c03687c5020a02dc06a807929225eac90b929d140e034c0f281e3084a43141c9839704f60a4c1458347095e591486385f3215a1fb40438ced000e50dc627408f8306484c06440798bea000a03bc3a9000500a63a6802880e71cac00140718e4e000a00fc01f019101b6a6a800280c7049c0d580dd01a2148a02fc0bb036d015e2f98002804b1a7406d401b8006009441283a7034e45fc00d4025992e00940d383ef197e0b6479c40259e72325c65f80af00be009411d964880ab097459488052ee901266708d01193a310c6778d44805f000c8968d4b1946096c31b82250f7631dc3e280190fde158c1f4802e806f00dcba88b8a806f18fc01b40458bda000a01bc63316dd00c63918002805b1d6c8624003800628e402a402b81be45aa014c7bb14ee45ca008c0cf007e035c3d08eea801745348af4003808a000c06a86cf00c601dc7ce400381aa01cc36780630016000c0168011006d007e09a80ea801702a4036873f0d9e002a008c0710022007c0018045006247a4005802b0692015ca1b80288063000c0a1804500f200c489088cb12425b04014401f808a007c04880490e7e02aa014c0a7005101c62d780710bed00ae39f802a80e3011440f808f014901a612d863f160d01763d1879f0e021544ac3405385160a14aad404580d2220c036400387b60264b1e800330d2014c0228071194a20a489e805d09ea188a04cc197000661a424980528097153421e40458132011402580a58d9e018a022c0990e820112029c09900c5000e1ed968301323ddc1659875014a065c3e583570006036420580530ac60a3c141833b00d903661ab809928ca1a9c03140a581323ddc164806d014a018a02bc73f00ad014606c90c0805b1fe4015802d01aa014416c8206806300c43a1802a81db3ed40b9904081b343142fd900280ab0154034403f807e033c06c40eb8bf2165a06ec5f92311001e309800681b3185400340d78c2e001a068c4f3000d033e27d80068197065400340c98336001a062c595000d030630f8006817b5eac1a6405fb0e6017a05bc5f504dd))) (q (q (ReplayFast.packedGroup 6 0xe4c046800f01325b8a003c08300160024039801501221fbc3f6805701aa0aac0038389002e021c422805300b60272003c01500e60aac13b80010016006c27080070102133c0048323002600f47f1800d072e5ef41ad801f003a09c43b78cfb222d007e17f80c705ee029420c82632161005e00a80730002002c00d84e1000e034495d801d0e8e08b200ac073001a00f400a801709c2133c1898285000e02c47d5800f008e034495d814704b6006450e877701ad004e0398009001600040098015002e138481b8006802f005404887ef0fda01cc01e8fe300120034005805700021adc06a82b104ee02245ff8d1704ca02bc1738f372c225b844218093072e1f340168bf509cd005604887ef0fda01cc004805700021adc1408297016200f406a8bff1a2e03640514013864603e4078800709c200461a08e9680130034005803d00ae000406a8013019e014405e805500e602440448009051602ac08580210dca2d1c14081c903be0b3c0568fb1003a019c00884c7017e100c2838449015e056401c80150142005c42c80e910f23a4474a8e6f0b6e51fa00ac0151e15005e04d922710b20c2c8ef807b1d19005678986c31ddd0046005800d00e600f406780550012014414584e7040612f2004c091011201cc028800d001600f400a84bd00220d6c1cb800901060434273401581221fbc3f68073001a02f4009800b00ae000435b80d50046584400a837500d2078c00b84e1099e0c4c0038fb100ce006c07d801d08061dec17f822d03e20b3c48792b32d71007686790b70d86419200dd09d21261b0c82e401781221fb402880cf01121fbc03480cd084a00f40f197bd038a01cc15980a305ce1cda00ac07303be018c03784e723f21192008c09100e600f41a184bd0102139c159806303be0b7a006c00b002248fc02b80d501221fb43f78f3d00190046028809700fa56ac01984bd00e6139a006c7ed1861002e06a84d900061fb43f7800b031a02a2005c4d900061fbc3f6805701aa002c2d3845d10ca285c034801f0175002e26c800300ae0354005800d019e00ac008835906b60d5c2e287ef0fda5b8c06e8429053e01d2008c03d009d003600584d900061fbc3f684db09a6015c00086b7007a035400697270022116c00a8fcb108601941cb87330686024c016401580061fbc3f6849d3102016406582b28023003400584d900061fbc3f684db007a015c00086b701aa5c9c034801100a2392c2148059002a3d9405180c10565005600086b7133d004602b80d509b2000c3f687ef2e4e134c01e80010d6e19b4072807528b249e406e8563003a6172006c00b09b2000c3f787ed09b61304269803d00ae000435b80d52c2233f40938129011639340088399072e1d6c016804b27a21cbc3998ab70aaa149492b82b28017136400187ef0fda00f402b80010d6e037c070876f00160d6c93c839703d2078c2048aa70386146c4d2400b807a136426d8fe301c2034c00582b3012a266c3d19196801700f426c84db01c23f8c269803700061fbc3f6800b053e032a005c0cd01be008426c80e10ede000c3f787ed09a6015c00086b72eae032c02c940f0e7a1272000c00100e2000c02b80d50fda1fbcb9389ab007a1a9c98a937500ca12042d380490185000600b800100762dc467b8d051a0207fc94383e9018a1d0c8268be08003000402b801701aa18b4009806d00162e4c6988015016a0034623400b81aa00a401796d10e9a2634823891d0172002c13f8b668017528401a400180ae035400095b5001618dc0db8043170e017c00d400b81aa2e4c69880b5188e52843179433123631d4664892b011e00fa000c05701aa00045c98d31002a02d4623800b2941000602b801701aa0004014c043170e017c0148d2c800301cc000402f805e2e3a000c01701b642ec3de80d500ae00f4001808521961fb43f780010db243343fe831d0ede02f44c680e1125a02dc7db85b301660d1c1cb80d1011e5b8c034804b0e5e022a06dc4cd23f2131c26080032196430c00390b50fda1424290877d1989005e06a825b188234ac00b8d41171a33bc02b8cde81b30ba4158406180e60182006c00d22bd035e3bd909c806b07fc01a40a5a14e424c20c903a80330064699406d80564f7a02ac39907260d5c052401980322e52024c06d00a900be0368048803301b401740038032000a068c06d1ed50076036801c819f01b4bd540cb80da11fa062c06d04f1030e0a88002818301b40da40bf80da5b6a05ec06d095d02ee036901c817301b438d40b780da436a055c06d232102a60368a1e814f01b41da40a580da5d1204cc06d241d025e03693328123616c001408980da5e92043d31f000501f6036929c80df01b490b406b80da5da2034c06d2d39018e03691be80c344b4001405180da5242026c06d25ed012e03692e4808f01b48b6403d8f8a000a01dc06d017d00d6036831a805b01b420a402180da0d1200bc06d193500560368ca0802701b477c400980da4cd2003c00300da17b439585f5225a004c00a808300125244bd59217253a281cba381e3018221940034009800600542fa85ed0e5644b400980d50012054c8638b0b005a43140108183006a08bc26d84cf216642e400b8493007648fc2db8fb4807701b45b880bf16f21b0cade4035800600842fa85ed0e5644b400980c88043) (ReplayFast.packedGroup 3 0x2400386ad013d002601880d303da05ac05398630966274a003c03d07260e5426b859f004d001605885c724b9000e000804500ae00c426780030fda1fbc829827b008202a47d54001808a0024006800b000201cc00a8fb1064607340338001001600240398015064600347d8801301221fbc01e80d5000e00440bb807f109221d49c8896f02c2044c0028121023e003c1f485630666233439f87910031003e000800b001201cc00a8323001a3ec4009817700fe212443a924f12de4e4406a815301221fbc3f680572ba65b8c1178691019218bc0128658800f02443f787ed0012003402b803d01aa001c14580b11f56)) (q (ReplayFast.packedGroup 1 0x1e4001800104f600c4c2f82af061e00141c9902f2c9e0d6ca85958700ba01ac01682e1009a4b84069846113a50016000827b000a00c400182af30be) (ReplayFast.packedGroup 0 0x7700c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42796 : (runProg 6 (evenMask 217) (s42796,get4 s42796 0) p42796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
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
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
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
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h78 h84 h91 h100 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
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
  have good : Claims4 f s42796 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3234 u61 61) u64 64),(R Z7356 u28 28),(R u1 Z3 1)⟩,⟨Z778,Z4251,Z778,Z778⟩,⟨(R u91 Z1584 91),Z5301,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6454 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3433,Z7615,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z997 84),Z4467,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1741 100),Z5602,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2482,(R Z6796 u28 28),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z363 71),Z3649,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z4667,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 Z1911 117),(R Z5804 u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2661,Z6976,Z2661,Z2661⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3864,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u91 Z1373 91),(R (R Z4880 u76 76) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 Z2099 57),Z6074,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u54 Z2894 54),Z7194,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u126 Z3294 126),Z7406,(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4291,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5370 u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2386 126),(R Z6558 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R Z272 u14 14),Z3489,Z7724,(R Z272 u14 14)⟩,⟨(R u84 Z1013 84),Z4554,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1779,Z5642,Z1779,Z1779⟩,⟨(R u57 Z2521 57),Z6882,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u1 Z402 1),Z3713,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1182,(R Z4700 u120 120),Z1182,Z1182⟩,⟨(R Z1971 u118 118),(R Z5829 u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u100 Z2700 100),Z7021,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z651,Z3955,Z651,Z651⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5199,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6170,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z7220,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,(R Z7448 u28 28),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),Z4383,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1653,Z5403,Z1653,Z1653⟩,⟨Z2418,Z6710,Z2418,Z2418⟩⟩,⟨⟨(R u7 Z314 7),Z3550,(R Z7754 u28 28),(R u7 Z314 7)⟩,⟨Z1054,Z4591,Z1054,Z1054⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5735 u120 120),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u54 Z2573 54),Z6899,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z455,Z3760,Z455,Z455⟩,⟨Z1222,(R Z4778 u76 76),Z1222,Z1222⟩,⟨(R u71 Z2007 71),Z5856,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z7072 u28 28),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u78 Z701 78),(R Z4022 u76 76),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1475,(R Z5244 u120 120),Z1475,Z1475⟩,⟨(R Z2213 u44 44),Z6286,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3046 121),Z7273,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨Z87,Z3382,(R Z7526 u28 28),Z87⟩,⟨Z909,Z4427,Z909,Z909⟩,⟨(R u65 Z1698 65),Z5551,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2443,Z6755,Z2443,Z2443⟩⟩,⟨⟨(R u71 Z331 71),Z3612,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1103,Z4630,Z1103,Z1103⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5776 u120 120),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2629,Z6929,Z2629,Z2629⟩⟩,⟨⟨(R Z514 u27 27),Z3824,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1288,(R Z4854 u76 76),Z1288,Z1288⟩,⟨(R Z2055 u36 36),Z5986,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u117 Z2862 117),(R Z7134 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z736 71),Z4203,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5279,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2241,(R Z6362 u28 28),Z2241,Z2241⟩,⟨(R u108 Z3114 108),(R Z7322 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3247,Z7364,(R u1 Z7 1)⟩,⟨Z783,Z4263,Z783,Z783⟩,⟨(R u91 Z1591 91),(R Z5310 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2332,Z6502,Z2332,Z2332⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3441,(R Z7633 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),Z4523,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1749 100),Z5617,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2488,Z6815,Z2488,Z2488⟩⟩,⟨⟨(R u71 Z367 71),Z3665,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),Z4675,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1925,Z5810,Z1925,Z1925⟩,⟨Z2665,Z6986,Z2665,Z2665⟩⟩,⟨⟨(R Z620 u14 14),Z3880,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1378 91),(R (R Z4886 u76 76) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u121 Z2117 121),Z6110,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2941 57),Z7199,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3315 u120 120),Z7415,(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z4301 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1637,Z5383,Z1637,Z1637⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6594,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R u78 Z290 78),Z3501,(R Z7734 u28 28),(R u78 Z290 78)⟩,⟨(R u84 Z1017 84),Z4567,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1789 u36 36),(R Z5651 u120 120),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2541 121),Z6886,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3722,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1202,Z4706,Z1202,Z1202⟩,⟨(R Z1976 u118 118),Z5837,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u100 (R u84 Z2708 84) 100),Z7026,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u78 Z682 78),(R Z3983 u76 76),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5205 u120 120),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R u108 Z2175 108),Z6186,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7226,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3351,Z7458,(R u1 Z43 1)⟩,⟨(R u84 Z892 84),Z4392,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1657,(R Z5409 u120 120),Z1657,Z1657⟩,⟨Z2426,Z6737,Z2426,Z2426⟩⟩,⟨⟨(R u71 Z318 71),Z3566,(R Z7762 u28 28),(R u71 Z318 71)⟩,⟨(R u117 Z1064 117),Z4599,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u100 Z1850 100),Z5742,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2602,Z6908,Z2602,Z2602⟩⟩,⟨⟨(R Z462 u14 14),Z3776,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u57 Z1242 57),(R Z4788 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2016 71),(R Z5866 u120 120),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7079,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z705,(R Z4030 u76 76),Z705,Z705⟩,⟨Z1490,Z5262,Z1490,Z1490⟩,⟨(R u108 Z2220 108),Z6306,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z3056 121),Z7285,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3388,(R Z7578 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),Z4438,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u65 Z1704 65),(R Z5563 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2450,Z6762,Z2450,Z2450⟩⟩,⟨⟨(R u7 Z335 7),Z3616,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,Z4642,Z1114,Z1114⟩,⟨Z1871,Z5781,Z1871,Z1871⟩,⟨Z2637,Z6940,Z2637,Z2637⟩⟩,⟨⟨(R Z519 u27 27),Z3835,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4863 u76 76),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u100 Z2061 100),Z6002,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u117 Z2866 117),Z7155,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z745 71),Z4219,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1553,Z5285,Z1553,Z1553⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6394,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3119,Z7332,Z3119,Z3119⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3257,Z7385,(R u1 Z14 1)⟩,⟨(R u78 Z799 78),Z4275,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u91 Z1597 91),Z5344,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2342 u125 125),Z6522,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3447,(R Z7650 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1005 84),Z4535,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u100 Z1753 100),Z5626,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u108 Z2497 108),(R Z6841 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨Z386,Z3690,Z386,Z386⟩,⟨(R u71 Z1163 71),(R Z4684 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u54 Z1936 54),Z5817,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2671,(R Z6998 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u78 Z626 78),Z3885,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u91 Z1386 91),(R Z4892 u76 76),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u121 Z2125 121),(R Z6130 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7205 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3320,Z7421,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4306,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1642,Z5390,Z1642,Z1642⟩,⟨Z2403,Z6634,Z2403,Z2403⟩⟩,⟨⟨Z296,Z3517,(R Z7739 u28 28),Z296⟩,⟨(R u84 Z1021 84),(R Z4577 u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u100 Z1793 100),Z5718,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 Z2548 121),Z6890,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3739,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1206,(R Z4723 u120 120),Z1206,Z1206⟩,⟨(R u7 Z1986 7),Z5842,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2761 117),(R Z7043 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u78 Z687 78),(R Z3998 u76 76),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u84 Z1438 84),Z5226,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2200,Z6206,Z2200,Z2200⟩,⟨Z3018,(R Z7249 u28 28),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,Z7469,(R u65 Z63 65)⟩,⟨Z899,(R Z4410 u120 120),Z899,Z899⟩,⟨(R u1 Z1666 1),Z5515,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,Z6745,Z2431,Z2431⟩⟩,⟨⟨(R u71 Z322 71),Z3591,Z7802,(R u71 Z322 71)⟩,⟨Z1077,(R Z4611 u120 120),Z1077,Z1077⟩,⟨(R u100 Z1854 100),(R Z5751 u120 120),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2612 u118 118),Z6915,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z476,Z3794,Z476,Z476⟩,⟨(R u121 Z1268 121),(R Z4820 u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2022 71),Z5954,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2834,(R Z7097 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4040 u76 76) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1498 u125 125),Z5268,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 Z2225 108),Z6322,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u121 (R u91 Z3060 91) 121),Z7292,(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3415,(R Z7590 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z943 u27 27),Z4446,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1729,(R Z5574 u120 120),Z1729,Z1729⟩,⟨Z2454,Z6773,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z339 7),Z3632,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1126 u118 118),Z4650,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1897 u53 53),Z5791,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2645,Z6953,Z2645,Z2645⟩⟩,⟨⟨(R Z541 u76 76),Z3841,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1336,(R Z4870 u76 76),Z1336,Z1336⟩,⟨(R u100 Z2074 100),Z6022,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u54 Z2879 54),Z7171,(R u54 Z2879 54),(R u54 Z2879 54)⟩⟩,⟨⟨(R u71 Z751 71),Z4228,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1562,Z5290,Z1562,Z1562⟩,⟨(R u108 Z2280 108),Z6414,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3205 126),Z7337,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3261 u125 125),Z7398,(R u1 Z18 1)⟩,⟨Z811,Z4283,Z811,Z811⟩,⟨Z1614,Z5363,Z1614,Z1614⟩,⟨(R u126 Z2377 126),(R Z6538 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R Z268 u14 14),Z3471,(R Z7692 u28 28),(R Z268 u14 14)⟩,⟨(R u84 Z1009 84),Z4546,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1757,(R Z5635 u120 120),Z1757,Z1757⟩,⟨Z2504,(R Z6847 u28 28),Z2504,Z2504⟩⟩,⟨⟨(R u1 Z395 1),Z3696,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1171 71),Z4690,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1954,Z5823,Z1954,Z1954⟩,⟨(R (R Z2691 u20 20) u36 36),Z7006,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u78 Z632 78),Z3919,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1391 91),(R (R Z4901 u76 76) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2136,Z6150,Z2136,Z2136⟩,⟨(R u121 Z2953 121),Z7216,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨Z35,Z3324,(R Z7444 u28 28),Z35⟩,⟨Z859,Z4370,Z859,Z859⟩,⟨Z1649,Z5397,Z1649,Z1649⟩,⟨Z2408,Z6666,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z306 7),Z3545,(R Z7749 u28 28),(R u7 Z306 7)⟩,⟨(R Z1046 u53 53),Z4583,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u100 Z1799 100),Z5726,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2564,Z6894,Z2564,Z2564⟩⟩,⟨⟨Z440,Z3754,Z440,Z440⟩,⟨Z1210,Z4731,Z1210,Z1210⟩,⟨(R u7 Z1993 7),(R Z5851 u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7052,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4010 u76 76),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5233,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2208,Z6230,Z2208,Z2208⟩,⟨(R u57 Z3029 57),(R Z7255 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,(R Z7502 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),Z4418,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1689 65),(R Z5539 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2438,Z6751,Z2438,Z2438⟩⟩,⟨⟨(R u71 Z327 71),Z3608,Z7831,(R u71 Z327 71)⟩,⟨(R u54 Z1083 54),Z4622,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5765 u120 120),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2619,(R Z6922 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R Z490 u76 76),Z3818,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4835 u76 76) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2038,Z5970,Z2038,Z2038⟩,⟨(R Z2848 u53 53),Z7112,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4046 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1535 126),(R Z5274 u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2232,Z6346,Z2232,Z2232⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7302,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3425,(R Z7595 u28 28),(R Z163 u36 36)⟩,⟨(R u84 Z950 84),(R Z4458 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1736 u36 36),Z5579,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6786,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z3642,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1132 7),Z4655,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1903 117),Z5797,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2656,Z6968,Z2656,Z2656⟩⟩,⟨⟨Z557,Z3860,Z557,Z557⟩,⟨(R u91 Z1368 91),(R Z4875 u76 76),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u57 Z2089 57),Z6042,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2885,Z7188,Z2885,Z2885⟩⟩,⟨⟨Z765,(R Z4243 u120 120),Z765,Z765⟩,⟨(R Z1579 u27 27),(R Z5295 u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2295,Z6430,Z2295,Z2295⟩,⟨Z3211,Z7342,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3235 u61 61) u64 64),(R Z7357 u28 28),(R u1 Z4 1)⟩,⟨(R Z779 u14 14),Z4258,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u91 Z1585 91),Z5302,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6486,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3434,Z7617,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z998 84),Z4515,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1743,(R Z5605 u120 120),Z1743,Z1743⟩,⟨(R u108 Z2485 108),(R Z6808 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 Z364 71),Z3651,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),Z4670,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u117 Z1914 117),Z5805,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2662,Z6979,Z2662,Z2662⟩⟩,⟨⟨Z599,Z3866,Z599,Z599⟩,⟨(R u91 Z1374 91),(R Z4881 u76 76),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u57 Z2100 57),Z6082,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2897,Z7195,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u126 Z3302 126),Z7409,(R u65 Z23 65)⟩,⟨(R u1 Z825 1),Z4292,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5376,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2388 126),(R Z6562 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u78 Z287 78),Z3491,Z7730,(R u78 Z287 78)⟩,⟨(R u84 Z1014 84),Z4555,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1782,(R Z5644 u120 120),Z1782,Z1782⟩,⟨(R u57 Z2522 57),Z6883,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u1 Z404 1),Z3715,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1184,Z4702,Z1184,Z1184⟩,⟨(R Z1973 u118 118),Z5831,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u84 Z2701 84),Z7022,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u78 Z679 78),Z3967,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u91 Z1424 91),Z5200,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6174,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z7222,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3333,(R Z7450 u28 28),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),Z4386,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1654,(R Z5405 u120 120),Z1654,Z1654⟩,⟨Z2420,Z6713,Z2420,Z2420⟩⟩,⟨⟨(R u7 Z315 7),Z3551,(R Z7756 u28 28),(R u7 Z315 7)⟩,⟨(R u117 Z1056 117),Z4594,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u100 Z1847 100),Z5738,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2576,Z6900,Z2576,Z2576⟩⟩,⟨⟨Z456,Z3762,Z456,Z456⟩,⟨(R u84 Z1225 84),(R (R Z4781 u76 76) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2010 71),(R Z5860 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7074,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4023 u76 76),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1484,Z5258,Z1484,Z1484⟩,⟨(R Z2214 u44 44),Z6294,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u121 Z3047 121),Z7275,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨Z88,Z3384,(R Z7528 u28 28),Z88⟩,⟨Z910,Z4430,Z910,Z910⟩,⟨(R u65 Z1700 65),Z5553,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2446,Z6757,Z2446,Z2446⟩⟩,⟨⟨(R u71 Z332 71),Z3613,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1105,Z4631,Z1105,Z1105⟩,⟨(R u100 Z1863 100),Z5777,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2632,Z6931,Z2632,Z2632⟩⟩,⟨⟨Z515,Z3825,Z515,Z515⟩,⟨Z1296,(R (R Z4856 u76 76) u120 120),Z1296,Z1296⟩,⟨(R Z2056 u36 36),(R Z5990 u28 28),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u117 Z2863 117),(R Z7135 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z739 71),Z4211,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1544 126),Z5280,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u108 Z2269 108),Z6366,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3115,Z7325,Z3115,Z3115⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3254,Z7365,(R u1 Z11 1)⟩,⟨(R u78 Z787 78),Z4271,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u91 Z1592 91),(R Z5311 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2334,Z6506,Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3443,(R Z7646 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),Z4526,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1750 100),Z5619,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2489,Z6816,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z368 71),Z3666,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z4676,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u54 Z1927 54),(R Z5814 u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2666,(R Z6993 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R Z621 u14 14),Z3881,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1379 91),(R Z4888 u76 76),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2119 121),Z6114,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),Z7200,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3317,Z7416,(R u65 Z27 65)⟩,⟨(R u65 Z845 65),(R Z4302 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1638,Z5384,Z1638,Z1638⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6602,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R u78 Z291 78),Z3503,(R Z7735 u28 28),(R u78 Z291 78)⟩,⟨(R u84 Z1018 84),Z4568,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1790 u36 36),Z5710,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2542 121),Z6887,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3733,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),Z4707,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1977,Z5838,Z1977,Z1977⟩,⟨(R u100 (R u84 Z2712 84) 100),Z7038,(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u78 Z683 78),(R Z3986 u76 76),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1431 84),Z5206,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2177 108),Z6190,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7241,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3352,Z7461,(R u1 Z44 1)⟩,⟨(R u84 Z894 84),Z4394,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1658,Z5410,Z1658,Z1658⟩,⟨Z2428,(R Z6738 u28 28),Z2428,Z2428⟩⟩,⟨⟨(R u71 Z319 71),Z3569,(R Z7766 u28 28),(R u71 Z319 71)⟩,⟨(R u117 Z1067 117),Z4602,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u100 Z1851 100),(R Z5744 u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2607 u118 118),Z6910,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R Z465 u14 14),Z3784,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u57 Z1244 57),(R Z4793 u76 76),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2018 71),(R Z5867 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2825,Z7080,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z707 7),(R Z4031 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1495 u125 125),Z5263,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2222 108),(R Z6310 u28 28),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7286,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3390,Z7581,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z940 u20 20),Z4439,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1706,Z5566,Z1706,Z1706⟩,⟨Z2451,Z6763,Z2451,Z2451⟩⟩,⟨⟨(R u7 Z336 7),Z3618,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1119,Z4643,Z1119,Z1119⟩,⟨Z1893,(R Z5786 u120 120),Z1893,Z1893⟩,⟨Z2640,Z6941,Z2640,Z2640⟩⟩,⟨⟨(R u91 Z531 91),Z3837,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1317,(R (R Z4865 u76 76) u120 120),Z1317,Z1317⟩,⟨(R u100 Z2067 100),Z6006,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2868,Z7156,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z746 71),Z4223,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1555,Z5286,Z1555,Z1555⟩,⟨(R u108 Z2274 108),Z6402,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z3200 126),(R Z7333 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3258 u125 125),Z7386,(R u1 Z15 1)⟩,⟨(R u78 Z800 78),Z4278,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u91 Z1598 91),Z5346,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2344 u125 125),Z6526,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3449,(R Z7689 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1006 84),(R Z4541 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u100 Z1754 100),(R Z5629 u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u108 Z2498 108),(R Z6843 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨Z387,Z3691,Z387,Z387⟩,⟨(R u71 Z1165 71),Z4686,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1937,Z5818,Z1937,Z1937⟩,⟨Z2677,(R Z6999 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z628 78),Z3886,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u91 Z1388 91),(R Z4893 u76 76),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2126 121),Z6134,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2949 121),Z7208,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3321,(R Z7424 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z4307,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1643,Z5391,Z1643,Z1643⟩,⟨Z2404,Z6642,Z2404,Z2404⟩⟩,⟨⟨(R u7 Z302 7),Z3519,(R Z7743 u28 28),(R u7 Z302 7)⟩,⟨(R u84 Z1022 84),(R Z4578 u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u100 Z1794 100),Z5719,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6891 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3741,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),(R Z4724 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1987 7),(R Z5844 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2764 117),Z7046,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u78 Z689 78),(R Z3999 u76 76),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1447,Z5227,Z1447,Z1447⟩,⟨Z2204,Z6210,Z2204,Z2204⟩,⟨(R u57 Z3019 57),(R Z7250 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3359,Z7471,(R u65 Z65 65)⟩,⟨(R u84 Z901 84),(R Z4411 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1672 1),Z5532,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2433,Z6746,Z2433,Z2433⟩⟩,⟨⟨(R u71 Z324 71),Z3593,Z7824,(R u71 Z324 71)⟩,⟨Z1079,Z4614,Z1079,Z1079⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5752,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2613,Z6916,Z2613,Z2613⟩⟩,⟨⟨(R u78 Z483 78),Z3795,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u121 Z1270 121),(R (R Z4823 u76 76) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2023 71),Z5958,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2842,Z7100,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z716 7),(R Z4042 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1499 u125 125),Z5269,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2226,Z6326,Z2226,Z2226⟩,⟨Z3071,Z7295,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3417,(R Z7591 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 (R u84 Z945 84) 91),Z4447,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1730,Z5575,Z1730,Z1730⟩,⟨Z2463,Z6780,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z340 7),Z3633,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1127 u118 118),Z4651,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1899,(R Z5793 u120 120),Z1899,Z1899⟩,⟨Z2647,(R Z6961 u28 28),Z2647,Z2647⟩⟩,⟨⟨Z547,Z3854,Z547,Z547⟩,⟨Z1337,(R Z4871 u76 76),Z1337,Z1337⟩,⟨(R Z2080 u120 120),Z6026,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u54 Z2881 54),Z7176,(R u54 Z2881 54),(R u54 Z2881 54)⟩⟩,⟨⟨Z754,Z4231,Z754,Z754⟩,⟨Z1563,Z5291,Z1563,Z1563⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6418,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u126 Z3206 126),Z7338,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3263 u125 125),(R Z7401 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4284,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5365,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2380 126),(R Z6542 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R Z269 u14 14),Z3472,(R Z7694 u28 28),(R Z269 u14 14)⟩,⟨(R u84 Z1010 84),Z4547,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1758,Z5638,Z1758,Z1758⟩,⟨Z2507,Z6864,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z396 1),Z3707,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1172 71),Z4691,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1957,(R Z5825 u120 120),Z1957,Z1957⟩,⟨Z2694,Z7010,Z2694,Z2694⟩⟩,⟨⟨(R u78 Z635 78),Z3923,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1392 91),(R (R Z4902 u76 76) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6158,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2955 121),(R Z7217 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3325,(R Z7445 u28 28),(R u1 Z36 1)⟩,⟨Z864,Z4371,Z864,Z864⟩,⟨Z1650,(R Z5400 u120 120),Z1650,Z1650⟩,⟨Z2411,Z6682,Z2411,Z2411⟩⟩,⟨⟨(R u7 Z308 7),Z3546,(R Z7751 u28 28),(R u7 Z308 7)⟩,⟨(R Z1049 u53 53),Z4586,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1805,(R Z5729 u120 120),Z1805,Z1805⟩,⟨(R u54 Z2567 54),Z6895,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z443,Z3756,Z443,Z443⟩,⟨(R u84 Z1213 84),(R Z4770 u76 76),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1995 7),Z5852,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7062,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4014 u76 76),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5236,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2209,Z6234,Z2209,Z2209⟩,⟨(R u57 Z3030 57),(R Z7256 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3376,Z7506,(R u65 Z69 65)⟩,⟨(R u84 Z905 84),Z4419,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1692 65),Z5545,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,Z6752,Z2439,Z2439⟩⟩,⟨⟨(R u71 Z328 71),Z3609,Z7832,(R u71 Z328 71)⟩,⟨Z1088,Z4623,Z1088,Z1088⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5768,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2620,Z6923,Z2620,Z2620⟩⟩,⟨⟨Z493,Z3821,Z493,Z493⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4837 u76 76),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2044,Z5974,Z2044,Z2044⟩,⟨(R Z2849 u53 53),Z7125,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u7 Z723 7),Z4191,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5275,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2233,Z6350,Z2233,Z2233⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7310 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3427,(R Z7596 u28 28),(R (R Z164 u20 20) u36 36)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z4459 u120 120),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R Z1738 u36 36),Z5580,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6788,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z3644,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),(R Z4662 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 Z1905 117),(R Z5799 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2658,(R Z6972 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3861,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u91 Z1369 91),(R Z4876 u76 76),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u57 Z2091 57),Z6050,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2888,Z7189,Z2888,Z2888⟩⟩,⟨⟨Z775,(R Z4244 u120 120),Z775,Z775⟩,⟨(R u91 Z1580 91),Z5297,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2310,Z6442,Z2310,Z2310⟩,⟨Z3231,Z7347,Z3231,Z3231⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3243,(R Z7359 u28 28),(R u1 Z5 1)⟩,⟨(R Z780 u14 14),Z4259,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u91 Z1586 91),(R Z5304 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2321 u61 61),(R Z6494 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z194,Z3437,Z7620,Z194⟩,⟨(R u84 Z999 84),Z4518,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1744,Z5611,Z1744,Z1744⟩,⟨(R u108 Z2486 108),Z6811,(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u71 Z365 71),Z3661,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),Z4671,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1919,Z5806,Z1919,Z1919⟩,⟨Z2663,Z6980,Z2663,Z2663⟩⟩,⟨⟨Z615,Z3868,Z615,Z615⟩,⟨(R u91 Z1375 91),(R Z4882 u76 76),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2112 121),Z6094,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2939 57),Z7196,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u126 Z3303 126),Z7412,(R u65 Z24 65)⟩,⟨(R u1 Z827 1),Z4294,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1634,(R Z5379 u120 120),Z1634,Z1634⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6566 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨(R u78 Z288 78),Z3498,Z7732,(R u78 Z288 78)⟩,⟨(R u84 Z1015 84),Z4559,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1787 u36 36),Z5645,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2535 121),Z6884,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3716,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1191,Z4703,Z1191,Z1191⟩,⟨(R Z1974 u118 118),(R Z5835 u120 120),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7024,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u78 Z680 78),Z3971,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5201,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R u108 Z2166 108),Z6178,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z2963 121),Z7224,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,(R Z7451 u28 28),(R u1 Z41 1)⟩,⟨(R Z888 u20 20),Z4387,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1655,Z5406,Z1655,Z1655⟩,⟨Z2423,Z6725,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z316 7),Z3563,(R Z7760 u28 28),(R u7 Z316 7)⟩,⟨(R u117 Z1058 117),Z4595,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u100 Z1848 100),(R Z5740 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u54 Z2579 54),Z6902,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z460,Z3763,Z460,Z460⟩,⟨(R Z1232 u120 120),(R Z4782 u76 76),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2012 71),(R Z5861 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7075,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4026 u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1485,Z5259,Z1485,Z1485⟩,⟨(R u108 Z2217 108),Z6298,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7276,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3385,(R Z7530 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z915,Z4434,Z915,Z915⟩,⟨(R u65 Z1701 65),(R Z5556 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2448,Z6759,Z2448,Z2448⟩⟩,⟨⟨(R u71 Z333 71),Z3614,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1107,(R Z4639 u120 120),Z1107,Z1107⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5778,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2634,Z6933,Z2634,Z2634⟩⟩,⟨⟨(R Z517 u27 27),Z3830,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4857 u76 76),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u100 Z2057 100),Z5994,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u117 Z2864 117),Z7145,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z740 71),Z4215,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5282 u120 120),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6370,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u108 Z3116 108),Z7326,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3255,Z7377,(R u1 Z12 1)⟩,⟨(R u78 Z788 78),Z4272,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1594,Z5334,Z1594,Z1594⟩,⟨Z2336,Z6510,Z2336,Z2336⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3445,(R Z7647 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1003 84),Z4527,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u100 Z1751 100),(R Z5622 u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2490,(R Z6839 u28 28),Z2490,Z2490⟩⟩,⟨⟨(R u71 Z369 71),Z3670,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1158 71),(R Z4682 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1928,(R Z5815 u120 120),Z1928,Z1928⟩,⟨Z2667,(R Z6995 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R Z623 u14 14),Z3882,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u91 Z1384 91),(R Z4889 u76 76),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2121 121),Z6118,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2946 57),Z7201,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3318,Z7418,(R u65 Z28 65)⟩,⟨(R u65 Z847 65),(R Z4303 u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1640,(R Z5387 u120 120),Z1640,Z1640⟩,⟨Z2401,Z6610,Z2401,Z2401⟩⟩,⟨⟨Z292,Z3505,(R Z7736 u28 28),Z292⟩,⟨(R u84 Z1019 84),Z4570,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1791,Z5711,Z1791,Z1791⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6888,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3735,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1204 u20 20),(R Z4721 u120 120),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5840 u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u117 Z2757 117),Z7040,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u78 Z684 78),(R Z3994 u76 76),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1433,Z5224,Z1433,Z1433⟩,⟨Z2187,(R Z6194 u28 28),Z2187,Z2187⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7243,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3353,Z7463,(R u1 Z45 1)⟩,⟨Z895,Z4399,Z895,Z895⟩,⟨Z1659,(R Z5415 u120 120),Z1659,Z1659⟩,⟨Z2429,Z6739,Z2429,Z2429⟩⟩,⟨⟨(R u71 Z320 71),Z3570,(R Z7767 u28 28),(R u71 Z320 71)⟩,⟨Z1070,Z4603,Z1070,Z1070⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5745,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2608 u118 118),Z6911,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u78 Z472 78),Z3789,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1245 57),(R (R Z4796 u76 76) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2019 71),Z5868,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2830,Z7088,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4038 u76 76) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1496 u125 125),(R Z5265 u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u108 Z2223 108),Z6314,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u121 Z3058 121),Z7290,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3412,(R Z7588 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z941 u20 20) u27 27),Z4442,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1712,(R Z5569 u120 120),Z1712,Z1712⟩,⟨Z2452,Z6767,Z2452,Z2452⟩⟩,⟨⟨(R u7 Z337 7),Z3619,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1124 u118 118),Z4646,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1894 u53 53),(R Z5787 u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2642,Z6947,Z2642,Z2642⟩⟩,⟨⟨(R u91 Z535 91),Z3839,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1322,(R Z4868 u76 76),Z1322,Z1322⟩,⟨(R u100 Z2069 100),Z6010,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2869,Z7157,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z748 71),Z4224,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1556,Z5287,Z1556,Z1556⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6406,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u126 Z3202 126),Z7334,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3259 u125 125),Z7390,(R u1 Z16 1)⟩,⟨Z804,Z4279,Z804,Z804⟩,⟨Z1603,(R Z5349 u120 120),Z1603,Z1603⟩,⟨(R Z2345 u125 125),Z6530,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3469,(R Z7690 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4543 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1755,Z5631,Z1755,Z1755⟩,⟨(R u108 Z2499 108),(R Z6845 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u1 Z389 1),Z3692,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1167 71),Z4687,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u54 Z1940 54),(R Z5820 u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7002,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u78 Z629 78),(R Z3895 u76 76),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u91 Z1389 91),(R (R Z4895 u76 76) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2128 121),Z6138,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2951 121),Z7210,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3322,Z7427,(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z4310,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1644,(R Z5394 u120 120),Z1644,Z1644⟩,⟨Z2406,Z6646,Z2406,Z2406⟩⟩,⟨⟨(R u7 Z304 7),Z3521,(R Z7745 u28 28),(R u7 Z304 7)⟩,⟨Z1023,(R Z4579 u120 120),Z1023,Z1023⟩,⟨(R u100 Z1796 100),(R Z5722 u120 120),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6892,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z431 65),Z3750,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1208 u20 20),(R Z4727 u120 120),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1990 7),Z5846,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7050,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4006 u76 76),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1459,Z5229,Z1459,Z1459⟩,⟨Z2206,Z6214,Z2206,Z2206⟩,⟨(R u57 Z3020 57),(R Z7252 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,Z7474,(R u65 Z66 65)⟩,⟨(R u84 Z902 84),Z4414,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1674 1),Z5534,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2435,Z6747,Z2435,Z2435⟩⟩,⟨⟨(R u71 Z325 71),Z3595,Z7826,(R u71 Z325 71)⟩,⟨(R u54 Z1080 54),Z4618,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u100 Z1856 100),Z5755,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2616,Z6919,Z2616,Z2616⟩⟩,⟨⟨(R u78 Z484 78),Z3799,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u121 Z1271 121),(R Z4830 u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2024,Z5962,Z2024,Z2024⟩,⟨Z2843,Z7104,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z719 7),(R Z4043 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1530 126),Z5270,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2228,Z6330,Z2228,Z2228⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7300,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3422,(R Z7592 u28 28),Z141⟩,⟨(R u84 Z947 84),Z4450,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1734 u36 36),Z5576,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6783 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z3635,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1128 u118 118),Z4652,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u117 Z1900 117),Z5794,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2651,Z6964,Z2651,Z2651⟩⟩,⟨⟨Z548,Z3858,Z548,Z548⟩,⟨Z1339,(R (R Z4873 u76 76) u120 120),Z1339,Z1339⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R u54 Z2882 54),(R Z7178 u28 28),(R u54 Z2882 54),(R u54 Z2882 54)⟩⟩,⟨⟨Z758,Z4235,Z758,Z758⟩,⟨(R Z1574 u27 27),Z5292,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6422,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u126 Z3209 126),Z7340,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 Z3291 126),Z7403,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z4286,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5366,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2382 126),(R Z6546 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z270,Z3475,(R Z7695 u28 28),Z270⟩,⟨(R u84 Z1011 84),Z4550,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1763,(R Z5640 u120 120),Z1763,Z1763⟩,⟨(R u57 Z2509 57),Z6866,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z398 1),Z3708,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1174 71),(R Z4698 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1959,Z5826,Z1959,Z1959⟩,⟨(R u100 Z2695 100),Z7013,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z641,Z3935,Z641,Z641⟩,⟨(R u91 Z1393 91),Z5197,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6162,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z7218,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3326,(R Z7446 u28 28),(R u1 Z37 1)⟩,⟨Z873,Z4379,Z873,Z873⟩,⟨Z1651,Z5401,Z1651,Z1651⟩,⟨Z2412,Z6686,Z2412,Z2412⟩⟩,⟨⟨(R u7 Z309 7),Z3547,(R Z7752 u28 28),(R u7 Z309 7)⟩,⟨Z1051,Z4587,Z1051,Z1051⟩,⟨Z1817,Z5730,Z1817,Z1817⟩,⟨Z2570,Z6896,Z2570,Z2570⟩⟩,⟨⟨Z444,Z3758,Z444,Z444⟩,⟨(R u84 Z1219 84),(R Z4773 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1996 7),(R Z5854 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7069,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4018 u76 76),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5238,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2210 u44 44),Z6250,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z3032 57),Z7267,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3378,(R Z7512 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z906 84),Z4425,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1694 65),(R Z5548 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,Z6753,Z2440,Z2440⟩⟩,⟨⟨(R u71 Z329 71),Z3610,Z7846,(R u71 Z329 71)⟩,⟨(R u54 Z1089 54),Z4627,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u100 Z1860 100),(R Z5771 u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2623,Z6925,Z2623,Z2623⟩⟩,⟨⟨Z497,Z3822,Z497,Z497⟩,⟨(R u121 Z1279 121),(R Z4850 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2052 u36 36),Z5978,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2850,(R Z7130 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z725 7),Z4199,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1539 126),Z5276,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2234,Z6354,Z2234,Z2234⟩,⟨(R u108 Z3103 108),Z7314,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3428,Z7612,(R (R Z165 u20 20) u36 36)⟩,⟨(R u91 Z958 91),Z4462,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u100 Z1739 100),(R Z5584 u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6790,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z3645,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z4663 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1908,Z5800,Z1908,Z1908⟩,⟨Z2659,Z6973,Z2659,Z2659⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3862,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u91 Z1370 91),(R Z4877 u76 76),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2095 57),Z6058,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u54 Z2890 54),Z7191,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨Z776,Z4246,Z776,Z776⟩,⟨Z1581,Z5298,Z1581,Z1581⟩,⟨(R (R Z2316 u46 46) u61 61),Z6446,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7348,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3245,(R Z7360 u28 28),(R u1 Z6 1)⟩,⟨(R Z782 u14 14),Z4262,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u91 Z1590 91),Z5305,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2323,Z6498,Z2323,Z2323⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3439,Z7624,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),Z4519,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1746,(R Z5614 u120 120),Z1746,Z1746⟩,⟨(R u108 Z2487 108),Z6813,(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 Z366 71),Z3663,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),Z4674,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1924,(R Z5808 u120 120),Z1924,Z1924⟩,⟨Z2664,Z6981,Z2664,Z2664⟩⟩,⟨⟨Z618,Z3875,Z618,Z618⟩,⟨(R u91 Z1376 91),(R Z4883 u76 76),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u121 Z2115 121),Z6102,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2940 57),Z7197,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u126 Z3306 126),(R Z7413 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4295,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1635,Z5382,Z1635,Z1635⟩,⟨(R u126 Z2391 126),Z6582,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z289,Z3500,(R Z7733 u28 28),Z289⟩,⟨(R u84 Z1016 84),Z4562,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1788 u36 36),(R Z5650 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6885,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3719,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,Z4704,Z1197,Z1197⟩,⟨(R Z1975 u118 118),(R Z5836 u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u84 Z2707 84),Z7025,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u78 Z681 78),(R Z3982 u76 76),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u91 Z1427 91),Z5202,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2171,Z6182,Z2171,Z2171⟩,⟨(R (R u121 Z2964 121) u125 125),Z7225,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3341,(R Z7452 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z891 84),Z4391,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1656,Z5407,Z1656,Z1656⟩,⟨Z2425,Z6735,Z2425,Z2425⟩⟩,⟨⟨(R u7 Z317 7),Z3564,(R Z7761 u28 28),(R u7 Z317 7)⟩,⟨(R u117 Z1062 117),Z4598,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5741,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R Z2584 u58 58),Z6905,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R Z461 u14 14),Z3764,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1235,(R Z4783 u76 76),Z1235,Z1235⟩,⟨(R u71 Z2013 71),Z5862,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7077,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u78 Z704 78),(R Z4027 u76 76),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1487,Z5261,Z1487,Z1487⟩,⟨(R u108 Z2219 108),Z6302,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z3055 121),Z7284,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3386,(R Z7568 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z917,Z4435,Z917,Z917⟩,⟨(R u65 Z1703 65),Z5560,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2449,Z6761,Z2449,Z2449⟩⟩,⟨⟨Z334,Z3615,Z334,Z334⟩,⟨Z1108,(R Z4640 u120 120),Z1108,Z1108⟩,⟨(R u100 Z1867 100),(R Z5780 u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2635,Z6939,Z2635,Z2635⟩⟩,⟨⟨(R Z518 u27 27),Z3833,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4862 u76 76),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2058,Z5998,Z2058,Z2058⟩,⟨(R u117 Z2865 117),Z7153,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z742 71),Z4218,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5283,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u108 Z2271 108),Z6382,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3117 108),Z7329,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3256,Z7383,(R u1 Z13 1)⟩,⟨(R u78 Z798 78),Z4274,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1595,(R Z5337 u120 120),Z1595,Z1595⟩,⟨Z2339,Z6514,Z2339,Z2339⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3446,(R Z7649 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),Z4531,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u100 Z1752 100),Z5625,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u108 Z2491 108),(R Z6840 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 Z370 71),Z3689,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),(R Z4683 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1931,Z5816,Z1931,Z1931⟩,⟨Z2668,(R Z6996 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z625,Z3883,Z625,Z625⟩,⟨(R u91 Z1385 91),(R (R Z4891 u76 76) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2123 121),Z6126,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z7202,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3319,Z7420,(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z4304 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1641,Z5389,Z1641,Z1641⟩,⟨Z2402,Z6622,Z2402,Z2402⟩⟩,⟨⟨(R u78 Z293 78),Z3506,(R Z7738 u28 28),(R u78 Z293 78)⟩,⟨(R u84 Z1020 84),Z4571,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u100 Z1792 100),(R Z5714 u120 120),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2547 121),Z6889,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3737,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),(R Z4722 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1984 7),Z5841,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2758 117),Z7042,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u78 Z686 78),(R Z3995 u76 76),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u84 Z1435 84),Z5225,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2189,Z6202,Z2189,Z2189⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7248 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3355,Z7465,(R u65 Z62 65)⟩,⟨Z897,Z4403,Z897,Z897⟩,⟨(R u1 Z1663 1),(R Z5416 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,Z6741,Z2430,Z2430⟩⟩,⟨⟨(R u71 Z321 71),Z3589,(R Z7768 u28 28),(R u71 Z321 71)⟩,⟨Z1076,(R Z4610 u120 120),Z1076,Z1076⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5750 u120 120),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R Z2611 u118 118),Z6912,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u78 Z473 78),Z3793,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4815 u76 76),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u71 Z2021 71),(R Z5872 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2832,Z7092,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4039 u76 76) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1497 u125 125),Z5266,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 Z2224 108),Z6318,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7291,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3413,(R Z7589 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z942 u20 20) u27 27),Z4443,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1720,Z5572,Z1720,Z1720⟩,⟨Z2453,(R Z6769 u28 28),Z2453,Z2453⟩⟩,⟨⟨(R u7 Z338 7),Z3620,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1125 u118 118),Z4647,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1895 u53 53),Z5790,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2644,(R Z6949 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u91 Z538 91),Z3840,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1328,(R Z4869 u76 76),Z1328,Z1328⟩,⟨Z2071,Z6018,Z2071,Z2071⟩,⟨(R Z2876 u120 120),Z7170,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z749 71),Z4227,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1557,(R Z5289 u120 120),Z1557,Z1557⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z6410 u28 28),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u126 Z3203 126),Z7336,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3260 u125 125),Z7391,(R u1 Z17 1)⟩,⟨(R Z809 u76 76),Z4282,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1606,Z5351,Z1606,Z1606⟩,⟨(R Z2346 u125 125),(R Z6534 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z247,Z3470,(R Z7691 u28 28),Z247⟩,⟨(R u84 Z1008 84),(R Z4544 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1756,Z5632,Z1756,Z1756⟩,⟨Z2500,(R Z6846 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u1 Z392 1),Z3694,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1169 71),Z4688,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1951,Z5821,Z1951,Z1951⟩,⟨(R (R Z2690 u20 20) u36 36),Z7003,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u78 Z631 78),Z3911,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1390 91),(R Z4897 u76 76),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2131,Z6142,Z2131,Z2131⟩,⟨(R u121 Z2952 121),Z7213,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3323,(R Z7434 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),Z4311,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1646,Z5396,Z1646,Z1646⟩,⟨Z2407,Z6650,Z2407,Z2407⟩⟩,⟨⟨(R u7 Z305 7),Z3524,(R Z7747 u28 28),(R u7 Z305 7)⟩,⟨Z1044,Z4582,Z1044,Z1044⟩,⟨(R u100 Z1797 100),Z5723,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2560,Z6893,Z2560,Z2560⟩⟩,⟨⟨Z436,Z3753,Z436,Z436⟩,⟨(R u84 Z1209 84),Z4730,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1992 7),(R Z5850 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7051,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4007 u76 76),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1461,(R Z5232 u120 120),Z1461,Z1461⟩,⟨Z2207,Z6226,Z2207,Z2207⟩,⟨(R u57 Z3021 57),(R Z7254 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,(R Z7491 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z903 84),Z4415,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1675 1),Z5536,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2437,Z6749,Z2437,Z2437⟩⟩,⟨⟨(R u71 Z326 71),Z3596,Z7830,(R u71 Z326 71)⟩,⟨Z1082,Z4619,Z1082,Z1082⟩,⟨(R u100 Z1857 100),(R Z5758 u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2617,Z6920,Z2617,Z2617⟩⟩,⟨⟨(R u78 Z485 78),Z3800,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4832 u76 76),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2030,Z5966,Z2030,Z2030⟩,⟨(R Z2846 u53 53),(R Z7108 u28 28),(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4044 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1533 126),Z5271,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2230,Z6342,Z2230,Z2230⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7301,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3424,(R Z7594 u28 28),(R Z162 u20 20)⟩,⟨(R u91 (R u84 Z948 84) 91),Z4451,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1735 u36 36),(R Z5578 u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6785,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),Z3641,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1129,Z4654,Z1129,Z1129⟩,⟨Z1902,Z5796,Z1902,Z1902⟩,⟨Z2655,Z6965,Z2655,Z2655⟩⟩,⟨⟨Z551,Z3859,Z551,Z551⟩,⟨Z1340,(R Z4874 u76 76),Z1340,Z1340⟩,⟨(R u57 Z2086 57),Z6034,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2884,Z7183,Z2884,Z2884⟩⟩,⟨⟨Z764,(R Z4241 u120 120),Z764,Z764⟩,⟨(R Z1578 u27 27),Z5293,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z6426,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7341,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3293 126),Z7404,(R u65 Z21 65)⟩,⟨(R u1 Z819 1),Z4290,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5367,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6550 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨(R Z271 u14 14),Z3488,(R Z7696 u28 28),(R Z271 u14 14)⟩,⟨(R u84 Z1012 84),Z4551,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1765,Z5641,Z1765,Z1765⟩,⟨(R u57 Z2515 57),Z6868,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u1 Z401 1),Z3710,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u71 Z1175 71),(R Z4699 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1963,Z5827,Z1963,Z1963⟩,⟨(R u84 Z2696 84),Z7016,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z644,Z3947,Z644,Z644⟩,⟨(R u91 Z1421 91),Z5198,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6166,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u121 Z2957 121),Z7219,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3327,(R Z7447 u28 28),(R u1 Z38 1)⟩,⟨Z882,Z4382,Z882,Z882⟩,⟨Z1652,Z5402,Z1652,Z1652⟩,⟨Z2413,Z6702,Z2413,Z2413⟩⟩,⟨⟨(R u7 Z310 7),Z3548,(R Z7753 u28 28),(R u7 Z310 7)⟩,⟨(R u117 Z1053 117),Z4590,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u100 Z1845 100),Z5732,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u54 Z2572 54),Z6898,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z454,Z3759,Z454,Z454⟩,⟨(R u84 Z1220 84),(R Z4776 u76 76),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1997 7),Z5855,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7071,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4019 u76 76),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5241,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2212 u44 44),(R Z6254 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3045 121),Z7271,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3380,(R Z7522 u28 28),(R u65 Z71 65)⟩,⟨Z907,Z4426,Z907,Z907⟩,⟨(R u65 Z1695 65),Z5550,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2441,(R Z6754 u28 28),Z2441,Z2441⟩⟩,⟨⟨(R u71 Z330 71),Z3611,Z7852,(R u71 Z330 71)⟩,⟨(R u54 Z1095 54),Z4628,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5774,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2625,Z6926,Z2625,Z2625⟩⟩,⟨⟨Z500,Z3823,Z500,Z500⟩,⟨(R u121 Z1280 121),(R Z4853 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2053 u36 36),Z5982,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z2851 u53 53),(R Z7132 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z733 71),Z4202,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1541 126),Z5277,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2235,Z6358,Z2235,Z2235⟩,⟨(R u108 Z3107 108),Z7320,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3430,Z7613,(R (R Z166 u20 20) u36 36)⟩,⟨(R u91 Z961 91),Z4466,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u100 Z1740 100),(R Z5585 u120 120),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u108 Z2481 108),Z6791,(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u71 Z362 71),Z3647,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),Z4666,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1909 117),Z5802,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2660,Z6975,Z2660,Z2660⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3863,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u91 Z1372 91),(R Z4878 u76 76),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2097 57),(R Z6062 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u54 Z2891 54),(R Z7192 u28 28),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨Z777,Z4247,Z777,Z777⟩,⟨Z1582,(R Z5300 u120 120),Z1582,Z1582⟩,⟨(R (R Z2318 u46 46) u61 61),Z6450,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7355 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42796 ok42796)
