import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s33836 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 891820483057057830) (lf 90117)) (node (lf 90067113590792198824411146) (lf 125352782102556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129756332376260) (lf 8486511185782886891584) (lf 129756332376260) (lf 129756332376260)) (node (lf 1080995317913796782) (lf 138000118136870) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11610988677) (lf 98965375664180) (lf 11610988677) (lf 11610988677)) (node (lf 3959840803) (lf 8634058105779951190060) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419557713690646) (lf 1035953265466703956) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2105595) (lf 1130534361642156102) (lf 2105595) (lf 2105595))) (node (node (lf 5704425477) (lf 1026943869403299936) (lf 5704425477) (lf 5704425477)) (node (lf 35738356244535) (lf 7379535399074901999670) (lf 35738356244535) (lf 35738356244535)) (node (lf 123159933730974) (lf 16844619784) (lf 123159933730974) (lf 123159933730974)) (node (lf 3277083) (lf 891817184522125320) (lf 3277083) (lf 3277083))) (node (node (lf 2214830093) (lf 900822184887795740) (lf 2214830093) (lf 2214830093)) (node (lf 15369543813) (lf 8486367067296275890234) (lf 15369543813) (lf 15369543813)) (node (lf 15504023753) (lf 134700241043478) (lf 15504023753) (lf 15504023753)) (node (lf 3162443) (lf 1071938082556919828) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597573) (lf 102258473926667) (lf 7305793463174249873470) (lf 1597573)) (node (lf 26941055131661) (lf 8633886968994110799916) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 1053947874377547840) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 138004682096678) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 1026922976333217803) (lf 1433735) (lf 1433735)) (node (lf 12685058227) (lf 1116987274044571692) (lf 12685058227) (lf 12685058227)) (node (lf 66526426882133) (lf 9150593984532266614870) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249018049) (lf 675621309442588680) (lf 17249018049) (lf 17249018049))) (node (node (lf 47832447049751) (lf 128652189614186) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115691405487) (lf 8633941017687197483062) (lf 106115691405487) (lf 106115691405487)) (node (lf 1153045214162190496) (lf 138002668584968) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3195179) (lf 6272559594774731063308) (lf 3195179) (lf 3195179))) (node (node (lf 1302683) (lf 1053947873035026460) (lf 1302683) (lf 1302683)) (node (lf 8486430125394151096454) (lf 1053944574500307002) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 1130534358420930582) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490135) (lf 8781559987581718446100) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483134469) (lf 126452897726492) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 7084387488397454164012) (lf 3288719403) (lf 3288719403)) (node (lf 16174948559) (lf 9150566955237920948296) (lf 16174948559) (lf 16174948559)) (node (lf 2056371) (lf 134703730999344) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 963880280480464968) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220161174) (lf 837768495193604148) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120967257) (lf 1080983765792981082) (lf 8120967257) (lf 8120967257)) (node (lf 3350935) (lf 82465922400264) (lf 3350935) (lf 3350935))) (node (node (lf 5972959253) (lf 1053936877918584860) (lf 5972959253) (lf 5972959253)) (node (lf 106115691421857) (lf 1080963973643927606) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772442819) (lf 1130507969470382092) (lf 15772442819) (lf 15772442819)) (node (lf 3424565) (lf 7969876222341210996748) (lf 3424565) (lf 3424565))) (node (node (lf 123158188531870) (lf 123151745450012) (lf 123158188531870) (lf 123158188531870)) (node (lf 12101460473106039095304) (lf 9150620990736868098106) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1941739) (lf 134700912132128) (lf 1941739) (lf 1941739)) (node (lf 3457383) (lf 972859988790083606) (lf 3457383) (lf 3457383)))) (node (node (node (lf 9740205138888510980100) (lf 1026915279751708683) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446957) (lf 900814489111822380) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134467) (lf 1080981565829988436) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 1103512763341062206) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 126452897726548) (lf 12013707411) (lf 12013707411)) (node (lf 103916399648939) (lf 1035926877187506228) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126020317460381850) (lf 1080990362862747750) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211535) (lf 909815090625380360) (lf 3211535) (lf 3211535))) (node (node (lf 102815008776339) (lf 1116991671687872540) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235326147) (lf 9150611981338590085174) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 137998641709076) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375425) (lf 6272613642368306118676) (lf 3375425) (lf 3375425))) (node (node (lf 55528894341157) (lf 1026940568519524380) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328519691862294538) (lf 1008911876090396736) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 69826438324327) (lf 16441983012) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424627) (lf 972865486348124192) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548871) (lf 9059926027) (lf 1071975465952673830) (lf 548871)) (node (lf 129204361732267) (lf 126452293746716) (lf 129204361732267) (lf 129204361732267)) (node (lf 129756332327052) (lf 1008911878103760960) (lf 129756332327052) (lf 129756332327052)) (node (lf 1076488969238724782) (lf 138001460477990) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 385055) (lf 100061195714571) (lf 385055) (lf 385055)) (node (lf 12550856883) (lf 8634103141776224976940) (lf 12550856883) (lf 12550856883)) (node (lf 16577667287) (lf 125352782102612) (lf 16577667287) (lf 16577667287)) (node (lf 2105581) (lf 1130522267282505802) (lf 2105581) (lf 2105581))) (node (node (lf 83418980840616371454885892) (lf 1080989263955099748) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738356211759) (lf 8412553067204515938358) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288929) (lf 138000118136840) (lf 6510288929) (lf 6510288929)) (node (lf 3277089) (lf 891820483057057800) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 1026922976333217820) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 864793391492759610) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974503) (lf 137998776008726) (lf 1974503) (lf 1974503)) (node (lf 3293515) (lf 972858889278455828) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1204363) (lf 5637373959) (lf 7969885257028256448574) (lf 1204363)) (node (lf 1351106279510458404) (lf 7084369473998944649260) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714439) (lf 963880277192114248) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 1130512369530224682) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 1080966172666970123) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 819754093865517108) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 1035945570495938646) (lf 6510288983) (lf 6510288983)) (node (lf 1157561459784024256) (lf 81366410756104) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 819742003734659206) (lf 136347898544139) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7084410014100092207262) (lf 900819986669961270) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6778806339) (lf 138004682096648) (lf 6778806339) (lf 6778806339)) (node (lf 3391789) (lf 7305577262904345001996) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 109956800512028) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 8265123232001670463546) (lf 1646665) (lf 1646665)) (node (lf 1630363545428901930) (lf 1130496975293464602) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3440993) (lf 720658406167543830) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4630814725) (lf 128649974218763) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 8486340038001930223660) (lf 3154468903) (lf 3154468903)) (node (lf 16175079633) (lf 8634112164368642523208) (lf 16175079633) (lf 16175079633)) (node (lf 9224480056518695862450) (lf 134704670638128) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 114359947894924) (lf 1035937874518523976) (lf 114359947894924) (lf 114359947894924)) (node (lf 1581237) (lf 8043645206227906461748) (lf 1581237) (lf 1581237)) (node (lf 136904298930377) (lf 1117015861346893920) (lf 136904298930377) (lf 136904298930377)) (node (lf 3547567) (lf 882787994900283400) (lf 3547567) (lf 3547567))) (node (node (lf 1261056275651919880) (lf 819754091852234780) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1153027620231151776) (lf 8486466144289054965814) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 55531981545509) (lf 1130512367516958732) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359031) (lf 6272568606372032331796) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 131948912214044) (lf 1335331) (lf 1335331)) (node (lf 119311039013063) (lf 1053944575842664506) (lf 119311039013063) (lf 119311039013063)) (node (lf 16175177901) (lf 137999447097376) (lf 16175177901) (lf 16175177901)) (node (lf 3457387) (lf 7969885235038023893014) (lf 3457387) (lf 3457387)))) (node (node (node (lf 352267) (lf 837768490630152203) (lf 352267) (lf 352267)) (node (lf 11216124835161333678124) (lf 981879282807242796) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 981902380672499858) (lf 1026940568519524436) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 1103496271069052996) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 131948912214027) (lf 14161207443) (lf 14161207443)) (node (lf 9224227824150620029082) (lf 98964502904884) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 794709) (lf 1117021358905032810) (lf 794709) (lf 794709)) (node (lf 3326223) (lf 104457765683208) (lf 3326223) (lf 3326223))) (node (node (lf 837756402512576650) (lf 900819985864507420) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 14161633475) (lf 9150620988537844842550) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 1103486372243030036) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522881) (lf 7674566191972782178324) (lf 3522881) (lf 3522881))) (node (node (lf 10773348927599370608674) (lf 1117012562409111580) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14698504387) (lf 1080969471202066496) (lf 14698504387) (lf 14698504387)) (node (lf 69826438324271) (lf 138001460477988) (lf 69826438324271) (lf 69826438324271)) (node (lf 3408249) (lf 7969876233336327274528) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286739) (lf 94567060045852) (lf 7969903260431649685546) (lf 286739)) (node (lf 129205167022243) (lf 1117024657037197340) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 9150611986836148224064) (lf 7449747535) (lf 7449747535)) (node (lf 202317723713584) (lf 138001997414438) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1187975) (lf 1116992772206690358) (lf 1187975) (lf 1187975)) (node (lf 12550824083) (lf 8855473077860397006892) (lf 12550824083) (lf 12550824083)) (node (lf 14430134471) (lf 126452293746772) (lf 14430134471) (lf 14430134471)) (node (lf 1941693) (lf 1130522267685158992) (lf 1941693) (lf 1941693))) (node (node (lf 98966046916740) (lf 125352782102539) (lf 98966046916740) (lf 98966046916740)) (node (lf 69823350956063) (lf 9150422830154240180278) (lf 69823350956063) (lf 69823350956063)) (node (lf 17248821465) (lf 138001460477960) (lf 17248821465) (lf 17248821465)) (node (lf 3309861) (lf 972886377069330440) (lf 3309861) (lf 3309861))) (node (node (lf 4228112411) (lf 102263037575196) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 8855337977568157040698) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974501) (lf 1103490770423824406) (lf 1974501) (lf 1974501)) (node (lf 3342673) (lf 7305793440084505690132) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1597603) (lf 117656804573212) (lf 7674737355146901635140) (lf 1597603)) (node (lf 103915460059277) (lf 8043600165833586163756) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192777) (lf 1035937872303784008) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007251) (lf 1130522265135022122) (lf 2007251) (lf 2007251))) (node (node (lf 2214731789) (lf 105558753935371) (lf 2214731789) (lf 2214731789)) (node (lf 11437260579116744491030) (lf 819754096684089396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287332425) (lf 1026940570264436826) (lf 53332287332425) (lf 53332287332425)) (node (lf 3219847) (lf 891794094777597960) (lf 3219847) (lf 3219847))) (node (node (lf 7896026205551422750854) (lf 864785690750451740) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 864796144030826654) (lf 8855337975369133785142) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913024035) (lf 1130488178260787212) (lf 6913024035) (lf 6913024035)) (node (lf 3178801) (lf 8781316788803793485836) (lf 3178801) (lf 3178801))) (node (node (lf 4362346525) (lf 1026930672914726940) (lf 4362346525) (lf 4362346525)) (node (lf 48933703852103) (lf 981886981804605498) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411962027) (lf 1130511268944838682) (lf 131407411962027) (lf 131407411962027)) (node (lf 3391845) (lf 7305631311597431685142) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 136348502523932) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 837764097147093036) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609906933904) (lf 1053952272424058952) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8523817079) (lf 1130511271360757822) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570207763) (lf 109959619084295) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 8855301945472603127860) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570696) (lf 1053967665586847844) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3227913) (lf 972859988789870600) (lf 3227913) (lf 3227913))) (node (node (lf 32437673631771) (lf 98961684070428) (lf 32437673631771) (lf 32437673631771)) (node (lf 5570601027) (lf 8634058111277509328950) (lf 5570601027) (lf 5570601027)) (node (lf 1603336999258325028) (lf 1103500665357533196) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359035) (lf 7674521155976508391444) (lf 3359035) (lf 3359035))) (node (node (lf 3422871587) (lf 1008923970718318620) (lf 3422871587) (lf 3422871587)) (node (lf 14564335817) (lf 900825484228100160) (lf 14564335817) (lf 14564335817)) (node (lf 1957999) (lf 1130512368859136032) (lf 1957999) (lf 1957999)) (node (lf 3309935) (lf 720660605325017114) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1400971) (lf 900818890580885556) (lf 1400971) (lf 1400971)) (node (lf 1466419) (lf 1053936877918912556) (lf 1466419) (lf 1466419)) (node (lf 5973385237) (lf 1117012562409111636) (lf 5973385237) (lf 5973385237)) (node (lf 25233924214) (lf 1103512763743715396) (lf 25233924214) (lf 25233924214))) (node (node (lf 1220629) (lf 8456404999) (lf 1220629) (lf 1220629)) (node (lf 12953559227) (lf 9150566944242804670516) (lf 12953559227) (lf 12953559227)) (node (lf 15101288663) (lf 134700106678280) (lf 15101288663) (lf 15101288663)) (node (lf 3277079) (lf 108856349081608) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 1008906378532012060) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530236715075) (lf 9150666024534118629430) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504007367) (lf 1103492969312894996) (lf 15504007367) (lf 15504007367)) (node (lf 3227973) (lf 882786895388770324) (lf 3227973) (lf 3227973))) (node (node (lf 56628540203047) (lf 1053965465221333020) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 8486466149786613104704) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361578709332567638062) (lf 138001997414436) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3506553) (lf 8781623044573571514400) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1106053) (lf 98965375057948) (lf 891820483057057840) (lf 1106053)) (node (lf 8633913990596238000266) (lf 6862999537914772619308) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448523) (lf 9150620994035402981440) (lf 14027448523) (lf 14027448523)) (node (lf 16175194321) (lf 138002668584998) (lf 16175194321) (lf 16175194321))) (node (node (lf 1302667) (lf 102260219002891) (lf 1302667) (lf 1302667)) (node (lf 169328347856932) (lf 9150638997438796218412) (lf 169328347856932) (lf 169328347856932)) (node (lf 9076770979996205891734) (lf 1117024657037197396) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210015244697662) (lf 666609712007053320) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 5838659603) (lf 1117019160485757030) (lf 5838659603) (lf 5838659603)) (node (lf 69823216705567) (lf 8043645207327418089526) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345441489) (lf 138001997414408) (lf 141302345441489) (lf 141302345441489)) (node (lf 3260711) (lf 5682263784414951669772) (lf 3260711) (lf 3260711))) (node (node (lf 12819112095) (lf 981890277923356700) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768159698950) (lf 981886979388637242) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974473) (lf 1130517865746268182) (lf 1974473) (lf 1974473)) (node (lf 3490133) (lf 7674737328758622568468) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409359877) (lf 123154631229468) (lf 7969930297422576746566) (lf 1409359877)) (node (lf 1062952877763674252) (lf 8633895976193365557292) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 101553901350691461298454544) (lf 109959619182664) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023635) (lf 134703328297008) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 1053947873035026443) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503480342) (lf 7896044232040197341236) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973385289) (lf 8855491117547673960538) (lf 5973385289) (lf 5973385289)) (node (lf 3285391) (lf 1071938082556772360) (lf 3285391) (lf 3285391))) (node (node (lf 2214780937) (lf 981879282806915100) (lf 2214780937) (lf 2214780937)) (node (lf 175926223028272) (lf 1008906378532257846) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 137998104838156) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 7969687071156861091852) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972919820304) (lf 1117002666804314140) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120437257) (lf 8634103149472806371386) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 1130522264061280282) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539301) (lf 972859988789985302) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 9060728860) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 8633941012189639344172) (lf 16040583343) (lf 16040583343)) (node (lf 5839151171) (lf 1008923970718318676) (lf 5839151171) (lf 5839151171)) (node (lf 8523800679) (lf 1103496270666399806) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422773267) (lf 119852807913483) (lf 3422773267) (lf 3422773267)) (node (lf 1414164371814563866) (lf 963869282075836468) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6107586587) (lf 8855491124144743727206) (lf 6107586587) (lf 6107586587)) (node (lf 3195149) (lf 87963480621064) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 1026919677798285340) (lf 50031738740763) (lf 50031738740763)) (node (lf 5570650179) (lf 1008906380545622070) (lf 5570650179) (lf 5570650179)) (node (lf 1099008066820260036) (lf 1130488178797658132) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3522875) (lf 693635709696950292) (lf 3522875) (lf 3522875))) (node (node (lf 15235113123) (lf 1080981565829988380) (lf 15235113123) (lf 15235113123)) (node (lf 58829979607107) (lf 8855337980866691924032) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929839) (lf 1130517866417356832) (lf 62129856929839) (lf 62129856929839)) (node (lf 3457393) (lf 972862187813339162) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9887580933094851559428) (lf 98965375320116) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3557187603) (lf 8486466138791496826924) (lf 3557187603) (lf 3557187603)) (node (lf 48934106488855) (lf 1053965465221333076) (lf 48934106488855) (lf 48934106488855)) (node (lf 2040025) (lf 1103496271203270726) (lf 2040025) (lf 2040025))) (node (node (lf 29139004465171) (lf 1035945571099918422) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953559213) (lf 1053941277307781172) (lf 12953559213) (lf 12953559213)) (node (lf 15101255839) (lf 137999044263944) (lf 15101255839) (lf 15101255839)) (node (lf 3490073) (lf 107756703318024) (lf 3490073) (lf 3490073))) (node (node (lf 1946378261) (lf 1080963973643681820) (lf 1946378261) (lf 1946378261)) (node (lf 13490495683) (lf 864793388674187322) (lf 13490495683) (lf 13490495683)) (node (lf 131407143526599) (lf 1130534358286712852) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293511) (lf 882786895388786708) (lf 3293511) (lf 3293511))) (node (node (lf 88859811120685952352403462) (lf 1035953265466703900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906463941) (lf 8634058116775067467840) (lf 15906463941) (lf 15906463941)) (node (lf 132507192090799) (lf 138002668584996) (lf 132507192090799) (lf 132507192090799)) (node (lf 3416479) (lf 1071975465952673828) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 972885277557686310) (lf 155653)) (node (lf 90068884478223274941366282) (lf 1053968763756265500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362766885004) (lf 8634085138372831739968) (lf 114362766885004) (lf 114362766885004)) (node (lf 8855513644349823500462) (lf 16442064934) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 774698310208405636) (lf 900819990092513334) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550840499) (lf 981879285223211052) (lf 12550840499) (lf 12550840499)) (node (lf 14564384979) (lf 1053967664244621396) (lf 14564384979) (lf 14564384979)) (node (lf 2056429) (lf 1103496271471706186) (lf 2056429) (lf 2056429))) (node (node (lf 5704687637) (lf 1035951068658057312) (lf 5704687637) (lf 5704687637)) (node (lf 35738356244527) (lf 837769591886659638) (lf 35738356244527) (lf 35738356244527)) (node (lf 123159665295518) (lf 16441982984) (lf 123159665295518) (lf 123159665295518)) (node (lf 3293467) (lf 936853181466918920) (lf 3293467) (lf 3293467))) (node (node (lf 1946329101) (lf 102260219002908) (lf 1946329101) (lf 1946329101)) (node (lf 1026930679425286276) (lf 8633941019886220738618) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 137998775926806) (lf 1892581) (lf 1892581)) (node (lf 3195211) (lf 7231889370199221420052) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204359) (lf 105562176487452) (lf 7674728344649111994430) (lf 1204359)) (node (lf 24741897609229) (lf 8855247897879028072492) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695947) (lf 9150666030031676768320) (lf 1695947) (lf 1695947)) (node (lf 974899) (lf 138000118186026) (lf 974899) (lf 974899))) (node (node (lf 1695879) (lf 1035930177937129530) (lf 1695879) (lf 1695879)) (node (lf 12148170901) (lf 6863008549512073887796) (lf 12148170901) (lf 12148170901)) (node (lf 5973401685) (lf 8486529212276024311894) (lf 5973401685) (lf 5973401685)) (node (lf 17248952545) (lf 693635708220506120) (lf 17248952545) (lf 17248952545))) (node (node (lf 84023517546408279781031942) (lf 1117024658043895920) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405471) (lf 8855301946572114755638) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 134704670638088) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 666609713886167052) (lf 3244331) (lf 3244331))) (node (node (lf 12819095703) (lf 1080969471201902620) (lf 12819095703) (lf 12819095703)) (node (lf 8486466154191170060422) (lf 1080966172667183162) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 58830516477995) (lf 1130491477735243802) (lf 58830516477995) (lf 58830516477995)) (node (lf 3277149) (lf 7969930269934786052116) (lf 3277149) (lf 3277149)))) (node (node (node (lf 4630618117) (lf 126450682527755) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 7379535393577343860780) (lf 3288719399) (lf 3288719399)) (node (lf 15101206729) (lf 981894678385999944) (lf 15101206729) (lf 15101206729)) (node (lf 1859795) (lf 138002265882672) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 981894678989979720) (lf 10805715085) (lf 10805715085)) (node (lf 1499317) (lf 7379562419573154644020) (lf 1499317) (lf 1499317)) (node (lf 8120901705) (lf 1117012562812010586) (lf 8120901705) (lf 8120901705)) (node (lf 3449251) (lf 765694402843820040) (lf 3449251) (lf 3449251))) (node (node (lf 5972860937) (lf 1080958476085461020) (lf 5972860937) (lf 5972860937)) (node (lf 12953575585) (lf 1116992771199762486) (lf 12953575585) (lf 12953575585)) (node (lf 15772442787) (lf 1103489670241091596) (lf 15772442787) (lf 15772442787)) (node (lf 3473717) (lf 5903633724897170210836) (lf 3473717) (lf 3473717))) (node (node (lf 1008911880453079184) (lf 125351037141020) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 114912455614661) (lf 1035930177333149754) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726061) (lf 137999447015456) (lf 15906726061) (lf 15906726061)) (node (lf 3359083) (lf 7969849206241004863510) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1138699) (lf 1035922481355735084) (lf 1138699) (lf 1138699)) (node (lf 62125695672337) (lf 8043681230626878980140) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 1117010363385823316) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1130534361105285182) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 126450682986507) (lf 14161191059) (lf 14161191059)) (node (lf 103916399583387) (lf 1053941275965423668) (lf 103916399583387) (lf 103916399583387)) (node (lf 794715) (lf 1117019159881777254) (lf 794715) (lf 794715)) (node (lf 3244303) (lf 936836688792256520) (lf 3244303) (lf 3244303))) (node (node (lf 120407194820755) (lf 98964502642716) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624729795) (lf 1026920779055136822) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780391) (lf 1103475377126588436) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408193) (lf 720657307461222420) (lf 3408193) (lf 3408193))) (node (node (lf 55528357404677) (lf 1035947767908483100) (lf 55528357404677) (lf 55528357404677)) (node (lf 99740291233317385788735498) (lf 1026926274868314176) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833871) (lf 16844636196) (lf 61030076833871) (lf 61030076833871)) (node (lf 3473779) (lf 972865486348140576) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 155659) (lf 109960223064075) (lf 7969849217236121141290) (lf 155659)) (node (lf 102815948431523) (lf 1080992560946429980) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 8486529200181396406336) (lf 1695823) (lf 1695823)) (node (lf 1974385) (lf 134703328296998) (lf 1974385) (lf 1974385))) (node (node (lf 647199) (lf 1008906381149601846) (lf 647199) (lf 647199)) (node (lf 12282388643) (lf 9150611975841031946284) (lf 12282388643) (lf 12282388643)) (node (lf 14564384919) (lf 1053968763756265556) (lf 14564384919) (lf 14564384919)) (node (lf 2105533) (lf 1103512764146368586) (lf 2105533) (lf 2105533))) (node (node (lf 98966046916740) (lf 1080989262411497483) (lf 98966046916740) (lf 98966046916740)) (node (lf 35738356211743) (lf 8486340043499488362550) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510223393) (lf 16442064904) (lf 6510223393) (lf 6510223393)) (node (lf 3178789) (lf 936856480001851400) (lf 3178789) (lf 3178789))) (node (node (lf 2214846487) (lf 1053944574500093980) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 900822185693216826) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040039) (lf 1130507970141470742) (lf 2040039) (lf 2040039)) (node (lf 3342667) (lf 1071938082557001748) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 9060384796) (lf 7969903271426765963326) (lf 1597579)) (node (lf 1351106279510458380) (lf 7379517379178834346028) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1958095) (lf 981894675970031688) (lf 1958095) (lf 1958095)) (node (lf 1666396739890462770) (lf 1130514568553513002) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7600842271574581133446) (lf 102263037575175) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 30239992635415) (lf 8043600170231632674868) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882121) (lf 9150666042126304673878) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162371) (lf 81367081844744) (lf 3162371) (lf 3162371))) (node (node (lf 963857191810515078) (lf 810742494416699420) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 864796144299327662) (lf 8043681236124437119030) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6778806307) (lf 1103463281961631756) (lf 6778806307) (lf 6778806307)) (node (lf 3440941) (lf 7453151215494289850380) (lf 3440941) (lf 3440941))) (node (node (lf 2214846493) (lf 963880277192015900) (lf 2214846493) (lf 2214846493)) (node (lf 44535120453701) (lf 8486484160886587736122) (lf 44535120453701) (lf 44535120453701)) (node (lf 1630361895557480490) (lf 134700509560858) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3490145) (lf 720658406301761558) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 131950455947292) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 8633913990591875072044) (lf 4228243499) (lf 4228243499)) (node (lf 15101206673) (lf 8855473093253559795784) (lf 15101206673) (lf 15101206673)) (node (lf 2040053) (lf 138003205521456) (lf 2040053) (lf 2040053))) (node (node (lf 1204243) (lf 1053952273028038728) (lf 1204243) (lf 1204243)) (node (lf 2039989) (lf 8412580087702768582708) (lf 2039989) (lf 2039989)) (node (lf 1117015867454570696) (lf 8855473108646722584676) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3383707) (lf 891795194289242120) (lf 3383707) (lf 3383707))) (node (node (lf 1261056276323024904) (lf 837768490630152220) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1597507) (lf 8855401025763917086774) (lf 1597507) (lf 1597507)) (node (lf 195719848542276) (lf 1103492968776024076) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408183) (lf 7010438369321756573716) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 136347495596060) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 9150666026733141884986) (lf 14027399367) (lf 14027399367)) (node (lf 1941733) (lf 1130507970812559392) (lf 1941733) (lf 1941733)) (node (lf 3539307) (lf 7969903249436533407766) (lf 3539307) (lf 3539307)))) (node (node (node (lf 614411) (lf 837768496066019380) (lf 614411) (lf 614411)) (node (lf 11216124826914795126800) (lf 1008900880974118956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704933445) (lf 1035947767908483156) (lf 5704933445) (lf 5704933445)) (node (lf 16577650871) (lf 1130517868833275972) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 136347495596039) (lf 12013756563) (lf 12013756563)) (node (lf 9224227824150619963546) (lf 8855401024664405458996) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794653) (lf 1117024657439916144) (lf 794653) (lf 794653)) (node (lf 3277077) (lf 107756703219720) (lf 3277077) (lf 3277077))) (node (node (lf 981871590588432522) (lf 100061195714588) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235375299) (lf 1035927978309894198) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 1103489670777962516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3547567) (lf 7969714097152671875092) (lf 3547567) (lf 3547567))) (node (node (lf 10773348923200854310916) (lf 119855223881756) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15772246211) (lf 1116998268757901376) (lf 15772246211) (lf 15772246211)) (node (lf 69826438291535) (lf 134703328296996) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424633) (lf 7969885240535582031904) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548883) (lf 94560953008139) (lf 891817184522125360) (lf 548883)) (node (lf 6862972516324592599178) (lf 131949851967516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 1026926276613275712) (lf 5302214727) (lf 5302214727)) (node (lf 202317723467824) (lf 134703730999334) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1302673) (lf 864793387331960843) (lf 1302673) (lf 1302673)) (node (lf 6863008549520194945170) (lf 9150620983040286703660) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 118211661586583) (lf 1080992560946430036) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058959936815292) (lf 1130534362313244752) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 98966046916740) (lf 1053968765702455398) (lf 98966046916740) (lf 98966046916740)) (node (lf 34638576148511) (lf 7379562420672666271798) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101272225) (lf 134703328296968) (lf 15101272225) (lf 15101272225)) (node (lf 3162407) (lf 972891874627551240) (lf 3162407) (lf 3162407))) (node (node (lf 4228112407) (lf 900825483422728220) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 9150485882748046737466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040037) (lf 1130512368188047382) (lf 2040037) (lf 2040037)) (node (lf 3277139) (lf 7453367392674450538516) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7158066364012550996100) (lf 119855827861532) (lf 7969885260326791331908) (lf 7158066364012550996100)) (node (lf 103365704237196) (lf 8264961094718503436332) (lf 103365704237196) (lf 103365704237196)) (node (lf 12396644407632502259728) (lf 1053952271081701448) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007219) (lf 1130534359763107882) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 105562445086784) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 7084387492795500675124) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 8634112174264247173210) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227907) (lf 909808493555515400) (lf 3227907) (lf 3227907))) (node (node (lf 2214780949) (lf 900814488306286620) (lf 2214780949) (lf 2214780949)) (node (lf 860289795624386718) (lf 900819989488533558) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181459523) (lf 1130491476795719692) (lf 7181459523) (lf 7181459523)) (node (lf 3211569) (lf 5903633720499123699724) (lf 3211569) (lf 3211569))) (node (node (lf 6509830173) (lf 1035937872303685660) (lf 6509830173) (lf 6509830173)) (node (lf 44535120453641) (lf 8634085135074296856634) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407411765419) (lf 1130512368456482842) (lf 131407411765419) (lf 131407411765419)) (node (lf 3424613) (lf 7674566193072293806102) (lf 3424613) (lf 3424613)))) (node (node (node (lf 73735) (lf 136347495137291) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 7379562415175108132908) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1080973870188331080) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 1103490773108179006) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 109960223506504) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 864790092957876276) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354476007624) (lf 9150666049822886068324) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293449) (lf 1071939182068416520) (lf 3293449) (lf 3293449))) (node (node (lf 32437539397651) (lf 963869282075574300) (lf 32437539397651) (lf 32437539397651)) (node (lf 5033746499) (lf 9150566945342316298294) (lf 5033746499) (lf 5033746499)) (node (lf 195719848296484) (lf 1103512759985618956) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391803) (lf 7969669061156398088212) (lf 3391803) (lf 3391803))) (node (node (lf 6644097059) (lf 1026938369496236060) (lf 6644097059) (lf 6644097059)) (node (lf 972891882211819716) (lf 7896107289032050409536) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129856929895) (lf 1103492970118201376) (lf 62129856929895) (lf 62129856929895)) (node (lf 3375473) (lf 7969714100451206758426) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1663115) (lf 98961684070407) (lf 1663115) (lf 1663115)) (node (lf 3691421747) (lf 1080958476085788716) (lf 3691421747) (lf 3691421747)) (node (lf 5704818709) (lf 119855223881812) (lf 5704818709) (lf 5704818709)) (node (lf 206716307161176) (lf 1130534361507938372) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1946329107) (lf 8456405003) (lf 1946329107) (lf 1946329107)) (node (lf 12685107381) (lf 981883683269722164) (lf 12685107381) (lf 12685107381)) (node (lf 15101288655) (lf 137998641561608) (lf 15101288655) (lf 15101288655)) (node (lf 3293463) (lf 118753161691144) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 1026920777309929500) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 1080963974583681078) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577847527) (lf 1103496267847827476) (lf 16577847527) (lf 16577847527)) (node (lf 3162439) (lf 972858889278357524) (lf 3162439) (lf 3162439))) (node (node (lf 10846928735012479320070) (lf 1080987063388209180) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14027415749) (lf 8855401031261475225664) (lf 14027415749) (lf 14027415749)) (node (lf 110621361578709332299202606) (lf 134703730999332) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3539321) (lf 972881979022753828) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 100064618266652) (lf 972885277557686320) (lf 1138821)) (node (lf 8633913991695749628042) (lf 7379508371979579588652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027448519) (lf 1035933475868033088) (lf 14027448519) (lf 14027448519)) (node (lf 16175177937) (lf 134704670638118) (lf 16175177937) (lf 16175177937))) (node (node (lf 1433739) (lf 981886982408585274) (lf 1433739) (lf 1433739)) (node (lf 169328347856916) (lf 1053936879261270060) (lf 169328347856916) (lf 169328347856916)) (node (lf 1777753) (lf 131949851967572) (lf 1777753) (lf 1777753)) (node (lf 210015244632126) (lf 675616911396012040) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 3691241495) (lf 126452897923174) (lf 3691241495) (lf 3691241495)) (node (lf 96111964126363120197550110) (lf 8265006136212335362102) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709622460577) (lf 134703730999304) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309863) (lf 5903624713299868942348) (lf 3309863) (lf 3309863))) (node (node (lf 1319071) (lf 1008911876090232860) (lf 1319071) (lf 1319071)) (node (lf 127008023060679) (lf 1008908577555513402) (lf 127008023060679) (lf 127008023060679)) (node (lf 2040009) (lf 1103500666028621846) (lf 2040009) (lf 2040009)) (node (lf 3539285) (lf 7969885233938512265236) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 125353386082332) (lf 8781623065464292442182) (lf 2483101701)) (node (lf 1062952877763674252) (lf 8855256905078282829868) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396716473473078722576) (lf 8265105225299742343240) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023603) (lf 138001863180336) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 1053947875249963072) (lf 5435957257) (lf 5435957257)) (node (lf 12819292311) (lf 8043618184630142189620) (lf 12819292311) (lf 12819292311)) (node (lf 8120901717) (lf 9150639022727563657306) (lf 8120901717) (lf 8120901717)) (node (lf 3293443) (lf 693636807732150280) (lf 3293443) (lf 3293443))) (node (node (lf 5972959255) (lf 1008900880973791260) (lf 5972959255) (lf 5972959255)) (node (lf 175926223028256) (lf 1026920777310175286) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772475619) (lf 1130496974353940492) (lf 15772475619) (lf 15772475619)) (node (lf 3326257) (lf 7969714092754625363980) (lf 3326257) (lf 3326257))) (node (node (lf 123708011454609) (lf 109959619084316) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933166948361) (lf 1026922978078392378) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224435015574619766954) (lf 1130534358689366042) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3359079) (lf 936831191234166806) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1237127) (lf 8455946251) (lf 1237127) (lf 1237127)) (node (lf 130854635823274) (lf 8855301941074556616748) (lf 130854635823274) (lf 130854635823274)) (node (lf 5839151123) (lf 1026938369496236116) (lf 5839151123) (lf 5839151123)) (node (lf 8523800663) (lf 1130517868430622782) (lf 8523800663) (lf 8523800663))) (node (node (lf 5570256915) (lf 123154362794068) (lf 5570256915) (lf 5570256915)) (node (lf 1414162721943142426) (lf 981883680853753908) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6107521051) (lf 9150639029324633423974) (lf 6107521051) (lf 6107521051)) (node (lf 3244301) (lf 87964151709704) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 1035926877187244060) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 8486529194683838267446) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1103469879568367636) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 7010456383720266088468) (lf 3244351) (lf 3244351))) (node (node (lf 124256760709283) (lf 1117010363385823260) (lf 124256760709283) (lf 124256760709283)) (node (lf 12175256455500754599946) (lf 900825487046672448) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 69826572574823) (lf 1130522264463933472) (lf 69826572574823) (lf 69826572574823)) (node (lf 3482023) (lf 7969849208440028119066) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9887652990688889487364) (lf 981883680853491723) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 963864886713696300) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419557713788998) (lf 1080987063388209236) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056427) (lf 1130517868967493702) (lf 2056427) (lf 2056427))) (node (node (lf 1946329093) (lf 1117010364392734806) (lf 1946329093) (lf 1946329093)) (node (lf 12685058221) (lf 9150666023434607001652) (lf 12685058221) (lf 12685058221)) (node (lf 14698602703) (lf 134700912082952) (lf 14698602703) (lf 14698602703)) (node (lf 3162395) (lf 108856349163528) (lf 3162395) (lf 3162395))) (node (node (lf 1946378253) (lf 1116992771199516700) (lf 1946378253) (lf 1946378253)) (node (lf 15369543875) (lf 8043645209526441345082) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941383) (lf 1130488178931875862) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342663) (lf 909808493555662868) (lf 3342663) (lf 3342663))) (node (node (lf 1400875) (lf 1053967664244621340) (lf 1400875) (lf 1400875)) (node (lf 13624713357) (lf 9150566950839874437184) (lf 13624713357) (lf 13624713357)) (node (lf 131407411994831) (lf 134704670638116) (lf 131407411994831) (lf 131407411994831)) (node (lf 3359103) (lf 104457765781542) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 972886377069330470) (lf 286725)) (node (lf 90068884532267569981440010) (lf 1080990361923141660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129756332376204) (lf 8855446067257749012544) (lf 129756332376204) (lf 129756332376204)) (node (lf 1080995317913600174) (lf 16844718118) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 253969) (lf 100061195714567) (lf 253969) (lf 253969)) (node (lf 12148170915) (lf 8486511174787770613804) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 1080989262411497556) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056381) (lf 1130517869235929162) (lf 2056381) (lf 2056381))) (node (node (lf 29139004465157) (lf 1117015861950873696) (lf 29139004465157) (lf 29139004465157)) (node (lf 35738356244511) (lf 8043618185729653817398) (lf 35738356244511) (lf 35738356244511)) (node (lf 119861130412190) (lf 16844636168) (lf 119861130412190) (lf 119861130412190)) (node (lf 3391773) (lf 972881979022753800) (lf 3391773) (lf 3391773))) (node (node (lf 10477894764999764770828) (lf 981886979388424220) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630279) (lf 8855301948771138011194) (lf 1630279) (lf 1630279)) (node (lf 16712081639) (lf 1130496975025029142) (lf 16712081639) (lf 16712081639)) (node (lf 3244363) (lf 7969759133148945661972) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1335431) (lf 105557411463179) (lf 7969876249829001691198) (lf 1335431)) (node (lf 26941055082509) (lf 810742499382820908) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 1080969472141819968) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 1130507971483648042) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 1053944576446644282) (lf 1433759) (lf 1433759)) (node (lf 12685058197) (lf 7084369478396991160372) (lf 12685058197) (lf 12685058197)) (node (lf 53332287348809) (lf 8855464093750886432854) (lf 53332287348809) (lf 53332287348809)) (node (lf 17248952513) (lf 720657306387382280) (lf 17248952513) (lf 17248952513))) (node (node (lf 100615985488019) (lf 131949851967499) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911309487) (lf 9150449851752004452406) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 138003205521416) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 7010429357724455305228) (lf 3260715) (lf 3260715))) (node (node (lf 1302679) (lf 1116998268757737500) (lf 1302679) (lf 1302679)) (node (lf 8486466157489772093574) (lf 1116994970223018042) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1630363545429098570) (lf 137999044345882) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342685) (lf 8781623037976501747732) (lf 3342685) (lf 3342685)))) (node (node (node (lf 2483200005) (lf 128649974218759) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 837764094328520748) (lf 4228259887) (lf 4228259887)) (node (lf 16174948553) (lf 9150593976835685220424) (lf 16174948553) (lf 16174948553)) (node (lf 1859763) (lf 134704133701680) (lf 1859763) (lf 1859763))) (node (node (lf 14026940557) (lf 1008916276754251848) (lf 14026940557) (lf 14026940557)) (node (lf 1581239) (lf 864790090139303988) (lf 1581239) (lf 1581239)) (node (lf 123709622509769) (lf 9150639026026098540640) (lf 123709622509769) (lf 123709622509769)) (node (lf 3482023) (lf 82466593488904) (lf 3482023) (lf 3482023))) (node (node (lf 5972959241) (lf 1116987273641295900) (lf 5972959241) (lf 5972959241)) (node (lf 141300197744801) (lf 100064014532662) (lf 141300197744801) (lf 141300197744801)) (node (lf 8634112179769926238370) (lf 1130511268005314572) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506485) (lf 675621310382129172) (lf 3506485) (lf 3506485))) (node (node (lf 1008911880453079184) (lf 126450682986524) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 119310502125765) (lf 8855491099955487916090) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175177957) (lf 1130496975696117792) (lf 16175177957) (lf 16175177957)) (node (lf 3391851) (lf 7674728322658879438870) (lf 3391851) (lf 3391851)))) (node (node (node (lf 106507) (lf 1053936879865249836) (lf 106507) (lf 106507)) (node (lf 62126769446929) (lf 900814491930394668) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569923) (lf 117656200593492) (lf 14698569923) (lf 14698569923)) (node (lf 16712130775) (lf 1103490773510832196) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403111059) (lf 128649974677515) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 1080962874132299828) (lf 105015911211163) (lf 105015911211163)) (node (lf 745557) (lf 9150666053121420951658) (lf 745557) (lf 745557)) (node (lf 3260687) (lf 972865486348091400) (lf 3260687) (lf 3260687))) (node (node (lf 120409073901723) (lf 837769590141796380) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161600707) (lf 8634112154473037873206) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 134700106907668) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 7305631310497920057364) (lf 3440961) (lf 3440961))) (node (node (lf 55528894275589) (lf 1053962166686400540) (lf 55528894275589) (lf 55528894275589)) (node (lf 14698537163) (lf 1035933474257272896) (lf 14698537163) (lf 14698537163)) (node (lf 61030076833839) (lf 16442064932) (lf 61030076833839) (lf 61030076833839)) (node (lf 3252619) (lf 972865486348222496) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286731) (lf 9060384779) (lf 7969876238833885413418) (lf 286731)) (node (lf 129204227498147) (lf 1117021358502264860) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 8634103152771341254720) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 138001863180326) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647215) (lf 1035927978913873974) (lf 647215) (lf 647215)) (node (lf 12282388627) (lf 1026915281496997932) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 1080990361923141716) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007277) (lf 1130534361910591562) (lf 2007277) (lf 2007277))) (node (node (lf 10000416900) (lf 1117018060974129252) (lf 10000416900) (lf 10000416900)) (node (lf 69823350956087) (lf 8633913996089433210934) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401054597152) (lf 16844718088) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195173) (lf 972885277557686280) (lf 3195173) (lf 3195173))) (node (node (lf 4228128799) (lf 1080966172666970140) (lf 4228128799) (lf 4228128799)) (node (lf 56630687883331) (lf 7896107285733515526202) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892553) (lf 1103489670912180246) (lf 1892553) (lf 1892553)) (node (lf 3178833) (lf 7674701299961603538964) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335443) (lf 5637373963) (lf 7969930293024530235454) (lf 1335443)) (node (lf 1351104630041640972) (lf 819749695819005996) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1712209) (lf 1008916274136907848) (lf 1712209) (lf 1712209)) (node (lf 2023669) (lf 1130517867088445482) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 105558753935367) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 8633895980591412068404) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973401673) (lf 1117010363788755030) (lf 5973401673) (lf 5973401673)) (node (lf 3187075) (lf 855765297221763080) (lf 3187075) (lf 3187075))) (node (node (lf 963870385950048390) (lf 819749693805658140) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 864796144299327646) (lf 8412616117599299239990) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7181492323) (lf 1130484879725854732) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 7674512144379207122956) (lf 3457325) (lf 3457325))) (node (node (lf 53328528793629) (lf 981894675969933340) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933166964805) (lf 8634058113476532584506) (lf 48933166964805) (lf 48933166964805)) (node (lf 13355938164155175485482) (lf 137999044444186) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3514795) (lf 720658406972850198) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 131948911755275) (lf 13221601413) (lf 13221601413)) (node (lf 7449468971) (lf 8855274919476792344620) (lf 7449468971) (lf 7449468971)) (node (lf 16174948497) (lf 1035937873914544200) (lf 16174948497) (lf 16174948497)) (node (lf 2007269) (lf 134706147213360) (lf 2007269) (lf 2007269))) (node (node (lf 1543675923) (lf 1080973870792310856) (lf 1543675923) (lf 1543675923)) (node (lf 2040001) (lf 8486367063997741006900) (lf 2040001) (lf 2040001)) (node (lf 136354476007638) (lf 9150621013826612281444) (lf 136354476007638) (lf 136354476007638)) (node (lf 3178761) (lf 909809593067159560) (lf 3178761) (lf 3178761))) (node (node (lf 1261056276323008520) (lf 864790088797028380) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 4765294659) (lf 9150548930943806783542) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542244) (lf 1103496267310956556) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424567) (lf 7305586274501646270484) (lf 3424567) (lf 3424567))) (node (node (lf 2885984291) (lf 8456405020) (lf 2885984291) (lf 2885984291)) (node (lf 14564270279) (lf 1080966173606936634) (lf 14564270279) (lf 14564270279)) (node (lf 15906676909) (lf 1103489671583268896) (lf 15906676909) (lf 15906676909)) (node (lf 3244399) (lf 7969930271034297679894) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1155211) (lf 864790088797028363) (lf 1155211) (lf 1155211)) (node (lf 91882494649641645491191824) (lf 1026915279752036396) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5704933397) (lf 1053962166686400596) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 1103500669115629636) (lf 2039929) (lf 2039929))) (node (node (lf 14161240211) (lf 136348502523988) (lf 14161240211) (lf 14161240211)) (node (lf 9224218816401005428890) (lf 963869284760207412) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 696349) (lf 134699569741832) (lf 696349) (lf 696349)) (node (lf 3162391) (lf 118753161674760) (lf 3162391) (lf 3162391))) (node (node (lf 981886983952621706) (lf 963870381587218460) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1613893) (lf 9150639002936354357302) (lf 1613893) (lf 1613893)) (node (lf 13208400238163494748198) (lf 1103490770289606676) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178821) (lf 8781370836397368541204) (lf 3178821) (lf 3178821))) (node (node (lf 10773348927599370608644) (lf 1026943867054456860) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 15772377291) (lf 105561572671552) (lf 15772377291) (lf 15772377291)) (node (lf 69826438291503) (lf 138001863180324) (lf 69826438291503) (lf 69826438291503)) (node (lf 3449251) (lf 7969903254934091546656) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548899) (lf 98965106622492) (lf 972881979022753840) (lf 548899)) (node (lf 8633859947400709554314) (lf 136347898544156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 8634112159970596012096) (lf 7449731147) (lf 7449731147)) (node (lf 16175194349) (lf 138002265882662) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433745) (lf 900822189115768890) (lf 1433745) (lf 1433745)) (node (lf 1482805) (lf 1035922480751755308) (lf 1482805) (lf 1482805)) (node (lf 14430036119) (lf 1117021358502264916) (lf 14430036119) (lf 14430036119)) (node (lf 210015244697710) (lf 1103512765085892696) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12080816260) (lf 1053968763756265483) (lf 12080816260) (lf 12080816260)) (node (lf 69823216705591) (lf 864791189650931766) (lf 69823216705591) (lf 69823216705591)) (node (lf 17248821457) (lf 138001863180296) (lf 17248821457) (lf 17248821457)) (node (lf 3211559) (lf 1071975465952673800) (lf 3211559) (lf 3211559))) (node (node (lf 10805829787) (lf 105558753935388) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821732469624815622) (lf 900822188511789114) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876169) (lf 1130514567211335702) (lf 1876169) (lf 1876169)) (node (lf 3342675) (lf 7969876226739257507860) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1089541) (lf 119852807454731) (lf 7969930296323065118788) (lf 1089541)) (node (lf 129754989961386) (lf 8412535047308448284716) (lf 129754989961386) (lf 129754989961386)) (node (lf 12396716465226540187664) (lf 1080973869248577608) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056439) (lf 134702925594672) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 1008911876090232843) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 7379535397975390371892) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288981) (lf 8855473103149164445786) (lf 6510288981) (lf 6510288981)) (node (lf 3252619) (lf 936830091722391560) (lf 3252619) (lf 3252619))) (node (node (lf 1543675913) (lf 94563637493788) (lf 1543675913) (lf 1543675913)) (node (lf 1581121) (lf 963870381587464246) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 137998104821772) (lf 15772459235) (lf 15772459235)) (node (lf 3244337) (lf 7674521151578461880332) (lf 3244337) (lf 3244337))) (node (node (lf 4362346513) (lf 1053952271081603100) (lf 4362346513) (lf 4362346513)) (node (lf 48933166964745) (lf 9150593969139103825978) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234498250) (lf 1130514567479771162) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3457381) (lf 7969714098252183502870) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 136348770959388) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 864785692092792876) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 1117002667207360584) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 1130512370872401982) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422740499) (lf 109959619084299) (lf 3422740499) (lf 3422740499)) (node (lf 1414164371814629418) (lf 900818887158333492) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1794139) (lf 1080989263351119972) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 720660604922314760) (lf 3326217) (lf 3326217))) (node (node (lf 50029725442067) (lf 981883680853491740) (lf 50029725442067) (lf 50029725442067)) (node (lf 5570617411) (lf 981884782781349942) (lf 5570617411) (lf 5570617411)) (node (lf 15369789637) (lf 1130534357749841932) (lf 15369789637) (lf 15369789637)) (node (lf 3440955) (lf 8781325800401094754324) (lf 3440955) (lf 3440955))) (node (node (lf 3422904355) (lf 1035945568885194780) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 8486403099391829803072) (lf 1663051) (lf 1663051)) (node (lf 69826572574827) (lf 1130514567882424352) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408241) (lf 972862187813240858) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1155085) (lf 98965106884660) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 1116987273641623596) (lf 3959857203) (lf 3959857203)) (node (lf 12544182333624451366932) (lf 1026943867054456916) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 25233924184) (lf 1103492972668338246) (lf 25233924184) (lf 25233924184))) (node (node (lf 3556941843) (lf 9329164372) (lf 3556941843) (lf 3556941843)) (node (lf 12685107373) (lf 8855473082258443518004) (lf 12685107373) (lf 12685107373)) (node (lf 15101288607) (lf 134700240912392) (lf 15101288607) (lf 15101288607)) (node (lf 3408153) (lf 972870983906312200) (lf 3408153) (lf 3408153))) (node (node (lf 2214830107) (lf 1035927976698888220) (lf 2214830107) (lf 2214830107)) (node (lf 55530236715013) (lf 1116992771602710582) (lf 55530236715013) (lf 55530236715013)) (node (lf 16040911047) (lf 1103500665894404116) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 765693303332323348) (lf 3211591) (lf 3211591))) (node (node (lf 10847144907794593103878) (lf 1117015860944044060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906513099) (lf 9150548936441364922432) (lf 15906513099) (lf 15906513099)) (node (lf 132507192090855) (lf 138002265882660) (lf 132507192090855) (lf 132507192090855)) (node (lf 3187075) (lf 1071961172301299748) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 100059182235659) (lf 972886377069330480) (lf 1204357)) (node (lf 1417261) (lf 810742496564248620) (lf 1417261) (lf 1417261)) (node (lf 1712335) (lf 8855491103254022799424) (lf 1712335) (lf 1712335)) (node (lf 17248952529) (lf 138003205521446) (lf 17248952529) (lf 17248952529))) (node (node (lf 1695883) (lf 981886979388424203) (lf 1695883) (lf 1695883)) (node (lf 1387137825643986964) (lf 9150666019036560490540) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287348821) (lf 136347898544212) (lf 53332287348821) (lf 53332287348821)) (node (lf 17249018097) (lf 720652908340805640) (lf 17249018097) (lf 17249018097))) (node (node (lf 5838725143) (lf 128651921178730) (lf 5838725143) (lf 5838725143)) (node (lf 96114251522628260181950494) (lf 8412580088802280210486) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 141302345441441) (lf 138002265882632) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326247) (lf 666609713080860684) (lf 3326247) (lf 3326247))) (node (node (lf 10671579287) (lf 1026926274868150300) (lf 10671579287) (lf 10671579287)) (node (lf 127008023044291) (lf 1026922976333430842) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117024664420122824) (lf 1130522263792844822) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3359063) (lf 8781541973183208931348) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 125351036682251) (lf 8781623067663315697738) (lf 4630585349)) (node (lf 129754989961356) (lf 9150404810258172526636) (lf 129754989961356) (lf 129754989961356)) (node (lf 14027448521) (lf 9150548940839411433544) (lf 14027448521) (lf 14027448521)) (node (lf 2056419) (lf 134703462531120) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 1080969471201902603) (lf 3288604689) (lf 3288604689)) (node (lf 16577388695) (lf 8486340042399976734772) (lf 16577388695) (lf 16577388695)) (node (lf 66526963769417) (lf 1053962168028708954) (lf 66526963769417) (lf 66526963769417)) (node (lf 3318163) (lf 720658405899026440) (lf 3318163) (lf 3318163))) (node (node (lf 5972877321) (lf 1026915279751708700) (lf 5972877321) (lf 5972877321)) (node (lf 175926222913568) (lf 1035927976699134006) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007363) (lf 134699570036748) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 972854491231846412) (lf 3375413) (lf 3375413))) (node (node (lf 105563922088080) (lf 117653516222492) (lf 105563922088080) (lf 105563922088080)) (node (lf 48933703852041) (lf 8634112156672061128762) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177963) (lf 134700912115744) (lf 16175177963) (lf 16175177963)) (node (lf 3408231) (lf 972859988790001686) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1630343) (lf 900814492534374444) (lf 1630343) (lf 1630343)) (node (lf 62126769446959) (lf 9150449846254446313516) (lf 62126769446959) (lf 62126769446959)) (node (lf 102157552558725185994768402) (lf 1035945568885194836) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8523800631) (lf 1103500668712976446) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 123154631229524) (lf 10134659219) (lf 10134659219)) (node (lf 105016045559979) (lf 1008905279020630068) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698569931) (lf 1053968765098475622) (lf 14698569931) (lf 14698569931)) (node (lf 3293453) (lf 882793492458504200) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 1053941275965161500) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 8634103147273783115830) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365639) (lf 134700106809364) (lf 61029808365639) (lf 61029808365639)) (node (lf 3309887) (lf 7969687075554907602964) (lf 3309887) (lf 3309887))) (node (node (lf 55528357404707) (lf 117656200593436) (lf 55528357404707) (lf 55528357404707)) (node (lf 12175328513094792527882) (lf 963875879145603136) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 62129856897103) (lf 1103512761327796256) (lf 62129856897103) (lf 62129856897103)) (node (lf 3359091) (lf 7969885237237047148570) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9731940485) (lf 1026919677798285323) (lf 9731940485) (lf 9731940485)) (node (lf 3691405347) (lf 8265123224305089069100) (lf 3691405347) (lf 3691405347)) (node (lf 12618104419557713788950) (lf 1117015860944044116) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056411) (lf 1103500669249847366) (lf 2056411) (lf 2056411))) (node (node (lf 3557007381) (lf 117656804900950) (lf 3557007381) (lf 3557007381)) (node (lf 864795044787683500) (lf 1080962875072053300) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 123159933796558) (lf 137999446966280) (lf 123159933796558) (lf 123159933796558)) (node (lf 3195163) (lf 118753161773064) (lf 3195163) (lf 3195163))) (node (node (lf 18143888187405) (lf 100064014286876) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369576645) (lf 8265006138411358617658) (lf 15369576645) (lf 15369576645)) (node (lf 1108016365720846534) (lf 1130491477466808342) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424585) (lf 936830091722539028) (lf 3424585) (lf 3424585))) (node (node (lf 58827831877675) (lf 1080989262411497500) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027366541) (lf 981890280339488832) (lf 14027366541) (lf 14027366541)) (node (lf 131407411994799) (lf 134706147213348) (lf 131407411994799) (lf 131407411994799)) (node (lf 3383707) (lf 972881979022753830) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 548869) (lf 3539327) (lf 972891874627551270) (lf 548869)) (node (lf 102816082665643) (lf 1117019159478976540) (lf 102816082665643) (lf 102816082665643)) (node (lf 129755929673868) (lf 9150593972437638709312) (lf 129755929673868) (lf 129755929673868)) (node (lf 1080995317645164718) (lf 134702925594662) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 253959) (lf 100064618512438) (lf 253959) (lf 253959)) (node (lf 12148170899) (lf 9150593961442522431532) (lf 12148170899) (lf 12148170899)) (node (lf 14564384967) (lf 1117018059967332436) (lf 14564384967) (lf 14564384967)) (node (lf 2105589) (lf 1103500669518282826) (lf 2105589) (lf 2105589))) (node (node (lf 46732801187861) (lf 1035953267681312868) (lf 46732801187861) (lf 46732801187861)) (node (lf 69823350956091) (lf 8264979114614571089974) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843297) (lf 134701583253512) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 1071961172301299720) (lf 3522845) (lf 3522845))) (node (node (lf 1302559) (lf 1008908577555300380) (lf 1302559) (lf 1302559)) (node (lf 56629748359235) (lf 9150449853951027707962) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175128777) (lf 134700241125398) (lf 16175128777) (lf 16175128777)) (node (lf 3260747) (lf 882786895388868628) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597575) (lf 109960223064092) (lf 7674737351848366751806) (lf 1597575)) (node (lf 11068262641749675245580) (lf 6863008545114027376684) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1695943) (lf 1116998269160849472) (lf 1695943) (lf 1695943)) (node (lf 811059) (lf 1130511270018580522) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 1053944576715079738) (lf 1695903) (lf 1695903)) (node (lf 1098981675319574676) (lf 7379517383576880857140) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526963769431) (lf 9150621006130030886998) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248821441) (lf 81366276538376) (lf 17248821441) (lf 17248821441))) (node (node (lf 118209782145171) (lf 136347898544135) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015911309471) (lf 864791192469504054) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181475939) (lf 134706147213320) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 7231790286609372577804) (lf 3309867) (lf 3309867))) (node (node (lf 1564831) (lf 105561572507676) (lf 1564831) (lf 1564831)) (node (lf 8486466157489704943750) (lf 102263037788218) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630363545429098538) (lf 137999044362266) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3318163) (lf 7969687076654419230742) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 128651921014812) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 8043618180232095678508) (lf 7449485359) (lf 7449485359)) (node (lf 14027399313) (lf 1026930674659786824) (lf 14027399313) (lf 14027399313)) (node (lf 1728691) (lf 138002668585008) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 1026930675263766600) (lf 14027071633) (lf 14027071633)) (node (lf 2039991) (lf 7896071253637961613364) (lf 2039991) (lf 2039991)) (node (lf 136904298930391) (lf 9150666047623862812768) (lf 136904298930391) (lf 136904298930391)) (node (lf 3514795) (lf 855766396733407240) (lf 3514795) (lf 3514795))) (node (node (lf 1261056276323024916) (lf 94566456066076) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12953559201) (lf 8412679167994082541622) (lf 12953559201) (lf 12953559201)) (node (lf 1876069) (lf 1103490769752735756) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 675621310516346900) (lf 3522869) (lf 3522869))) (node (node (lf 123158188531856) (lf 128649974677532) (lf 123158188531856) (lf 123158188531856)) (node (lf 13490512069) (lf 9150639005135377612858) (lf 13490512069) (lf 13490512069)) (node (lf 1974509) (lf 134700912214048) (lf 1974509) (lf 1974509)) (node (lf 3441003) (lf 7969876227838769135638) (lf 3441003) (lf 3441003)))) (node (node (node (lf 221195) (lf 1053936880133685292) (lf 221195) (lf 221195)) (node (lf 11215908654132681342992) (lf 963864884029325356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 1008926169741606996) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 1130512371275055172) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 131950455947348) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150620029098) (lf 1116991671688134708) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 745501) (lf 1080992561886003306) (lf 745501) (lf 745501)) (node (lf 3293455) (lf 1071944679626637320) (lf 3293455) (lf 3293455))) (node (node (lf 120409073868947) (lf 864791188308672540) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235342531) (lf 8855473083357955145782) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 137998641790996) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473729) (lf 7453205263087864905748) (lf 3473729) (lf 3473729))) (node (node (lf 10773132750418740527108) (lf 1080983764853276700) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15772278987) (lf 1053947873035190336) (lf 15772278987) (lf 15772278987)) (node (lf 69826438324303) (lf 16844718116) (lf 69826438324303) (lf 69826438324303)) (node (lf 3375481) (lf 7969849211738563002400) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548875) (lf 117656804573195) (lf 7969885246033140170794) (lf 548875)) (node (lf 129205167038635) (lf 128651317035036) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465223) (lf 8855464081656258527296) (lf 5436465223) (lf 5436465223)) (node (lf 202317723713616) (lf 134703462531110) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 81605370723245044590002182) (lf 1053942375476805643) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 8634112148975479734316) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1117019159478976596) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007229) (lf 1103500669920936016) (lf 2007229) (lf 2007229))) (node (node (lf 12080816274) (lf 125353386295396) (lf 12080816274) (lf 12080816274)) (node (lf 69823350956079) (lf 8855274924974350483510) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101272273) (lf 134702925594632) (lf 15101272273) (lf 15101272273)) (node (lf 3227941) (lf 936857579513495560) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 1116994970222805020) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 8043681238323460374586) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712081637) (lf 1130511268676403222) (lf 16712081637) (lf 16712081637)) (node (lf 3211601) (lf 7969849205141493235732) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597587) (lf 9328820252) (lf 8781623061066245931070) (lf 1597587)) (node (lf 1351106279510409228) (lf 7896026213243641315372) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62127843434569) (lf 1026930672914825288) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007267) (lf 1103500667370799146) (lf 2007267) (lf 2007267))) (node (node (lf 1140957193) (lf 105562176651328) (lf 1140957193) (lf 1140957193)) (node (lf 65424633159703) (lf 8855256909476329340980) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901719) (lf 8634103167064992415834) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 882786895388639240) (lf 3195139) (lf 3195139))) (node (node (lf 963870386419851398) (lf 837764092583575580) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 864796144299262110) (lf 8486403093894271664182) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6913024067) (lf 1103464381473275916) (lf 6913024067) (lf 6913024067)) (node (lf 3522861) (lf 7969660049559096819724) (lf 3522861) (lf 3522861))) (node (node (lf 4362346527) (lf 1008916274136809500) (lf 4362346527) (lf 4362346527)) (node (lf 40136939708425) (lf 8855419042361449857082) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411962059) (lf 1130507970409906202) (lf 131407411962059) (lf 131407411962059)) (node (lf 3375461) (lf 7231844335302459260950) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221666949) (lf 136347495137287) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 9150422824656682041388) (lf 4228243495) (lf 4228243495)) (node (lf 132506252353681) (lf 8855491107652069310536) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007221) (lf 138004682096688) (lf 2007221) (lf 2007221))) (node (node (lf 1812111379) (lf 1117002667811340360) (lf 1812111379) (lf 1812111379)) (node (lf 136352328237236) (lf 8633941016587685855284) (lf 136352328237236) (lf 136352328237236)) (node (lf 136354006221000) (lf 9150639028225121796196) (lf 136354006221000) (lf 136354006221000)) (node (lf 3211529) (lf 936831191234035720) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 900818886352863260) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 963870384271835190) (lf 5033730115) (lf 5033730115)) (node (lf 1603336999258325028) (lf 1130517865075179532) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3522871) (lf 7453160227091591118868) (lf 3522871) (lf 3522871))) (node (node (lf 2886000675) (lf 981902372551442460) (lf 2886000675) (lf 2886000675)) (node (lf 14564270277) (lf 1116994970625966138) (lf 14564270277) (lf 14564270277)) (node (lf 1941677) (lf 1103490771094913056) (lf 1941677) (lf 1941677)) (node (lf 3285391) (lf 8781623039076013375510) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1269899) (lf 864790093830291508) (lf 1269899) (lf 1269899)) (node (lf 11216124835161333678096) (lf 1035922479140995116) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5973385285) (lf 1080983764853276756) (lf 5973385285) (lf 5973385285)) (node (lf 206716307161176) (lf 1130522266879852612) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7748434236364146507923) (lf 136347495596043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227823600260169882) (lf 8265123228703135580212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1567305452923551772) (lf 137998104625160) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 3227927) (lf 107756703236104) (lf 3227927) (lf 3227927))) (node (node (lf 8043618172539877081226) (lf 981884780365135900) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734143692867) (lf 1053942376819408950) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040911075) (lf 1130512368053829652) (lf 16040911075) (lf 16040911075)) (node (lf 3195205) (lf 855765297221894164) (lf 3195205) (lf 3195205))) (node (node (lf 56628540137507) (lf 1035951066443415580) (lf 56628540137507) (lf 56628540137507)) (node (lf 129207314768067) (lf 8412679173491640680512) (lf 129207314768067) (lf 129207314768067)) (node (lf 110620845065368920025317422) (lf 134703462531108) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3473785) (lf 7969930276531855818784) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 98959536390155) (lf 1071961172301299760) (lf 77978150488493595035746308)) (node (lf 8633913991695816810634) (lf 6715425585324827770924) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731143) (lf 8855473088855513284672) (lf 7449731143) (lf 7449731143)) (node (lf 17248952559) (lf 134704133701670) (lf 17248952559) (lf 17248952559))) (node (node (lf 1695889) (lf 102260219002887) (lf 1695889) (lf 1695889)) (node (lf 29140480991253) (lf 8855491092258906521644) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650839) (lf 128651317035092) (lf 16577650839) (lf 16577650839)) (node (lf 1720444884563640382) (lf 1130534362850115672) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1237015) (lf 1080990363466727526) (lf 1237015) (lf 1237015)) (node (lf 69823216705583) (lf 7896071254737473241142) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101206689) (lf 134703462531080) (lf 15101206689) (lf 15101206689)) (node (lf 3227943) (lf 5534689831825006821388) (lf 3227943) (lf 3227943))) (node (node (lf 10805829783) (lf 963875879145439260) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768226848774) (lf 963872580610719802) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2040049) (lf 1103496267982045206) (lf 2040049) (lf 2040049)) (node (lf 3391829) (lf 8781532965983954173972) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 123154362794012) (lf 8781623064364780814404) (lf 872488965)) (node (lf 129753983303820) (lf 8486322023603420708908) (lf 129753983303820) (lf 129753983303820)) (node (lf 12396716473473078771728) (lf 1117002666804412488) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023651) (lf 138001460478000) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 1035933476472012864) (lf 2214731785) (lf 2214731785)) (node (lf 11437512780695877238806) (lf 837768492375031860) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426865737) (lf 1035947769519194202) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260675) (lf 972858889278226440) (lf 3260675) (lf 3260675))) (node (node (lf 5972877333) (lf 963864884028997660) (lf 5972877333) (lf 5972877333)) (node (lf 35738356162593) (lf 981884780365381686) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 134699569954828) (lf 15369789635) (lf 15369789635)) (node (lf 3260721) (lf 7969669056758351577100) (lf 3260721) (lf 3260721))) (node (node (lf 6510092321) (lf 1080973869248479260) (lf 6510092321) (lf 6510092321)) (node (lf 48933703852101) (lf 1008908579568877626) (lf 48933703852101) (lf 48933703852101)) (node (lf 9224444023324234498218) (lf 1130517866014703642) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3506533) (lf 936831191234150422) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 8455946247) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 8486367059599694495788) (lf 16040452267) (lf 16040452267)) (node (lf 6107619411) (lf 981902372551442516) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 1130514569895690302) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570224147) (lf 117656804573268) (lf 5570224147) (lf 5570224147)) (node (lf 1414164371814629402) (lf 900818889976905780) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6107586635) (lf 1117018060370149476) (lf 6107586635) (lf 6107586635)) (node (lf 3178765) (lf 87963346403336) (lf 3178765) (lf 3178765))) (node (node (lf 50031738724379) (lf 1008905279020367900) (lf 50031738724379) (lf 50031738724379)) (node (lf 6644359235) (lf 9150593966940080570422) (lf 6644359235) (lf 6644359235)) (node (lf 15906676933) (lf 1103464382010146836) (lf 15906676933) (lf 15906676933)) (node (lf 3473723) (lf 693635709025861652) (lf 3473723) (lf 3473723))) (node (node (lf 12013887651) (lf 1053959967663112220) (lf 12013887651) (lf 12013887651)) (node (lf 58829979639883) (lf 8633977051981774651456) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856929871) (lf 1103496268653133856) (lf 62129856929871) (lf 62129856929871)) (node (lf 3441009) (lf 7969759136447480545306) (lf 3441009) (lf 3441009)))) (node (node (node (lf 80999653353768227677749252) (lf 98961684070411) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3557187619) (lf 94566456393772) (lf 3557187619) (lf 3557187619)) (node (lf 1761367) (lf 1035951066443415636) (lf 1761367) (lf 1761367)) (node (lf 2040055) (lf 1130514570432561222) (lf 2040055) (lf 2040055))) (node (node (lf 5704425491) (lf 1008923973335646294) (lf 5704425491) (lf 5704425491)) (node (lf 12953559221) (lf 1035926878798266420) (lf 12953559221) (lf 12953559221)) (node (lf 15101255887) (lf 137998775795720) (lf 15101255887) (lf 15101255887)) (node (lf 3424537) (lf 104457765781512) (lf 3424537) (lf 3424537))) (node (node (lf 15944730714125) (lf 1053942375476805660) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868501719538221060) (lf 7379562422871689527354) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577781959) (lf 1103512760522489876) (lf 16577781959) (lf 16577781959)) (node (lf 3227975) (lf 81367081992212) (lf 3227975) (lf 3227975))) (node (node (lf 10847144912193109417990) (lf 123153758814236) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027415693) (lf 963875881829974080) (lf 14027415693) (lf 14027415693)) (node (lf 132507192090831) (lf 134704133701668) (lf 132507192090831) (lf 132507192090831)) (node (lf 3219847) (lf 972885277557686308) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 102263641554972) (lf 1071975465952673840) (lf 1335429)) (node (lf 26941055131685) (lf 8486313016404165951532) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 9150639008433912496192) (lf 16040730831) (lf 16040730831)) (node (lf 1153054011731837136) (lf 134706147213350) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1302663) (lf 981886982677020730) (lf 1302663) (lf 1302663)) (node (lf 169328347742228) (lf 1080958477025542188) (lf 169328347742228) (lf 169328347742228)) (node (lf 48934106603593) (lf 8634058128869695373398) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249018081) (lf 972854491231649800) (lf 17249018081) (lf 17249018081))) (node (node (lf 5838921751) (lf 128651317035019) (lf 5838921751) (lf 5838921751)) (node (lf 106115691405495) (lf 8486367065097252634678) (lf 106115691405495) (lf 106115691405495)) (node (lf 141302345375905) (lf 134704133701640) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162411) (lf 666609713215078412) (lf 3162411) (lf 3162411))) (node (node (lf 12819095707) (lf 1035933474257109020) (lf 12819095707) (lf 12819095707)) (node (lf 7896134315035445444742) (lf 1035930175722389562) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 1103512760656707606) (lf 1925227) (lf 1925227)) (node (lf 3424599) (lf 7969903248337021779988) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409392645) (lf 126450682527751) (lf 8781623070961850581072) (lf 1409392645)) (node (lf 1433647) (lf 819749698637578284) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 963880279876485192) (lf 15101206735) (lf 15101206735)) (node (lf 2056403) (lf 138001997414448) (lf 2056403) (lf 2056403))) (node (node (lf 5436088337) (lf 109960223162440) (lf 5436088337) (lf 5436088337)) (node (lf 135802505322647) (lf 8855274923874838855732) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288969) (lf 9150666044325327929434) (lf 6510288969) (lf 6510288969)) (node (lf 3326211) (lf 82465788182536) (lf 3326211) (lf 3326211))) (node (node (lf 2214764553) (lf 1035922479140667420) (lf 2214764553) (lf 2214764553)) (node (lf 12953575613) (lf 1053942375477051446) (lf 12953575613) (lf 12953575613)) (node (lf 15504007331) (lf 137998104920076) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 7969849200743446724620) (lf 3391797) (lf 3391797))) (node (node (lf 123156108132496) (lf 119852807913500) (lf 123156108132496) (lf 123156108132496)) (node (lf 12101460473106039095364) (lf 8855473085556978401338) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906726117) (lf 137999446999072) (lf 15906726117) (lf 15906726117)) (node (lf 3424615) (lf 936831191234248726) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4899020805) (lf 94563637493771) (lf 4899020805) (lf 4899020805)) (node (lf 35737416605713) (lf 864785694911365164) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698602707) (lf 1053959967663112276) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 1130522266477199422) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 125351037141003) (lf 10403094675) (lf 10403094675)) (node (lf 105016045559963) (lf 1026919677798547508) (lf 105016045559963) (lf 105016045559963)) (node (lf 14698504347) (lf 9150666050922397696102) (lf 14698504347) (lf 14698504347)) (node (lf 3162383) (lf 891800691847462920) (lf 3162383) (lf 3162383))) (node (node (lf 85232590957989897410068490) (lf 1080962874132037660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 8855464076158700388406) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 134700106825748) (lf 61029808365607) (lf 61029808365607)) (node (lf 3350935) (lf 720657306790133780) (lf 3350935) (lf 3350935))) (node (node (lf 55528894275619) (lf 1008926169741606940) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175328519692063694858) (lf 981890277923520576) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 69826572574799) (lf 1130534359092019232) (lf 69826572574799) (lf 69826572574799)) (node (lf 3391859) (lf 7969903251635556663322) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11611021453) (lf 1116991672695062580) (lf 11611021453) (lf 11611021453)) (node (lf 3691405331) (lf 8486484153190006341676) (lf 3691405331) (lf 3691405331)) (node (lf 103367511405016791359471638) (lf 123153758814292) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056379) (lf 1130522267014070342) (lf 2056379) (lf 2056379))) (node (node (lf 5704491029) (lf 1026940568519524363) (lf 5704491029) (lf 5704491029)) (node (lf 1564735) (lf 7084387493895012302902) (lf 1564735) (lf 1564735)) (node (lf 123159933796510) (lf 16441966600) (lf 123159933796510) (lf 123159933796510)) (node (lf 3244315) (lf 882809985133166600) (lf 3244315) (lf 3244315))) (node (node (lf 2214830101) (lf 864793387331960860) (lf 2214830101) (lf 2214830101)) (node (lf 13490495621) (lf 8412580091001303466042) (lf 13490495621) (lf 13490495621)) (node (lf 16711999717) (lf 137998775910422) (lf 16711999717) (lf 16711999717)) (node (lf 3457353) (lf 972858889278373908) (lf 3457353) (lf 3457353))) (node (node (lf 58827831861283) (lf 1117018059967332380) (lf 58827831861283) (lf 58827831861283)) (node (lf 15906414733) (lf 8412724209487914467392) (lf 15906414733) (lf 15906414733)) (node (lf 1080995317913796814) (lf 138004682096676) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 3408255) (lf 1071961172301299750) (lf 3408255) (lf 3408255)))))))
set_option maxRecDepth 524288 in
private def p33836 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4386870832ea23f19fc33d806700d236b4711904d04aa00b410d4a9fa252094402b808f0dc61ad438b90d7153e446a86bc0570cfe19ec0f990cd0392388c12a821a953f19fc15490d684471bcc8948e0504a2015c33f90ed1a7e42f40328e23153e44ac1119123011e0ccc04d80a92186372454b81cf04a2015c33e912f1c7e15940fa9055223e391a861c189031636b48618d88a25f19f4896c4950a09088e0e7806504a2015c33e867b0dc21b8c35886b50e421c5c0fa85651c7e41fc72185a10406088c6f3512b953e19fc1958d3f01620d0c6e44a9f9c0a43b485e8e23039e34fc379912904a2015c15481f30e2e1ad43718a9f224701940c38199011e02c46e44a9fa246391c70290ed217a388c0e7825100ae0aa40f987170d6a1b8c69f806522522a7c04780b1224a3722894c67d0cf6105420b91279c8641fc71f51258cfa415254fc67d153e44846d6818920aa3722891ce0521da42f471181cf04a2015c15481f30e2e1ad43718d3f00ca02d4208808f030e2a7c8908dad0312447c6e4512180de430a88fc05700ca104412887170d6a1b8c05a808f030e1c6c35e87790e2a1ac43c191050846109c7218e3f0b4244761a983dca20b104402b867d0a0214142898477092a392c71f83b10aca0e5a54fc187152f434c8824a918cf62a4454b85e1153d446e6e48d0d02723622886c0c108224432136c26d011d443e88784111a4101de03b826722331b6488bc7f70e6544563f286ee982f19ec6128c1d0bc2305a889c6ef22231f94371510f848e441c690910d811e1834136c6e704da1ce635e8738a217001c1c9510980ce01a46d45107818202e46905101a202440c10f91059b5a063c6c451039b52063c6c251019afe063c6d250ff80da42ea376c7f50dd943ae3e787009bdb37b468083af1be11bce6ff8e210396015c379821d0d0a1a0c33f90eb010a02240c38e4f046a0954199832f21e30aa419a90f6a1d7393c6ff8e21039643c403686f3043a1a14341867f0cf608d412a821b005a439c6dd806721d643f405e90e91bbd43ae33f82550cf643c4036821b004a43ac20581a7015543f612180570cfe023c86486e3066a1ad41958717055207ca87dd0cd066a0aa419550f988ee141286ad0d50e2543de133907b03e543d63fa8712a1e71fdc37e50f1a1da1bca877c1a7065d43b63428683047943ae37986850d0608f403f86f28f0f1fd43b946b98fee1b82004c15d0dfa1c0435886b90dc21e1c047800907b543a633f819906860cba873c19f20991bce37990bd1c66393c10f8dfea1cb037409450d98de21f3c38c50d58fea1b32867c7fd0fb91bce85e86f31c6542f633f867b00e24352379d0d9066a1bcc0d390cf0cfa01a48728095013602a411f8e211c9e015c85e50e58cfe438e15d8332a1b3436437950b79d260fdc6aa46f3834e433c33f867d1b42438c19780a904aa141471984770de6032c06990b6a1c7368402a81a7219e19f419a90e3012a026c054823f04aa393c71980692179438e0d3867f21c141be039906ea1c30b1419946f380aa19fc195832f055208fc0918e210de6073c0f990df8d7a1c6a86ec7ff0f8b1fe43e250db8e36023c35e86e6a1b319fc15d832aa18719fc33e90c2a1ab095410b50cfa19e377c86a8dbb031e368433f82bb21af0d0c19550d5830e434e33f867d21a301bc0b650cf830e19fc33e8189031636ec6d0806f2185021e0448087219b073c0f950cb8cfe19f40b650c381ca05ba85ed0bd1bbe430c82a8e92a193099c863c08f218b1cc43fa86dea18719f433d80c104ce1cc435686df011e103420787d8a17b19fc33e80bd04ce1cdc35c87090a02141c0dc90bd02da36ea860c67f217f069c19950bd82e205cc6bc8d552177012c04147d99d0241fc74646c58d8a1f6285cc6510d961a5a85bd04d1b7542d62168400a09b19fc33e874f80de05ba196c65120990cae19680a506551b26364874ea12f425c3a846c78d8e1fc2859d09f0d971b2c3fd50b18ca619ba857c6510d3142468488750a15b09d4855c67321530a6c853c7e90e7f1fe439f46c38fd61b0c3b283388d971b2c3f38672a14b197c1c5847aa147194433950a18d961d8284fc65d0d31427636587610675426e19d82b50ec21d263fe87488e831d0419d86c30ec942663fd90978ffa1cf284ac2730535424e08f82b48fc31f8431546f98d8e1be2848c7fd0fcd423e361874d05691e763fe879ca117422c324508d8fda1d02845c02d005e1512844c11f08f91db61bb80170eda1fd435550878b820fb420050858d2a183c841c7fb0ffa1f4a840cf41044a406a248c495092203ba83fc07308420d8c1f8507d84d641ee38987f50e610bb633f82f505d941e633f82eca0ef0be43495075874241ce2b885770c9141c602e8421073d41be21183f0a0db19e4269506b885602aa234c0e308d141a62068436838f024404f81c28383071c04981c0a0cf145c832c41d08a1418e33d867f17914186219905f8ee641763fa878ca0b7147c34950598a2a1a4a82bc19b037a06fc353869289ff106c02e83c306b60e8227ec4ff014e13f282ac19b0a2e414e20e8500a0a319c42a6904f8fd21ec63fc87b0a09b19c434b904b8fce41263fe87faa08f1954257867281db03b40b550458cae19ca2ecc5d70bb2023a821c2610c25410613d830105a9) (ReplayFast.packedGroup 6 0x1c5487d82668ac7073c02b82470cfe19ec87e808f043e1b7c37186ad0d6a1cc438b9105219a158c15482ab06560cd416682c904de176c57c8ce922cf0a648b2d0a70ce143b689990ed217a458c6e281391a11458e0cc90e90686452e04a81bca27b067c86950ed8d0a1a0c11a90ed00da08748998a210de6105403582230cfe19ec12a821b21d200b40e490e7227a43f48a0c0bd017233f289ec18b031e368a899ca210de6105403581ad044619fc33d91331b0a01c412a8217043643a410e802d039235f487380bd1af6062487e513380d6091c34286830cf607ec2d081cf19ee35fc11a80b9043e44741018a9b0bb62a66390911704d528863798223035a44cc70085a11b061a14341867f0cf644f46e1834306560b1c1618d05046a378c10f8a9b1532292c5108651026a09d4854d0a90ce144f60d6855d1b0544ce6c1825521d234e66e1855d827234120d6c67f034644f40d642699c2a159473b41ad835a068c89086f30446091c34186810cfa19ec88491410aba32bc1348e1520fe44cc708841722be353c2e985e12296187c1fb83f31a723834110804304d6458688c807a8db31fdc36c514b8cfe19f46608bcd03fa0564863d0c704d5353e111915f0de6353c8a5515f818202cc70c83f71a71452e3798223048e457413587310d5a452a8aec21f1bc5353e33d860d0bb638641fb90ed1a72088454d42698de6068c89081ad0aba32bc8a091091a9e09a28adc21f1be909a63798565039e015c11182470cfe39dc8ad8a8304061c7c39086ad0d621cc438a90cd05520cac19a826904ce18340598d499cf60fdc6a44a838de61594111867f0cfa178c2e985e122be0fdc8768d4915062944059915ca2bf088c34186810cfe19f430f8e7b19822f34060915d82b243f28adc6f30aca088c10f8df099770aa48664caf8cfa19ec6d38db50aca41fc6d9455d834644840d686f30aba369c2b28a81952e36ca2aec6f32282068c0d6822305fe32ec54b8e110aba168426d86850d0619f433d8caf043e08d4540514b8e3e080c0e68de299771bcc8a085a10346448488481ad04460bfc2af914b043e136c657c67d0cf632f42ed8cb90b2e164465d8caf0a9a42bc8acd0490f5d455e54b8e7aa297073c02b85a1048e1a14341867f0cf6080c38f87210d5a1ac43988715219a0aa4195833504d2176c11a8a9aa19f18ac86787aea283068c0d686f31c02159454b8e28a27f176c2e98cbc835b068c54b81aca25f00541ed511d80d2015c0e791052223080c38a910b8fee1c826a7c1a3152d34ce888871699b3015c8824a97884e44ba542c06d1493031404141ad834644843798223048e1a0c340863d0c6a15f489f81ad1492087c54b8a850c3e0fdc66c85a11be933668a391330cfa19ec65985ef0f9a1ad438b91051b4e136c70a4a97843e01a489982470cfa19ec3068bbd04c607f466e8cb3152e177c1fb8cd9011e05646d24cd980d244cc37086e30d621ad43c18717220a384488e8e14952f01a48998e191cf636dc882841722161c5a542c67f0cf62a5c66c4a498d0a1a0c89f81fb046a292253fc5d5196d29260d6913f0c6a18f42be81a322421bcc34186810cfe19f433d8a7f14922a3c8a085a10c3e0fdc6da8157127d06b689f8069226618d431e857d034644843798223048e1a0c340867f0cfa19ec8768d4f22ae34cc11080b314fe29245479141127e07fc30f81572296369c6d18a85035a43f2699c0691a7234c46999105017a062486d51578cfa102c20884171a9239ec1108501229711248a05125a0aa39ea6a7d0ed227e18d431e857d0346448411186f30d061a04892861f228208846988d4f0c1a452a8a0c67b151e2a542ea8a90a27f44cc0d191210de6088c123913f1c0238a468484170172450469d803722920ecc1da8e2d1c6245640639156a2b334ec6d4910922aa37128abc1a30a3606fa8aac18902e6454e047807922a31b7c3fa86d6a28344fc6848e2922820ecc1d78e2d07fa389a8a7c0b3044a09aa8a6c93f12b607844fc4bbd8cfe19ec5e185d51779452e33f867d196a2efc0ab8a04a29300dc35e806103ea1b3400a86ad0ee60e4a8a3c415082e39da885c6b502b2450a360c08f0d821ba235ec7130e361ab435e86cd0ef2442a8a0d13f226618d431e857d034644843798223048e38047148d09082e02e48a083f71c560d4c1c987730ef21ab435e86cd0e36018400281f4a28b1ad48a1c6e3011d450634186810c3e44ea89fc1a30cfe44f612a90e2a277441c123867f0cfa44246d48e291c5a342420b860d196a2efc0ac808f0dbe1b8c35686b50d9a1ddc885d10b00c144e63f28776a26f1c6c3d38778a26b19fc33d8cd9177e07f4135513380ae0164708513180d2091c33f867d0cf644c4208860d19b232d45df81fd04d61cc435686df0e26023c88281591b4d44c633e8e191cf6441420b871b0d7a1de41c9839706a611dc74284230a09448e0fa911f8392086a882c1cf03e9088e8828222a23715941a98398a20b19f468680b70176430e6e490551c8d2a7e1a181bc952f07f45df42238446068c0cc911a8447088c0368e050de6447c8918e23225602a48618a97153d430e0e7825100ae430c0fa8565225e38fa861d12904a2015c33e87170e361ad435e86e30ef2023c8618dc920aa4414723512b8cfe4382891c67f04aa)) (q (ReplayFast.packedGroup 6 0x339e6bd8da3027233e2567c21d0cf619fc87f8acf05520c54490891d19ce36a410c8217005a02946d382ad025235ea673c67b1242087433f90e719ce43f610c8217005a02948264ce79b0a0ab47004acf85021d443fe87e719ce0c1c5674ce7a1fe0bfc10e867b0cfe248487e90e71b52339c87dc1c904312b3e33d8acf058a0b1c6108aad183d2b3e33d8b6f16420b345b68aad8ca219c2140d0fb05fe43fc16d828104f609d467390e721fa0c1c33d8aad0cf62b3c1618b2099cf087433e86810d0619ec33f8da900e2086410b8031015208fc12b83f11b4a369c6d68dbb1b6a089402b81f300d61054698871b0f4e1b9c3c483dd069e36c41fe8db70c3e0304306808f0632339a87fd0ff220535666ac91138206325a881cda5043e36b287fc2ff0d0a1a0433d90ff062a0c048778c20a1ff439c17f90fd060e43fa0b6c349032a05b287fd0e70d0a1a0433d90ff164243be8778348a20312ec59f50ff8c8218d416050fd8c8218d433d82c116dd43ee16b827b04ea438e8718d11227a33e2871d0e321db36bc8768dcb21df065486950eda1ce04e46c550e7833a4482871c67f21c243bc33d8aad858a0b2455650e184b206b2860c27b062a0b5a85fc0c321fd42ee33d8259083e37c630c86048ff71ff43fd90ae9bdb09d416b8dbf8ea21ff43f386709b1f36a42d08db49a9f06b412c8d4e9aff15d43044d4f8856351633d8a8e9a73107c0554d358482090c7004ccb8856140260ac67f0346438a5b2c093013242ea548c0a7151f18242c486049443080c492c08f0d721c8238fc7f50e3d245628784988ddf19f433d8e2b20fe38a2368c07104aa19fc33d8217043608740e490fc8d6b352401b80788d5b015c86681f70aca38a22b1c7e50e2d157e3f286d08abb168470a422380aa023c8898122835b1bcc33f867d0cf6088c12381ad0abe158c70a8d8322be01cc83f80551c22105c3568e0100d2245419582a90aba370c0cc90e901520fc401790e71b4e063c069808f0dc61ad437790f9024524562b181ad1b060d0c69c46b18ffa1d42356c0730cfe19f433d8255043600c41f880a721c1158e2b1855f035a1bcc11182470cfa19ec358907f1b2a37d468e81cb0172245449286ad04ce0cd409c813d1baa3a240cc8a828d5b015c33f87310d5a1c4c0f982a902720cac1a18dd4924b02e402b82470d061a0430f8e850822183413587310d5a1b7c38981f503e6178408d8925011d245610e821f217a38aa358c0570abe06b43798223048e1a0c340863d0c6a15f435889151bea37c46808a21082e1594547861f1bf218341d98c4b0d7a16542cd81f503ee332c66f81d3055e4142547cd011be2015c1fb83f31a6a37b48a449158de6088c0d6855f0d62015c12381cb122a347413491471cee02e40fa86bd07660ed47428e89027237540cc83431507031c28d81c4922b072c3798223035a157c35886350c7a15f42b186830d0219f433d8073122a15942e98d19151e187c21684191a920fc40328225005e2a0c8738cae951f1a1434181391ba243a412a82351c52087c5484915844628840e586350c7a15f402b86f3048e07d448a8d190272458c6e84a21817202cc88383f719dd245637984170e261ab439886d70446245451083f707e633bc68a8065044a010c03d4a218de6088c12386830d02187c690860d04d644d410e90bd1a11245638986ad0dae01cc33e867b00761af41d983af027224546ec8e6b21d20d7405483f0922b0fdc1f98d450f9b0194112807a8d63015c1238d951afe33dc6c981cb0172105c2b281f50d7a0ecc1d78d9907e6363a2b1c55f035a1bcc11182470cfa19ec5b287cd0ac6360c6ca907f1b2635fc2b2821f2239158e11181ad0abe2d943e681fb00d218d433f832b05521bcc34286830cfa19ec31e8055122a41fc2be8563046a378c10f8d4f151d158e33d867d0de6088c2af867f16ca0cac15481ad0f9a015448a907f03f601a412381cf219a1c5435887210406087c51081991be234048698417017244042b1491580d2091c70a81cf219a1c54358872122b6080a3e6c67f1b7e1f34715825521dd1f3602a867f06560aa437982470cfa19ec31e863500e641fc2be90bf015209541f88e011c5200bc20b856521ce305448a81f722061c5c35a86e30f9a023c13285eea17f19fc8774dbf8cfe19f433d8d951b0a01cc12a821b065e00c405383f096cb157c0d6867f0cfa19ec6df8b651b2a361403990c096cb36fc2af82230de619fc33e867b0c7a18d485f807320fe15f45b28e012183095410d803107e20b14053833296cb19ec33e907f00e6015412382c506864304054825507e238a46e2802f0696105c2b280bd0316439c5b2811f07321ddc8849144a17f19fc7158255058a42fa6dfc3431441352633e867b20fe3522510c1ad144234e46c14a2184464504034855f035a1bcc123867d0cf643ec10f8d7f1bea36fc83f818b1be2105c2b1455f844644cc05e80b90abe0d0c67e455fa266288487681cf0de6168402b841500d6088c123867f0cf60cac15482c7219a1c5438b86b10d6a1c843e68203043e097c1318c1f184230742f786510b22157c8288c0ca2671bcc87685a12266288420a806b0446091c2b18187031e43ec10f90d31b49305e33d8c15182e176c61050fb839e015c33f82030e3e1c8435686b10e62) (ReplayFast.packedGroup 6 0x436e19b82d3148143160e786e69b8743141374c178aea38fa3adc75b04a2094c704475b9c42093c73146f18aca4412373d0db03e9176637881a5034e362c0cd8d7d0bb20cdc6c445d98de206946c186e7034e362c127819b0c8218d416080530bb207d46c486e7034235ec0338d7d016e362c0c380530d0a1a041a488bb22da36842f18c168dcf029404c867b0cfe07240e7821b1b09176602986f1034a069c6c581a11af6360c0cd8d7d016e1d6c033824f0c8218d41608187014e029434286810cf61c6c38987a70fea1b9c39890ef069209bc45d860b0bb218146d0475b849e061c05280990cf619fc88887130e2e1fd43f287310eb60c6c1698d85042e08741338d888de3190431a81170272370c87f916905fe0b0437850fd8cfa19ec20a841721f91bc6156916305fe1a14340867b03360d248a886f1164145be10e8216a2d745ac0fb51638342458a60bc25100a602e404786df0dc61fd43f287310e2e09bc0fa860b0ba6156c60b516d8486029c052867b0c1218142ad860b03ea45ae83d826ea2d304e48b450ff827243fc8b4c19b034e372a886c7f90fbf1f7c31550ff9b8604e408b81a10c8218d417f82ad058243fc14086f122c5305660a871a8de30ab41278117033622940cd80d300ce061c029867d22d637448b48dd90a1e13f423b81230de21f3c38c910ca2d3066c0c380530176103c8b4516b8336019c0c380530cfa19ec83f84871baa13f41eb850f1bb202ec8b4c08f0dc61f9438b910ca2c7066c6d14dc38272066c6e1515f8cfa19fc87f8301061a2ec28a8c67d0cfe2c645fe831516f545262af8734a28b11dc28384fca27b156c3045135848636b2899c24b048238da88fc2531c65444e19b826ea223029404c867b0cfe43340f9911f1b09443605280990cf619fc86681f3223e3712699cd3303ed43fe33e867f16aa0c1c58250fd9baa41fc6e850ef9c6e0ab46c446b9802e023c35c86ae8e4f1e9c39350a1a14236ea865c05b034a122c09550a185a638ca3b8c7e50ee142763af877a8e071e9c3815063a2a2023a82ec6e1011d376e219905d0dbd36be71182d31c6d22e657c833c914b22e44524d9d8abe1b6a6acc0690401247648e808e9a9f0c1c19c4ce78ffe1d4e3fc87528e4b1f3c3924c158f4e1b7257cc7eb0ec91b0636087909503292c57180ff12b9292e07e8103138d24863d386ba923b1f3c37248b9917235f40a28cf6917304f409d8cfc914b36746ed81391a491b1e36387988ea342743a847eb8fda1faa402c6e7011d1e863d087ad10091e5e3fc8796911f04cc14d486784ea0a6a0b6c16d111e068443390ca85030cd433d867f0501223e6a7867b0cfe36bc45c888f066a0a0660a828120c5223e0b68d4f1b5e22e449086850d0608d434086851a9e36bc45c88bb06920b2445280a5014236b40b6867b04ae369c6dd80572142223c57c8b6f055a35ec09480dd1ab1223e122867d0cf60c5418c888f221a247245dc67b0cfe292a45cc8a5014a36b46a78daf048a05b432086350cf60aa46d382c100ae0b1416188bb03f6095c6dd8ce71b46063419b80bd1172432420b8a8099cf36ec6d682450cfa19ec8508ce718420c6482a8db711724432850cdbb1b5a19f434086830cf619fc82a8db70c3e18345e24ce78cf60c1c57c827505b61d443fe873d22260a6a45dc0571b5244240e79111219922966a786850d02369c45d88a503360d22525cc151705248633d867f19ce292a452c16d10ce353c342868111760cd41a482c51149219e34286830cf601c4036823910cd22966d68d4f1b5e09140b6867d114a43fc38987f50e62099c060891da0aa36da452c8a51a9e36bc0b686850d0619ec33f8315055a2a6c48e8920914b353c6d7816d0d0a1a0c33d867f1496229458682ad124335ec094802d043608d245dc16d0d0a1a0c33d867f214243f46d188bb149608f448fc0c3037922ee87e8da32142353c877805b1b4e36b46d7816d117602b40de48bb982a0aa402b82450cf622ec1838305124243fc38d87130f4e1fd4373873104d6182c899891f011d44ce33d840b015618140638dbb082236da87fc0570cf619fc87f48bb80ae19ec33f88bb04ce1cd43f2871721ff43340f9911f1b5143f66a78da700ae36b46d7824502da19ec33f818d066e02f45c188b91842099c86483150e6a102c3f2871703ee35142f58dbaa143353c87790a1032e368a877cda71b5e190431a867b0cfe35ec16082ad182a2c32850cdad1a9e36bc32086350cf619fc19b8b83182a06941604de9817a41f2673ca9b062a28e260ac67b182a0c0418a8c20982b19ec5b783071641229e19c90a10ea10a061868b0c82db0a0483186410c6a19ec33f8c1519ce439c0b68e37114e43f45c148a78d0a1a04877416d8cf619fc45386850cfa1a046f4816d170537a687390630c8218d433d867f1bd243f618682c1161937a610e90fd1c4a34c610f8de899cf36b4140867b0cfe229c10e8ce7012a369410f82251b5234c410c801f0105438e224861ea1c309bc30585fe99cf19fc33d8281114e087410b8da9043e369260ad0e1227a43a460a8ce6959f196c34c42819a9e2b3c71b90ff159e36bc10e90fd1c4a0a043a887fd0e7a087c871912184ea0a6287fd0ff2207068486950fd80de19ec33f90fca1ff0aa4567867f1b5e438419981a30332))) (q (q (ReplayFast.packedGroup 6 0x41542878449088608e41a486b51a7e2e44521826116ed34fe1da83af1cdd1ad633f8e3b1a7e37241d791468503092c03385d900a6386473581cf007a0ebc03086cd0fea1aac3898017219a034c15481291b31055633e85d904b6108c280850508ee01cc33d83f106ba0d2c6ce824b0322019c029808f0dbe1b8c3fa87e50f1a1ddc1408d8304b601cc33e867b08460fc41ae907f0bb214041a5850508ee367412580670322014c04786df0fea1e3437187e50eee0a04733803d0dc21fdc35786d70a0e073c86280171b26055424586b51cfe0ef4219428180a638341c883b5075e39bc2878e6a84b7176433e825b0816141474482811cee2a5c243915b1b290a066ce825b1d120b4c20683d70cfa1764205850505fe1764342867d0c8218d4340867b0cfe45c454b848705820a045c1834920aa451409e8e90a2e30bfc342867d0d0219ec33f8e7b1c7e41546e8834922c30cdc5c14e898cfa176420585010826103c74290550a1e37540a28e8884b7176433e825b09b639dc54b84271b2a1414243915b827a3a228a2d1571b3144960299170a18b06440339192a16f0ed41d98e890a1e3a1270ec00700c13766283843884b7096c1c28d9d0496019c0c8805309b6385413490c484b7367412580670322014c04786e10fee1c84169825b1c2a390c0e7915b0401096e6ce824b00ce0644029808f0dc61f943bb86e10fee1c8437e86df0fea1e3439881fb05fe176433e867b07b2383470e90b70a0a140412d847707220e641da855b0bfe182c30c8e471d22144c8898dd8a16f1764029867d0cf63874282850108ee0e441cc83b50ab61824749850f1d2d387620e842b1d253836029867d07660e448a284329b3b0644033867d0cf619fc70e83d500e641fc21183f100620d74706911f22f6086410e8d9d0fb238fc7338411007a35248b091249b3b19ec33e907f082e103c73990b722d200f46ce807aa23f01cc33e867b08460fc41ae85d90a020f5417f86850d021bbc713840f075e38b41fb9055088634ec6e2834902e6388c19b89929c1b19f42ec84230a0a11dc039867b07e20d741a5802720fe0bfc029911f22f61d6c04786df0dc61fd43f286cd0eee45a470691a91c213836029839107320ebc2b28e0ca23f19f42ec84230a02141c039867b07e20d741a583d500a61bbc7139195075e1dcc3bb87f50fca1e343718433011e38b411f917d223d38762ec867d1c62467c70e90ff0822105454b8e8522ea415409c8dd4a32b1764029867d0a0a140423b8391076a0ecc8ca4e1da33e094c03381910bb219f46c291a71b06136c73b8a97084e465c6ca4d838bb219f47088a97084e360c2828487027a3872725ce4b027a36228d4c0710dc61f9438b86df0fea1cc412985d900a619ec33f8e3f224a087410c802d039207cc15482ad0252364a892c2530cfa099c13583370c1a44946e851a780e2094c033819100a6023c37187e50e2e1ddc2ec867b0cfe0e148d18e1504d207d40fb81c9002a0aa4156821b073236540508477025d468e0338053011e1b8c3f287770bb219f41a991a31ac202a4282850108ee0e441da83b3234b38742878e189ac301c437087f70d5e1b7c3fa870b00ce014c33d867f042e086c10e801f005a07246f1803b002e079c0678295022235828d1c35300e2014c04786e30fca1ddc2ec867d0cf619fc2b2839908ee1414054821b03921b9a8c8c0532321361612980670322014c04786e30fca1ddc2ec867d1c5638048d18e29152e109c8cb8d84a3471764029867d06a615941cc918508ee38b48d0c41d0a09467e71885d90cfa3a348cf90ff081a2a5c7498da120aa04e46ef519f9c420bfc3ad819100ce1764029867d011e1b7c3fa86cd1bfe3a0454b84271b42465e28280d3055a11dc1114dff8bb219f46ff83b507663a5c749841d0a1e14026ffc05300c200ec6ff4e318cfa176421585052332465c8ce8a97090e35fc718813d1b0946768cd8e771c5210346f88e7aa337104c2078e2b1be23a128ccc245049e38128cbc5d90856064403380530cf6023c37187e50eee1c5c8cb91991c52448c12b913ca33319f4215850508ee06440338a971afe38048c98d849aff19ec12b8d7ea247014c33d867f1c2238a403882572245465e33e85d90856141423b850100a619ec6fa835307320e442ad83b50766182412b91959c5a143c7184df59c5637c46fa519381a60ab411151918aca1b9a8c7c6810d0619ec33f842d0c1a187c5e685e11789398e3798e62a2d3014c74091691ce5463601b807aa317174c504517d80e6109433e867b07e2009c8be8604a31309bc83d90cca30b103402983532309461e029918587660e4a8bfc67d0cf645fa86dc22121b545f6039917ca30711dc09551818c1609ba8bfc07307e2113401380aaa2fb1134055517b8cfe01c433d8257043600c433e842507e145c62ad86e69beb014c74280bb1be937c620f867b04ae37c26fac3b31c2a093c6fa808f007645c28bccda11cc6034c169815ea2ef3a046e890ff082205cc6a446e98dd2023a8bacda1082a36523ecc67d0cf61f628b9c08f22e31b7c3fa86cd00c1363e0b68d8f1b7545b62d083e2a23f092c88f5169807a0ebc03051638fea1e3421a514782e626021ecc24b05a6004c00a815f07b20812888c4db175943fe8a38e8108263a32877c6df011d) (ReplayFast.packedGroup 6 0x95c6bf86090ab6448a2c2c5d102aa019c029867d0cf619fc71b8e3f032241fc2148d7f1c86388c6d78e052332073c5d68bb1224a023c2d18bab0dc219643fb85690dfa1ef40af87f901b603643ef4269885a055433e863d0c6a1a04341867b070a161430f82690de615f435a8b911c0a15941cbca7f196509a621686810d06161430f8269070a055403380530c7a18d43ad857d072e023c0c88e630d6a38da1cbc5d90cfa1b8c3f2877721f20e5a35ac60d1721161613483b302aa19f433d85d10d6a0bfc12c86050c12161c2c28c43065a310235ac2690bb219f435a81910a0a140423b85070ee51ad613483b300ce1764029867b197244cc04786df0dc21b8c3fa87f70fca1b3437e87770e2e1ad41698e091b3a4334030855b0552001c3048391014211dc08f812f1b15362603380532266023c37187e50eee1b843fb86fd03f605542ec867d0cfe36bc44d815f0196004c06983912306362265cccb91bb246641218e089bb332e413483b300ce014c33d808f000645ec12b913d1cd5000e0338053011e1b8c3f287170dc21fdc37e86df0fea1cc436681550cf638047128d9d00c2156c00180050bfe057c0f9860b060209ba65cce371c4645ec718476f9cae168465c46b582aa019c029905e84d30ecc1c2842d02aa18f431a86810d0610ac30f857d0ede09a40c88e631722183435a8e36972319f433d8cc11972178465a46b580a6381486b85650d7909a621581ad08561dbc35a81fb00ce014c04783850c6a18f42be842d0d021a0c30f83b317223824710842305a637641348d989723019c029808f0dc21fdc37e86df0fea1b340aa814f1b3a01842b280031cc642840af476f8eb61dbc37946b58d061a1433d80a9013a19fc0a7842d076610ac35a8217047a08740338053011e1b7c3fa86cd0f1a379c8988b911bfd44c61d9838507f610d430691688d6b0e1431a863d0afa1a04341861f0d6a38ca6f3ce051bce393c0e59190a1ef02a404e867b0cfe086c10b81c9043a43da895c2491c09435e2ec80a90cfe0ccc154809d21ae3812861c599171d39ee20f84291cf542de1a983daa0bf057c00180609cff013c0864e6b8dc61f943bb86e10fee1bf48c29187182e395a699cd33011d397e12490cc9c3b19f420585d90a02055487f8e7b07e6415428784431cce45dc73f83bb13590f661ec83da8eeb1dd46e5c7f70f050e5e02983b3072d3676029808f0dbe1fd43668061000a1b9a1cbc38507220e5c1a583531d2209a47464c1783220554033801306a6057c1698df482ab096c0aa4bc59cc61cee12c85d92255055639d81ad02a91cee39d8bc50cf6367411f86090aea305c1218e109b3b2f1439d8155177b1764029867b0cfe096419783330c0a182419a82a90c16156c2ba8c1722d638420aac73b0cfa17645e2850502aa395454b84871b1604f472f473b977a2f140aa806700a61cec73184171c1a1dbc3bb87e50dc6023c0c481ad0ef719f46ce473b977a19f42ec8bc50a02055433d8dc90ef6104c39d83b5075e42dc70e807307e209641ae860522fe39aa39dcbc5177a37243bd84130cfa176428284770a02055434286830e76096412b8e5b1c6e395c71283f720aa350411c8dcb088605cc11089328e7737242ec80530cf619fc30286090c16156c30c8e5b1c8e417c1978395066a1cea6e4c67b047e181430c8e190486391a3bdcbbd0cfa17645e2850508ee14040aa80530cf619fc6e483b51c3a096419786050c120cd4305855b0c32417c72383990e771dec137875f0e75417e1a583531d223a1270ece5b0a1e397a6e4cbbd0cfa17645e2850508ee019c0298dc91bb7023c36f86e30fea1f9436687771c3a0e426e4c1550cfa06246a282591b3b396c82a8dca977b0ecc207867d0bb22f1428085070a0a11dc0aa806700a61dcc731876f177a05646e4808e977b18d41c2863d0afa36745de47738766103c0298ddb047e096412b8e251c12073c21c839106960d4c7488e56887319ec3b987790fea1e9c3c6871b087207d4305855b0bfd376e207867b0c0a1824305855b1bb5383620b83850cfa176428284770a02014c706834b06a63a4413490b7072d3a4633e867b1cdf01cc1f84e0d882e19f42ec850508ee1404029839107320ed42b291a4977b105c5de8ddb872e417c21c4dc9882e376a5e2c155084e10ac5e281ad1ca92f160aa842b083a2f140d68e5a978b10ac20e86810d06187c0aa8e631b9209341d98423084e102c033814f00a618f431a867b0cfe15f470685a11bb2023c0ac8d991792176c5e24e0d8bb2014c72182692261376637187e50eee1b7c3fa878d0766014c33e8353230a0e442b284771c0a13f43068dd89b9310ac20e86810d06187c1d981551cc6108c213840b015202740a7863d0c6a19ec33f857d0d6a085c10e8b9102b236646cec565231e38126ccc67f177a2efa5c8c76f00ce014c8d18e430c1a431a3b7c24704a2381235ac0531c4638042b2913a82ab055412dc0b7017202ec33e90c282ab3674169825b02aa01cc33e867b08460fc41ae907f1cce0d2c0fd86850d0619fc71f86b51a9239ec03a822120aa08e46e88173125d1ad601e80530772018436787f70ede13941bb415582aa096c6ce840f050301cc33e867b08460fc41ae834b005e009c2ec850105a607ec17f86850d021a0c33f828107ee)) (q (ReplayFast.packedGroup 6 0x45b42ad834f09fe3942217c15501b21d6c2c280670cfa19ec33f82d3175a057c008820104423524217855d1c4110be06c858500ce0554169815f019619fc33e889b1762176402990cd220a0aa43b7812922f10f661cb80d90b0a019c02980030eb6023c37087f70f06055433e867b07b2396c72a8e0920fe395c21784ff1ca20d3c1ed442f811e1b843fb87830ab644bc37343d9872e360c1cb80d90b0a019c02980030eb6023c36f87f50e6209a40aa867d0cf619fc35686f100e20f6421780a10152156c37991a90ede32f42e98cc1218e166410e83a1006208623b7c67d0cf619fc2f085db1a6a2eb2379c06700a6023c36f87f50d9a1f647408c4109fe018473983a907760e9465c8e968de30e5c0018e330dde0f546c246ad8cfa1a04341867b1c5a187c749842f0ab644fc5c8442f80e2023c36f87f50e6219ec33f8d330dce0aa40e4915f0432087413343d980e209a433d867f07b10e5e06c858500ce014c001875b011e1b8c3f287170dc21fdc39086fd0dbe1fd4366826902aa0e1421783970d5a0b4c70486f11cc51ab631a863d0afa0554033867d0cf619fc5d68bb1113e057c5d58011019e17841008d7922d20874110804f149235521cbc635000618f41c2857d0eb603642c2826902aa019c029867d0cf619fc1cb8e091c4a398c038856519661b9c65b81c90baa168e10c821d218d0e5e0aa80d9000610bc2c2806700a61d6c04786e30fca1ddc1cb8e211c02383405484191ac20d4c70a439782aa036400186350c7a0e142be858500ce014c3ad808f0dc61f9438b86df0fea1cc4134867b0cfe168c03883970c16431c137821d22be086415481c903e50e5e31a863d070a15f40aa867d0cf61ab42b2839717211ab60aa80d9085e0e140338053011e1b843fb87830dbe1fd4366916907e642dc74645a3870a19f433f8e330d5a15945d58315196d0f6610d83d9042d10be31a863d070a15f433e86810d0619ec70c861f1d2615941cb8cb4800703642c280670cf6000c73d842f2266168c3798e09039e449435a46f380ce014c04786e10fee1c8437e80d91cf609a40aa867d0cfe0b4c5d8815f0022080410f8de300a6023c37187e50e2e1b7c3fa87310cf64334892830d21c1168e06c858500ce014c2179133011e1b8c3f287170dbe1fd439880031cf609a40aa867b1c32396c0e790cd224a0aa42ff915f230110be06c8585000639ec2178e551afe3892217c42f01b216140018e7b04d2019c0298245011e1b8c3f287170b461bbc700861900ce014c04786e10fee1e0c06c8e7b02aa19ec2ff912f224916160c881890ef5000e0018585226609a40aa806700a6023c37087f70dfa1c843798e0905a6057c008915d04011bce37187e50e2e107c029867b220a156c35ac6190bfd1616899826901b2386472d81cf03221f7c10f8df8800709a406c815500ce014c217841f1be237247128191011e000c37083af0fee389c37e878307e6305c1ed8df4885f09a406c867b0cfe38647168e5b049e01c412b821b042e06441ecc1c9043a1f7a134c269035a09a406c90bb1c8d09a606c8e4704d238fc20d86f284d338dc0c8806700a609a47278253011e1b8c3f2877701b2393c723841d1c1909a606c8e47083e38dc0c8815500ce014c8cc808f0dc21fdc37e87210f0610bc71f82691afe0f64711442f9c6e064406c8e4702aa019c6f88e231b5e36240af83af0196033c71d8e7f1acd03660aa85d90cfa190431a867b0cfe0364205808d081e104420687d9177a10bc83f8a971cae38542c28e30885f10bc208840f081a1f6420581550cfa19ec33f8e551cee01cc1f8917b223e0d741698e670772430a217c411081e10343ec840b02aa176433e86410c6a19ec33f860504ae1bbc217907f152e395c70a85858582365416982ad160910be206840f08221f6433d840b0c0a095c37785ff02aa19f433f8e5505a62ebc217858d171d09a633e867b224d036606c81ad14fe1dcc21686810d06036430f826902aa176433e87bd0d6a06440c785848d6b03643ad8773085a1a04341861f04d2055403380530cf619fc6988e631c121dbc30686b500e2156c86386e7043a43ea698c0d90eb6019c029808f0dbe1fd43988773085a1a04341861f02aa19f433f8d310c1a33045d78d35860e09ba698c0d90eb6019c029808f0dbe1fd4366815504d210b434086830c3e1dcc3de805d14fe1f647108c4100c20ea41de83b91d2e39cc1ad839f197311dc24790c51b4131060338053011e1b843fb878302aa001c1ed476f8cfa19ec7318e551c4a183483f876e94ff1dcc21686810d06036430f826902aa109c3de47df80ce014c04786e30fca1c5c0aa90c903e60aa48af47bd8c7a18d4740857d0d691dce1348e3f084e1bce2ec867d0a0a12542438e4a81b309a406c86f308562ef469a82431afe3842379ce3f085235fc5de912b1c45036613485d90cfa10ac06c8191031e39542c2d12d1b15036613485850856019c029867b01b239547048d7f048638940e791250bfe182c69890c681b309a42c285d102aa019c029867d0cf619fc122808f0dc21fdc37e86f305a62eb45d8815f0022036c06c8773175614b432c8569221a1ef23b9c575224a3842379c06700a609a42c28245011e1b8c3f287170856168c714800300ba15d41d483b907420d6c71345a38cf6) (q (ReplayFast.packedGroup 6 0x33dc1568b0f060e2dca35ac0030cfa41546908057082a066c54b8d19038a0d4c2b283930a260ec469245858cfa41548cc819100ce0cd41eb84150b4615760018d05220e348402b826d811e18346e14269840246640c880670d0a190431a86810cf619fc1a48269013202942ae8e151c863a346ea8057066e02f40d282c11b2a22ec1568aff164e0b4c2f385d51c5645bc136455d84d20694320863505821a0434283490ab909a60018d1d040209a42d185850bb3000c67e455d89b615722c2d199000634141eb819100ce02f402b8415011e1b8c3f28777066e000c33e85850a0a11dc8628cf7152e446c68c458580e2000c33d867f0152107410b821d221d0f5e0018d2883eb015c0fa42698d021a141a4820104d2000c33d867f1a52342467e85a105a64582134c67d0cf619fc3798daf22210806134867b0402095c54842698d061a1433d820100e2095c33f8217043608f413480c3004a41aa134c2010cf601c412b867f042e08740fd91990322019c00182691a1a000c6828cfd2282015c19b90c884030804053867b014a2a3a100c0031a3a19f410090550006341434086850692080420f91990cfa1404282850708ee16142ec82d30b46143c001867d0cf619fc67e8d2522820cdc5c18b7b07ae43141fe844319ee34545bb8a97075a34622ecc0031a11161602b86850d0608e42c285a3000619fc67e90db19dd168e0018d0c8b0b0644033867d0cf6388c69d8dc502e602cc19b81b91342266438483d7123910e6372808e840346640c88067000634146908d091a1a015c060840d05a6073c04786e10fee1c84100821f1a010fc602083d9816245521cbc41d0155096e341840482df418c03d408792ca0c344bf40038b0a021c039825b010a02240b780030bb219f433d867f1b4e36b41ec8da904aa0cbc199821b066a0aa4018839707e10f660018dad1b4e021c0b781ad04b60214044816f0bb219ec33f8259084a0cbc1998605066a0aa43058154810f161404343198f9e1baa043c25b010a02240b780030bb2014c33d867f1b4e36b40438071217a095410d821d065e0ccc0e490f0810f000c6da825b010a02240b785d90cf619fc3778da904b20cbc199833505520554043860b0e36181430087a7083e10a42ad87791b6e46146d9425b8b0a096c0b780031b4e36b412184390359096e12d85d90632434c00191351b4d0c662c2816f05fe000c6d68db51b4e0c6420a8bc48633000c6da806b02de1764029867f011e1b4437186ef1b521f9412c871719760cca0b7c00321da19ec33e831920fe000c2ec805302de021404584230a0a3a44378847706960d74873848b1b6236cc69f803d07b201820b7c67b0cfa0c6483f80730006176433f85a31b66439c0b780df0df9168e18c8585233210e41ea800300a636ec6d68da7195e105c05c84231d220d746d883af1b3a1af400681f4887319ec33e907f00061764029842522f63a44017835d209a36c46d68db31b4e44246d4803d075e02e403086cd0fea1b7c389808f220a103c2ad86b51b6d0c6621c875b0632161400185d91b761bbc6d68db51b66369c03584150b46064c54b8d7a8b4702e4038800302da014c33d867f011e1b8c3f287170e7635ec1568d3303e6174c0e485a28e77176454b46f39c86388c2d08e4e863310e43ad8585070a18d431e857d21fe000c33e86810d0636ec6d68db51b4e1594379818d1b46415430f8db71b32183418c8ce08de7159403580031b5a02e402986e70396369221cc4390856176486986f28dfb364c09a8d6e8de7000c2ec867d1b66141424a84871af604f46dc44398b0a10e2378c5d90cfa18d431f8193031a35f428285010a26126221cc42b000636d41a98413000636b412280b90bb21a1433e86410c6a1a046d38d4504ae36a40e785050a0210e46dc848b0a1e13142898d7b058236dc1a48da3055a0ecc19b8b12887319f42ec85010a0e141423b800300a60ed41c884391b6e41540a28da28ddf000c6c746ad80d2088a2c2c5d921a510be04791630dbd0f661c882818f0e1b32001c25b000503661b98c728007036400181ac82ab014c8c440038006036433d840b04b22a3a06cc5850006102c2ec867d01b2055472a850520aa125424388a482ab03642c2842f07b205542ec86850cfa190431a86810cfe0b4c82a83490aba2dec1608337152e374206cc58507b2000c20580d902aa176433e84130502395c280877b07ee0fcc28784431a8234fc0b989ac8503000c06c82811d1116161ec80d902aa176433e86410c6a19fc72d82d31c3216148a29157055a0b0458245858006036420982811d0910be71b80d91c8e0f640aa85d90d0a19f432086350d0210bc71f9055152e0d24160855da2be4542217c00301b2104c1408e4287b3000c20580d902aa1764342867d0c8218d4340867b07b210bc2ae8585082e105482a8e1d069243f483f8a970582395c19b91508b0b176433e850120aa143c6ef81451d2d157600180d90cfa19ec7498417082a387483f8e84885f44a472743d9800609a471283d90dde0f5471843d9a23e466a134c40b22f635fc8ce4003800609a40d6439780a643da134c73b000703642c2826902aa019c029867d0cf6000c3ad808f0dbe1b8437187f50fee1f9439886fd0e421e0c38b839707b210bc72d8e551c12398c83f8e57220a) (ReplayFast.packedGroup 6 0xac615886230571381612182471f0138061548199868606648a583309bff16841ee4df9816a18346e8c0411ba137d601b80789be301c412a80aa9bdb17042db4de787e63caa6f1c6af0d9d377e29e86690c91376617c85cf00fe08e2380c24104ce1c046ac4dd58b9615626e8c22500f6372688c826a9b8b18341374dc3833a03940984db9890e36de21383a49b1710846c54db19ea6121c7a64329833e0b9412a83289b5f169c6d6c2ff03f60b9a3b2d08d0ec9369618a90b29b4714942a64da18ebe1eba6ccc6a10d25045606f8168821f045400e810e9b2b175434b4d9384aa0cc25d7c64b0d3a2eba6c7c5bd0d25362e1b183a09b131d1c14c4d8586e6152a6c1c28320f1238e1b690869087238c4214d7f860e0b626bdc6510a6a0fb46bd85b49afb1a8c3494d7b8ba21a526bcc273061a0ad26b7c2f70d25359e22190869ac30fb42704d55841e0bb22d4c5d50b51352603f84049a8b14d42da4d418c9a1dba69fc36d0a9534ee29c8537006534d617a869291c713b44714d3395f20cea698c261045534a610785b69a4b083c1734d2184ea0b6a68ec06b00d2345268cc7eb0f8d345629385aa9a23015c3bc913921be450c00681f49a1b01ac20a87809a1301b406180aa9a0b0d6c1e2839e9a030e4c140c28100c10e5e0cd80c7072d33f629d85b499f3091419b88050dc20c6a67bccf7203a0eec80c4cf7875e0ed480d4cf3804605aa677c19d01ca05a2670c5cf080d2dee1ad849516f52e3e2df8b8e8fef087c0e687f699831b34030475b807601822bdc5430eb515e62bc857b0c910d9e05281bc86cb0d9c1b2864887af42741c8424b80d2092c16983d6997b442c1024cbba1aa07d265cc41b074132d686a81f29967109c1d34caf878e0e82620c05b034602aa60bc5c10b7522ee12481cf00d2015c8a188050ac61c9c45d458580b616125e2c5250aa12ef6198828920f10c8e19180aa975f171c3494b91834e2e42302c6070c0a14ec2dd4bad869a0e422fbc5f701550d7e1af8382975710ac5244b9184b241aa5c7c5350b752e0e2de85ba96f7109c1cf4a9f84ea0b5254cc41b073d2a5e14c873f0ec60ce2548c61d0c361a4a547c4e10a0929fe04a8093065d292612c8606924b0d6c1d349218552088a48ec1cf21ea1c7c45dc1f3040a0aa41688328914b10a41ad83a0913f066454f47fd8c9e192c16747f9866a071211bc1a30eb908ce11b869104651fde1208a9904051fd62e086928fdb122c09743618ed20cea1afc36106be192203bc0b30082089403b47e58ac607ca3f1d13707250026035800880ef019403b416f80ca05ba373c0570dcd1f8602b8d328fbb195c6f647db80ba41d20aac24302a91af602c86bc8fa3091488947cf849e43123e4c40f230d1f0e032918c8f83092488e406180a601820adc06702b507ce02b81f280f7019403d420380d2080a0aec06702b9057e033815e872b01641ca439380b20e4a1eec06b07b90e4602c8390873301641cc41f980ae07e20fbc05703ed048e02a812287b701ac1ed43df80d60f7a1f0c06b07c101e60328078840b01a410243e380d60f8a3dfc7ed0fc11ece3f687be8f3f1fb43cf477d8fda1df23a6c7ed0e991bde3f686f68f5b1fb43d947298ff21ca2382c7f90e091ace3f286b28e1f1f9438747818fea43ba355c7f50d551dae3fa87808ed31dac3b447598ed61d623a3c76b0e8d1cbe3b5872e8e0f1dac38347ab8f5a1eaa3ccc7ad0f311eee3ed87c88f6b1f6c3e0477f8fb61dfa3d3c7db0f691e563fe87948f4b1ff43e1475f8ffa1eea277c75f09dd11763af845c8f231d7c3c847a38f4e1f42388c7a70e211e4e3e787928d7f1f3c35f47098f9e1c22357c7f70d5d1c363fb870c8c571f8c31547958fba18aa277c7a509dd1e4e3d184ee88bb1e5422e46bf8f26117200bc6bf002d1aee35d80168d6f1adc00b46b38d66005a357c6af002d1aae355801691370b4c0c8824b06351f7e02b8e5e8fb3031c83342a78c9e0a9a2dbc67b0b6d086e038821a842701c4109421580e2085210bc071042d0866038821885d319fc17445bb8cf616ea270c67d09c10e8602e83a08253016c094412f80b604ba098c05b0261020e0368082825b016c096412b80b604aa2acc64d0ab116e633d85b88b6b19ec2da42ef8cfe0bba175c67f05d50b9e33f82e681db01bc076416b80de05aa0b4c06f02d10e8e02e83a2874b01741d2439f80ba0e7a3dec36320e1000e0018d248f17000c68e4783800634623bdc0031a091dde0018cf68ee7000c679476f8b961a4a0cbc05b032e04a23aec05b21c91d6e2a080328e43016c390473b845a1cb63a187258fb61cb2390c1a502511c6e17c82348e2f0bec389c5cf04691c0e12280bd066e099a380d1170e411bf62e784008df7030c37746f3a0ae0be40de46f18a361142377c19b0a2606fa1d3c05d074d1bae28981c08dcb1404281845f09c11b8e39287008dc31e9c3ae46df8e061c6a368c75f0f151ad63fa86fa811f440c0474681802e248438d4585832e02aa2aec35b07050f5e4928204811f023c134c00319f1023e047820084b7095c304420180063442047c0031a3a000c68280670322466410082690cfa415434086830c3e16141eb84150b46157402b84150cfa415400186410c6a19fc8838d21011e183437187e50eee096c06186b50582))))) (q (q (q (ReplayFast.packedGroup 6 0xea402e822109a63c4247bc507225921963218637093108861d4912509a6028c04883a90c360884228906b224a44fc78a8ef30aca162488e422188624494110913f1e25186e1d4912509a6186c21883a910ca0ebc1da890d09d219d43f487f10e7e1eac28684e322763d1c702906b11ee37ec14f8a91054a21d247bc1a900b623dc09c8fc71f9e0fcc20b85651f9643f41a983db1e9f372c38a4f4982723f02702c05b1c093d1e051809100b61144702c1391f99243643283b508620ea40518091121a114402d8fcd013e024409c81bf1fdd243643283b5075e10c41d49125004e00642c48919121a44f481a906b206d24361da8565224623da432d125227e017443291231fd5219602e805b02723f22110c3a904411ea635290c48efb1cfc14f461b88620ea489280a30122017430d8f9908a244fc7028591121a21943d4877d077e0dcc476486580ba016c4328f4c9c0b017402d8f4d0cea1fc43d588658272143230dc431076a44ec1d483af038e070c7d18221a24a134a0e3c027003219341c18d6a8387028c04884510c3a182c835861b10ca3de47cb8f87082e070c1108f9307ee43147938065038e38141128f7084433de42b28251082e028c04884510c16186c050802506a617bc2cf85a11f0634d410a41c39ef23e5c2b28251082e182c050802503863e4c1a985ef0b3e168410d8f8283873de47c380b91f2e094430580a1004a0fdc5488f2700ca070c1098f830442336460a87c290cb182c1f983fd15223d3c4328f491e563e8403284171e8d3d267a7806b08263d1e0e191231e91070e04f809100a2008c10e82f902d2070c7028f631e463e2c7ac803704a20f62702c05b00a202e412190c704d61ccc36c87c31e36062c78b4865813e024402d805100463ddc7a38f7b1e3e02e47028413006e219410e82f902de05a40e1818f03163f42432cf811ef6028401282130b723dd411085a110c93d3e04f809100b6014417a82f103863d247af8f771e8e3dec78f80b7031638140358413006e05bc1ec82211eae0b8c7ba4f4980b63d247aa81391ed93d2602d8f491ece04e47a74f498aca094420b80a100b600941a985ef0b3e168410a8f4902723d82896d125227d10c621883bd0752449489184d3225936c609f81391b61457602e805b1f6204d47b2515ba19a19d28abc6510d2945561f685b4a27f12f425888ec91cf137c679443180ba10c404f80910a1606fc76f4431886244fc4735151868607128a5c1cb220d239e27488e68eeb0d4c719877507b5452618390aea27f449489f83ab07660ec478691478752134a8a2c35307b533ce04f8cf2a27f009c00c83a9227b16441c1433f8142027c19f8330a277028c04f867d0a0144d6292854aa0bf417c33a513383c2154a892c6792249340600a80051a0144c622a90a49f23017489883b307723e42898c05d1d620eac757512f804e00642ab8382a25b017402d83b31f9204e47f54a9784e62a5a895cd891b4544a68a4826aa24f3ee477681391fc123de02d8ef31f7a04e47f148c580b6231476081431e8d231609e81371d5112a625488f7097e2302254c4a9095a2312842c6590bb64212892c0a3013e017402d85030a02199422f8498a1b3008c00c810c824707e486c81228c37028c048861aa247027c04881bea23f2a4422848b7916e0c3448d511d89d2238288dc30d213e446619c91178ed2201a889c73f0535444609c813f1ea1443e14482c0a0d7028c048906aa20f090c37346bd8d7a07d284dc18f0322426a882c28921ff0bd417450fd83961dc612881f486ef10341ed83770ee21e1287dc42907411e2604b80950c1117be1ee85ef0f461e2287cc18f01a6048a87bc0c3010543c60c98122a1df34cc33a50ed974613b44c650e789da2d02872d0e109ca139c4e450e198de13b44f347a58f4a1cf286dd0db01fa040c4e150db92b203fc56f50d78d46112429050d3a1a62054081882aa1a703fc07e8874a19b1fa43d8854aa18b19fc1788692a1871a9c83b50bd86e642ee293854aa16f0fb420350b38ba614b42d250a1861a0cea3ebc7ad0fad424e293854d1b1336243dc508f80da01c41194cbb9976018283ac79d08f941c61a986b8a0d71864228461b8c361142833d0490d2d40660398071171e01b4015801b0b824062831c5d10d2d417e3f4873f10cd415e25d8103215539fe2e38e7ea033101c202844307053a5e2a68e938f4e1d0a746c7e90ce13a2617c8e7380da01c47394e8584e603f414d45f3882a17cc3d188049d030c541964e7f80e601b4224840490f339fc07f80fd10f139fe40c8103105d39ee33190928f371d1c3cd456f8ade192273bc2fb047539ce2e482389cd71eec3ab4e678a4e1532098c48b0261396e32b8e5a9cc73e3c0bb8f3e9cbf423c4004e579cae0ad272dc2b50ce6395e36487f29adf193c6b74e5588be1382728c65704f60c0484d4e4f82ee3cea725c6210c4a11ea723c1d703b21922721c64903b241e271fc0690482201271dc5130a0538de02b81cb0d5532be1ad8cae9c6710541a98565073138c605980bd1d3938b60e581e69c57196434b43f987f21a4a714c42907491fee3fd87e69c4f13946614e258aa6388e82786709c43149c2a84e1d9a32169a70cc6111c2b1b143f74e119a664112706cf2f027a3c5a704c6d1002d0ae606380c31e59) (ReplayFast.packedGroup 6 0x2602d83a900261bbc066800902b60ed401c83af07663ef47e38fcd07fa3cdc7e080af067e41ac7e785651f721f3460a90fc867f016c00480cd0dde004c0ad83b507663f3428b81d3827e3ed20adc05b1da20ec476788db00b63b4428b81411d79002602d80cd0dde027c048833f0012056c0e981bf1d79074e1d483af03a6016c3bb80a30122447c1d9805b013e02440df8fb282b7004c09f80cd00b6002419f801302b63b3c218817f106d056e02d8cf50eee3a82004c33f019a1bbc00983a90146027c02d912302b60db41d7804712023b0475e906b1d8a3b4c05e8243082e0d1c1c483f71d763b3406781710312002426a8500868f016c7608ec504863af428e869100a23a6c20383d911ce3aea0adc33f2246016c06686ef002602840288025068e3b0475e851d1d920ffc76783fd07e63a6c766803f02fa104c1a980b10dae1ad43b583db07ba13542cf8cf31d76033c0c483d902b60924168821b1d850ffe066805b002610c41ff8e9b07123aec0b8883687ff3a8c0094347a246016c07883b307fe00e402d83a9014602442288eb30c160d1c1fe813f1f563ccc0578fad1f5208941218dc90f990d1e02d8eb3027e3eba0e9c05b03a6363219fc50f019a1bbc1d48483225e016c06683a90eee1bbc24181d300261444349833f05f6434a19fc0cd068e0ea4377848300b63b3c0098ec51d823afc0e580450182009c00c833f1d3608941c187cd0a8e155e36d870f03d51476050805b004a01a403280671d863a6c75d823105c6084a1a3c3a90dde0334241805b002603c401c83b3068e0ffe8888fb2868f19e402d8fbb03a614747db81cb1f7e02e412183470b8e155c2ce83ff0ab63cd40fa8c150f990d1e02d8777068d120e02d8901075e0ecc7e240cd9d562414773850f0026241406681331dce144c48140cd802604cc1d485d9120a074c0668679013e0244269851d225e1f92066c0cd0dde004c02881351db23b8c1fe8e9d1db600fc71884828bb3203c2ec43f98d961a52066c01302660ea4482906d07f21bbc48280130a2603323f2ce4b0d2503361d98e9d07f63b641d48679099e11dc06644898e2a07ca1fcc90507f2004a241ced70396090c3e6807b0db6046c3f243f980ea0ea40e9802700320e0c7708ee70cf215542678511004e028c74883f90906122432482a121a53b9e1d4906c9dc310b41d4912f0809033620780cd014602840288ee100d60d4c76b80450396005c84e86d11c660e641ee8ee70ab6167c3044efb8a321a4a76fcd590e4e38fa194c2a906513ad624186489d5f05f40b88f389d5704d40094905802604d400981371d55236e89288db096212dc4824eab8026027c04881331dca3ad40de4cd98e2207aa377c6ef0026336409a805d00b6050c7e446ef8dde3aaa1a3c693068e3aba76ec26106793ad616490d29d67146c8914eaf813e02440de4eab80263aac078915d19b13aae009813f19b110c628384309d53137c0b54ea388623a8a1c4c09f0122008c00c838901053a8e0be88369d430ea40518091223d336602e801300b63b2c7508cd8816305f405880789d4301747508f110ddf02443774ea180ba016c09b8eca91b7236c25e88ec85bf027c01182df02d1392e1a381bc99b304cc76f490380ba3b7477183ab1dbd240602d8ec907563b3a360c2a90fc110de360843691fb072c0f948fb83fa410247bc5db0ad11b1e36386749117176c1868e2a901f028c05080271d2243a4047477387663e8a30dce79077239922b3c1cf0dcd15860f0829f1d26154a268c24919b112a60fd904087e3412c84f43bf8ff62ab21c4c2f502d10d5e386873286ab0eb477d407b8486072c112807a867f024400c808280f705bc03d83890db6158c0fa42af85f208f2110c65722ca42520e9c027003219341c141c79c9615a2009d0d90025071646d84ed106d070e335910e81af1fa439f90948027035c009805d1d62016c7a6809f012204e40df8f6481af004c02e8eb101ae3e641de8f9b00b63d3428981391ec9035e02e80131d62016c7a680d70a1e04f47cd40d78442004c21683a901460244892890508a216442c489011206035c25b88da81af449448286530cde1fbc3bf83bf06e6236a009c013075e08841d480d7038a071c3b981c2838b0ecc04f809100b63d447be81391ed207141a182c51f1a0ab444540d780260ed41d9805b01ae3e8c28991111ed1035e02d850f0a2e3d4c09c8f6a8027004c06b9125098e3adc1d883ad055e3ad40e98eae81af088400980d707620eb475a8eaf055e074c261890483a7014427888fd07e63a947598ea707fa33cc03584131d320fc475140d788ee3aa402d8ea119e21dcc1d48eb70c3613c447e850f0a223a9475a818b017e3e4420782af225e33cc3498ea300ce034c3e782231d5a0aa419f40138752004c89284a909a23ada009cea900b63a8447e8ea5031604ec75b850f1d6a3e4420780bf0cf2004c1c581d3055e035c032806b1d320fec75942af9d52090c75541d39d52072c75340d783161b9a06ac1d303a21e52009cea900b63a84028880f11f60abc47b824f055a450c11191390026035406b83990ace158470242af8aca09448a191390732004c1ab835504460abc1558e058cde24363ca87e691fb144c28b8eb707623ad247bc32d11f9186e8a38eb6844323dc28391250c36)) (q (ReplayFast.packedGroup 6 0x4466130911894fb29f42728a6aa35f09cc081829aa35b0f5420151ab89c613a45344dc59b8a3abe29385a6845b0784757822c9c8719fc721912c8e5f1cbc3dc51a99ef2469e7498e66a34b09cc849c1e12125468e1309043233f466419c46f58eca0a6a223c73f0de910f621e8446a33b012c08844a58caa12928cdc0970a0512fe25f8c36a3331b143b3519785fe07ec60a50b587aa42d28cac4610c91457e2ea915ea3270f541b68400a32317547704d93a0f2364c174518f84c218428c6c103053d46262ea826122bd461e3f787b50ad5460e0e686b30e4635628c0d0eb0d6d45fe2ea860e8d8709843614e1d9c3a19c2622c65d0d2d12d625a84b918890d1e32e83468d8f1b1c23a517d84e6195c1594c3b8ca62bda253c3e50801129629685d31f7d127661d849d094e1292650d17105cd30ee8be8c3b194145f662c8c7d095630b261dc4a1096e30ea650cc45093e3282252cc63094a30da8bdc6510cae194c5b551798a5a174c2d3517785d20bac0389170a2eb01bc03882eaa2e30a3c1488032a2df195c32a8b169ec33d84203516d84c20ce28b5c651215545a62ea91569b5f14b42f08daf1c55458e88c8696a2c30c7c144812b0581457e70c8aaca2bb2ab43f390491f99451e10f86109d5f3abc3954c7998f213a427589c698f331e427689f0a2830784328913f9f5a2ab289ec6231b1144ee2e48d348e8303f40d88740a25f14b4666512da0f20ba412a821495df44b44ab84e715dd44b627184eb12a9449632282e6a247413c337511f8a7e076a88ec289064a0b9a888c0bd2295443e18683f10a120cec88b909e87e30c341f89044a21331b427389c6a1d3139c56d50cd8bc23dd486e8e2aa14f17242ec46c38d8619c284bcbdf09ce2652835cc7109ce272a826c5d10c3d412e63984e7139940de63484e713853fbe14482ee98cf319c27384e313812a5e1868a9698cf319c27589be9c47388c85d4fdb89da26727e8c4ed13fd277e27689de9f9f040c7b14fcd8bc2196434a4e0584e638124efc4e909ca277a7e5c21505cd2ef60b58bbd05d53efe1c584ab1f7d3f1e27489709f7f3efc3394fc58ebe1f9a7dfc7ef0f6a15a27ddc1e10a4a3a5e74b8f789f6f149432990509f6709cc33087949f5f13ac63e4fad8fd21cfc14c862720a13e86749829e9f3313ac56e4f9389d631fa7c8c4e913ed3e362748c069f1713a44fa4f8789d2266a7c1c599129d3e0627489569efb194c3384f7b83c23de613982989b330bc46cc4f7783c20a7a7bac52d0bc216927b8c2f105120c7c1744741861a1d022a2c65517ed0dae1b585449edb19fc1448dde86c30d844034bbd82d62ef27b4c289064e0b9a69ac67f1a693d9e333857c9ec71df43394f619cde106420440a7814e0cc27acc2f91b313d5e3e387ad217501ee059807a9eab0c047084f518012233a7a3c30d1c213ce600488ca9e6b055c6904f33805e0084088429d84e60a72223c44701553b9e325869f0d253b8e2308032917322e43374ee18cba0c3434b4edb88921a8c30f4ed9885a183a066c52d0ca6033276bc307155a424454f4ed390ce429c5564ecf884a095c10d80311cdd2416329890521653b367618db59b6a2002764c19d01ca05aa3a0c74121293b0e32c85db0d293afe64985db19153abe846829e989717542f08c4a9d5717542f08c8c894f129c25e8c288efb1df43f44ea988c61922751c3070d2d36663258d989d43348484b91209c77174c64847fb8ff619ca718c38b0ad116b629685e10b59313e2ea83f88ddf1bbc6274e2da09236ca6e4c5d52171035e06b90449b8b1eec40186969b770e042ac4db58fd62ab26d9c5db1c5536c60ca80aa917f002443848278012209a259cd190b5112c600488be893b12c4259849d187936a618a90c11b4f339c34b4da58f7642ca6bdc5db1d0124863288657156123de0a28db08bdf10542f748378cba36923e8c5c11af5092e0c8824a8f9b196447b4377869e0dda3e1c0c11b89055605c81548f17195441b43898b860e223c1c0410f991dee01d8e2c80f302d403c4777833638ea2d1c0bd0fa110c60d0843081630684754403f807e02c2134c0b91c6102be186909e814302bc3e1402780ce19ec33e806b1b6a41fc6d980691b52369c8bd8dbb0c7a18d46e440258cfe009433d80a10436008c04f904d2212016c3bb826901a601743c180270cfa028c737878b0826168c3bd82430a0a11dc0c7808f21d245044908332982b0a0c60a4d458b7e351274ec5890b320e8274dce4f1141398e2b286bc9c9f019c0348d209c9710ac12b80aa9b9315942be88429b1b109c2438d049a0307841164cf38fd619c2626c4ed102d312643d84e510ed305617982e6921b00740178382920b346433949038c26385433a490181721af2473c28305e60ba246dc42504ae16cc30146bd9a021af241bc4a108aa11fa407ce631fb51f967578e4f1fa51f5e32f86550cb6338a3b8c6ef189a174c62846ef8bb6175462446cb8aa61f5c30846b58396093c0f9411583420452300c53f00650fe632883f88bff0d6c54c45d98d4a187a28ec33306620bc483c44838aea43ea218c42309be14021ffc5c10a820fac2da43d98bfe02a43004389841e08d21a3c5db0d2e20043a687b30566189c2b5433f809a020a0adc6530a4a433433840cd921a19c2009c5650ee1) (q (ReplayFast.packedGroup 6 0x1b643c152a18892100294fc5f519f934e603882571a714a7612781f69703306c5c08315163d398e20b8e62a537063405f86e8a52f095c10d43a588360e92453d0410602229a3cfc74d0f3e0ad4314847e9e93445c8504709834a14120b9cf2f1eba05cc7b546139c2a184a2abc041044a155c3c141b983721c2439b4ec59d8a05147a44ec5a52e3b1294cd0f302b94a5e09d8efca52b034c0ae4e479c8e084a949c79108654a4613d82d6a51f288c4338a4c82d306840b4528d834a04ba136c24704d91c060e6821f0e0143260348241043e4322945c55b039607d2829c1a520a5488e072922286c710841b183a6a50f34441c9800f801e1b9e00a86e693ef27dc60481b3134d27de0db81b113ed49de2df9276a50b015402b82b68e37172438d527f81ba04b289fc1a3025d44f608191129f5b3eb4310913c9f5b3eb43385129817244a403049f588b61aba4cdc2f3054d25c632985e10d29255e4cd927f12ae27bc4b885c71d9a27ca4abc99b12e2162c4fa86510592255c2e589ed227e173c49d5283862a0efa940c7b5100525c64cd82cd12e227b42c889f32502176c2c189eea503266c940928b13e925c64cd897113ea1944942893a92e3266c94389f325021fbc3f4875305f208d40fd928913e20e244c38971153e4a0a4b8c99b062a0b144b8528b8fce41248ab52898baa495a943d2810fd21ec42cc89af13ea16244f7928712760b244ab82f90ea608d40fd82c512e24a2418a89870712270485e89f0a5130cb454f85e1130e0e244f8528793ea1944942d13f25070b244ab5281955a49fe16689f4a4fb36cc8ac8da2a4af1eec92b527b85f21a941a44901848624025ffcbff09d22f8a72fc65d1cbe427a8b9c05322e549e620983530721085e067818902b9076610b821303b216d21a2c0e501610d061a283410d2549de29a85b6a4cf499c3b1527581720182181c303067149ce2c6888ca4e314ec633526fa132219a936d117242d49ae274882aa4d307c42b547e3882e072c3f152678ea6497a932d2610389498e0839094a4c313a4275882aa4bf09d416b4e159c2a19c292ec1330675330601d8e371981378e6f18060a4b709ec18082b2a4b31f1492bceaf24ab07ec11a4d2585ea3492694cc67041e4492633c5c31a511a060e586810d691f0e12387c293bf277c63352538b9e36ea767c5b31d9d0e2617a83888f0702cc3c150b78b8242da03dc05900f517ce03585f2a137062484d4cf9831a33e248ec249123944de2b28e33226e07da3f1c5650fc6004a928c1b112ed493e0838866a49b1744307524b85f61a4a69cc0c71a7149266998670a487490c4bb524784ea491607e90aaa48713b459f46f58dea485a920c06d00e6101a91fc06f00e6138291ecd8b19721002904d203241148ee037807301321b92656c6390c7603ba24fccad18aa127c64e523997aa17845eb52378a720a2c0ed52198a72076a088c04f022147a690c8c26a32b19ac8ca47d78fae47a23c4c7890c3d48d62fc861ea46717e42db422983fa08a28ebd1d7094212dc5e947a58f4a169a918c38b195948be10f83389d53199c754521f80e6487a916c1a705d148ae1868307144d48a618382d6a44f1074281522586022ac2911c19d025501e60218078a44306740728128a43f0d7401941d383a63dac75b81391ea5074e90f81d31da1487e09981351dc9487612a821a9d233a4404751bd812646f2304c2590c11486e21383a0a417482c5504d798cba35e290ccbcf06022dd290bc307067548561f484009caf194472b90a2a3f347e47c74b118cd2480c32444bf962212fa909c30716013e367c68beaa4230c045e4520f86b64812906c0e90c91482e67481fd179d48263358ea8a40f16ec2fc8212a40b0a141438032a4070a2c146803298fb12ec2608c2c897f2e1c18a8b24896b12d425f8c7ca3c32f1c2f08bc0a3ab47548f0520188ae42928ffcba722422ba28fecbed09ca2ff25c6c4b7171947e68fc8fc2a3f70c1c16a51f9826a3c128fbcb79062a2c52588c30d060e2c428facb45174e41045f651f3860e0b54673869aa3e31d3440051ef860e2252070c0e101c61922125c1cf049547b61838db2a3d712dc57451e98ca632a261dc671155a30ea8f3caa5062a2aca8f2cdb522ad0c8e18690b886430c8419151e3a3ca12e48f151e598ca12b461c51e1a3c22faa8eac4bb23a9478e2518c3e9b5b36b46ca51d9897647628eac4af17b930f68ea84b9094630f28f0c4a317e9477e186832c88df19442378e22a3bb12ec2618a60a3b712ec2578a66a3b312bc62f51d797a212ac5ee51d598c612b461b47218e4212628e9c3af02914746328865716e5473e1ad83a2a39b149c2d251cb88860f4a6d6cdad1d5d47261868338a38f175470c90a2a38b115c84451c386da056a718c5d31c612a7654e81e115f51b2e1b986caa10342047fb516384c2458a8e0d1170d2d46fe18683611dc146f604b8504a377112c21f80aaa27f078489f4a3194621394516513da27a1532300c6670c9214f629e86008f431e8423e50759b6a45a23fdc6510ff5388683a87e69b13362471051b984c2410c285833c8f7f09cc32e87bea36f171c20451b58e521d8a8d9c0c10e011dae3b586d69eaf3d5c7574edf84823b7a8d8c0c10c1a091c8634e058cae3812827c66f209e399a833d0670fa5) (ReplayFast.packedGroup 6 0x9bc3058cb31e52104c79586070ab6134479085b3269532ce6968d2b0af24cb487d46e7804600a40d280ad267e02ac20f8f2c8923008c01481a509221b06056933f0156107479644919e62039478c81911e3e015c0339347269a12448a191390d8211dc24a8f290aca1b9c1cc46c1892200bc6598f29251a3c7c2b280e51e32019c9a381910d81124607380e5082e10547948f2b09220d8a9a6c1a5269a199c334812ea69b156c79880e51e32064417f8f1f01d2039c9a3802d1a5a34ac324853b26963c842b380e701ca00bc0118029034a104420b8f2d1e5210f42488a98a697086c87f8214a693170467e53479e3e4d161218f22951f2a3c2338504a68710ac7984db98aea36e20d2c1a51d314d061de83b91e5e3634793533f81763a6299eccaf1e4d2eb61d58baca6770ab435a53398d6a3c720d2c1a503363c5c99bc1391e354cd605c8e98a667123c2675035882e104420a8f291e5a3cac1e484dc8de30f44378442988520e9a1cdc2d302bd07e679884110182156c11f80a908ee0e6c81a8f171e3e048e0c98055055a002c8a182230ac600440fc400b80160034091507b8c1a030411f82551e3e3c8478e84d120f64c6281ac39d20694836073920ca66304e4997c1291e2d4cb679682b907923c6c74c8f13828a3cba547c1a70b662a3a719ce331e260d14795532b87660ed4796850f1e5d4ca60c682450f01435686a81f6a64f107c2878502a64b103c20684111e523cac798857506c54c8e1e58a98a6430694095531f9e2615943bc90df21f94c7605d8060a6370ecc74c5319843e09aa1b4c42306d1159e0348566997b159420b91390ac60e4c65dc015002510d606082510766398a1a2c3f31e4d0d06000800d197502260448f250322064c78c83451e2d022621180850112061c6968d2b175618241a0832f0c16167c2d982d1086a3c8465e878ea62f068c097931189163a641da8f2e83334c4478d819701ca3c640c881991e494c460c492211e3140d624a839e9e2715941a68417073106e63818337031a06e22b7c5730add0f1e1e384829e1b3c4c78683b320693c4e1d583af1e2512d625a8c7d898631f27e2c5c924cd2e067be8fc526212dfe5c08bc306022daa585cb6318260c045dd4b0996122c7418a8b7e96130c341838b08891b2e0418683071615121624684850c9148ae8f48a2914820c5452f51e9a45628fc1808a50897f12fc8f45315a08a2d8a989cb1b062a2df2988c5250ad94c3e09e8143028a3d0a983c2f5260d4c369868935020624aa986c0fd01fe2872985c79108694c2606087f68a37146c26952bf809a4afa983c2ed033e0b9a982c9c50206256a981c10301fe258a980c6450b62147297fc307130d2c1e183830d160d484e1869212a5fb2d145d3830117d94bee53084ed12654be60398071170539de039807100de0bbc32384e0914f098445348dda08a4244820483980da01c42e48e768fcb01b40388e7682e71f940b9482f905e13b42758e7f11b920be41784e91cfe20e297bc5cd055d4bd606087009e933d24057523b8cfa027491d52f380da01c4344868b047541c62e78d348c0b18142dc46f584ea1bd20a9c41320e105460a881530d714bc6038806f05120bb2175c07100de0bd41754d8380e201bc1798d82a5df01cc0368443080932e66c58cb908090a4e018802f0525261e977898709d2260a977c4eb09da2e6a976c02f08ca05a60b484e0a5d7268c4d38db3133d4ba65f084eb13294b9e89190ba9f173e2c4e552e589d613a44e152e3a5c6139c2728982a5c726142768b9897534b8c5d484eb13094b8e27384e3130d4b8617a92df0416328296fc03302ce45da96ec07100e62e3a933c2fb0469470618391c1242d03e613c80f905351cbe1839267242d1546117872f0aa129262128a4895f7192c3278afb0206326295ec3b31bdd45961f385b4987741bc200489f817602e472241d18396074414c48738cae45947bc41bb8c4e0a6207dc1bb0282227c95e84c301f603f44d4858d0b3227144e68ecd139103ee95e82a90c9e193486d887712a221cc56a80fb01e6163457082c515d230ec3298525158a1fa43f787f30f621ed43b4833b0b322b942ed8da30f9a056c2b5834d0d01117622e80168377227c0dd50cfa19e152a44fc64b0c9e12ec08180ff12c106ee0dd80fd026e05040a1864b0c9e0b3c55486330d1e33d467d922106860ba46878ae9062a2ada0ddd2bd026e13040a08143138225ac319868f0c96193c1678cf519f648840dd889f05d2343c4e6831513054b6e0f0912aa5b30eec1de8e68a5af09441218e4ca5ab072c969c24303e94b462078432a59f01fc11e52cda56629aa965d2b312694b262928fb2a58f27a427289caa46718bc3469232a58b4b1473283b51a254b161d683bb1a2d4b0e32b9248a58330c427689b2a57f19342ae52bd8c96193c57380fd13954aee4e5810312c109b6060826ca57319a416052b78b8614ec2db4e1d8a5a174c70e5255a4aa410226ec4870f790da61b484dd1cdd4ad608a84e0a56707847d6501b8772406a904d209006548b60d0922ca56309dc14d4a5794be295c6d98a5aa55f063c0c48ebca55b02e412081cd0076087c133835703cd01de19b824500ed4aae33e86928f43196c3d08698a55342f425b9122a54f0c5413d82d4a54b17542d352a38e2a)))) (q (q (ReplayFast.packedGroup 6 0x8c014840b03163c6c2318e991e62108c1cb8f2d086a3c8a211c0a90eed102e0428f17023e125c792824b1e52021478b84791e5e11dc0118029034a108c2058f30892f021478b84771e3e01549a382ad092e108c79881272286158c99c4423892e3c7c1258f29268e15943f080ef1e32008c01481a500d63cac21184df237a02aa24bc0ef1e320694054849700d63cac26f8504892f3c7c0428f1700aa4d1c8a18563092e3cc412b87df1e41125e1258f29268e15940fb446388561dda093c0ef1e3200bc016806900d63c840938f2a866715940074127884a16cc10d81671cdd003e688800f073103be0148f23024e008c0d28497015602141258f291e2e03bc18dc40f0b5d03be18d8f2500523c8c0938023034a4cd424b80ab010a3c5c0c78067029e01549a380cb005e007482e90f30a3a0aa419982d122e2057c07784d508c646f218dcf231e3e021478b82ad0635125e24b93428a3b3c8c18d8f25266a125c79880851e2e063c033824b1e524d1c065802300520694111847708f23cbc205c42b17224c9c3bb80c88637049c99a84971e623c7c0428f17031e019c1258f2900aa4d1c0118029005a0694205905d0f9e147418d8dcb08ee3c84168842b043602ac2cf85b31e560d4c1f184d52379102e1258f29010a3c5c0118029034a102c20780ab0b5f0ae42bcd3371d31049e99a84971e623c7c042814f195a3c5c0c7824b1e524d1c06581a50152096412b8f251e420ab416981270a3a057c20784d51e5a141466584631229125e78f80851e2e063c1258f29268e159420b85af1e464cd42bc82ad092e3c922d7c4db04963ca420b8f1f0aca021478b818f00ce01549a388050dd2437c84e85790026005408f83988af3092c7948417010a3c5c0c7934700ce3c7c2b287e089b7008c01481a50d810c6e1258f29010a3c5c033818f01964d1c11184791e5e015440286e119f2136c18d451d84963ca40428f1700ce063c0659347044611e47978055100a1b84169889b19f2136e19a86eb1e35125e12a8f231e424cd42b343a79e4a37c4790424b884e3a64017824b074e0e7a214d275000a07ca1d3c0850737121c706424b810a3a641e68e0c824f1bfc2b181cf01d30ab40f94085805e092c79880e9010a1cdc7944085824e092c7988f1f010a095c7908f2304b23c943ef82a901ca3c64169933501ce0bbc78e8233043e47a43804085824e092c7988f1f00ae039478c82591e4a095c79082d3039e3c8c99a80850152019c9a380cb005e1c542b1910b21e6450c102815f0826167c1cd40e9824e092c7988f1f04ae3c840e78f23266a096479280a901ca3c6407480e7268e34b4695855b0af23ca426d86df03e9092e1258f22873713547378f2a8497092c78f42bf9b3a45cc2ad803d2679092e017824b0822105c7968f29092a4c8a125d3351d32021402b80e51e32019c9a39143024e02a401781a504963ca42b28cbd0fc20ed415487ed1e5d092e24a83a7073e156c1d48d9c810b049c054809501ca3c6407480e7268e00bc0118029010a06447928b911e623a647918f1f04963ca47318435076a0ebc7968f2f1e4e122c1f984e10e11092e6968d2b0495049e07480e7005e34b4695839b024e3ca4125c49520e60e9a093c1271e6200a401181a5073602ac056824b1e4a3c7c0728f19268e159420b82bf1e36062428e42bf815a0ae498d8e631d31049e0148023034a0e6c05580ad04963c9478f805701ca3c6403380e901ce4d1c0178d2d1a5632ec2cf85af1e561b9c15f8cb30c9216c49808f210552049c0e787df0e2a158c8858dcb228608140ac8428857f0e6c0d280e501ce092c7928cbb057e125c54746e79a5634b40d280e501ce03a41258f25197616bc795855b0af21b9c79445af8b5e16cc15f864899770e6c1258f2501d2039c6968d2b0ade1822373c029004606941cd80ab015a092c7928f1f01ca3c649a384130a3a062478d82b926361af474c451d80ce1f8494382a9262d10a62cf853b07c610a41a98f28857f0afc28e4491884e3ca21cdc39b08733a6405c8f228737092c792839b057606621cdc40b1e3e015c0728f1900ce4d1c402914321be44e42158f310736108420c8f291e5a159465d87c91d310e6e0728f1900ce4d1c2058f1f00ae10ac798914322723cac213841d1e523cb42b291851d31092e248842b087243ac24886e701ca3c6417f8f1f01d2039c01681a51a5a34ac125855b0af23ca426d839b1e41136e0c89347019600bc0e782d30ace13440af84130e2a1354795910b1cde167c102439ba69616c42d9864909c24cfa125c02900460694055843921d6124437380e51e32064417f8f1f01ce032c017802d1966092c795932d269641bc79084d50735092e01784910e6e3ca437380e51e32019c9a381911e3e015c07380e90052008c0d280ab19661ba4368843921d60bfc065802d06a6092c9a58f2105a6136c0af424b80ae06946968d2b0b3e0f8c26a933f0c9216c4125533f892e1412996c0570b3e16cc125c24b1e4132ce39b8f29081e3cb422686068e6f1254214443989221b9c0728f1903223c7c02b806701d2039c9a38d2d1a5610e439b840f081a3ca479584950af20d8a39bc02f01ce03a424880e51e32064403393471e3e015c37384390052008c0d2840b01561cdc38c82ff005a0ae478d8f23066e) (ReplayFast.packedGroup 6 0x540f982a9032d022e98881f8810b3a640fc800709163cbc1da83c71e39001e0038f29084e022c0428f2d000e3ca402e8f1f1e463a640d281311e2e064c0c7818b1e4a3c6478d8df100de2e447908f310c1a046c70681550a261fe20fcc00f034a04aa094c4951e51022e0428f2d0116001c794805d1e463c7c1218e99266a003c0d282051e4204a4793803d0772031c8b986cd00d6003487a8f2b03e610841548df1072e3c92094c2051e4201c40428f2d0116001c794805d1e463c7c1218e99266a014c0d2835b0252450c0358f2b084237c40558f2504ae092c2ad81f906820ea43de424b800e3ca40358f2b084232ba094c2051e4201c40428f2d000e3ca402e8f23034a04a412583a11be202ac1cf8f2504ae07e2125c007092108160428f2d0116001c7948f231e3e090c74c933500a6069403481cf0ace38fc8a1855b0e4e1e8c2af80c71e4e0d6c0948d8b21f60e847958f3101521684306826d040a17c419a830711763c92094ce991e463c7c0428f2d0abe031c79380071e520ea41e28128818f00f41dc931c810b031c0038f290836017478f81a504960d8c6f88f21010a1e142b1811b0fbd02161a280071e52106c042855b07420d2c16f8f2b1e62069402e824b06c637c479085a101160f72042c2df1e563cc40038f290836069402e824b06c637c479085a11e3e073c0458f230486003c26887152216372c10282d107be13540ac808484970b7c795806b000e3ca420d808b00ba3c8c78f8243266a0694125856707920e9a125cf231e3e090c99a82df1e5601ac74c805301161ba43688f311a1a1cc40038f2908360afc1a281a50ab60e841d2824b06963cbc2478f17027215e478d43c981163c8c78f8243266a003c0d287e105520e5e156932e86c73c9420d81a50326063478b8f1b092a145c2814345800e0f2c79442df800e3ca416f80071e52156c1e583451e4a001c79487bd01163c8c99a8f1f048611dc0918438868b001c794841b00ba3a647918f1f034a37c479083cb1b16156c1f984d11e4e43d401e86cd24ea0eec26e8f2e85bf0f2c6c5408b9d3204c470690351e62001c7948d8d090e3c9c0458f2d079206662ba8e2881173a6401e808b000e3ca47918f1f081a0ee498e8f2b0d9a0e5c1b14131800e3ca400781a5092a04aa003c3451e3e001c79683331e46090c74c9335001e069435e83b51e5e0f5c154819902623c5a0ccc2df07ae06647928e991e463c7c12180071e5a0ccc99a86bd034a062c78d932b22a1046e154800f034a046c99743d785be001c7968e991e464cd478f82430666031c79886bd075e3c9c1eb91371bcd0f5e00781a508ee04741eb43338aca0cca1a2c4131e56001c7968e9908160ebc1a2440b800e3cb47918f1f04863a6499a8e6306650b7e0038f2d05be0cce0638f3085bf3a647918f1f000e3cb41219335034a398c20b8333076a11dc797850f244d001e1c28f231e3e090c74c9335034a10d420583b3081e3cc435e855b000e3c8403882570156016c78b82df07c601ac4058f2b0b32236a1f1c053228645cc6ed8563000a047c0f942df83260b7c79240079e3e3a647918243081e4cd41d986bd0ab610d479883850816003c0e780071e4a09642c282df1e2e310403780731e323cac1a990cb0c1204a42cf87230f0a08140ac83e285bf09640d28d2d1a56063c78c806f175602ac30b861505be1a4a2c2cf1f039e01a42078e9907663c8c121933500a6003c0d291431bb6158c23b81f3023e0f5a003cf1f039e01a42078e9907663c8c121933500a6003c0d280072286376c2b1847703e60ab41ebc12b1e2d001e2078e9907663c8c78f8243001e06940c98f17033207cc38e90f50d9a49d4003812b08ee0f5a0ccc1931e2e0aa40cc4579848e2a0c19a826f0ba60f7228ec2412631136e1d9931c892f4cc478d4479839600ec98e81eb08c71c443694439892a3c5a211c2472285102e7948f1f08563cc421a8e98878f00ec05680608253090c00781a50abe158c2148e0d055204a21cbc243266a014c2ad83410f0210442ba8f3084970ed41dd8f2909fe3c9a077c5350ab1031e79180c71e363a6478980c701dd049e0358f2a81df003c2bc90cb1e2d031e0638f2f266a186420f80ef04963c8436681271e3d031e0638619083e1bc2125ce99083e092c030803b1e39092e1dd83b51e4e3ca42ba8cae824f003c0d290f509a21f7c2ad82a9032e3c5c1568f2504b20d0c301859f123903be74c80c7083e069403882571a7216147598e0c81130d6c1e340858e9e3c62007c0851e2e092c79480ef1e32003c209840f1e563cb426f90550af1003e0428f17004600a40d28423001e3cc421580ab0b5e021478b85790846003c798812709b6102c78f824b1e52021478b8055268e4c6c74c8f231bb602243bc909d21be1b5408d84288113092c7948f1f2636003c7988f231d3224042ad80851e2e4d1c02a840b0846136c0938ddb03263c945d5861524f20e4479580150111003e791824b1e523c7c2b2842309b6102c0428f17268e008c014800f03163c6c1cb8e99086a3cb2211c40b1e3e092c79480851e2e4d1c21c84231e6215940918f2504aa3c8c790907b09a23cb438e909d1c65108e2058f1f010a3c5c9a380cb04b2095c7928f2103260ab4356440b8872092c79480851e2e11e479784771e3e)) (q (ReplayFast.packedGroup 6 0x5fc0bc872e9c5b48945604e299566430455245098a12363a332c17506751426284866495bb03f46b7450985f235f417d850915ba142417d8ddb09d62542284c2f51c5213ac2748509130538a67149149060e09d467386bd0ffe201c39f876905360cec2388171138138a617a898699cf45246738cbc9c3328542768c9c9703194c5c04add9bb62b72332c66500293856275898e9c1b42448224e0186024a426ffcf931399379e183830112f9376e2768f809ba33e644a84d9da5fe35f26c7cd8f1f2227326c7c4ed1f25199617a86790b16166c27d8cbb0cca117c1d0849919de358433284990d1e1a1416385930e42039c8454d7da5d213b47c34d6f83621bd269cca0f09da325a696cbe50bc22f9a510ca21214534ae4c884ed174d344639e8c03a09202ba4f8c651248d06ce0d98c03036227c2686d26f229134160b8921699f313b44bf4b0b991213b45004b0996122c2a65ec30724bd11ee22b847a969f195c3288b4e9177196445d4cbb87d24bb265bc41322892eb62078bac996b171c950421782e2085a3ebc66d0fad0abe2e482ae996716f494f4cb18b7a481a657c411236132b632a8fbe988702cc6e84c418cb6471261ec5bd24691f5e32887d698531ddc61e45ff8f7a17fc202419380aa064c402424b84963c341da83b1075a3c2a125c24b18520eec1db8f0e985340c41de8f088497092c8194b838b96110c1be8400836706cc0db89a095c70c04547439b823e0e6a0e3c38b038d2b3e2e891e4951f09ec73d4a839c3219c24d6c3ab1359298e2ed86590f4525764ae84ed15c5288657c9216935b14942b4424b849640e24cdc383009a1012492c27505a21a3c34286912256078453b90c317da273407e81b105361cfc3b1833b058e4bf248eccc302ae285248ac91519be178467249158baa176c66d490199c633ac2e98ce8917714b42f0856a913706343fd480b87da4ad4233810d009e012c85b47f9897631923f6c5251d861f8694087cc8fbf16ec2da82570c0d1f3e3538d6e8f47419c3074777898612bc25d8c288ebf01a4510474f809e0e0a1b2c2c3021d0a4e14983648843047c21047378422076a396c4e714c51c2671687ae8de313ac49a46eb84f64432374c6531c2a183a373c58b173d06ee0f087b10e7e06ec2a646e38a46188483185b68dbf017c368c6431ac11b0602a805302951af618387fa8a130c1c32886990ff6201c2848769242d1ab61838ace8af715ec5c146818916488a30ac0091ea20cb44694603827204ec74f45f789164a322f8c0fd02062652077c5cb01dd16ce3299166838f197c3ce875f038d16c602e920e801b105400645af809e3ccc1c14043806e01040218eea8b0b0d941cf4579803e00b40864367812a0d9a2b3c04f06bd137698280ff01fa2b8224bc04d06bd124635390c4888f175475742d3817a0cdc169870085030ebc140927882a701ac0a9443983fa45e221ac0e31dc510a62d38e6b05a9108e12d860905cd045608a8e54884303f40a384472129102e35183a687c7193c9028e910c9108ee2dd83fb04750f7e2e09154843300c4109821904ae0ffa1eec54300bd0f5e2e1820f05ea08ea1e4c5c71af90f1e18083c583624b0a1d3c67b1b1d0e967bc90991dc10e5e2fc85f6872b06c487740d9872e19443298cb70b1a19441ca8cb10c42310c06c915a873719d40a386f90fe10e5e32884bb18e50e5632886530b0632da1b1d19f0c210d162e781968683173c119823d05ea3b3c202433397be0ca62768998863713b44d642df85be03fc081895e85bf272407e8ae4857f0ae44df80fd15b50ae607f810312a909b6221840884973c341dc8f10844f14ec29a859c81431b5c0504205829e0b4c27083d5219907e61399244834b089c3968298832f193c925415d8ba6183a0aac5cd0ab104c695390c1040604a6371815c824f0c5413d811f095e395a08dc1fd254d03a62e18234811709cc89e87e9208d02162e1820f0b75017e1f68c16802b3e2c2768fae802302f4211400f855a1a02006c34f1bfd001e1f3934880033c7c9a28001010a001c79480151d320e6c9924007802a3c5c18d800680170a0c4cd40019e3e005478b8f1d0396002c36690f503e6000400380ad1d32014c09c811b1e361e041a1800c80173c740e58e990076000400a8f17000e02b404b80611c1a04e478d82b9018e136c7918f271e52003c6828caf08ee156c8838e01001500360348067001a3c8478c832903e5003e00380151e2e062c78d82b926823a62000cf23000e02b474c8053002a3c5c79281930116450c2b191150f021b340008097001e3c9c78f82ad0fc210a407480850ab6017c00884db21e23ca423b8924801f001c74c800f034a031c15c84968117019c78c806b1e56003c058400180023c7a042c0151e2e16bc00340018552005478b8f250326001c05680971d32383409c8f1b05723c8c042808b1e4e341479483b307c600040068cb524e9022e01e80c7077245cc366800d21ea07ca042ce99000e005478b81391e3638347928193015a003c0d284770cd61f3c1608f1905121d3c2438e99000e0ae400a8f17015a3ca41d983e309be049a00ac1f902523c8c78f824303f211dc04286cd0f0e43d40458131066607d400a8394826307e423b80850d9a1e1c0458f231e3e090c00390f5001e3cb4064840f0722) (q (ReplayFast.packedGroup 6 0x10b43d1434190a221541a085230c5611c4506462ba4a60bd465d869102a60fb402f8405041a082401991bb08ce058c6b04341801e276c4e58a1106fa26e422a82fb12c20bd44c782750d221e5431587d30f6a0d04506853502a60fb41ef84050ba23b621a0ca111c620d021bec00f13b6272c22a82fb12c20bd44c78275002a13944f4891d0e8a27fc1be85810de62e0c0778a070c560f546d28a0c8e8b0bec00789db05ea263c48e8443139611544b082751cae128c433873d0e8a1e543cc852708ea238c506491d8cb62852379c37d0a46055234dc20d0a86076a284c307142911c6293852d13fe0d062c18a0686530fb49a441ab8b3226e20b8cac9129a055c559415986021d447004153846237541fd8c168283188c88940878682187a007c00f0a12277a007c50905f6003c0d58153010e0564194817102823d220b8ce5702e211c44e6417182e2195c18086f31d1905c60b883339d32258a0b8c301124a1d4c948817108e225420b8c1711e910ca604381ab02b20c0413d81530a120bec194869b05361cf482486b1252202bc48e4329810e06ac0ac850905f60ca419949258ffe4522199c657060219c43f487e70ea64124948914912c6055c57943298cae09ec85440a19a224252043c1ab05f60ccc17a8509001e054c050808714420ca4686897b09ce2d4a194ca21124a041c1948b4302e2339a492c47112d50ca60838b3702ae1cba0a9c3330a12054c04381530356003c28482fb0652162c2c9832f13d6282450089250b3612e44dd49eb86021bcc3b181b106751bce13d873f0ea60a6c94881570de50ca60a9800f05ea166c194415385ea0ccc17c832b0356003c17d81531e920c340878141028a3ab20a9c3330356003c17a8153060e2c0c2cd84b92425054e17a83330356142417d8153021e27aa0a9c15313e2288655584e7129127c60818e3312d527ae17a850925c60ccc28489eb12de13944b549eb85ea0ccc17c832b0a1213e48688f5b03560bec0ab8d6f155521e661c84ed1375203e756813d1e951bd619d8af915591bce639810715e51bb678484c68d7b273425b89ba8667003c28482c706663c244e684bb1429145e98189cd01fa2ba2199c2fb001e06ac0ac82c70666395c18390af100e1da40a09216866705640d582fb0a12003c16385170d3612ec19989508d372bc427389608a2f343437a81b1258d13de27289e886670c1c0d884e715e249b4857432f8d36258a194cba709722e52169c1b1261e3a9215ccbb109ce264212cd21b10c9088e272832883570be4284833305f2139c767417b99f22de20acc50905ea4b8a0a9caa312ca041c5814151958226440838ba681432c142738964810f2d54273897c80ab021c01bcde7134e0c544b3400f82f6056415c850905f60bd4345821d021e13e427b90d1001e016c24a80551eba3e6c0338059006e14840b98f6b07ee08c41fe81891f3e3e147b98f891f2a104c1a98241039a012405e81511dbd00de02c82f521a23d7402d82f90d1e1a14348821d06ce145c3798d09065e3e8c0568eb7101e00042078f89006e0644122816e80ab0bd486882fb021e0be435e82bf02ae3f7402a83671a120b4c197880e80ab016417a82fb0d7a0afc0ab887921a2043c345852102e60fdc11880c5015608fc7e98fdf1fb23f5c7ea80bd008a07340d580f302a5003e17a850909f2434417d810f02b20ae423b82f90d16003c1958a7f065e0aa40de823f04b214840b983f701421af402a8157057d02867b58f5d1ea63e247d28f9f00ce062406980bd082a088a007c2f50a1213e486882fb021e05ec0ac82b908ee0be434786850d161a4410e800f0a421bcc061880f05a63d747a98eb700023dfc15690f90dda0282169c6bd060e03f42738ac8801f0bd428490d105f6043c82a817307ee08c41fe82d3001e01567e981331f4d003e0338171019e3ed47f38fed1fc23fa47f18055069e011400742d39ed63d747c78f731f0a0b4c7c446bd81fa03fc55b417b8d7a056415c850905f60bd417c84f921a227ac0bd81b101fa2ff40ab810f1eb905ee15c817b0d7a056417d80fd021e3daa4f5c50905ea27ac0ac417b82b2142417a86910d0a1a3c17d82b90d7a13e437980c302f527ae2738bb082f713e4868810f01fa00040bd8f5c8d7b056428482fb0d37139c57941598a120bec775850905ea0be4263815905fe0cac34d87fb058e263a34dc2f905ea1424263815906561a6c35e82c7258d1a6e17c85091dc5056617a850905f20bec15c84c702b2043c34d92e3021e3b8c1838f8f027e3c1234dcfe71ed64b8c18385f082b30bd428482f905f60ae4263821d0352145c9718ee3242e0c1c39786f50ec240b4782901500ce0afc824805302b232bc34d44c793d613944e642b98a120bd426389f10572288496386bd25c5288615c89f1098e0bec28482f51e1606c47868a2109ca2aea510c1b109ce28845784f0d95ce288455b4f0b836203f437a92e28573142415c8f0989da139c6394d33836234ca15cc50905f60ae4775c95509ca254215cc2fb098e142417a89cd09ca27a44c280d9057242b24f8c4c70a120be48fe82f905f60bd44f88ee393323b3e27289948a1313c428449f189da2b145bc89f117d53ace5f584ed13493a662768ae89cdf13b455b4e57a57603fc07e8ae69c7f0c341838aa29c67) (ReplayFast.packedGroup 6 0xb2401241978cae194c93941018202053640a88748203040401282c51b49040668c8d0d0cae19c43f4873f1d0a1654080849b0cae19c43f4873f004a20ec2cc8f7b1096204417c85cf0b1a210411a81fb21a618ac85688470712207a080c05d07a60db42ca858d1076056c42040f7804a002425882c50592220c43884bb0cae07e441340f3820642b206ac0fd2151028e4628f7e813f174c8c74091a1ea1b3493a4051881e0e42012c197004a014426281c509d6065c0128051098a49ac0e24051832e0094048805119f22142028c0911062028c42080230032043441190470fce027c86980510586206c08f8e510016207a04fc0911062411c3f390490fd21e5c012866d099a20ac22a80a31082065c24d84e508ea20cc1b68443210e211c7e6885880a3208c0d781b51056115432f880900ba016c028810101ee434c09f813305863b2c760881b071e0e3406a81f10d7102460cb8025013e02440de80230032043493081c50992208c051849b0012017402d81b109da238440688ed11ae194c0a68fab1d7a3ec47a180b7071a03cc6608fa8829b208c82387f10df2028c4708653101a008c00c810d013e02440de80250936002402e811f0232221c161887521a63d8c0a68ea51ebe3d941c68cc0832f002401286790962134c26784e509e2230a051c0090146049a08ec2730cba0c3477087ff100246fc39f874d111e0ad2051c009023a0e4c2ad858905b601742eb80a30ba217547b3853b0b1a232a051c58d014504762c6802508ee19b426740a38cda009424d80091046016c2eb861506460bfc183889511060a2495c40258012208c01280a301220b4c48482db03862324093811d085a11440ce88c10caa184c130885d0b9e243c28a8196833b00240ce812683870024169890905b6166c2c68919023a070c47c9047095e1fc43d5842d1046143445741c39236208c02d81c285b723342c68916824f162c2c688ce823b00241698127023a0b6c1c9819d833a175e2c688d287271634460419d80ba016c432819c85b7208c02d88f91236070e1df82ff116e0c1c44681c31145049e2c185951191047641186550ce21fbc362866d00120e4c093918f023a3ce442e83890c2a47bc469411d824e01741e9836d0b1a195433887ef0d8a1fa43d882d30012017402d8843120e3754257854b0c22183c295852901820b6c7888ef31da2103c08e914a85b7017402d805100764c746f186cd02321e1c3e48fc8824f0e4c32a86710fe61da402e85d1024e0f4c1b684af1d322bc42e888230ce21fa43a987b105a6002402d80510b1a210c48388631baa244c2a585c30712148c313852b0a5216dc45187e303f60b6c7798fbd016e034c01d8de2824f195433887f30ed219b4484800900ba167479c8e990a762174469857d071219a444a812711050e4e32a86710fd21ec4169800900ba389446384af1cce388c70e85d715e20d341c987e3213a3bcc80386d5018d387633887f30ed23a6470e4e2580ba0f4c1b68e230b1a241a70ec6710fd21f1400488c710ba3abc0fd8717121d242616980090b12166446442d392123874411809f0122008c00c81bd10a2043402d81d311da03fc1694e1d8b3624247a882cb121f22fc411809f0122016c01180191c65242672385951c3a389448789089d33208c02d82611d8a3b72487cecd121d389670e80090b3216444634909801223342ca89089c3b3874712445d89b21172746c301245e4102725c4af03620e6a723c09f0122016c25884bb21b206f40e94e25a386208c04f809100b6008c00c8e25117e38ce0de8827021603f416981d29c3b208c7be87f10f561f9c824805d23860b0c70e83d3085a110c0e284c10a1b06dc2864e1d9046002470e88829c4b499402e91ca9bcf194c6f34e1d815e234a6f3c5d31505375671289069b633f8c1568fb4902b13b440a4da5903636862768886816f02dc05c88b89b0b1a8c6734d19896213b44134d0d91da13b44284cf989924992677c5250716152c6d087cc86ab3be41aa8efc99cf17240cb4caf8a4a461a457c4430389208e45784ed1045067602e8acf1ecd039667780e51b8606748b04bb18b6a16ec12b8e46829b06d445c80b902992d3e0378db095f30bd41734af1a072183480e4a7f8caa2d3a510c315170927fe8ca920893e3115c5ef49eb8cfa19244c6c46708ca00ca136c5cf04d92496034806b2021066e0cd8520923b19c43f487c51506087c2d349158ca6174c7be89011f6e2a0c3f787010d8a030430749018ca63872212c085084a319a227c44f0c3d238e2768c9890ab0be417d81ab1346284c4c68ed712bd1d160e7824904051bce9578ed503163aea02ac0711c9500de02a8037132118ae8588d1922f1128e31584a309762d32315cb35095e2d0a284c32b22e2364a238c37924290df648a890086c30d846d94341880a0cfe19f840083570d040d58471140e0df44ff8341139614242938a0d19660fb427b450986fa27fc4e58373001e276c22a82fb12c20bd44c78275123a433a238c37d13fe0d0400789db1396115417d896105ea263c13a865f0a4a1e543d785991b0a26e21bec5910683003c4ed891d002a272c27b8a1106fa26e400789db1396115417d896105ea263c13a82f9134a0d044ff83730a12433c34885230a4e28341f6805f07be08c42e88405142a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37242ea91c7254a0c5445f4e9993da395427689a1088e269a72acbe7088e2fb2728c9cd108e29da723d1c90c1a0c8a4cbcbdd09da265a718c7531baa13b44c848638ce21fcc3b487e70e921fa43a98e231a5238c44318e33931613b45d04e318ff221648ed4e25a176388c3d386510fde2d1425d86749c3b28b4276892c9a5326842768be693e311ac4f88bdc90c7195c61588dd0602496c4318338994b329469440d39866277c6be89870cae1354180827b0ce24b0c3f487e70ea61d248208e0101a6496a615cc2b1c020c047aa8175151e24da07ac0f50a671d2408f8e7b056e072c12781f50e2a1abc29984590f2937c67a38c889bb717541914dd5992e2e9c5f688fb14ed1a26344868b046937462f083229b4b268c2768be8994b13b44b989fb127a274c4ce8989094230aa59cc95b09da2b8247cc8f912bd076e10581da884310845f649ef895e12ec63049af89822ce2487c9af09d213b44f749099212243a268cc8509423292069c4d1056a063c0ba80d325321c526d0c243225134ee3e4864724591f260b284e082c30bd4017801d102a1f24103816101552dfe9168d92891b12345bf4d29973a2cec6418a6d11f62f8a684c6531a112ce625d8b389a3312ec6444d0d89762f920b8c1711c512eee1418dae96c72eec5b147218c8e0a1c3904c4792ce13b458a4c339866311a210ca5516f2046c5f34285850a1082684c6550cae2d2267cd0c5125d2d3e5a78ad498ef14b4601cc0301ad26be4d78c7699a31d4c3b48e8c99432cf4276897498eb25745118abf02362bf262dc30d1b29311e59c84eb12d530de2768f90986713b47e34c2f9062058c2704c2d861a37125ddcc1319a22a345dd8c2b83fa237230ac67f0c2a0e42602c65704e6415a601c46d1c092ee641b8bb898032cec5c8c4ed12e52d3e276894e94fb46ac53e4b2b81c20432588cddb1ba12bc61448dae857b173411e4125857a049402d48c9a44623224f5c9eb192127fe2268441015527ce4668ade93db3f6c5f149eb89da28224eecbe509da267a4d8cc5d09da2752049c093068126be27589c4931b30042748be483b307642dc40938126466a192c325064e02aa4acc5030342138224bc401092e1012491cbed09d2302248dc94d09da2b1248ccbed09da269a3fcc4af0ff1245e63284ed13b9244e0d380aa921f31ec27589c8921313a427689f2920f13b45d148f989da2b92476c9f309d22722470cbe909d230121bcc3790801235e4fe84ed1909234e4e984ed18b5233e27684e513c1233627689588ecb44843b28d4e9197488c16048c981ba05ca463d2e513da13b463a48c585ea34a245bd04d1dc122be33f86148c031184300485d915e22dc42e82db118a13b497d914115a923164a791411265111e3f390490fd21f1422391971b29230e06f810c90bb228c45b885d0fde0b6c28686f505e20e242e79289118326d42768c32917f4bd430748b78a1a311c5998657115e2b5c13992b314ca42a41c48c511c4611cc61c48af85921bd2446caad18061f9a37ac88d0a1a221c43c86f5114726dc2768c348deb2ab43f98769061a0cb42e885db0baa1bd48e4826111451cb6396893291474bec0d889b324e226d2448c1a71b2514361cd838d912214341c6819d112b13c4614450d897626a21c6c38d0a1922464438879106e0c6a446c99309da2f42443c96909da2ca2441c3ed1ca903ce25d80f290ff07ec3714875820e42a2438c53b00bd218e13087c090bb19c455686571665216613091c890a313b461b484b9d920b02423c1b11db921064b484e7165515e67628fe4884315e4153405583621082004c00900a920ee0048b4e906700244f5483180122632415c00913fd142600485088af700242bd4435801210d229ec0090a791806004860087c700241f1439780120e5a413c00925c1208e0048b10903f002496f481b801234ea40ac00919412046004921e86430024190480d80124812404c00923751f8e0049202887b002421e47cf801245c23e4c00922ed1eae0048df08f0b002468446e980122e42055c009015500ce00480328c2b0bcc32783c88baf4acc4a7450d89d630b2264d2b315a90dde1bb860e896310b4821439b986e13b44dc439388d61baa1c8c38d185a13ac4d4438d89d213b44d742db85b630ba18dcb8b09da260216dc4ed13610b4e1ea8cb4838b173c7ac419d833a30ac27389a8837b01d48d6419d89ca0c6a0cbc0091ac2059c1f685bd05ca15ec2dc8b91089a065603e8404829b083c8928084824f266c843411382260b946b041138b820fb402f85b90a762eaa080c7d5231d03de2af878481473b748cc918e8117172c204405d832a06f202dd20d0255002668c859b001100962968e3080470d343f14019895e0e6a004c10100320f4424d819d004a00247a888bf104e19d416287e911061cfc7424019833a0404216802500ba016c01180190116214443f810b01fa0b140048f510146224409385991d0a246449187430d8a183c2b28eb11f3604f47a6408b8116165407b408b833a04042168025004600640e2811321a603dc16285990b1a065c0a686710fd21ec401282c500ba0b4c425883b108220ac40d84bb014644d4374808b263e3e6a169c6710fd21cfc84a8da0838b067400c80230226016c8698ea71ee604f47a241c38b821f3a080c101033b) (ReplayFast.packedGroup 6 0x7bc76f8d59035e1c8c00c814b0abe00e498e424195ca075616f9094804b45bc33787e90f6207541208b15162642f458e858316262c5c8b7866f0fde1ed458f80250b222c8a120c66d0482034c16742418cda45bc33787e903aa133c3f786c50f6a1ec41208bd317ba2fc485e852d17de133414a859117e605742e983570ad20ecc77640cd8a5a03341c5856d05561e2a120d16f0cde1f9c0ea89f10cda133c3ce87ef0f6a047c120859d0a8e0c4c22a84ed0f160f4c4cf4433a3a611d21e9c29522de19bc3f786c50f6a1fa4296838b0dd62f645bb8357001649fc7dc431397ca2fa40128bd08483164408f866f0fce1e7482487e90f8a1ec412084550f160c4c5ea90bd18150c4e066838b04e20e345ed82f31b5d090608f8be509022f420eac58d06262c5c58a8455075245bc33787ef0d8a1ed458f852d071e03342cc8b231202174c6f3815d048207542b580c103e61c743c884e908650c4e2c683a922de19bc3f786c50f6a1fa43e2859907a6141c1898bf117e614b42e990b31bce05742b4840d24f2030483043138b3245bc2ca89dd1b4a27b433787ef0f6a14b42e9856b00ae1b140ae8de7018224041c787e70e92413c48a90c906262a3a266cc05158d0d5e29689ef1202174c6f3815d039a2474060826706ae07a21e9c599131a14b42ca866d099a45bc33787ef0d8a1ed43f487b111c2174c0ae8569085a0e142f183d293e319b416745e386da42ec5ff4149823e00640a481af036a45ca1c7c52d0bc60e3c2b449ef8a5a179493449ad94f22fc44ea8ca30362399c76e825e81eb1fa439f87e71ef203d484a496d82fe3b72240c38b09011b0651b884716cd17ce4bc896d004a25d212fc1b1072a0cf47a386c106160c2412f821f1a2a17cc75748918d8a1ed42e98025231e24da432c1b1072a0ab40a5485d96be2d6c5ae8025168d05862e989ad02b900a60148160904f19b442e438d8cda0e3240fc67d0fe9113e351844e88f7196c23d41c38cf6070a40ac449236d053617a814c8fcb014c6f1479f8cc61e7a03dc04100f50a0601e828083f3195c0fc424f817a4ca2091c24f024506e605e81b88fb739dc40f45e784a2398a175c2eb104d14a68ba8814804b197c01240f5808a1d24139928501e9131e1b885290a9510d64a6895f1bb6258a1cfc6a322750ac625d84c317a1034e2c480d283a7173c96740d381a6074c00582c90586160c2ad866d0562173c141867f05f60d1435484f1073e0084040804f1ec10e7e08680df09f2364a158ca7f0ce21f9c82485e70f3a002c07882831b060bec1588e99086a04341f180df1d960e7c4738ddb05fe0e5426344358b9e020411e43e3821a00bc06f8891104d0e7e1f1839f141d0f8e2738c9f16a200640d88bf8873f25dc4eb8c4113c9098e0d890a083a70b242c6858901a60b0c17d85830c9e19b42e787e50e2e08f4142821b252e020405280a904aa074c3338263054e1d740868435005e0e0c74883e30fb621942698efb09e230ea131c6670c8a098c40641d38cda0b0c2e7885d05f61c5c11e828503f6086c05280a906ce04bc040866d185229fc33787e90ea6133c2e782fb03a60a9c086802f01c60e0c1cf824b07ee4ad49718ecb24aa4a9c13d8c1313e230820e9c2a303a517a65078b6f18420f1c5e445e794fe19b44f787f90946476462d91d48afb2ab494487ee81a7160c2c480d2864713ac01b40d38586034a158d1d113de19bc3f3879d0e92235c6d289a109da27645058979142615f408f83231e8e0c343c582b10bce17a444d81b5250d26865a085331391218e2938e230e0311ac3ca40d38592034c8e8866d11ae36942c6885d098615f42768533168115f64e492a9141514ce2768395061a326a223c0490a65034e16180d2845708ac61f84a11871098e1ce857c845712ac25b8c6481a7034c2c6866d10ba156c13184c304560b2453f866f13421fcc3b48447164228e49288edc888f1fbc36285d5088e2c748c78a34845719b442e84c30592390a0ded04304c210b419c82ff182a07ec68a81bd0455098e336885d0e020b2453f84c30cde1fcc3b48263161a130c1318bb91d760dcc53f88628e03130c1648b6284c7428c3f487c50ca237242ea91c7161248ac7578263209e09840fe870081a7034c2c6866d10ba389416484c31c86428c3f487b11d4e268685187f30ed2194454484471c8e13b44a088591341391e85187f30ed21fbc3628be714e2391c8214a89a1461fcc3b48ec9151221646064e439c863ac65a284ed12f9390e32b866f0fd21fcc3d88769161634e485e8e5117d9389626182c91c852c365868ec114712ee65848dc917712d8e5b18eb1168a2dbc1b98e249d63195c33787e90fe63ac43b48a9b1d7a3082721c4f11c853a9e9218e1d180242f47534eb18ea61ec485e8eb09c8719d43f48ecb25c620dc32b87531baa2d8c9548d3881a7163433684d30cce193c2ad89df0cfa117c06982f30506390c32492210ae21262069c2c901a5315e4de84e718ad3b2e76584ed09ca25ba765cb3709ce25aa4f8c66f0fd2149c97389f12219291e49784e7148d28ce49684eb14653b266ed89ec9d832c846a7c2611a9d3af613083392392484275dcc97106e2e82758cdd51bb61082756c3071b913a9e58a918916892a0e2ea8a829d4b195c33787ef0d8a1fa43e2904f0a4e)) (q (ReplayFast.packedGroup 6 0x2eb20f1c161208a13b432b92a90fde003c4a785cf0b32257c92b85d30b1a256a0b0d0450fce195c0b040d1819a3f6c00c800f019a195c0f180d303fe17242cc866f0fd21fbc3d89257217a03420ffc4ed1b4a3a944d341e3819a195c33787e709da25340b0c27310c5033606680d302c2078c0ff8c811ba232220ffc0cd01a605840f190450fe61da412081ff0cae413c82287f30ed21fc437c87e90f8a1d4c30582ab1ba229bc12f89c4855722bc6ea4241921e37446ff41ff9342376c72841e397c62f9432b866f0fd2193c0ee82d10cfe0bcc48a8be9079235f20eec7530841058606680d30cae006423b81ff208a1fa43f787b10f8a1ed436283090a4e347482792e7055601240f184c703ba09044d08ddb02c23242120c2fb0b9220e411e83f1174e020433f82408613270c0d88df0855741143f782fb01a616644d085cf1bb638ec92b41ff819a034c32b8be30cde1fbc2e782fb24ae34b45f641e39862374461c41dda08a1f9c3a487e90ea6195c13d8e0111ba07fc375928501b6117208cc0f51bb6462c92b40f59426374450240d1a4722f6a066c657003219bc3f4873f019a046407a86570cde1f9c3a487e90f8a1d4c39f87b108ee42ec73380d112a206c47a38ae881a33dec068411997c629547bd8ac4819b195c33787e90e7e006406680f5043a195c33787f30ed21f9c3a487e90f8a1d4c39f87b108ee42ec73380d1021325440d890a115d103460248d1d0a4e195c139909503be3814942835101a21aec35b87270d7e135c26c91cd1a2a38041268d5881eb2b7c86d9094819b195c33787e90e7e2b14742899480330064066924281cf042462f40cd819a034c68480190cde1f9c3a480f501ce042627689d681cf006406680d31a1219bc3f3874901ea115407340f597ce317c5718ba10016271c0788e4a81cf1e7484440cd8032490c00c8675016f1fa439f895d004b292c84a4019804a02dc00c89f101a6342433787ef0d8a04640738591019a03d4684866f0fde1b1408487f30ed21ed40ee86c10be5077622a866f0fce1e7485240e7823227c40698d090cde1fbc3da87e90f8a006405b85cd0b22039c5978b3122f205260fd9266823327c40698d090cde1f9c3ce87ef0f6a1fa43d88019016e0aac0a48887023242f45a3913116b50466684866f0fce1e743f787b50fd21ec44428889166a2cec59e8a2d209e149c2638cad0716078c0ee85e50ada07cc38a86af08b6046423f42ab9a12209c42e92a90199052617d87b10b92052415590bd17210aae2e48b3b167a495c2f08b4482932cbc59692590bc22cca07acb2f1456027c59840e7819a13b42f940cd96522cd459e84a51681006605b8025208a1fbc07a82ab13e2034c073801909da03344ec889113a9033682287f10df21f9c3ce87490fde1ed43f487970cae03340a48ddb13d5052622a8ae3023e2efc23f800b01e210ca066c4550cae0332073c9f10292034c15580f50cda02dc26782fb0b9a08d407381fb023e13b44ec890113a9006627689b7136600644d5414993e2034c155866d016e1672097c7e720921fa43e2838d13762eec4d9412d81fe040c4a740f5804a41143f987690fce1d243f786c50cae19b405b84cf13e2034c1558149023e2b8c2ce80e7025a03d46468a6f173e3b74130800b24fe3b1207ac52d01ea32b47558c9a825b30c400c8c3481cf0a5410e85cd24ce07ec184812d025e370c89f80e7005a02949a543099f723f047de8ed10396090c3bd80b90e161c3c87a873503ea240413542ab8b22009415589f101a641143f387490fd21d4c32b80b718560adc1848ca5115e231a184c66d099e4b9c1b683090d4611244578815196a435c0cd92e307ca0d9c3c243098b8e193c4c389df0cfe0bcc548824b242a0e8a15bc61507190aae4f88025208a1fa43a9866d016e133c17d85c91072495411e80030102090632782fb0792261c4ef828307c6002a07ac52d013e174c5308fbf14cd02de01280b713e2034c684866f0fde1b1407a8599048213b46508e1d013e25e2120c59901ea27c40698d090cde1fbc05b82fb0b9e16542768ca112f206bc4b9410996962d2404f8a2e81eb00944f880d31a1219bc3f786c5016e2cf42cc8b41013e240407a8a2c816f02dc01290450fde1b1408480d30b3205242ca80d3208a1fcc3b487f10df21fbc36287e90f8a1ec412089ad09da276404f893684830bec2e784ed13b227544e981af8ba6495a0a5c1e70e221de20a4cc6118ba027c48080f514cd042605b90450fd21cfc08491af09da254a084c0b7208a1fa439f8ad91d0a26f207ac1fb0e2d02de05b8657023e41143f3879d08aa11f205bc02501ea034c1d485990b2a02dc32b811f1c42411205bc295208a1f9c3a486570c52116c94280b710863204827844725cd02de32b811f208a1f9c3a48629056e116422d87f10df200640f7810911d23214432904f007602dc3f241098032321432b811f208a1f9c3a48629056e07bc3f787b5071e39ec184928508b2116c3f886f90fd21f1482792e71a3a01240a486b70632042207ac59901ea00942c690450fd21cfc8d784ed0752257c00c895a81eb163401283a90b3241143f4873f0cae090400c884301ea2b8200cc11f208a1f9c3a48ae30fe21be43f786c50f6a195c29689ef071e027c48085d31bce05742b5826500ae) (ReplayFast.packedGroup 6 0x61c03d80431e7a00ec74f416b80320e2400e803502d6061c03dc27d070a10cc1e08cf7075e3d0403d8ff687833bb477e807b1d3d09f633a87e70e921fbc3bf83c1224e11f42bc8783044a1b6c36e8a310e1e1ce432b877b03ce3f8c13e870305651206204824b0802012c24087bc8c2b0b2c30a859c8ebb193c15286008e1b04fc7c7461585960b24354864f0ab61c3417986148e1b12d42698295065607043888ffd202a3f9c7f98f050486072c01d81f50e2a4a8c3868f3f03ce04fc10e8f8f02722d943ae8fc28bd30cac38884a28743362c1d080310bd122163778b0906e6123425f8b09226a45ec26191228feb0064550801919d22f3c61388fb16e9179644287f50bc9221e27284ed139d22168108eff076a409243ac4f1099d21966a2885d88561f7a423c019071d17ce61485f2907313c43de47f587760eb478047f18b160052053c0a9014d1dc68f08bce87a732541e98ba483db1dc47558ebe83d307a400281ec8fcb1504299c2190a651e2e5db8c0906022d623bcc095012e181a2f4c5410bd11dc664d8e3b192d1c9e27c84f102d51c8e64c85d519391c4601b84ed0ddd1be611190968ddf4bf48fb8307061a2c0a360c01906fa338c60c8ee116d1084e2e08c17042616d235fc4430b82102235bc6a90c01185630a80148c57006400a46158c020062086c10d0807037c5bf40b18162100a1a2c69f0689180e201907f07c5180633d87f48be740b478283b32051128e2518f0487430e8487d8d8b01520762284c1a70a1117a62de8cb10b6905ae0b58d92846f488411b82e88bcb3c141d790288bc713b44f245d39fa2321a2b6ccd70baa333a29ed1cd225e1692299c3eb182d13de50384ed191d13368bd867089832e94276898e894b0fac5c744a3a05a0ee481244858ae212121f1c4a307c60ebc1dc90268947408c77f83b3204112067548601006511fe8ee84b914e911f679b86031e75118e87e81f50486407a1f1cf0107563c0a185c3e30615117677883ad1ddd111e231877a8427095c10944359efe04d47de443388663bca017c02f00420432219d003075e40121f1c77107c510862ea87a287e3072c95192d287c7312c62943d383fa29d21c7d06b09da13da1abc8e314210c66027874f005e0432189ca0d09da3252185c6ef18a10c26261819c8337066c48f42b79dd613b487442b18f621f1485d919323990aae467903684bf2a344238cd4849b1944120c5d5123908e61448cbb0fc507fe6ef853d1045078e65e8d0510cd07769318a70837b0c546d941b389da24ea0b0c07100da08e20a5c27310e9052668e91cd1a2a09348c14121971612ac5cb410989d63162069c30b02420ad2068c94b09ce2aea00cc01901a2440400c84bb01a22f9c4468c9681a3034c00c866d094603444d740d381a6006425d81490296042432b86710fe61da43f390490fd202bc3a982ab1ca2326a0a5c6570ce21fcc3b484bb098229ac63e89c103623b742cc8c7a8293006426084bb01a6195c1588be10ce205243f48be30f8a2e0c2c08bed07aa3dd4686414994aa469456286570ce21fa40ee88af0291034e0d9814b003212ec26186570ce21f9c824816101a616442ca8c31186a222c61c416180321654158414b803212ec26186570ce21fcc3b48161029626a41318c38829700640b0812f0cae19c43f98769037a12ec25781b3029606c48508c890cae0bec711836d09ce2e9c47a8c7304da0a0c005808107c5052e33887ef0d8a1ed414a821d1386149c711905101a616644e2814b139105860de8019097606cc0b08be2837b006426084bb17c212ec26089c103624b0c1868c7e836700640d981098976195c33887f30ed2042425d86570ce21f9c3a487e90e7e09cc8548e85026e35e44e641b38976195c562899501ab09cc06a41618cae19c45f6816123ee0efa0b0c64f073e052672a8be8825f195c33887e70e9209ec18082b502764b0a07ac67d1b0903360fd92a6816f2344949929a803302dc066801901a313c476540cd986602de06880cd01ea02dc06986570cde1f9c82481490fe61da469c888b025d052664984ed141504be501826319b903d606680b701a203d432b866f0fce412445786a30b8e112445b85e881eb033406880b70cae19bc3f987690cda06cc0e08f5506760bfc07a88e7244216642698db081eb262c2758bb2816f195c06680b70cdd034669480cd8cae27c406980d10cde1fbc36280cd025e03d46ed816113d613b404f8946819b03444f880d3019a173409780f51bb627ac0a4862a81eb14cc07a412f8cae034433787e7209200646be812f09da1394278899882c329dc04f8c90825f2fb48b48be88233160c5f240d18b22033632b80cd01a2046433787ef0d8a058409780d31fb613b446b893d013e27e20b0c657023219bc3f987690fde1b143f487c50e521ec43f380d1019a42ec1b681e302c213b4431827b086a034c07a8ddb128e06f471841e3823207fc0664119819a046409780d304823f6a097c6570cde1fa439f812e8233033432b81192552166415b41198cae19bc3f487b1217a05842768f8281a3078c069811901a20334120c4ed13f2374450041e3823241143f4873f019a04be86d90951199046606890450fde006400780cd0cae4aa427681e301a604bc2cc85cf0231052e02485d3120205742b481cd0296))) (q (q (ReplayFast.packedGroup 6 0x1f4c8248ee116d20cc44bd425f85920b2c01a858301de0e24005853505061cdc028816a846f176c27b420185920b2c01a858301de0e24005853505061cdc0288eb283cf0bfc46182e880bb13b45f54051809e4b748bd86710fe61da4028891900ba0a0c17980df05d20bfc13e412f805e00ca028c04f05060bcc96e812f22f6014433887f30ed2013c14182f30ba2176c6a2881101be0ba417f833904c229bc276893e80a3013c14182f325ba0144097c32d05fe0ba406f805d86f600ca028c5db13b900d616482cb046e04bc00c837d00a212fc01a8ce519be334c6118b7119d62f2c29690cd0cb238ac6e287ff0ea61bac700845309ae081465f403585920b2c097801900a212fc195823706fa0f6401a83a9052a017410e8ff503ce080461341e7846e0b24097801905960df4028832b097e0f6401a805d1fea08741d4829503ce080680b8fff1e0e099401d844700c1079e16582c9052a307c60c8c110cb2371480b92ad1e0d017600c84bf06fa017405882a104be0a9c5498cdb03fa0ffa028c237059204bc00c82cb06fa0c6438b81fb00a2339466f8cd318462dc467586591859014616482cb006a08dc09783190e2e07ec10e801906fa0ea414a820119d2338c4948cd7124e309c5ba852d1d5e3d5c33087c70f8a1eb43a687b30faa368c4f785690ad605743088049069a103c0e5826503ce1c2c3c38e370f02014413f80d284030b241658237025e0c6438b81fb00320df41f183f507fe080422fc30d080725ec2768b42840319646e2820106c10ffe5b48cdb0cba30b21facccf199a2d84296919121ba4a921f1c2d10032307c60c8c111d861ffc40187b10f8a1b146d1917902ba4bd4308431980320df418c8c2316e233ac1e0d1bf072706c4508431980320df418c8aa1184e028c1c2c1b114290c6600c837d06320ae2198c33105ce28f2198c30d03620d8218cc01909ee0c24506897b128a4644841809e861313b453a82e78362028a15cc0191d650a9e5e08a4f0bb636cc841918e854330646088b2514ba2e1c2ed8db324fa09ec3ff88030ea61b148a382d484fb0ce419d82610362251a097c27d046e0b24165812f054e13dc70c84bf0b860bec1ab86591b661ffc3a982a109820d8492a81b112f50a863d88c110a4a0a8489a42a7825e170c17d827d046e0b248bd82a70ce21fa43f387b10ea60ae418482e724aa3ac2173c71105cd0c266098bed03b21494380913485cf2e9c25d839513210ae660d8bc324aa2daa153c27d05920a9c15c85db0e220cb215cc2c9046e09f424683be854f0b2415383bf060e0c3458742a796464a0c5c2412f859609f411b8035059204ba12fc6591b66176c3ff88030d8a1ec4308825f0a4a44d41508261149e29d41c98a3c85432fac5928393170d097e545918f182107665c4827b164d04be097838f002a17041f68443068202543bc81d8825f45ec09782870ce21fcc3b4825f0e223ac448c89eb2586056c4fb836d1acd0a1e38883be825f45ec09786710fd21fcc3d887530ed2097c37c8ecb20960ae44f58da309da3a344a3412f8df23b2c971812f106d068e9108d9303460ba213ec03505960b24005828305e6193c35b810d009e012c35f425f9402097c60942378b1a00d2100c1b11419067e00c8c1f164a297408d8b86816300645508bcf19d6309c5ba920b114d017600c80b100ba334c5458b6119ae304488c8ee0822b0b9c19882e7033e41e201ac2cb006a1672054cd8b114a16d2053c5c324cd01ee215850480bb30445b0830d19ad010e05480a71f9500d616482cb0c2a00d4021805d00f502c62b68cd280f711f4267405d899e002c388864f0032017415085110c01017600c853b00160cac10086670c9e3ad2021c0350c2a0b2416582a50546193c18c84cf00860cac2868711040212141f185191df61d7400c83f5022a0e3a021c4cf054a0a8c2018726806b185416482cb006a002c2ad805d0c8e0a1c150804300321434388832b01621794423883902d1010e322863b0c8e1434388832b0ab6193c2e09019008608f4040880d00f60ffc2ba85e480f718ec1fe85b10e4217ca021c5c106561c44100804317610176005832b0a1a1c442ad864f054e0bec02e801900f602c61c78cbb070601342788c291ffa40547f983f11e7d01ee10085e50ae215dc2138585046e192202ec32b0a1a1c44100855b0a7614cc0219349042615cc241801f06be1792021c50d0e220cac1f6804306120e3a021cffd202a3fcc12181cb03ea4a8c79f83f707f6128a01ac61505960b2415282a30c9e0a54142831900860cac2868711040217942b885771656192400d803500960174195850d0e22080418c85e50ae215dc595804b0c9200bc03d80b1153208de22f838e81631434388832b063217a444a860280f7202c1c7405d80320cac28683190e2217941c28201005e202c2e08469047a120482d8493061210b413e4043854a0a14151864f052a360c021839b063201ec22580b100ba1454838405d846e44b4461805d00960f04614847d89e20e3a1e0d12708fa15e4112816b928a13b453a40b186320e6c03d867f0b82416203dc67f049615c42bb8481165603842e085cf009602c4896404380320e2429d86f50cfe0c642e08601090210b428f804300962a12021c01907121bd411b8319216e0c240b588c31b26) (ReplayFast.packedGroup 6 0xbe49a84e51271002e01a8591059200bc0058710805f00bc01a82cb00ba014407a838e80a3017402882cb014e335c165800b059228540d880a90ea21fd2054c2cb142a2dd40058bcf006a162467186610a4a06c419d81590ec6053c0ab86eb1986114c6b040a78596017420180510596002c02e8035005e0b2419580a9016202ec50680a7128902ee0d8833b0ec61d4c27683d3254d02c64c781b1237e16243b840a98596193c05880a9128a102c152827b1e9202bc72f87ff100e04cc3a987691d1a3dba058c98f015306c47a4405d806a00bc35182c9003219ec673803500a2002c2c483bf00ba2dac4be8d331ef9017602e80a9078e251c5048f7d1f6e1fa466887f2815328040d88d191c2101761e2899080a3014416482cb1d65014616489190592311c164800b003205ec0289291029e4a9c0fd86df0df101463288dbe805f0b24165800b005e006425f803500a2017466480b103f63f14905405d85920b2c005802f003212fc01a805d198a2ed45ab80a7150e3f14051c1fb0145029e054811a80bb014416482cb001600bc00c84bf006a01740538fc503f600640db833b0ec61d4c95384eb12f5029e02e805105920b2c005802f003212fc00c84eb141a25ec4a281b70ea2046a02ec2c90596002c01780191c29014616482cb005e00647c6402f8592002c017832300a100be01a802f1f8a07ec16582c9001601740538cc9176a2d5c603904101531d64403909e814f017401a802f1f8a07ec164800b014e02a45db8b590cae02ec46e40a98592002c01a802f1f8a07ec02e80a70ca21fec05489af0177410413d87550ea61d343b182b502760cea054c00b09762e6a053cc0916fa2c6c3288dbf254d0176165800b00ba00d40178fc503f60b2405380a901632f3c5ba81b70ea24102054ce15036e0cec3b187610ea6412495382d90d5a138c5a98b4d029e220a053cb25184e2e1c051c65d254e1d64049c8070d31017601780351f8a0b2c164800b03f6017425e85990a19017602e87fb13ee3844275897c80bb1fec0ec8b89164e383416a40518f162c1c989404383f6053c36f402f806a16641658015006a16f4005805107420b2c16489df096a0fb428681c1065622142698fe71fe640a481589f7113601ac20990151ffa42e42b291108017010c00582f3006a172411e804b0506360c164802f118604ba021c05105920174049828305e6108c14280428127017417980350c9e185c1d3405d806a22bc16582c9006a01442cc862b05e6193c20585bd05e6193c02e89df0b7a0fb440f861d0125022e7728fe51fe23f8c7f58fe904d20ebc2f3405d80160bcc14181a3005e134c12c85b5245a10c46c940518b1200d605382cb0592014400c8035184633ac5b8837d078100d616482cb00a2006470c8295006a151c164805d06560b2c0288019097e029c1ec837d1fea022c10e81e90e1643d42e682b9017636cc3ff87530f8a405c9338fff04ba07ec8bc88fd20822f1a045c019097e02c4051808b1b66201c3b4833904c2088a051c019183e2c940cf85d50cba369a045c01916d21b04549830d22310176054805d05960b240288019011628540d88ce916ea002c07880a718aa0df4671852d0cc2028c550871703f6169c3e387cb0f8a1bdc3d987690faa15ac2b4833b02ba0ab41d881468153165401a408b80ba002c14182f30592014416580a70116013c05440bb80321b0488b8b6904c6281a054c01911860ba483c82ff03f602a46d987ff100e1f143b4917916da098c506408b80a20b2400c82cb00ba117c01a800b05e60a1402882c90596029c141808b057a012c086408b80320df489688c3009602a432c87a3085a022a054c01909ed0176164805100320b2c4d282c900a20064165805c814f160c01a4051806a0b24165858300a2029c0548cdf18462dc46758bcb0cb20e4c90b91c10ec617443a984a924ed02a605382c900a20cac01a85950b06167c8bd86710fd21fcc3a9876901c6314c5e68c2516e6130c18092c3208209ec19c81b51cb61fdc09c8ee8814f0b24028832b006a16542c180ef0a6a16fc05482cb01fe12fc0f38bcf184e2dd413d80bb1542029c0fd82d50ea61d8c1c2833a83cf0b24165805101fe00d42ca858303ce03ba05dc26123460ce47fd8ef720261d9c05d83b30d8a179c8c741e783ce12fc19585350b7e02a4100822304c2468c7fd8ef7202602ec1d989b90bce0c22111ca93128a176c19841e7897e14d42df8c19164a2e1c6d9827b10021d3473d8bf517d613945fd84fb07da1f7a07fc0e301fe0b2401a858322f619c43f9876900a214d42df80ef03ce080617d82bd07f621920f3c71104f903fe16480350b0645ec33887e90f2e16540718bdb0986079c4d380ff17d9079e16480ef06da2fb427484e508ea30245fe845509e22fda071c2c9050e0146165805106ae014401a800b05920bcc29a82830e6e165407780e30402314c261804f1426079c1ca4201859200d4077853505061cdc005804f05060bcc10081e706590806005804f05060bcc96e85d11a8a20441ae80df025f142417440e3809e4b7409780e301be2fa46b0822280a300d4077800b009e0b2429a82830e6e0e2496e858305960144100812f01c6037c64e8d611c4d080616482cb006a160c0778389001614d4141873700a2080411b825f231e)) (q (ReplayFast.packedGroup 6 0x167c19582a509ca1bbc1968e591c6a47d498491fe854b19c43f987690fce41243f487530e7e090414182211dc2145a141cb55160a078c4b7424197be2c649318998838f071c27287e720922ba456288b71551071e3f3904915e62aac45b8ac882c739fc22486a30b820fb40d09087080a013403f82310c3e1b7c2bd8163072d070e0e38241038630dc13e4241838e09040128d7d18660d5c887893a8483450458840cd8ca2195c066892084474acc19741c78b32088c2c481c68447112401280190a8e06742e083ed210e266c2a0839310f1071e0128019054e11242e0854709e20fb4843840506820db44cd804d21ee113c2a090d70ba20e4c24d86750fd21f9c3d8879d038e44cc1524025801600920eac5d1056100960ea8223004a145c1104223804a3ac20f3c4ed1551077691d814c8343173c1f6881f0c6218bc27083df034217e41cb89ff1a91052e51f8a770296251a0eac0250665070e4a384ed14ed03369598a3e804b002c55687ef038600940ea81e705f2173c9448909004a070c17c8aad0fde173c94480cd0fd207540f390e70e7e07747428ae483bb2ab43f487c50fce412401281d503860be42e784910c6636bc3f79289019a079c873873f0ca2151c9549263104e163457a41d5819a00940e182f9155a1fbc2e792890fd21d4c39f81d509da2e8c5728b41218205e443341d5955a00940e187ef03ba2ab43f390491866194434c8315130d0336556802503860be43f785cf251203340f381d51211079e33f82f90b9e3a2438d82af24ae081c03f85d1214e110454883210c6649ec41d82e8819b07540e182f9155a1fbc2e7802525121fa43a987b1019a23b417c85cf0e36495c0fd85d1214e11141c690bd254e260a0eac02503860be455687ef0b9e4a243f4873f03aa077617c85cf08920a0a066caad0fce19444b2896b129209d44314025801603344ae8aad0fd21cfc01292428387002c19a81c3019a079c12082d1070a07741bb8aad0fd21ec473385270fde1b143e28323155a1fa439f822314450dde55687e90f62399c29387ef0d8a1f1451d8377142d07761c281e7019a2ab43f4873f12ba077451c4385819a070c0f38aad0fd21ec48a084ed12ba149c733824d15c9090655687e720921fa43a9873f0ca213b41208a71070a387418a90c11b2a05e49474385955a1fa43d88e670a4e1fbc36287c5149a28641bbc5d522be4a940ef91b30c1d090655687e90ea61ec48a0895d0a4e399c1268c75155d079e19a80cd0386079c168800b155a1fbc36287e90f8a1ec412089411286149c73383238baa457c45f92a484832ab43f487b10ca245044ae895f0a4e090473341e780162ab43f390490ca20ddc1c2831503ce25046ca89428387002c0e1832306af13b427592cd16210c8e0e1833512ae13a49658b1083cf2ab43f487532282257408d89488387171c19141978ba24d220a6c3ed010a0534321819681d3083c69284251bb20c82066c00b0386170455687e90ea6079c0748aef256629f417c8389046a03345d440e983ce070c55687e90ea61cfc19a835705f22bbc07481fb041e2ea44338d2102f2255c271896e872b412476143579466450457741e787da079c567934883cf079c0e18aad0fce41244848ec3121d079e00585890d4a070c0f382f913be207c317839283cf070c58892b303ce13ac2768a6a83cf1a940e185c1155a1f9c3f48753127624fc496892b0a4a3ecc2718453127235841c9814f0c5e430467c41c38cf617040f390c30c5e0e4c0e18aad0fd20d5c39f8ecb1d0a0ada1abc67b0b82079c861862f0726070c76582b7066230141c4898283ab257c0ea897883cf0d5c0f3853b03860a9c1c9cacf07bd0e16497914112950cc655687e90ea63a0495385d103f637b20f3caad0fd2070c3a9873f03ce0cc42768385072642549598179218229121c9cae515c235ec55b438595524acc70e41e783861704248862f03ce0a9e15382b68663070c1bb8547070a21cc959914d066235ec497438592b6252c6bd895e86ef24b48a0894886af170419143318b82250c191c449159e176218cc20f24e217f408a43098fd21fcc39f87530ed2078a16cc1fb05b10bce00782fc85b3174495b42cb8a76208a161ced7060e21fa15ecac52566295215cc1fb23f50ab65bc838914a90a9e959802e854b2bb457b913115d10a8656f90951675076e29f81da8133007404c428785ea21520a9c53502a5076e14781da813302646174197832e044a142c3af1cd90a0e85385d124ad09fe1bb91cc84fb4acc5744121824212845c642698512232c174426397ba1fcc3b487e90ea61cfc6328ad9137a078c5cb425f83da12dc1854259876611e2072c0e52571071e53d8a95038e299211dc1fb120108de5608abd11162aca0a5c6570295088e5399263128508061f6885d07bd07a617a820f0475079e1f683df0fbe1de420f834083b3212c87f41c18d464aaa0dac6a72555068e1a98e09196d067e0cf8b4d0cbe2da20cfc6610cc6329a0bdc383248105769188c54828f148c69f413b872e16da099c5990705014602892f8825f00cc1f7857a821b0fb40b440ff82ba42d448240e386da10b484340bb8bb6463a058c307077d02a630780a7885a0ac202ec4ed09ca279a017c02f09da139c53440518c8648fa01ace0100864102005c2c30015) (q (ReplayFast.packedGroup 6 0x2941b3836508a209ec09588c90116179428381b91f1104968478583024214d42ca859104be07b4185853707461554005808f0b9a1934040881b0196092c1fb869305f208c400c892505160d94219827b09ca015c0e78f731f3e3e6c7ca8049034504862c985950b22160c04785cd043a19342a3925302aa0dec8478693001e0be417a91cf024a054c11883fb07fa072400c87e3243200cc06582cb0242097c005836504f60962090c3d90fae19c43f39049070a08ac8eb8ea302410e16492903f203e3fe481d903d01820d4c78a900907663302165c693001e133a0e4c00b021e055409283fd0b2a19342e6808f0d26160c00791cf0b26002c2678c291cae0b2c0d641258c9a1734047869305f2164c00582cf0b2a19342e6808f0d26003c2c984cf0c9a17340478693001e164c2ca8591185208cc0fd81550b06423c1bd92530b26002c326854706ca07241c28379048200cc092838d1d3e04d479b438d871a3bb409a8fb8871b155c7e081351df90e1600083851ee507260e48033024a0e340e58eed1f7204d47b9438d886a3bca1c2c5571f110de616f8e5709ba240454042599ee63e8c7cd8eb704b23dfa165c2cb1d6d06b642881aa811f173431f867b0c6a18f432086850b0616441ec8379035a023c1fd823c825f059c09743818d4e0bc46a0437f8baa1a521bcc64d0ab21a0c3244377a1b6009472b4357883a244a198c653195e3df218ccb71004a2d7a076c5c1068103a60d387aa810b14d4929864d05ea05341078c67010a129429487cf149235540749307063203b409441e98b9a14d40f480ee865f197415991f1213d0c8e0fe87a510cd04060dd810085971dcc7cd41e38ed21d1c3ac81e285731f3c17742b1848623f20cbc1971d850abe31382b90dc5075622486a30b8e075430f42a783c22f12152c6a71a8108de30782370b4908062c185350b960802146c22b093d0a2e77a900f075e4032142cfe91fd60ebc7724137a3f2203c0a181371d8d0a0e00e828d06bd09f620f860684f70b7c28b85db09b909b633787ef0d8a03fa131c5d1049314d41ef41b386f60e043f1415782ae06cc535424185161a6a04bc5c1012e0f9c21f8340846f10b41ea86fc83bb077489a42238e1244d20eec1dd0f6d079e3f2811483bb1e6423a41c38f7a17fc20341a18cb637120cbd159226900a6192802882f717041004175925613b450e417187da421c85b8213003e2a120abc4e90de1052e3288544828f0a2439b413b8b7a04ea094c67b059502a6040837f04d900ae2ea80a88037006c015817a815748fc27980aa824f0fac1bc411587da170409340a78baa365421080a70ffd041e13e8a7681ab02ac21e84a681a717042808ccb22c903461428e7c819b39bc4a540378d4a0be40d040258016009201ac3e70b71009608a8025003200d401b80cd256603441c4814a81a3009400c8115006a00dc0668657004a19c495987f30ed21fa439f801904420e24068926302fe428452a40d1a566195c33887e72092090449840cd8cae19c43f987690fce412406680d115fa220456980d3144a053419740d38ce21fbc36287e90f6217048c78223208617441f6842d07be051c20040d18cae19c43f3904909da02bc56240cd929a258c4af91c91dc2222c13085d112b649c44954037804a00d401b92b300320e2470e403783ce252201ac115019a034408380350cae035201ac0250cae19c43f3874920921fa43a9822104e6087400c85c10b3e00dc8be812902ae00d48208e0124aa1f0400785251f6613640694157815e2642094c6570ce21f9c82489a712fe070c975410781a2041c3f48128820f041c094caad1d61041e39f81070252055c184924f1689055e2768b028253009401b83bf12f9041e0128b2715fe259c769810716290346066821d004a045400c859f124219c43f487e70fe61d4c82487490ed204a40ab817101a24104700830124b609ec84d833b0672015c0e78249017a1d7c0ba896312be177c770417187da00d455f8ac123be065c11b415780322b4c5598e2902e20cc40a786d08253009449086710fce41245528ab122922a8a066c025022a006406686710fd21f9c3f9873f0ea641243b48129256648ac0ab822103ba0cec0bf8241815e251a0eeca5f1482295c0e1c53b0661055e51f892d1452078c5134129822a009406686710fe61da43f48753003204a40e1817103ba055c70083010cc90776012803712be1b0c49541c38ea6246c01a8157957e286442c8ac082532a945588aaf1546353c50b40d3930a273c8208e0124b6034c3a280cf025105460ab87dc822b04544ef8025022a00641f68cb322f619c43f390490fd21d4c0e181dd1622090400c89231866088401a8150848309040578c32848300946be41c7871612ac23d4115804a0064120917b004a00640e182410d4604542cc81c682e305c4569424188921a8c2e085f50c3d045617a820f227648cc3198114838f0a9401280190b821a8c22481c302c619c40e387e70f3a41241c6824109ca098c25584570c3e17448ab90a51921090633887f30ed21f9c82487e90ea61cfc01280190b82090414188b70dd90a9601280190b821a8c22481c302c619c40e3867b001e0f243198c3d054a083c08a42a58d46009400c85c10892070c33d800f0792187c2e886710fd21d4c39f81630c16) (ReplayFast.packedGroup 6 0x842028407089211344ff8009047e489c23b860b0b1213fc03e8de51c9a39047018e3d03960354009407d80fa384c69b8e0f1bc232dc3b5878280fb01f40568c431a8d02b60e580ad0e2a1ccc009914f1aa502b66e586d9196e1e0c6a5407d9bfa37cc6f784170ee9008631884e105ca059c3e4864f02c2467403e84490882113454283fd0012008491381bf08ee3a740568ddd1b9a36f46e7931f1b8102b63058e9d015a03dc09f8d0a81ef03dc09f8d1681ef02f409680f719fe0a046f9412d827e344a07bc0bd01ee3a2c1408d2681ef016498f84171c26381c035812c815b35dc6b58d5d1ada4c7c6af407d8c62193c2708167233a058417280710b8e182c26a83410802025405680c300fa187c04481330b3e0844019834b01ee0724029813f1aca35c46b48d731ada0ecc122806b081a063421741c99a3e342c6878d1b1a2e01ac2068059025903de6ad8cfb1ba6375c6e7803909b603dc1f04133842a00c409941618b8e0bd40b08d3b034639cc11e823500fe081c00489ff0c3d071630f81b9889200520d1c6a30029058617a85c70cfa137c1f2816103461a4a0b0c2f50c6648b487f90790f5601fc0b041a383460fa403985c7035b0bd411e86890102082c01941a387d20f9426f82f50b8e00b400e82910fb648b483c92cf0f55058617a85c70479056e2e2864d0f51042e0058aae81bf388c4ae404b8096037c085415788ce4c820aac3070659054e2158608825b168c12787308257256427e4125890e132a08dc5891b15042622180148147143c00a404387da170418a80430ba2028c2dc40d59e9e32da04cc1fd0baa0b5421487590c42201c6ca403784ea0c1c32c85e10a5a38ac21487ff0ea6443465e84530409005600a80991211005600a85d11b1e277c2ed85d5121e0ca463c4015806e046c4638025002a03541668d7c81ab046c463812b18f2149c6c7803718663b843ff8801024a1d4c0ab812d05f60bd40078b11130e042413987bf2452053c06a412d9b1e00dc6198ee1024a055c32e811b118e04ac63c830d1b8a07ec389412b806e046c4638025002a363c4ef923b186619f42e08043130e05340ab8d991afa3b84092c7ff0e7e046c463803718663dec09540438cba0c5434b87ff0ea64a9c02190c0823700dc6198d8f0cba277c33e864d0b9604940968015038a1a840ab90c5130e0c540a986970ffe1d4c95390c1023607ec0a786df18f1054e4ef8d8f0ba2092463c85d502a904b609285cb0c9a363c01b8c3313be054c18a89870f52242409685d10baa092463c412d9b1e04b48ab4153806e30cc6c7909f025b36d46c741259b1e00dc61989df1afa0c342c98015003209242e8832c81c7098454b40d5806e30cc33189df08a6189422c845b1ac2138463c83d50b4a1f1c3e5908d0e9a1da43ac8037186609cc4ef84d505f20bd46be898706023de470090951c9e4a1419d81e503be460410b409981aa00dc0128597002900de6c789df0cfa049404c8baf002a00dc0ab800b1622450406ac591118d00de4ef867d024a02645d78015105e363c55680d50fce053401b9049130e45246be40d598f2277c04c867d024a2ebc00a8aad0fce41244b8890f0b12026616282c7002a242409289df1afa038c130812d02ae231c2e781610e2608f40e981fb0102054c487859d02b624041b68c7907da09040a682091062035404c810c82a70b1c00a858d096a19d43f487b10f8a054c63c90bb1a2a0db41ea90650df9054e2e789df029a054a071cd7d058e0054484812513be19f400583651622068c46380e32566243c0ab86690b1a173c11e908f072212d4269808112063bf4724823906be406a0d1c2c7002a160c2ca890f096a134c32988b91f1204fc77e412d858e0054484812513be09840ab82010b061c4c63c823b121d0496092812b80162c42092c12b02ae0494487868b025a068c0458597118e056c00a41a38256055c34581a30116231a0d1c12d024a243c0958157001e042432f82f5130e09d415485250b320e441c5837506e2165c00a86711f6e32b45c087e903be094402b81f30ea6443438a8e4f13e904b6092890f0256055c00781090cbe0bd44c382750d16022c4638525225607940ef812d0752166c00a86712152056c3f484730ea64434727845908b61db402b8059170104b61c88125121e04ac0ab800f02120e2c34589090116231c3f68d8e8213042427484ed13a1042608489bc81c7277c3298de70c26056c0718c78825704ac1638014825704ac092890f0ca619c495987ef118e1b1409681558b222422096c9df013e463c1318c7882570b146be4125825a35f417c81251b1e04ac0ab91410fe104b6096815705ea261c348800f066a162c00a85890b1a242424e815318f23ab46c7415393be0fb467e85d11b1e3674196412d8016162c5888015256604ae2c188c6824b0bdc5884121825a26a407e8ad48117164c2c1808b0242155429b8595011e1734326876f247a003c005810f1cae06b42678c291f2a3e6c1d78eb681171734045800f011e1934349408b8b2a164c26785830b2a048429a85930b22023c2e6864d011641dc1ec801923ca002c14683650a2e3e92045c583024214d42ca859104be0c2c2e885370746155429c86370c8a002c2e6821d024a08cc11e92f705ea00646708409243a086c20c82c1012a))))) (q (q (q (ReplayFast.packedGroup 6 0xae2033c06509ca01a403340f580d60a541c482c080d301ac031814d00160a32033c4ed106901960b6872900ca01a4033815b00ce1ca403580f500ca01a414780151a0234c40058c4911f2004c224859903cd05b6145806501ea1ca40348d310b220a02033c7530e5203d4033806500d2237c43084e51a6223fc4858013122235fc450415b90be340415c406b80d6009c1658d1d0f8e1fac55686710cea039c00a88f309ca13c406c406b8596009c03587c70fd62ab433886751222194c42180270b02235425b88f280d705b4421806b045a056a035c281004e01ac31086270ce21fa43a9859101ea01a448891fb1142004c170406b80d601a42d5416d80d601a429685aa81eb0a9c013802501ea009c2668027155a056e2c1891081eb03d43f4816d02b60b3c171800b0ea60a44172428d989a1d4c727828c85cb004c74d887c85831d4c62482e51c9e0b02172c7531132393c62442e3804e0354170c8ff09ca237a167c02701aa242a0adc2cf02b60a02167c2cf00161fa43a98e4f0b2223e2167c59111510b06272889c82db03d4153816c84ff02141ec416d804e00943f487c500d601a40b685a912221f14034917904fd0a36276882082db0b2c033816d051a002c160428d804e00943f487531c9e0b3c1468027004a0b8441e84ed11bd0b86305820085ab160c0bd428d91fe2274178828c859f1394273882c8583009c012887d0a6a182c2c1887709ca05ec43d42a7858a03d2148c0d5004d0a36152801484ff160c421422d804e01ac03484b31559009e13f822d004e0a2e147885e845b0b04146828b00ca01a40d880fd052208b415342c180160a342768876851b0a3440e82c705150a360058817051a2094013881300ca01a416082cf0e763de2167c261109a07842c8883c8583009c409800b102e09cc145806500d206940f085931079009e01382c1106a139441642c189ce13b446c427f851a03d2013c02710b6009c13f42b9801621da013c28d004e03d641284ed1161009e0138063029a03d441084ed113103d607a806700d235fc3ac880723da210c2c5828a855f058c00a40f581ea0a0642684ed11d103d62cb828a804f0abc013828105820abc0138281051a0ae416782d509d603d216ac06700d222a46bf88bc81eb019c03482d51afe22d407a886c85ab21a407a8014859f0ae415780270516393c2cb88a885730abc013828100d601a43ab87bb1a3a16b442184ed11be15fc14542818516212442682b90eae1eec68e858f1079009e157806b00d2009c275884905020ae2013c2af004e0b2a15cc28d00ce01a44108d7f1049009e03580690b521f2c3ac8067004e35fc15c8820804f0a2c013828d112622d4727834510d90ae603580690b521f2c3ac87070516009c03380651afe00541a2886903620ae2165c849058313b447242b981fa0612157c02705ea0a2c2e7821a852301940348290854f165c2c9890a852334c48da8edc851f13b44094027a206009a146c2cd0517214c27688ee850339ac2d4427f89da23ca131c00b158902766b98d650c1a35da04dc5c721c501ce038807301360274302425f8172090c83e82b084b73a4c89a425989da2b52128c43308ba0eec1da900084970dcc67740e781ce12bc4438c5681cf1ddc3fc80e704961284128915d04b2320483a858709a109662c8858120ea3232128cc830b2216046498ecd1915092e07391d9155a1f9c82487ef0d8a1fa43e287b1002a195425083a909aa388c7338fcd0092075412585d504fd092e2c68c8c81cf00542ca88d3122e194455687e90f8a039c2378e2320ea0db46308cb50b0e0f547ba8c5c847f33dc1aa423b83761d8c3ea91b88473002c167422f82ba3b0a114c15d1b65086e7738014842f165c4514205862a31120f9cfa1054d02d605a8df4828f150c0a3413ba5f204ea089c0130225076633f8d988393063c94a40078bf6001a05bc8d5016d07160e58462837f0ea423f419f860e0aba0cac18105b5024601d8091056106062c9816190f20e6c2c18591155a1f9c824819d0fa20c2c8f240b7817e02da0aec5250bb61ffc40088030f621ecc36291350f9a0eac30741338cc2176c186916281330c5404c412f825e0784130822f0266060c14f41338e7e1d8c0c08edc825f07843958725211a1d9c4b6829e808f0784293827503fa44847508d890e861cf402387250f761ac468082290b4e16ac54f80b302ee094c20a819122a504b61ca87ae81ef1a7c00a40d5858a0092056c2f515e102961908325003101f62768c7080f70a240ec405180f6468430f40218a6e1562009c1a30b22004c01085c707da014436f83dd0b7204bc0b285f9072e27fc0ca40218b1200840b085c703721e241a040218026171c03983e909be0294010801f051e447c03e82b8814b171c31d82ef0b1201f60a981c48043004c26f807d0b12008203ec68f0c6641e2010c36b0cfa171c1b483d50f521924144802109e20052010c0190b2e067c27b85990b8e0054224861f0ba20c4c296853d0f8e1eec3d988030ad21a540ae4013802616241f283ed0b8e096c0e240138b8e004c0dc8404802705842e380130cfa1a4c17182dd05c200840418341003e1124220861909c2190c33e83df2696029437240218b8e004c33e869305c6138431c82e1089a166424b401380e2171c26a86310f92) (ReplayFast.packedGroup 6 0x1140ac800b143604b455a402783020b6c0b98525062a196445185db037a49f41a3806b0ffe015c0f786eb032e11ac1a880db0092009a022c15f0b2e03dc05b831504e6056432c88a30bb606f403587ff10021cfc3a987c50e9a3de44338a9f250a0acc15a804502f2033c0e681f1031e067426a81c902621bfc29690b305160d6437540b781ee09cc0ac80b702be058452181d9032a294c451830d11160d843ff873f053605fc4994161863604b605b815f05ea19fc10d40f782c2056497d80f7016e057c325801504762c044b4884104c619f48618b1281ef056405b815f0c9607640ca88a3025a294c07b8d34832b057c325869d2276004c396412d832a085c06f822f025a368a117c22f061e0c4402b85db0d6a158c14882650c220e543e9422f8fda103c84240df8a4a176c715836106c6298c4008803017a037c28587b30e3a1f343c892d0842f14942ed86590ad61ed40fbc8031d8505660b988a30bb607dc10b80b702be08bc0ec8159162608ee163815e845f07dc0ac815f032a4b6c13a82c71601085e080819483ef002c5a7415982b2060416d800b02be3eec1668ac282b3057c0998216816f057c05b88a30d061a445d740b78016056411780b7158617042e7895d1436253c2ea82e682b32b5c05bc1f702be085c2e7815914ca08bc5ed8261047606ec08087630faa3b7419c904304a6104405b41598b9e08bc348825914a607842e085c717ae228c2ea90931cce09c431182750f5a05645bb42598d06057c3488259175e228a12cc5cf04b24bea131d1ed03c6201a12cc101025e17542e089b4845f0b340af41f78b960b6a0c8c58b02bd05ce2cb815e82c3085c0afc00b169e0e6c0af801502c20b6c43c92b304561fbc36287e925f623042e7802b03aa228a0afc39b02be05cc41382c503ee0e6c0b9800b1146064411789bb129e264c4c08ecd1dae055416c89b2845f002c2768ad509da30e4016822b06122e2a0c8c1f70736057c11587f305b6002c172819109da132450d8a6503c6294a0fbc15f05b605cc1cd800b0b8201cc0ce814d25f6064495982588323175c499417382be0e6c0b9801525f6058c0ce417384561fa400582db03762d3a0afc5910a6a160c0bd819c82b31f1c4008dac8137174404d415781660894133414b805e0adc95982aa827714c42978cd905190486977801a8233139c4e240e583f60de2041c17902b100b6005802d01ca2f8a016cac50226173c0418beb04561fbc36287e9005a2fa4459811916f22fb401586f9029a2f9a08cc08317d608ac3f4873f0be2219a041c0830b162f92089c08317ca162c0728be314aa2fac959826281cb0464041c0e501062faa072cbed005a3b345f440838106164c5f1408397da00b45f48ecd17d6020c2cd8bd081bf19642ed85250f4e1ed46d182b10ad5020e016822f17d1016e00c802517c614d4016805b02f61be202dc58b17d6160c0128be2805b00542c48be50b222f8c292802d0b2e2fac0058ac500b616cc1398275162a2de4178867f05ea1fa43d8854f1cce0db45f383c9102a083c317807f1ed204ea02dc59717d616445f180250b222f8c0058ac503be0794016859917a216245f2859717d6194c2e4821d0a4a22b415482f10fd21fbc39f87b503aa3b6c5f385d1132a0ab45f6832d066215a407c8317070e0b8a016c591005a165c5f5402d80160af45f14011805e0adc0dd85830555001e2c685830cfa19a400885c1000e21c41f6802d02260c9c16e86310a06416424b402da5720bdc0ab8d60802303943368583002608ac3f482d10cfa1354334855b0fe61da43e282a901ce004495c82f7099e09a47f7868f02960054016871909e64c842c2828300b64a7406f405b821e400c7bf900502420ebc779402d83f6043c33e84d5002a141c27a932100b600b400e828308ce148c10a84e1012a0d9c1ea808302e616ac84089b50f260dcc4fd414b821e08ac3f4873f05524c347c78f7f1eba4a740c881750e2a0a6c879827902bd00462c180e70cda08ac3f4855b0fe61da417f8365099e037c9868f7f00224bea06fc0e703ee45b40a5826b0376037c5628373158509ae6098dc9181907de47c92b311ad004602b822b0fe61da43f390490fd21ec415482fb067243bc05e824303ee158c39a826b002229dc54690bd15350046196889b0bbe004217dca5b14be45a452c42f7a4464ae2072c6691ee20c7c07242ef98da1754637422b8cea2ab4177822b0ce21954329858d19510a3e0c68411017e0c74370828e85e319c43298655155a0bbc2c48ca885df2ab400a84f10dd90b96521800b17260b6c5ca914115690b8e15c8488804f009c3b64193804e064a127c027049d0046013801085c3009c35c42cf804e452a165c027086d0b060138e36802f009c00b42b9804e1aba153c0270d550a9601387808523009c8a1428f804e2012146c0270d750a2e01386b28503009c863422d944230920f3c1e11d2d05b62768c6882b731a427689e080fb01f44f4413d801625542768ada81eb1a1c34783490ff9023e31487a080d719746d440699aea33c409e8d5680cf284450685d51429011e013804680cb0be404782a480c747ac56b4027804e018c3f486710ca6210c33a8aad11e612dc2c688d480c71d4c035806300ca019c07a8899029a01a207ace4f057101a6033806501ea)) (q (ReplayFast.packedGroup 6 0x1a3432783770002358c06188db067d00e612180610da61ce436786d90c9600e4048815705520cd411c40399aba060c05a4005807a192c32788f9001a008c44f806d009e19343478687011a090c0598335058a0d24137831905fe1cd4139855f0ac61d6c030800500724b4c14e86610e7a1d2415a8139021e356a059c04f001a01b4011803d011a192c32788f90ffa0aa40488dbd0166308c016822b02061df2059c64f11f20aa404880270c9a04e419b80b3077e3eb466a40b38c961a1c64c8145036e331c29084c5195611543d08cea811b227c70b8dc1011a02cc03086d30e72168c70387fd057604e46c0408d804e1a3c3438335069202cc03086d30e721f0c70f858d175500f60068023113e01b4027803d066a0d0c0468e07048a09bc39a855f00c202ce01c8078811b090c13787350abe1d6c030803900d6357203cc64f0097043c6af403d83520034011889f00da013c01e803b00c2368489486d51c2e0234985403b8c9e00e401d810f1ab900f6326864b0c9e0874025807919a62a7401e40798c9e23e4326822b25661fa43f98c85181e335439f8769214202448c6404b8c9e23e444f864d1c2e37843ad81e10daa32143c884e9087500f6325864f11f21934669804b007a49d407b86cd03ce43d429592d2807b00e401e8560809719343258cd30c9e23e46d187b90e8e2bec14f4023804601ac67840238096193c47c8afb016e01e424d80b300da009c1fc83cd004502de0818c9a80f303ec691404b81660034346840100da009c327804b1a2e0f3403c8d2280971a34059800d081201b4013804f1a3e16343068d2711b6341c67f821f0d1e08d4327804b217e4c34678404b8166344c1a6800d1a3e103c346840900da009c027858d0c1a349c46d8d0719fe087c3478235016e340c0e7824300ae030432780c519e2467402580cb01ba1bcc17040c58c9e4c32059c06d004e0f3c691864f00f303ec0878cf080db013c006864d0c960ea40368d1f1a0601e46898cff0b3a072c2ad92d307e21c74676909d257e0fec68b8d1b081e0ec41a983991a4611dc2674079801a01b468f83ab1a2e193432583a90b3a15d469384110ab60edc691804f0182340c67f8109059e33d40c58cfb0a2641b2036c3a9001a193c03680791cd24b641d78e8f1cf204246cb81350147043c6b94079801a01b41d480791cf20ed4747864d0c9600342ce855b00f239e470b804f1bee4b541f8871d1a9a42741fd8e8306a6104c2678477073101e60068e17009e1a341ad92bf197235346fb855b07e101b61d4804f07720ecc0368e0b1c1e4afc0448d371bc2387c1238df880db013c1de83b907520034326864b0b3a01b40208deb1b1a37ea036c55b07660ef41dc83a90c964b5438a86d900da186c7368487099d01b6326864b0c9e16bc3c1806d1ada39f409a84cf09163642036c64f0c9a16bc34692bf038600046a8848f026a34ba027c00d0c9a192c7228d0b1c06227c02786cd21ea01b41d483b9076638e471e80890b3a379496b928a80db00347228d0b113e009c02786cf0db201ac6b28143027e04d47248dc71b0e1a0437d8dab1aca34f40bb8079079e38e2035c64f021d013e327804f00c200e40878d64809f031c71c864d0d1a0ea41de83b31c9238f41ad92bf0e9e070c6b2848f026a361a020d2bd1bed003600a8443008219343258027014616742ad804f1a16348c67f806b1a260eb468b85751a4e340c96a83f10e2a33b46e5806d018a0fdc68d800d1a0e09541ab406b99fe342c1fe8180809f193432580a30b3a156c01380b302b237ec1dd8deb025a013c03541598c9a192c051859d0ab602cc2ba804102be056409692bf009e03ec0b98d6482b3009c02080a30c9a192c2ce855b016615d40af83bb0c5e1a340c7816107ee16d40ac415f8836014c7248e951c3602e412381c507e21c542b18d511b9603141fb92bf1d0e39b400684151c5e0a440c387aa8167009c0af81910165010602083d102dd0656325851a831b192c26940779c7a394c6e780771a8d05be020864b0263143c26941098c964cca020c1090b1a04c4084855b004e057c0208d230167392473e83af1cda0ff46a883f11c35010601381911a16343c68b824500b20eb468983f307fa346c6768413008202cc112816f031a1f6467d4191804e1a3c325868d07760ed47328e3d07fa08f46a38225037d057e67f8def076a37ea098c64d0796009c0988cff1bf60eec6f5835b0e9e01aa098c109079615d40af8130831f342c1dd8e3882bf009c326815f1a160eec71c835b0e9e050c6b2415f8212009c2ad864d0d1a057c0e1839d01f605cc3a781610776060668183f119d905ce6af83f10001058670583f11a85057e01383f7257e02dc0af8e0b0776340a0afc68d0c5e16d42ad864f00ae072c969871502b2344c68d834f0572032c07d919d19e1056632583bb1ce2130c25c8723192904c608483cb0aea156c6918e491cba3a5470d80530172091487e83f10e2a158c86f8d511b960fdc95f8e871cda0d3c20a83db0522064c26a81871b3612548d040239a26345c67f80231a050426326864b0212167205bc0b71a26012467f412d8c9a0f0c2ae40f78486435493a40db890e143c26540b7807a00ec6f5406b81f63572022c4ed0059009e0c892c110f2009c022815f00160b1c5534027804e) (q (ReplayFast.packedGroup 6 0x440de89c480cb130c0134063804e013c005805300c214d4077837b0b9636ec96e8069003601dc25b801500ca1bbc03580630d7a2d140a88ba680d72ab43f3904900d501de029804f00c24b7429a85cb1b7603bc1bd8069003619d43f3904909ca01aa036cae9139a3cd45d3406b8036005476584e70dda0194057899480d300040bd887107be08342b98033106220cc0758d6080bb014c02780610a6a01a44e482d500b901a62c1853502f60132030c0010032013c2e580530b0601840f6822b0fce4124034801501ce12442788ecb00d61bb2034c00b00c201a44ae8b3f03f2271a034c0010016014c027858300c201a411587e90f8a00642e5801500ca124462789eb14ee10e45d3406b840a4b8a034c8f9139207e45a04061801601844ae84ed12ee292c11040618016014c0278583004e12dc03084ed189e3ac44f5852d1806258a030c8f909da282c4bc8c771409016647c833302ea03340fe92a480a71644027c025009e0024600404f804e0b2402780250986014c3f4873f21b60a8484a8b9080a7428c98a405189ca006a027c2c9004a27ca026c4e70035012e2ca8026808309843b2403d86e6009a011ced725c5006e01e801b004e008c2ca89e0804700f4011801b0dda009c276816d0b2216046378ecd18d500f600582b70002008c3769141007a24e411587ef0d8a1fa400a80d9137e03cc97185cf073e0e244f3802b13c900f6011801b0dda450411587f30082009c27681e314d22e642e7859905ea0e24637857d18d9008e03e801b0b36009a00dc00b056e008c00582bf0036012c1b6803d01b2130c376916b214607e49238f630c4e09dc3f487f30f621c143b484ed005a2cdc5cc81b1067a0cec17f854b02da155c2c8818518de053c76e910514d100f601e838e809700f41c780010046005406c84c30dda428c92387e90fde012c27681bb173229a41c485cf05ea0e7c63682ef24ad012e261802301b205b42c885830b9603bc2768c6d18de09b46354023807a002c4aa89e901b2130c33987e90f2e012c01189bf215618a423a83730b062782025c9e3007a27a406c800b098619cc3f786c512aa008c4df90a90c521b1c1b6837313c216442e580ef13ce03fc4f2403d8036012c4cc858b13c6164c4f086ed0b2e0b1c4f3803d12dd012e276813d003600b41638b370e821bb2020c01b0df100f60ae888a807702f414040398452037a018c00120e1006e162801a804703f408189be8037006c166838e8037006c01180650029006e00080230dda194400d860b0016005401782b71d9609cc2e58cf309221d5440092e301324a9c10281fb0ba249dc2f182ee80370b341c7801b004700940ad401b8b224382006c66b00f50026154802513da22341548025161500161db8026800300142cc8000800b003400a8005004e00241da83bd0002112473c400d800a009c004801500021124343868d0c3e022496c4009800206e4002802700021a1c346861f1a3e0ec41db8d170112344a002c01b1a46192c01c8d17004e001468983ab0262347a002c01b1a4619344868005219633d2002c64d0036348c01c8d1700b2342c00086870d1a008c01d83fd009a0fec30f8d1f070600140068cff1a36103468580010c1618bc34680090062341c2dd851d02a61ce40c98d0e806300c421580010c1618bc319868f0432095c009922d042a1e140698cfb0a0e062c16540098002182c347868d043a074c11a8281030e002201dc01b19da342c000860b19fe003462140238b12000200dc64d0036008c01c8e6d06b62dec3a78d9b026a35d201cc0010d0e1a3424380390a1e066430f40238036009c32583b9004600ec06d8e488077006c000811b0036009c1dc80230002112401c803b092a366c23b86191d2a091c22680b90c9e3a1c1a7803d243604d47998068807b105421380010c16156c2f78e1b0b42048c71780e91cb900ee00085891b6d00e6325812480470004343868d0c3e36e4747401b804e192c00d803900460ee41d78e790a1e132c2458d91032a04e46e74023804e00e432581310045006e325803b1cfa04c432584d300021a1c346861f0c9a006c01385131b9e00f473a835d07f61d3c0648d471ada0104374817d00ed00f62898dcf0a0e39e400086870d1a38f405c864d121a014c305864f07aa1034834899b0f1e1e341a58dcb049e0f6c72984d5034e0144245811111ed00ee326890d004e00041d9803b007a11242898dd70272432c6cb403d8c9a243401383b3031a00ee000862d0c623a3c20e844907e604ac24c9053002605a201cd2c501a1008e7328e690766344a006c2431a05001644f80c11a150006002800d004601b4013804f0c9a192c3278001007a163401d80391c2d00ee306813f1b8236f401d8ddc807b0004002800d004601b4013804f0c9e1634025864f021e02746ae803b81220aa45d580f48003003432780010146013c00680011c2e008c036864d0c96193c01ccdf701220aa41bb400180da009c2c6804f000a18340068023113e01b4325803b00c21b3487a80011c3e37f404882a904720d0c730806b267602746cf85f701f63a52000c00100f21934325864f21b6395c19884dc8003227c03086d30e721934325864f00d600e40008d5d21b6395c7db84dc8003090c44f864b01220aa411c833504ce087410f864d0c96) (ReplayFast.packedGroup 6 0x3cc8b587ef1312189c31486c500261b1c4fe836d049a27ec16290870962267200bc00b000e27cc00585830b22005c29a817b056d005e005895d016e164483a88f880231654008400f800e32240168adf13860c245ce4007800e003c00a8017004a0a2417a92f10046173c00e820b040e08f4040807f005220c427980ab014a014a014c01b09ca442200ec5cf05ea08d200bc025001e001c17a8023003a009c11587e90f8a1ec42e790bb217a0db411a8015011a173c032828925e219fc0fd820b040e345475783d503da1bf4203843f089602041928029269602440d6846105ed003e00b804f04561fa43e28007001e3eb43d890bb06da007401390bd03ca131c3f786c50e7e173c10e80151306225c5d380f9005605241698ba2802f013c11587e9000e003c7d687b1003a009c85e81df03ca131c026867d09aa1d4c39f87f3002a018c0168035002e219c07c80cf197a273201ac03511e1005e00a85070fd21cfc433801701fa13ba027c00f04561fa401182950e7e013c5408866809f008c719404d84561fa4003801b09ca008c3f786c50b9e139c4e386ed22ba00ac4e285891391008e00380d5003a151c0118389009a32ec08a404d801e0a5411587e90e7e006c272802d25c6219c0588516806b078c4144023800e00d42e7807301aa00541c4801d001e0a5411587e90ea619b402681fb0412202427c804f07da006c272802d004601b2027c66d000e007401a8015001e01340fd82950b9e0e24216822b0fde1b143f4873f0a8e30a4267804f047a16749a485d10c1e0b7c1438867120d013e21680350cf6001c2e7823107fa017400e8027001e08ac3f786c50fd21cfc003821d0a8e19b42ce855b269215d42e88251047e0a1430781d1048637a40fa404d84660fdc1138c16806b03540078295000e0e2433d801d0cda005422486a3010a058c01a82f3099e02d201ac5cf047a1a2c043401d803a166400a8443000e02a411587e90e7e003c14d862710ce001c2e78547002a04843d8854b06da102437e807f006a1bb41f6804d1a5500d600380150b9e08ac3f487b10e7e003c14d86270a960db4204807f0dfa219c2a381210fde1b1401a8389009a006c87284e709ca00ac4e3404d8b9e485417583e5014900d611587ef0d8a1fa400385cf25c60fb4719802b21d9007600385cf0a8e166400a81210152003c14a802504561f9c82487ef0d8a1fa416f85171d9a00ac32884dd150219ec00e80a300c6114c2f88fad052e09041c4879510620b0c971401d8886049a007c00b04561fa4007895d000e1fbc36285cf003a23e40158332803b002c007895d04561fa40ea8014801f001c00e82af004a0074003800b01aa01342e7800f041e0bd488e8f6907ae2ef403f8029072e00d2007c01d000e19ec027800f010a0052027c01d03460354005801d0b1208ac3f3879d20921664013804f15ee2bb42928cad01360052027c01b009e452455e81c71571013e56681c7132d013611587e72092001c978804e803b002c00e806f00e2206436f804c803b002c47c80d5004a001c120822b0fce412402f806100ee007415b8831014603341998ecd22922b3203bc22b00c21fbc36285cf0066020415b83ed021a1014321842d249a0f7a030ccbb056d017e003814d056d001e06a800680b30c1419d818905ad007e12e8302800f0054003800b05fa009411587e720921fa43d88547017201640f0805f0cfa021403b83ed00c20db42a58523003d01de003800b05fa08ac3f3904900b202e40f0805f0cfa021403b84ed148a29dc184802c80ef24c44a3892f1282250c2ea815480bf006c52384e7126245244a34059800e002c17e802504561fa43d8854700b242ec2a5895d0a4619ec03c80bd02960fb400fc05f02f6084c334801f03ae163403b40598172001c00582fd04561fa43e2854706da152405e895d056e19f40428058817b0bf40a580618b8219ec03090868173001c005822b0fce41243f487530e7e1ec4733854d0aa6148c313836d053225742e081710036139c4a5894d033e258a05bc00b0665001e2a380b70016005405c80070026052a003c0250512151c08380bd256623e40a58ecd000e2b8205ec025020e0a242a38a731d9a052c0038a6e8173151c278814a816f002c00a8025051202dc95984ed09ca006c2788013000e251c49f8ecd128502de0058015004a0a24272801b09e2004c47c800709da0ccc766895a80c7173c03140b583361482059c1e103e50006000829281470004094409d8002070204cc0010369024600081fe811b00041cf4089800220aa042c001079101f6000849080f700042b340798002102a03bc00106bd01ae00080e080d300047b64065800234d2031c00121850186000905880bb000482d405b93fa280454189fa80a705949a54047808e0c8a027c86f10d64524440402f820605047b140118002009c027805300c2017429a80ef06f6172c6dd92dd00221f3c032802f0dda12dc00a8aad09221f9c02d9049015e3b2a017d2dd0a6a172c6dd80ef06f61f3c03280850cea018c0174065800219ec0bd887107be0844418856e80c7000429a85cb002a124403186f907262462031c7f30ed21fbc362918f22da17441248ecb061a1bb2008c04f0016014c030805d00c6019433a87e90fce4124100801b09ca3b2c27386ed25c6)))) (q (q (ReplayFast.packedGroup 6 0x18c00480250b9e04840038013002200842ea801700320194011801d005600bc32e830d014d00ae17a8289006600ac27882e920f2012417f81fb034100ce23280688057059c030401d8012005c00c800f0046076c2e78021002600442ea801500a6048400384ed00661ffc00e802a8067173c3d887c5217a3abc01381fb088611c405487cf0066059c176402b8042004c1bf80108047003c004801700320bd40038021002600442e7805b035e07da00bc021002600442ea801500a619f40078063003e00941838023002e078c40386970cb613c4024402389da003c01080130022001c00a80530cfa018c01283070b9e029c00ec65b09e2007200cc02909da008a009c01500a619f400780630b9e007c0108013013a058c012804f001a13b42c48029006e016a007c01f001600540298009000e017400c8cbb001e00442248599022a00340288066801f006400f8009000e01740f0802100a6003c006802b09da008c0218059058a0104012402b801e003400c805d0012001c00f802100a6005c014804300b20b140978024801f006402e8009000e007c01085270baa00ac276800f008e00a2015c009000e149c00c805d003e012c02380228033007c004800700ba014c009801100320b14012812f0056017c080402b803e0024003801900ba014c0098011002a0b14012812f002e09840f0802109e217041f68097003a00ac0138443210e03b4202836d012a01d4302855103f6189c0d2402b8d96092c2e88cfd00b5006602980130022007c004800700ba078401080150032170402c807d01c6009200cc00d0012001c00f802b09da46a400c402b801a0024003801f235200ba00fc00b0056007a004c5910022160c004402b89da00d2012c0450049008601584ed0041004600884ed007d00262ca860b002a014c005810f00a200242aa817b009a0f6427884cf18523e92004c0270b9603bc02683d91f2e3ae400483af247a3e72000c00121f5019e0f091a71eed01862e781ac800f001c2e9405f800e019a02ec00702d5016e00384f680b3001c2014053800e0e3a028c0071cad013e00381aa809b001c1be404b800e213a024c00718c500fe0038a10806b001c573402f800e2d0a015c007193900a60038ba4804b001c4d24023800e263a010c0071429007e0038960803b001c4ed4019800e25ea00bc007139500460038c98801f001c475400d800e0c4a004c5cb06f60082003c00900220b1400480070b2a009c26185910b06005c016801d20be00345d18ba71d9a2e7a006c017003200242ca822b0fd21cfc003802d003a0a6c311800f004e130c3f3904901164bcc005810f0b2200442c1866d03d209fc0f686ed0d2e3e9417f800d099d00760038019001216440088583002e002c336851704f603f4196815513060bfc0f4828901ca2be2007c007005a0064004808b0cda1644354822b0fce41243f487c50022160c00b800b040207b40078517150203f426e8155015a260a007c0090b22001c2c1820103da0f642ca80270986002c087866d10ea3e92003c0190012165401384c304561fbc3da87e90f2e1cfc2c88583043a005c003810309da00bc272801b04020a6c958862904f211d4024836f03d61c2c15382c110ae211445d883e8013007400a8019002e001c3288009020612ec07990a30fd21fbc3cb87c50d8a45ac27686270c52262423a8389011a0db44fd805b13fa45fc30682368013194400f8007001600b400c801721b600244e18b3b036208ac92490a90fd21fcc00782ff04ee1c1439f8769220a0a7c19e814f0aae061200fc01500320be400382ab0b9e026200ec0071615006600a801f00a20064012801c8033007400882c5003e0074276858300322ab43f390490b2200a4011893f12e22502014caad0fce412450289711415008e0118ecd133d008e55687ef0d8a02ec130915f1405006600f801d0b22008c014801904560b143f786c50b0613b450789471412284c04f89a6803319fc1c080188053007400f84e50036009629a859105a9008e00e8011003e00742c8801704561fa439f8023179a493c5094023858a008c11587e90e7e007c00b8b89249e269a011c023115600a4528402384561fa439f801f002e040c433401f803a164400b802511e229dc64d802b174e09d4011822b0fd21fbc3f987290e7e1d4c3e286c50ed2219c2c18c910872325c162811300b23b7400f918f208617442ee80bf24ee0a940fd86d7007e34c2015c02514ee00742c88c9b11e20b442e5807d02260044014c2a904561fbc3f986c50ed2463c8218edd22da094c1474025803a009401682c50021009600e8591004a00742c181ed23c9009633d801d25ba1644014802301de06cc2df85351b76009404485830056009c85187e70f3a1fbc362817b003600d408c85db2402463c5334035991a48046304029803a1644014804a8057165400e4029803a16fc29a8dbb25ba19ec255802304561fbc362858301de06cc012808914ce26c405d8c60804b00742c1822b0fde1b1400b9237028e07ec76b8b9f148a02ec5d140238022007611587ef0d8a0074003802317c63224536800b001e052c0098c8504c2463c05d915f0ba232041948c828047001c00e82c51676001c00b800b21b6088200ec4bb002e001c00590db01ae0aac58584ed0ca2428c49e89731f9e) (ReplayFast.packedGroup 5 0x36272800c8023006c005802f061a176c014801115d5006e2f585db0bda196402d801b061a008c02b803a8037012402d804b0a4a09cc15485e10bb619642e8806b2592443439e874b0052013c023801b056a045c1c4909500ba03c409b406b805a012c139806988da11ac12d829a80370bfc0278047118a006a02dcfbb0097176c0258069211a016c6bc8273111e3d22034c801015d016e3648807015d012e010802900b500ee0258d791e92446c0c5803a80971b24049402384e60c34197401f84e61ffc40088070e7e1d343b4829b24ba35e200ec04b000e00c45878add12f1002600a80091399004e00e801f0026008c780401d9e06409c00e902c807f00fc7168050803f3c1400f902880cf001c00a4027804e271201ac067006a0442033c5af054601ea00dc01b0459019600d86ee800f1a7c00340638cee001a030c01b133d00b600d802c80bf006c4d1405d80360caa02dc01b181d016600d8acc80ab006c568405380362b2a028c01b15a5013e00d8c1c809b006c58e404b80362c8a024c679000d011e00d8a5a808b009c4e44043804e270a020c02712d500fe00d8e3f23cd00e600d802d061a2aa201bc02712a100d62aa806a804f0054004c007006600d4004859b00162ba45a2801b08ee00b48f180548013006c0038035005a1a7c019800b0b26165c2cd858b004e00245a08b3d1676098c0978b03006228b2004c01b000e00d4019800b0b26165c2cd858b004e00b4050801b000e00242cb8593190a00b401a80330016166c2c58027191a14940f38a730d3e05fc0bc80310e5e2e8a004c01b000e00d4019800b0b26165c2cd858b004e00b434f8037190204bc5378d1100624254004817f010500de186800f1116176c09983470ffe20041d280570e7e1ecc84a80f90f9a0414292813a804f006c0168aa915ca2b8456f800f111614943f04011823e0044013403580420054273800d11a6006c0038c650d3e00b40058ad901fa35bc5cb803114ce04bc2cb8c6080670b1c003402f8b36001a010c593000d006e1668006802f00bc00b8f01003640a200bc01700423c12017d0251dfe0074810402b8b16001a014c597000d009e0478e5e804b1e7c40040238762009a010c3af004d007e1d98026803b0ed4013401b8776009a00cc4b9004d005e1d6802680270ef40134011895a009a007c38b004d0036278801a80131b9c0144007802a014c010867d001e173c0318013002200240038121004a005c006814d0032010c183801d0072016a00ec053002e0034010800f0b9e00540048121029a006433e8063004a007c13a832910e217440fd91f2802f0054029867d001e)) (q (ReplayFast.packedGroup 4 0x404006811d1459003601680310082019400f8ee08013001c010803300020024016804d235e0e5439e4009800e008402180210066000427689731a2246ba003c003005e00840008b0b0012001601e810303ba18a40344003805e000400c8029008a0024016802f004200cc0018b3b061a007c4454003802200b40808015000601941868007145900060178333000200ac59c8033004200a400c8adf15ca00e401282228007088c0028a628003012400e800d006600a4015803f00ba40540078001143e098457a4001801a0ccc019803f00920174782800300560074031802f002238ac817880700021da400b833b006a1c32007c00d066600cc01f804900ba3ff47f981cb202a090c7828003005600a4031802f043a1dec385871f21ea07d4008902f07b200042cf8013040609f4104900a801b00a400a802b00660ccc017802302162b9400d800d001d0096017803d006d008e0158033003a0ccc0338031006e05d42768b390266252200ec02100a6014400e802900aa00ac0cb8058803b0084029802d005e00f2007cafd15ea2bac008800f023e0094715401b82160c3402a4007800e00c2008c02f006600442ed80290042042c5af8b41020600f40598a3b003a0052008c00b0022006c2ed802900a9004600d800b0bb60044014801515ca) (q (ReplayFast.packedGroup 2 0x25d2002c02d000600ac2768060800700840198001009200bc0148003000a001c5af8b41020600f4059810f1f123dcc75b825f1efd001e0028003005200bc0108001000e00b4276805e800f09cc0038cd5008a040c8d7879b007a01a423a400780220472002c007000600bc0338033000200240028011005a) (ReplayFast.packedGroup 0 0x58005005600cc00184dd004e00042768a090142)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33836 : (runProg 6 (evenMask 217) (s33836,get4 s33836 0) p33836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4101 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h64 h78 h84 h92 h102 h106 h111 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s33836 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R Z7605 u83 83),(R u1 Z4 1)⟩,⟨Z1044,(R (R Z5046 u78 78) u127 127),Z1044,Z1044⟩,⟨(R (R u102 Z1971 102) u110 110),Z5633,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R Z2873 u127 127),(R Z6404 u83 83),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4312 u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u57 Z1253 57),Z5288,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2214 u47 47),(R Z5774 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u126 Z3195 126),Z6652,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u12 Z455 12),Z4650,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1554,Z5419,Z1554,Z1554⟩,⟨(R (R u111 Z2451 111) u127 127),(R (R Z5976 u68 68) u82 82),(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,⟨Z3446,(R Z6849 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u46 Z667 46),(R Z4967 u78 78),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u102 Z1757 102),Z5516,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u116 Z2695 116),(R Z6182 u83 83),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3661,(R Z7106 u83 83),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4067 u78 78),Z7769,(R u65 Z23 65)⟩,⟨Z1079,Z5204,Z1079,Z1079⟩,⟨(R u71 Z2016 71),(R Z5649 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),(R Z6448 u83 83),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4399,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 Z1315 92),(R Z5312 u127 127),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2245,Z5800,Z2245,Z2245⟩,⟨(R u126 Z3303 126),(R Z6731 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z512,(R Z4720 u127 127),Z512,Z512⟩,⟨Z1581,Z5439,Z1581,Z1581⟩,⟨(R Z2506 u110 110),(R Z6012 u68 68),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3519,Z6889,Z3519,Z3519⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R Z4987 u78 78),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1814,(R Z5547 u106 106),Z1814,Z1814⟩,⟨Z2735,Z6232,Z2735,Z2735⟩,⟨Z3722,Z7162,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4102 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),Z5222,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z2059 102),Z5685,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2960 121),(R Z6510 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4478,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1393 u83 83),(R Z5339 u127 127),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u12 Z2261 12),(R Z5836 u127 127),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3328,(R (R Z6751 u68 68) u83 83),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z559 12),(R Z4933 u78 78),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1635,(R Z5470 u106 106),Z1635,Z1635⟩,⟨(R u121 Z2550 121),Z6068,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3566,Z7012,Z3566,Z3566⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z5014 u78 78) u106 106),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R Z1843 u52 52),Z5579,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6298 u83 83),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3789,(R Z7244 u88 88),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4231,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1197,(R Z5248 u106 106),Z1197,Z1197⟩,⟨(R u121 Z2123 121),(R Z5758 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3033 57),Z6598,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4570 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1478,(R Z5377 u106 106),Z1478,Z1478⟩,⟨(R Z2346 u110 110),(R Z5867 u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3384,(R Z6787 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z637,(R Z4950 u78 78),Z637,Z637⟩,⟨(R u65 Z1695 65),Z5497,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,(R Z6120 u83 83),Z2629,Z2629⟩,⟨Z3614,Z7070,Z3614,Z3614⟩⟩,⟨⟨Z882,(R Z5030 u78 78),Z882,Z882⟩,⟨(R Z1896 u38 38),(R Z5610 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2836,(R (R Z6350 u82 82) u83 83),Z2836,Z2836⟩,⟨Z3837,(R Z7407 u82 82),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3899 u78 78),(R Z7629 u83 83),(R u1 Z11 1)⟩,⟨Z1053,(R (R Z5050 u78 78) u127 127),Z1053,Z1053⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5637 u127 127),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R Z2877 u127 127),(R Z6416 u83 83),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4331 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1274 121),Z5299,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 Z2221 111),(R (R Z5778 u106 106) u127 127),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u126 Z3201 126),Z6660,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z465,Z4682,Z465,Z465⟩,⟨Z1558,Z5425,Z1558,Z1558⟩,⟨(R u46 Z2467 46),(R Z5984 u68 68),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3472,(R Z6856 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),(R Z4973 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,(R Z5520 u127 127),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6192 u88 88),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3668,(R Z7124 u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4081 u78 78) u106 106),Z7778,(R u65 Z28 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5209,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R Z5663 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z6468,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4411,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R Z5317 u106 106),Z1341,Z1341⟩,⟨(R u12 Z2249 12),(R Z5810 u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z3315 u127 127),(R (R Z6735 u68 68) u83 83),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4731 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1600,(R Z5444 u106 106),Z1600,Z1600⟩,⟨(R u57 Z2515 57),(R Z6028 u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3528,Z6894,Z3528,Z3528⟩⟩,⟨⟨Z758,(R (R Z4992 u78 78) u106 106),Z758,Z758⟩,⟨Z1818,Z5559,Z1818,Z1818⟩,⟨(R (R Z2743 u54 54) u61 61),Z6248,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3760,(R Z7188 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4107 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),Z5230,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2070 102),Z5698,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2964 121),(R Z6518 u88 88),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),Z4494,(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5344,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2285,(R Z5852 u127 127),Z2285,Z2285⟩,⟨Z3339,(R Z6756 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4937 u78 78),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1656 u88 88),Z5476,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2570,Z6076,Z2570,Z2570⟩,⟨Z3572,Z7041,Z3572,Z3572⟩⟩,⟨⟨Z811,(R (R Z5018 u78 78) u106 106),Z811,Z811⟩,⟨Z1849,(R Z5583 u127 127),Z1849,Z1849⟩,⟨(R u126 Z2813 126),(R Z6308 u88 88),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3806,Z7274,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4259,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1204 u20 20),(R Z5269 u106 106),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2131 u106 106),(R Z5762 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z3059 121),Z6610,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4579 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1496,(R (R Z5381 u106 106) u127 127),Z1496,Z1496⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5871 u127 127),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3390,(R (R Z6797 u68 68) u82 82),Z3390,Z3390⟩⟩,⟨⟨(R Z646 u78 78),(R Z4954 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1703 65),Z5501,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),Z6134,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3619,Z7077,Z3619,Z3619⟩⟩,⟨⟨(R Z886 u20 20),(R Z5034 u78 78),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u102 Z1902 102),(R Z5614 u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2840,(R Z6368 u82 82),Z2840,Z2840⟩,⟨Z3859,Z7464,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4054 u78 78),Z7674,(R u1 Z15 1)⟩,⟨Z1067,(R Z5054 u78 78),Z1067,Z1067⟩,⟨(R u7 Z1987 7),Z5641,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6424 u83 83),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z4362,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1280 121),Z5304,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2226 111),(R (R Z5782 u106 106) u127 127),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u126 Z3208 126),Z6676,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z4691 u127 127),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1563,Z5429,Z1563,Z1563⟩,⟨(R u111 Z2486 111),(R Z5996 u68 68),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3495,(R Z6865 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4978 u78 78) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,Z5529,Z1787,Z1787⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6206,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3696,Z7145,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4086 u78 78),Z7798,(R u65 Z33 65)⟩,⟨Z1110,Z5214,Z1110,Z1110⟩,⟨Z2047,(R Z5667 u106 106),Z2047,Z2047⟩,⟨(R u121 Z2952 121),Z6480,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4431 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1362 u28 28),(R Z5326 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2253,(R Z5827 u127 127),Z2253,Z2253⟩,⟨Z3320,(R Z6741 u68 68),Z3320,Z3320⟩⟩,⟨⟨Z545,(R Z4924 u78 78),Z545,Z545⟩,⟨(R Z1604 u127 127),Z5451,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2522 57),Z6040,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3545,Z6900,Z3545,Z3545⟩⟩,⟨⟨(R u12 Z770 12),(R Z4996 u78 78),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1823,(R Z5565 u127 127),Z1823,Z1823⟩,⟨Z2758,Z6264,Z2758,Z2758⟩,⟨Z3776,Z7195,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,(R Z4114 u78 78),Z88,Z88⟩,⟨(R u7 Z1148 7),(R Z5234 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2081,(R Z5704 u127 127),Z2081,Z2081⟩,⟨(R u57 Z3019 57),Z6572,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4509 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1447,Z5349,Z1447,Z1447⟩,⟨(R Z2293 u76 76),(R Z5859 u127 127),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3353,(R Z6760 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z602,(R (R Z4942 u78 78) u106 106),Z602,Z602⟩,⟨(R u1 Z1668 1),Z5484,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6086,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3589,Z7048,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z825 1),(R Z5022 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 Z1861 116),(R Z5588 u106 106),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2825,Z6324,Z2825,Z2825⟩,⟨Z3824,(R Z7294 u83 83),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4266,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,(R Z5273 u106 106),Z1235,Z1235⟩,⟨(R u46 Z2149 46),(R Z5766 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6626,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z440,(R (R Z4585 u106 106) u127 127),Z440,Z440⟩,⟨(R u126 Z1530 126),Z5395,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u111 Z2428 111),(R Z5958 u68 68),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3427,(R (R Z6811 u68 68) u83 83),Z3427,Z3427⟩⟩,⟨⟨Z653,(R Z4959 u78 78),Z653,Z653⟩,⟨Z1715,Z5506,Z1715,Z1715⟩,⟨(R u116 Z2642 116),Z6146,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3635,(R Z7087 u82 82),Z3635,Z3635⟩⟩,⟨⟨Z935,(R Z5038 u78 78),Z935,Z935⟩,⟨Z1923,Z5620,Z1923,Z1923⟩,⟨Z2849,(R Z6376 u82 82),Z2849,Z2849⟩,⟨Z3863,Z7485,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4060 u78 78),(R Z7705 u88 88),(R u65 Z19 65)⟩,⟨Z1074,Z5194,Z1074,Z1074⟩,⟨(R u71 Z2007 71),Z5645,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2910 116),(R Z6432 u83 83),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4383 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5308,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2239,(R Z5786 u106 106),Z2239,Z2239⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6713 u68 68),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z497 12),Z4702,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1569,Z5435,Z1569,Z1569⟩,⟨Z2497,(R Z6004 u68 68),Z2497,Z2497⟩,⟨Z3503,Z6885,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z739 71),(R Z4983 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1791,(R Z5543 u106 106),Z1791,Z1791⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6216,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3713,Z7153,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4096 u78 78),Z7823,(R u1 Z37 1)⟩,⟨(R Z1126 u88 88),Z5218,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2055,(R (R Z5671 u106 106) u127 127),Z2055,Z2055⟩,⟨(R u121 Z2956 121),(R Z6502 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4455,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1366 u28 28),Z5331,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u12 Z2257 12),Z5832,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3324,(R Z6747 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u12 Z551 12),(R Z4929 u78 78),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5466 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z6052 u83 83),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,Z6928,Z3550,Z3550⟩⟩,⟨⟨Z782,(R Z5000 u78 78),Z782,Z782⟩,⟨Z1831,Z5573,Z1831,Z1831⟩,⟨Z2769,Z6280,Z2769,Z2769⟩,⟨Z3783,(R Z7211 u82 82),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4118 u78 78) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),Z5243,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2097 57),(R Z5754 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3029 57),Z6582,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4559 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5373 u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2302 46),Z5863,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3373,(R (R Z6780 u68 68) u83 83),Z3373,Z3373⟩⟩,⟨⟨Z615,(R Z4946 u78 78),Z615,Z615⟩,⟨(R u1 Z1677 1),(R Z5493 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2611 u82 82),Z6108,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3596,(R Z7057 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z856 65),(R Z5026 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1888,Z5595,Z1888,Z1888⟩,⟨Z2829,Z6332,Z2829,Z2829⟩,⟨Z3829,(R Z7349 u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4276 u106 106),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u57 Z1245 57),Z5280,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2198,(R Z5770 u106 106),Z2198,Z2198⟩,⟨(R u116 (R u92 Z3117 92) 116),Z6634,(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨Z446,Z4602,Z446,Z446⟩,⟨(R u126 Z1541 126),(R Z5414 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u111 Z2434 111),(R Z5968 u68 68),(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3437,(R (R Z6831 u68 68) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u46 Z659 46),(R Z4963 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u102 Z1739 102),(R Z5511 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2651,Z6168,Z2651,Z2651⟩,⟨Z3649,(R Z7099 u83 83),Z3649,Z3649⟩⟩,⟨⟨Z943,(R Z5042 u78 78),Z943,Z943⟩,⟨(R u102 Z1956 102),Z5628,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2855,(R Z6384 u82 82),Z2855,Z2855⟩,⟨Z3875,(R Z7563 u82 82),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R Z7608 u83 83),(R u1 Z5 1)⟩,⟨Z1046,(R Z5047 u78 78),Z1046,Z1046⟩,⟨(R (R u102 Z1972 102) u110 110),Z5634,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2874,(R (R Z6406 u83 83) u88 88),Z2874,Z2874⟩⟩,⟨⟨(R Z294 u78 78),Z4322,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1268 121),(R Z5291 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u111 Z2216 111),(R Z5775 u106 106),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u126 Z3197 126),Z6654,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z456 12),Z4654,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1555,(R Z5421 u106 106),Z1555,Z1555⟩,⟨(R (R u111 Z2452 111) u127 127),(R (R Z5978 u68 68) u83 83),(R (R u111 Z2452 111) u127 127),(R (R u111 Z2452 111) u127 127)⟩,⟨Z3447,(R Z6851 u68 68),Z3447,Z3447⟩⟩,⟨⟨(R u46 Z670 46),(R (R Z4969 u78 78) u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1762 u106 106),Z5517,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6184 u83 83),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3663,Z7110,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4070 u78 78),Z7771,(R u65 Z25 65)⟩,⟨Z1082,Z5205,Z1082,Z1082⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5650,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u57 Z2941 57),(R Z6452 u88 88),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4402,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 Z1317 92),Z5313,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u12 Z2246 12),Z5802,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u126 Z3304 126),(R Z6732 u68 68),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z519,Z4722,Z519,Z519⟩,⟨Z1582,Z5440,Z1582,Z1582⟩,⟨Z2507,(R Z6014 u68 68),Z2507,Z2507⟩,⟨Z3521,(R Z6890 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z748 71),(R Z4988 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1815,(R Z5548 u106 106),Z1815,Z1815⟩,⟨Z2738,Z6236,Z2738,Z2738⟩,⟨Z3746,Z7163,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4103 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),Z5223,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z2067 102),(R Z5686 u127 127),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2961 121),(R Z6512 u88 88),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4482,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5340,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u12 Z2262 12),(R Z5837 u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3333,(R Z6752 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z561 12),(R Z4934 u78 78),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u92 Z1638 92),(R Z5471 u106 106),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u121 Z2551 121),Z6070,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3568,Z7038,Z3568,Z3568⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z5015 u78 78) u106 106),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1845,(R Z5580 u127 127),Z1845,Z1845⟩,⟨(R u126 Z2807 126),(R Z6300 u83 83),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3801,Z7261,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z194,Z4234,Z194,Z194⟩,⟨Z1198,Z5250,Z1198,Z1198⟩,⟨(R u121 Z2125 121),(R Z5759 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3034 57),Z6600,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4571 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1481,(R Z5378 u106 106),Z1481,Z1481⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5868 u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3385,(R Z6788 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z638,(R (R Z4951 u78 78) u127 127),Z638,Z638⟩,⟨(R u65 Z1698 65),(R Z5498 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2631,Z6122,Z2631,Z2631⟩,⟨Z3615,(R Z7071 u88 88),Z3615,Z3615⟩⟩,⟨⟨Z883,(R Z5031 u78 78),Z883,Z883⟩,⟨Z1897,(R Z5611 u106 106),Z1897,Z1897⟩,⟨Z2837,(R (R Z6352 u82 82) u83 83),Z2837,Z2837⟩,⟨Z3839,(R Z7419 u83 83),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3927,Z7656,(R u1 Z12 1)⟩,⟨Z1054,(R Z5051 u78 78),Z1054,Z1054⟩,⟨Z1977,Z5638,Z1977,Z1977⟩,⟨Z2878,(R Z6418 u83 83),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z315 7),Z4342,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),Z5301,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u111 Z2222 111),(R Z5779 u106 106),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u126 Z3203 126),Z6670,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4683,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1559,Z5426,Z1559,Z1559⟩,⟨(R u46 Z2469 46),(R (R Z5986 u68 68) u88 88),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3488,(R Z6858 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z710 7),(R Z4975 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R Z5522 u106 106),Z1773,Z1773⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6200,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3670,(R Z7127 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4082 u78 78) u106 106),Z7783,(R u65 Z30 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5210,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5664 u106 106),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6472,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4417 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1355,Z5319,Z1355,Z1355⟩,⟨Z2250,Z5814,Z2250,Z2250⟩,⟨Z3317,(R (R Z6737 u68 68) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z541 u76 76),(R Z4921 u78 78),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1601 u127 127),Z5446,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2516 57),Z6030,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3530,Z6895,Z3530,Z3530⟩⟩,⟨⟨(R u12 Z759 12),(R Z4993 u78 78),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1819,Z5561,Z1819,Z1819⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6250 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3762,(R Z7189 u83 83),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4110 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),Z5231,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z2071 102),Z5699,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6520 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z387,Z4498,Z387,Z387⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5346,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2289 u106 106),Z5854,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3341,(R Z6757 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4938 u78 78),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1659,Z5478,Z1659,Z1659⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6078,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3574,Z7044,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5019 u78 78) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u116 Z1850 116),Z5584,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6316,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3809,Z7279,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4260,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u20 20),(R Z5270 u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2141 46),(R Z5763 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z3060 121),Z6612,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4581 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1497,Z5387,Z1497,Z1497⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5872 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3417,(R (R Z6798 u68 68) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4956 u78 78) u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1704 65),(R Z5502 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),Z6138,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3620,Z7078,Z3620,Z3620⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5035 u78 78) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1903 102),(R Z5615 u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2842,(R Z6370 u82 82),Z2842,Z2842⟩,⟨Z3860,Z7470,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4055 u78 78),(R Z7698 u88 88),(R u1 Z16 1)⟩,⟨Z1070,(R (R Z5055 u78 78) u127 127),Z1070,Z1070⟩,⟨(R u7 Z1990 7),(R Z5642 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6426 u83 83),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4371,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1282,Z5305,Z1282,Z1282⟩,⟨Z2230,(R Z5783 u106 106),Z2230,Z2230⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6688,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4694,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1565,Z5431,Z1565,Z1565⟩,⟨(R u111 Z2487 111),(R Z5998 u68 68),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3498,(R Z6874 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z722 7),(R Z4979 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,Z5530,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6208,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3703,Z7146,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4090 u78 78),Z7799,(R u65 Z34 65)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5215,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2052 u38 38),(R Z5668 u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2953 121),Z6492,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4432 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),Z5327,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,Z5828,Z2254,Z2254⟩,⟨Z3321,(R Z6742 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z547 12),(R Z4925 u78 78),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1605 u127 127),(R Z5453 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2524 57),Z6044,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3546,Z6902,Z3546,Z3546⟩⟩,⟨⟨(R u12 Z771 12),(R Z4997 u78 78),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1825,Z5568,Z1825,Z1825⟩,⟨Z2761,Z6268,Z2761,Z2761⟩,⟨Z3778,Z7197,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4115 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),Z5235,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z5706 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3020 57),Z6574,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4510 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,(R Z5351 u127 127),Z1461,Z1461⟩,⟨(R (R Z2294 u76 76) u106 106),Z5860,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3357,(R Z6763 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z605,(R Z4943 u78 78),Z605,Z605⟩,⟨(R u1 Z1672 1),Z5486,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6098,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3591,Z7049,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z827 1),(R Z5023 u78 78),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1866 u68 68),Z5589,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2826,Z6326,Z2826,Z2826⟩,⟨Z3826,Z7303,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4273 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5274 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2154 46),(R (R Z5767 u106 106) u127 127),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6628,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z441 12),(R (R Z4587 u106 106) u127 127),(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R u126 Z1533 126),(R Z5396 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u111 Z2429 111),(R Z5960 u68 68),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3428,(R (R Z6814 u68 68) u83 83),Z3428,Z3428⟩⟩,⟨⟨Z654,(R Z4960 u78 78),Z654,Z654⟩,⟨Z1726,(R Z5507 u127 127),Z1726,Z1726⟩,⟨(R u116 Z2644 116),Z6150,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3642,(R Z7091 u82 82),Z3642,Z3642⟩⟩,⟨⟨(R Z938 u20 20),(R Z5039 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1951 102),Z5622,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2850,(R Z6378 u82 82),Z2850,Z2850⟩,⟨Z3864,(R Z7535 u82 82),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4062 u78 78),(R Z7708 u88 88),(R u65 Z20 65)⟩,⟨Z1075,Z5196,Z1075,Z1075⟩,⟨(R u71 Z2010 71),(R Z5646 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2916 116),(R Z6434 u83 83),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4390,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5309 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2242,(R (R Z5787 u106 106) u127 127),Z2242,Z2242⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6714 u68 68),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4706 u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1574,Z5436,Z1574,Z1574⟩,⟨Z2498,(R Z6006 u68 68),Z2498,Z2498⟩,⟨Z3505,Z6886,Z3505,Z3505⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z4984 u78 78),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1799,(R Z5544 u106 106),Z1799,Z1799⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6218,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3715,Z7154,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4098 u78 78),Z7829,(R u1 Z38 1)⟩,⟨(R Z1127 u82 82),Z5219,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R Z2056 u38 38),Z5673,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2957 121),(R Z6504 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4456,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 Z1373 92),Z5332,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u12 Z2258 12),Z5833,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3325,(R Z6748 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z553 12),(R Z4930 u78 78),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5467 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z6056,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3551,Z6942,Z3551,Z3551⟩⟩,⟨⟨Z804,(R (R Z5001 u78 78) u127 127),Z804,Z804⟩,⟨Z1833,(R Z5576 u127 127),Z1833,Z1833⟩,⟨Z2770,Z6292,Z2770,Z2770⟩,⟨Z3784,(R Z7222 u83 83),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4119 u78 78) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1177 u83 83) u88 88),Z5244,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u57 Z2099 57),(R Z5755 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3030 57),Z6584,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4562 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5374 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2304 46),Z5864,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3375,(R (R Z6782 u68 68) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z620,(R Z4947 u78 78),Z620,Z620⟩,⟨(R u65 Z1689 65),Z5494,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6110,Z2613,Z2613⟩,⟨Z3609,Z7059,Z3609,Z3609⟩⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R Z5027 u78 78),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R Z1893 u38 38),(R Z5597 u127 127),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2830,Z6336,Z2830,Z2830⟩,⟨Z3830,Z7366,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4283,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u57 Z1248 57),(R Z5284 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2210 u47 47),(R Z5771 u106 106),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6636,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u12 Z451 12),Z4614,(R u12 Z451 12),(R u12 Z451 12)⟩,⟨(R u126 Z1544 126),Z5415,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u111 Z2438 111),(R Z5970 u68 68),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3441,(R (R Z6832 u68 68) u88 88),Z3441,Z3441⟩⟩,⟨⟨(R u46 Z661 46),(R Z4964 u78 78),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u102 Z1744 102),Z5513,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2656,Z6172,Z2656,Z2656⟩,⟨Z3651,(R Z7101 u83 83),Z3651,Z3651⟩⟩,⟨⟨Z1023,(R Z5043 u78 78),Z1023,Z1023⟩,⟨(R u102 Z1957 102),Z5630,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2863,(R Z6386 u82 82),Z2863,Z2863⟩,⟨Z3880,(R (R Z7579 u83 83) u88 88),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R Z7614 u83 83),(R u1 Z6 1)⟩,⟨Z1049,(R Z5048 u78 78),Z1049,Z1049⟩,⟨(R (R u102 Z1974 102) u110 110),Z5635,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R Z2875 u127 127),(R (R Z6408 u83 83) u88 88),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4329 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1270 121),Z5293,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,(R Z5776 u106 106),Z2217,Z2217⟩,⟨(R u126 Z3199 126),Z6656,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z457,Z4666,Z457,Z457⟩,⟨Z1556,Z5423,Z1556,Z1556⟩,⟨(R (R u111 Z2453 111) u127 127),(R (R Z5980 u68 68) u83 83),(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,⟨Z3452,(R Z6852 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R Z673 u30 30),(R Z4971 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1765,Z5518,Z1765,Z1765⟩,⟨(R u116 Z2697 116),Z6188,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3665,Z7114,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4071 u78 78),Z7772,(R u65 Z26 65)⟩,⟨Z1088,(R Z5207 u127 127),Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z5651 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),Z6460,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4406,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u92 Z1326 92),Z5314,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2247,Z5804,Z2247,Z2247⟩,⟨(R u126 Z3305 126),(R Z6733 u68 68),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z531,(R Z4727 u127 127),Z531,Z531⟩,⟨Z1590,Z5441,Z1590,Z1590⟩,⟨(R u57 Z2509 57),(R Z6016 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,Z6892,Z3522,Z3522⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z4989 u78 78),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1816,(R Z5549 u106 106),Z1816,Z1816⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6240 u82 82),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3749,Z7169,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4105 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),(R Z5225 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z2068 102),Z5691,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z2962 121),(R Z6514 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4486,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5342 u106 106),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2273,Z5848,Z2273,Z2273⟩,⟨Z3335,(R (R Z6753 u68 68) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z564 12),(R Z4935 u78 78),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1642,(R (R Z5472 u106 106) u127 127),Z1642,Z1642⟩,⟨Z2556,Z6072,Z2556,Z2556⟩,⟨Z3569,(R Z7039 u82 82),Z3569,Z3569⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z5016 u78 78) u106 106),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1846,Z5581,Z1846,Z1846⟩,⟨(R u126 Z2809 126),Z6304,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3803,Z7267,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4238,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1202,(R Z5257 u127 127),Z1202,Z1202⟩,⟨(R u121 Z2126 121),(R (R Z5760 u106 106) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3047 121),Z6602,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4575 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,(R Z5379 u106 106),Z1487,Z1487⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5869,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3386,(R Z6789 u68 68),Z3386,Z3386⟩⟩,⟨⟨Z641,(R Z4952 u78 78),Z641,Z641⟩,⟨(R u65 Z1700 65),Z5499,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z6126 u88 88),Z2632,Z2632⟩,⟨Z3616,Z7075,Z3616,Z3616⟩⟩,⟨⟨Z884,(R Z5032 u78 78),Z884,Z884⟩,⟨(R u102 Z1899 102),(R Z5612 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2838,(R (R Z6358 u82 82) u88 88),Z2838,Z2838⟩,⟨Z3854,(R Z7440 u88 88),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3935 u106 106),Z7663,(R u1 Z13 1)⟩,⟨Z1056,(R Z5052 u78 78),Z1056,Z1056⟩,⟨(R u7 Z1981 7),Z5639,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,(R Z6420 u83 83),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z316 7),Z4350,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R Z5302 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,(R Z5780 u106 106),Z2223,Z2223⟩,⟨(R u126 Z3204 126),Z6672,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),Z4686,(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨Z1560,Z5427,Z1560,Z1560⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z5988 u68 68) u88 88),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3489,(R Z6859 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z713 7),(R Z4976 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1779,Z5523,Z1779,Z1779⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6202,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3689,Z7140,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4083 u78 78) u106 106),Z7787,(R u65 Z31 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5212 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2030,(R Z5665 u106 106),Z2030,Z2030⟩,⟨(R u121 Z2949 121),Z6476,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z334,(R Z4429 u106 106),Z334,Z334⟩,⟨Z1358,Z5323,Z1358,Z1358⟩,⟨(R u12 Z2251 12),(R Z5816 u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3318,(R Z6739 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R Z543 u76 76),(R Z4922 u78 78),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1602 u127 127),Z5448,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2518 57),Z6032,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,Z6896,Z3531,Z3531⟩⟩,⟨⟨Z762,(R Z4994 u78 78),Z762,Z762⟩,⟨Z1820,Z5562,Z1820,Z1820⟩,⟨(R Z2745 u61 61),(R Z6252 u88 88),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3763,(R Z7191 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4111 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),Z5232,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u102 Z2072 102),(R Z5701 u127 127),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6530 u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4502,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5347,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5855,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3351,(R Z6758 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4939 u78 78),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u1 Z1663 1),Z5479,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6082,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3575,Z7046,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5020 u78 78) u106 106) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 Z1852 116),(R Z5585 u127 127),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u126 Z2816 126),Z6318,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3821,Z7283,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4263,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1206,(R Z5271 u106 106),Z1206,Z1206⟩,⟨(R u46 Z2143 46),(R Z5764 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3071,Z6614,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z431 65),(R Z4582 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1498,(R Z5389 u127 127),Z1498,Z1498⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5954 u68 68),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3422,(R (R Z6802 u68 68) u82 82),Z3422,Z3422⟩⟩,⟨⟨(R Z649 u78 78),(R Z4957 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1712,Z5504,Z1712,Z1712⟩,⟨(R Z2637 u52 52),Z6142,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3632,Z7081,Z3632,Z3632⟩⟩,⟨⟨(R Z890 u20 20),(R Z5036 u78 78),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u102 Z1905 102),(R (R Z5616 u106 106) u127 127),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2843,(R Z6372 u82 82),Z2843,Z2843⟩,⟨Z3861,Z7475,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4058 u78 78),(R Z7701 u88 88),(R u1 Z17 1)⟩,⟨Z1072,(R (R Z5056 u78 78) u127 127),Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z5643,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z2905 116),(R Z6428 u83 83),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4374,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1288,(R Z5306 u127 127),Z1288,Z1288⟩,⟨(R u111 Z2233 111),(R Z5784 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6698,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),Z4695,(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨Z1566,(R Z5433 u106 106),Z1566,Z1566⟩,⟨(R u111 Z2488 111),(R Z6000 u68 68),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3500,(R Z6880 u68 68),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4981 u78 78) u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1789,(R Z5531 u127 127),Z1789,Z1789⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6212,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3706,Z7148,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z35,(R Z4091 u78 78),Z7808,Z35⟩,⟨(R (R Z1124 u82 82) u88 88),Z5216,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2053 u38 38),(R Z5669 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2954 121),(R Z6498 u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4443,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),Z5328,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2255 12),Z5829,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3322,(R Z6743 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4927 u78 78) u106 106),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1606,(R Z5464 u106 106),Z1606,Z1606⟩,⟨(R u121 Z2538 121),(R Z6048 u82 82),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3547,Z6912,Z3547,Z3547⟩⟩,⟨⟨(R u12 Z775 12),(R Z4998 u78 78),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1827,Z5570,Z1827,Z1827⟩,⟨Z2766,Z6272,Z2766,Z2766⟩,⟨Z3780,Z7198,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4116 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5237 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R Z5707 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z6576,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4511 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5353 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2295,(R Z5861 u127 127),Z2295,Z2295⟩,⟨Z3359,(R Z6764 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z606,(R Z4944 u78 78),Z606,Z606⟩,⟨(R u1 Z1674 1),(R Z5487 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2589 116),Z6100,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3593,Z7052,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z828 1),(R Z5024 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨Z2827,Z6328,Z2827,Z2827⟩,⟨Z3827,(R Z7316 u82 82),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z247,(R Z4274 u106 106),Z247,Z247⟩,⟨(R u57 Z1242 57),(R Z5275 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2160 u58 58),(R Z5768 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6630,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z4588 u106 106) u127 127),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u126 Z1535 126),Z5409,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u111 Z2431 111),(R Z5962 u68 68),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3433,(R Z6825 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R u46 Z656 46),(R Z4961 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1728,(R Z5508 u127 127),Z1728,Z1728⟩,⟨(R u116 Z2645 116),Z6154,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3644,(R Z7095 u83 83),Z3644,Z3644⟩⟩,⟨⟨(R Z940 u20 20),(R Z5040 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1953 102),Z5623,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2852,(R Z6380 u82 82),Z2852,Z2852⟩,⟨Z3866,(R Z7538 u82 82),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4063 u78 78),(R Z7714 u88 88),(R u65 Z21 65)⟩,⟨Z1076,(R Z5198 u106 106),Z1076,Z1076⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5647,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u116 Z2921 116),(R Z6436 u83 83),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4391,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5310,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2243,(R (R Z5788 u106 106) u127 127),Z2243,Z2243⟩,⟨(R u126 Z3301 126),(R Z6716 u68 68),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4718 u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1579,Z5437,Z1579,Z1579⟩,⟨Z2499,(R Z6008 u68 68),Z2499,Z2499⟩,⟨Z3506,(R Z6887 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z742 71),(R Z4985 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1805,(R Z5545 u106 106),Z1805,Z1805⟩,⟨(R u116 Z2713 116),Z6220,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3716,Z7157,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4099 u78 78),Z7839,(R u1 Z39 1)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5220,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u102 Z2057 102),Z5678,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z2958 121),(R Z6506 u88 88),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4459,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u92 Z1377 92),Z5335,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2259,(R Z5834 u127 127),Z2259,Z2259⟩,⟨Z3326,(R Z6749 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z555 12),(R Z4931 u78 78),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5468 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6058 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,(R Z6955 u82 82),Z3563,Z3563⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z5012 u78 78) u106 106),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1836,Z5577,Z1836,Z1836⟩,⟨(R u126 Z2800 126),(R Z6294 u82 82),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3786,(R Z7223 u83 83),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4206,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1191,Z5245,Z1191,Z1191⟩,⟨Z2105,(R Z5756 u106 106),Z2105,Z2105⟩,⟨(R u57 Z3031 57),Z6586,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4564 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1475,(R Z5375 u106 106),Z1475,Z1475⟩,⟨(R u111 Z2332 111),(R Z5865 u127 127),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3378,(R Z6785 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z621,(R Z4948 u78 78),Z621,Z621⟩,⟨(R u65 Z1692 65),Z5495,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2625,(R Z6114 u82 82),Z2625,Z2625⟩,⟨Z3611,Z7064,Z3611,Z3611⟩⟩,⟨⟨Z871,(R (R Z5028 u78 78) u127 127),Z871,Z871⟩,⟨(R Z1894 u38 38),(R Z5608 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2831,Z6346,Z2831,Z2831⟩,⟨Z3833,Z7379,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u102 Z286 102),Z4291,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u57 Z1250 57),Z5285,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2212 u47 47),(R Z5772 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6638,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4618 u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1547 u78 78),(R Z5416 u127 127),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R (R u111 Z2448 111) u127 127),(R Z5972 u68 68),(R (R u111 Z2448 111) u127 127),(R (R u111 Z2448 111) u127 127)⟩,⟨Z3443,(R (R Z6835 u68 68) u88 88),Z3443,Z3443⟩⟩,⟨⟨Z663,(R (R Z4965 u78 78) u127 127),Z663,Z663⟩,⟨(R u102 Z1750 102),Z5514,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2665 u83 83),Z6176,(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3654,(R Z7102 u83 83),Z3654,Z3654⟩⟩,⟨⟨Z1032,(R Z5044 u78 78),Z1032,Z1032⟩,⟨(R u102 Z1963 102),(R Z5631 u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2864,(R Z6398 u82 82),Z2864,Z2864⟩,⟨Z3881,(R Z7601 u83 83),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R Z7623 u83 83),(R u1 Z7 1)⟩,⟨Z1051,(R Z5049 u78 78),Z1051,Z1051⟩,⟨(R (R u102 Z1975 102) u110 110),Z5636,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R Z2876 u127 127),(R Z6414 u83 83),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4330 u106 106),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u121 Z1271 121),Z5296,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u111 Z2220 111),(R Z5777 u106 106),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u126 Z3200 126),Z6658,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z459,Z4674,Z459,Z459⟩,⟨Z1557,Z5424,Z1557,Z1557⟩,⟨Z2454,(R Z5982 u68 68),Z2454,Z2454⟩,⟨Z3458,(R Z6855 u68 68),Z3458,Z3458⟩⟩,⟨⟨Z705,(R Z4972 u78 78),Z705,Z705⟩,⟨Z1768,Z5519,Z1768,Z1768⟩,⟨(R u116 Z2698 116),(R Z6190 u88 88),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3666,(R Z7120 u88 88),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4074 u78 78),Z7777,(R u65 Z27 65)⟩,⟨(R Z1097 u30 30),Z5208,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5652 u127 127),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u57 Z2946 57),Z6464,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4408,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1339 u82 82),Z5315,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2248,Z5809,Z2248,Z2248⟩,⟨(R u126 Z3306 126),(R (R Z6734 u68 68) u82 82),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z535,(R Z4729 u127 127),Z535,Z535⟩,⟨Z1591,(R Z5442 u127 127),Z1591,Z1591⟩,⟨(R u57 Z2512 57),(R Z6026 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,Z6893,Z3524,Z3524⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z4990 u78 78) u127 127),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1817,(R (R Z5550 u106 106) u127 127),Z1817,Z1817⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6244 u83 83),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3756,Z7184,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4106 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),Z5227,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z2069 102),(R Z5697 u127 127),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z2963 121),(R Z6516 u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4490,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5343,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2274,Z5850,Z2274,Z2274⟩,⟨Z3337,(R Z6755 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z4936 u78 78) u127 127),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u92 Z1644 92),Z5475,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2560,Z6074,Z2560,Z2560⟩,⟨Z3570,(R Z7040 u83 83),Z3570,Z3570⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z5017 u78 78) u106 106),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u116 Z1847 116),Z5582,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6306 u88 88),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3805,Z7268,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4240,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1203 u20 20),(R Z5268 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),(R Z5761 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3058 121),Z6604,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4578 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1495,(R Z5380 u106 106),Z1495,Z1495⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5870 u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3388,(R Z6792 u68 68),Z3388,Z3388⟩⟩,⟨⟨Z644,(R Z4953 u78 78),Z644,Z644⟩,⟨(R u65 Z1701 65),Z5500,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,(R Z6128 u88 88),Z2633,Z2633⟩,⟨Z3617,Z7076,Z3617,Z3617⟩⟩,⟨⟨(R Z885 u20 20),(R Z5033 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1900 102),(R Z5613 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2839,(R (R Z6360 u82 82) u88 88),Z2839,Z2839⟩,⟨Z3858,Z7457,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3939,Z7669,(R u1 Z14 1)⟩,⟨Z1058,(R (R Z5053 u78 78) u127 127),Z1058,Z1058⟩,⟨(R u7 Z1984 7),Z5640,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6422 u83 83),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4355,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),Z5303,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,(R Z5781 u106 106),Z2224,Z2224⟩,⟨(R u126 Z3206 126),Z6674,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),(R Z4690 u127 127),(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨Z1562,Z5428,Z1562,Z1562⟩,⟨(R u111 Z2485 111),(R Z5994 u68 68),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3491,(R Z6864 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z716 7),(R Z4977 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1782,Z5524,Z1782,Z1782⟩,⟨(R u116 Z2703 116),Z6204,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3690,Z7141,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4084 u78 78) u106 106),Z7793,(R u65 Z32 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5213,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2036,(R Z5666 u106 106),Z2036,Z2036⟩,⟨(R u121 Z2951 121),Z6478,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4430 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1361,Z5324,Z1361,Z1361⟩,⟨(R u12 Z2252 12),Z5824,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3319,(R Z6740 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R Z544 u76 76),(R Z4923 u78 78),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1603 u127 127),Z5449,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u57 Z2521 57),Z6034,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3534,Z6897,Z3534,Z3534⟩⟩,⟨⟨(R u12 Z764 12),(R Z4995 u78 78),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1822,Z5563,Z1822,Z1822⟩,⟨Z2757,Z6260,Z2757,Z2757⟩,⟨Z3775,Z7194,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4113 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),Z5233,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2076,Z5702,Z2076,Z2076⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6532 u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 (R Z1443 u76 76) 92),Z5348,(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5858,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3352,(R Z6759 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z599,(R Z4940 u78 78),Z599,Z599⟩,⟨(R u1 Z1666 1),(R Z5480 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6084,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3579,Z7047,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z823 1),(R Z5021 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1858 116),(R Z5586 u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6322,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3823,Z7289,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4264,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1207 u20 20),(R Z5272 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z2147 46),(R Z5765 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6616,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z436,(R Z4583 u106 106),Z436,Z436⟩,⟨Z1499,Z5390,Z1499,Z1499⟩,⟨(R u46 (R Z2370 u38 38) 46),(R Z5956 u68 68),(R u46 (R Z2370 u38 38) 46),(R u46 (R Z2370 u38 38) 46)⟩,⟨Z3425,(R (R Z6810 u68 68) u83 83),Z3425,Z3425⟩⟩,⟨⟨Z651,(R Z4958 u78 78),Z651,Z651⟩,⟨Z1714,(R Z5505 u127 127),Z1714,Z1714⟩,⟨(R u116 Z2640 116),Z6144,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3633,(R Z7086 u82 82),Z3633,Z3633⟩⟩,⟨⟨Z932,(R Z5037 u78 78),Z932,Z932⟩,⟨Z1914,Z5619,Z1914,Z1914⟩,⟨Z2848,(R Z6374 u82 82),Z2848,Z2848⟩,⟨Z3862,Z7479,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4059 u78 78),(R Z7704 u88 88),(R u1 Z18 1)⟩,⟨Z1073,Z5193,Z1073,Z1073⟩,⟨(R u7 Z1996 7),Z5644,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z2909 116),(R Z6430 u83 83),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4381 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1296,Z5307,Z1296,Z1296⟩,⟨(R u111 Z2234 111),(R (R Z5785 u106 106) u127 127),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6700,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z493,Z4698,Z493,Z493⟩,⟨Z1568,Z5434,Z1568,Z1568⟩,⟨(R u111 Z2489 111),(R Z6002 u68 68),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3501,Z6884,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z736 71),(R Z4982 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1790,(R Z5542 u106 106),Z1790,Z1790⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6214,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3708,Z7151,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4094 u78 78),Z7814,(R u1 Z36 1)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5217,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2054 u38 38),(R Z5670 u106 106),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z2955 121),(R Z6500 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4450,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1365 u28 28),(R Z5330 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2256,(R Z5831 u127 127),Z2256,Z2256⟩,⟨Z3323,(R Z6744 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u12 Z550 12),(R Z4928 u78 78),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1614,(R Z5465 u106 106),Z1614,Z1614⟩,⟨(R u121 Z2541 121),(R Z6050 u83 83),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3548,Z6913,Z3548,Z3548⟩⟩,⟨⟨(R u12 Z777 12),(R Z4999 u78 78),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1829,(R Z5571 u127 127),Z1829,Z1829⟩,⟨Z2767,Z6276,Z2767,Z2767⟩,⟨Z3782,(R Z7210 u82 82),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4117 u78 78) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),Z5242,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2095 57),(R Z5753 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),Z6580,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4554 u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5362 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2300 46),(R Z5862 u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3372,(R (R Z6779 u68 68) u82 82),Z3372,Z3372⟩⟩,⟨⟨Z609,(R Z4945 u78 78),Z609,Z609⟩,⟨(R u1 Z1675 1),Z5492,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2598 116),Z6102,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3594,(R Z7055 u83 83),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z854 65),(R Z5025 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1885,Z5594,Z1885,Z1885⟩,⟨Z2828,Z6330,Z2828,Z2828⟩,⟨Z3828,Z7339,Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z268,(R Z4275 u106 106),Z268,Z268⟩,⟨(R u57 Z1244 57),(R (R Z5276 u106 106) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2189,(R Z5769 u106 106),Z2189,Z2189⟩,⟨(R u116 (R u92 Z3106 92) 116),Z6632,(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩⟩,⟨⟨(R u12 Z444 12),Z4594,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u126 Z1539 126),(R Z5411 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u111 Z2432 111),(R Z5964 u68 68),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3434,(R (R Z6830 u68 68) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z657,(R Z4962 u78 78),Z657,Z657⟩,⟨(R Z1734 u38 38),Z5509,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2647 116),Z6166,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3645,(R (R Z7096 u83 83) u88 88),Z3645,Z3645⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z5041 u78 78) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u102 Z1954 102),(R Z5624 u127 127),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2854,(R Z6382 u82 82),Z2854,Z2854⟩,⟨Z3868,(R Z7542 u82 82),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4066 u78 78),(R Z7729 u88 88),(R u65 Z22 65)⟩,⟨Z1077,Z5203,Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z5648,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2928 u88 88),(R Z6446 u83 83),(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R u71 Z327 71),Z4392,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5311 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2244,Z5792,Z2244,Z2244⟩,⟨(R u126 Z3302 126),(R Z6727 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4719 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1580,Z5438,Z1580,Z1580⟩,⟨Z2500,(R Z6010 u68 68),Z2500,Z2500⟩,⟨Z3517,(R Z6888 u83 83),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z745 71),(R Z4986 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1813,(R Z5546 u106 106),Z1813,Z1813⟩,⟨Z2719,Z6230,Z2719,Z2719⟩,⟨Z3719,Z7159,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4101 u78 78),Z7845,(R u1 Z40 1)⟩,⟨Z1129,(R Z5221 u127 127),Z1129,Z1129⟩,⟨(R u102 Z2058 102),(R Z5679 u127 127),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2959 121),(R Z6508 u88 88),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4474 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1386,Z5337,Z1386,Z1386⟩,⟨(R u12 Z2260 12),Z5835,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3327,(R (R Z6750 u68 68) u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u12 Z557 12),(R Z4932 u78 78),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u92 Z1633 92),(R Z5469 u106 106),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u121 Z2548 121),(R Z6060 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,Z7005,Z3564,Z3564⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z5013 u78 78) u106 106),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R Z1839 u52 52),Z5578,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2803 126),(R Z6296 u82 82),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3787,(R Z7243 u88 88),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4215 u106 106),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1196,(R Z5246 u127 127),Z1196,Z1196⟩,⟨(R u121 Z2121 121),(R Z5757 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3032 57),Z6588,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4567 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1476,(R Z5376 u106 106),Z1476,Z1476⟩,⟨(R u111 Z2336 111),Z5866,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3382,(R Z6786 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z625,(R Z4949 u78 78),Z625,Z625⟩,⟨(R u65 Z1694 65),Z5496,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,(R Z6118 u83 83),Z2626,Z2626⟩,⟨Z3613,(R Z7069 u83 83),Z3613,Z3613⟩⟩,⟨⟨Z873,(R Z5029 u78 78),Z873,Z873⟩,⟨(R Z1895 u38 38),(R Z5609 u106 106),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2833,Z6348,Z2833,Z2833⟩,⟨Z3835,Z7384,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4306,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u57 Z1251 57),Z5287,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2213,(R (R Z5773 u106 106) u127 127),Z2213,Z2213⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6640,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u12 Z453 12),Z4627,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1553,Z5418,Z1553,Z1553⟩,⟨(R (R u111 Z2450 111) u127 127),(R (R Z5974 u68 68) u82 82),(R (R u111 Z2450 111) u127 127),(R (R u111 Z2450 111) u127 127)⟩,⟨Z3445,(R Z6848 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u46 Z665 46),(R Z4966 u78 78),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u102 Z1751 102),Z5515,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u116 Z2694 116),(R Z6180 u82 82),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3656,(R Z7103 u83 83),Z3656,Z3656⟩⟩,⟨⟨Z1041,(R Z5045 u78 78),Z1041,Z1041⟩,⟨(R u102 Z1969 102),Z5632,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2872 u127 127),(R Z6400 u82 82),(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨Z3882,(R Z7604 u83 83),Z3882,Z3882⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33836 ok33836)
