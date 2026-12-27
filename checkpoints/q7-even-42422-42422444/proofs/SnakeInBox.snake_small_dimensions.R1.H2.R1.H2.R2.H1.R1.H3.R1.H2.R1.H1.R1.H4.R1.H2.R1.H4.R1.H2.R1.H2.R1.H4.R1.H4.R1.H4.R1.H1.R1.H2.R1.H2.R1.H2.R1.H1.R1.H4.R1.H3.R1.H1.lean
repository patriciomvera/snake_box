import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s31371 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116976278524854279) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 8265060162915189489688) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 8855419040162426601526) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 6493929530858903093260) (lf 2023603) (lf 2023603))) (node (node (lf 352267) (lf 100064886849590) (lf 352267) (lf 352267)) (node (lf 58827026571307) (lf 128649974464540) (lf 58827026571307) (lf 58827026571307)) (node (lf 14295916739) (lf 1117015860944044104) (lf 14295916739) (lf 14295916739)) (node (lf 3326223) (lf 6051252713483388846100) (lf 3326223) (lf 3326223))) (node (node (lf 1812127763) (lf 1117004867103031372) (lf 1812127763) (lf 1812127763)) (node (lf 417813) (lf 1116985074618155048) (lf 417813) (lf 417813)) (node (lf 15101264080) (lf 9372026976508780085344) (lf 15101264080) (lf 15101264080)) (node (lf 3227973) (lf 891795195900248086) (lf 3227973) (lf 3227973))) (node (node (lf 7969714099905612644488) (lf 83567715778584) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 14161584323) (lf 139646433034284) (lf 14161584323) (lf 14161584323)) (node (lf 130857655943338) (lf 6272631650169745866760) (lf 130857655943338) (lf 130857655943338)) (node (lf 3375473) (lf 936839988938145830) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1335431) (lf 123154631229468) (lf 1335431) (lf 1335431)) (node (lf 92370051022980) (lf 1008889886260592664) (lf 92370051022980) (lf 92370051022980)) (node (lf 112713499443340) (lf 9372026953419035902006) (lf 112713499443340) (lf 112713499443340)) (node (lf 17114800375) (lf 720652913172807692) (lf 17114800375) (lf 17114800375))) (node (node (lf 112159850864778) (lf 1080963975187660854) (lf 112159850864778) (lf 112159850864778)) (node (lf 11068532859376786292772) (lf 1080980466318344220) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 972894631594852500) (lf 9150566957436944203852) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3178785) (lf 7231916391796985692180) (lf 3178785) (lf 3178785))) (node (node (lf 1946361877) (lf 1053962168901124186) (lf 1946361877) (lf 1946361877)) (node (lf 135801968320663) (lf 9150503887250951602216) (lf 135801968320663) (lf 135801968320663)) (node (lf 15168209060) (lf 118760410144836) (lf 15168209060) (lf 15168209060)) (node (lf 3490125) (lf 7010528444612839030810) (lf 3490125) (lf 3490125))) (node (node (lf 981871590588432522) (lf 8264898033328603856920) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14295867589) (lf 123152148201516) (lf 14295867589) (lf 14295867589)) (node (lf 69826438324303) (lf 7453250292487068925960) (lf 69826438324303) (lf 69826438324303)) (node (lf 3187075) (lf 8781587021274110623786) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 1008898684836642856) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 819747494782369820) (lf 1384489) (lf 1384489)) (node (lf 13893198023) (lf 1080983764853276730) (lf 13893198023) (lf 13893198023)) (node (lf 2089087) (lf 972874285930905612) (lf 2089087) (lf 2089087))) (node (node (lf 1695883) (lf 6845579275) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 1117021358502264860) (lf 11879702699) (lf 11879702699)) (node (lf 136354476007636) (lf 1008922871609426004) (lf 136354476007636) (lf 136354476007636)) (node (lf 3440941) (lf 972891878654083092) (lf 3440941) (lf 3440941))) (node (node (lf 1237015) (lf 1117015862219309152) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 8855446054063609479208) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214782563847118569510) (lf 7674476113383164837896) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3359067) (lf 747687704405524516) (lf 3359067) (lf 3359067))) (node (node (lf 6375596059) (lf 1116976278525018136) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874311) (lf 981884780365168694) (lf 57729796874311) (lf 57729796874311)) (node (lf 1144046262788145326) (lf 891787499318853640) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 100064886702087) (lf 972886384317087812) (lf 100064886702087) (lf 100064886702087)))) (node (node (node (lf 1122313) (lf 116557561364524) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 123151745122332) (lf 57727112224777) (lf 57727112224777)) (node (lf 132506252353743) (lf 112157031759944) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293443) (lf 6272568606372032331796) (lf 3293443) (lf 3293443))) (node (node (lf 5436088337) (lf 9328967752) (lf 5436088337) (lf 5436088337)) (node (lf 11879702697) (lf 1144006672784916520) (lf 11879702697) (lf 11879702697)) (node (lf 6510338139) (lf 9150593986731289870426) (lf 6510338139) (lf 6510338139)) (node (lf 3227961) (lf 7010501420816051503126) (lf 3227961) (lf 3227961))) (node (node (lf 2214797335) (lf 1117021359777448042) (lf 2214797335) (lf 2214797335)) (node (lf 12819292319) (lf 954863182198259756) (lf 12819292319) (lf 12819292319)) (node (lf 61030211084363) (lf 7010438362724686807048) (lf 61030211084363) (lf 61030211084363)) (node (lf 3408231) (lf 792724800190939174) (lf 3408231) (lf 3408231))) (node (node (lf 10625473221738958618640) (lf 1008889885857628184) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99739700883462732043010058) (lf 8265060179407863906358) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175186096) (lf 6124985642184786214924) (lf 16175186096) (lf 16175186096)) (node (lf 83571943997464) (lf 1071975471858434118) (lf 83571943997464) (lf 83571943997464))))) (node (node (node (node (lf 155659) (lf 1143997877296545816) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 9150503878454858579992) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 8634085132875273601078) (lf 44535388872717) (lf 44535388872717)) (node (lf 135255098540210) (lf 7674521151578461880332) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1400971) (lf 954863185889493046) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 112155286896668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981901281160872082) (lf 136347495743560) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227927) (lf 7674566191972782178324) (lf 3227927) (lf 3227927))) (node (node (lf 12013707411) (lf 1008922874092453972) (lf 12013707411) (lf 12013707411)) (node (lf 4228309043) (lf 981877083783888936) (lf 4228309043) (lf 4228309043)) (node (lf 1859683) (lf 1117024657037197414) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 936831192845123606) (lf 3342663) (lf 3342663))) (node (node (lf 972865490711117960) (lf 1008889885857382424) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15235342531) (lf 1080976068271767596) (lf 15235342531) (lf 15235342531)) (node (lf 7315742797) (lf 6272640657369000624136) (lf 7315742797) (lf 7315742797)) (node (lf 3359091) (lf 1071947978162028582) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335443) (lf 136348502523932) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 9371954879332323426328) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 136347495497786) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 6272640659568023879692) (lf 2039929) (lf 2039929))) (node (node (lf 385041) (lf 1116992772475125814) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 119853613269020) (lf 1433647) (lf 1433647)) (node (lf 5570617367) (lf 1080976068271980620) (lf 5570617367) (lf 5570617367)) (node (lf 3293473) (lf 7305766418486741418004) (lf 3293473) (lf 3293473))) (node (node (lf 46731190509573) (lf 1117012563684425818) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107986125593821334) (lf 954855486825070632) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 57731273482311) (lf 118761215451216) (lf 57731273482311) (lf 57731273482311)) (node (lf 3342673) (lf 8781541976481743814682) (lf 3342673) (lf 3342673))) (node (node (lf 18143888187405) (lf 9150341748868272947224) (lf 18143888187405) (lf 18143888187405)) (node (lf 954875284410613892) (lf 1144037459110920236) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 110621361578709332299202606) (lf 972874285662470152) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3416479) (lf 891809489551409200) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 1053934681110429736) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 954855485616750620) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412361) (lf 1053965465221333050) (lf 53331750412361) (lf 53331750412361)) (node (lf 14093884496544902398014) (lf 972886380558991372) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433759) (lf 131948912001035) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 1144050653250650140) (lf 11745452199) (lf 11745452199)) (node (lf 136354476007576) (lf 9371954912317672259668) (lf 136354476007576) (lf 136354476007576)) (node (lf 3178801) (lf 81370840547348) (lf 3178801) (lf 3178801))) (node (node (lf 100615582834835) (lf 128649974824971) (lf 100615582834835) (lf 100615582834835)) (node (lf 11585104751532957843482) (lf 1080956277062680616) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66527500755017) (lf 7010429355525432049672) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490139) (lf 8781415881189735350308) (lf 3490139) (lf 3490139))) (node (node (lf 10805829787) (lf 7527091320773662916632) (lf 10805829787) (lf 10805829787)) (node (lf 44535120437257) (lf 1080963973643714614) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856913489) (lf 909801898499457032) (lf 62129856913489) (lf 62129856913489)) (node (lf 83564762955787) (lf 936856481612562500) (lf 83564762955787) (lf 83564762955787)))) (node (node (node (lf 79791760605864921497911300) (lf 128652189450284) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7046766601) (lf 100059450884124) (lf 7046766601) (lf 7046766601)) (node (lf 132506252353681) (lf 116555078336584) (lf 132506252353681) (lf 132506252353681)) (node (lf 3514795) (lf 7453160227091591118868) (lf 3514795) (lf 3514795))) (node (node (lf 11879456909) (lf 131948912115723) (lf 11879456909) (lf 11879456909)) (node (lf 16174686377) (lf 7822239234749645635624) (lf 16174686377) (lf 16174686377)) (node (lf 6510338079) (lf 1144034160576086106) (lf 6510338079) (lf 6510338079)) (node (lf 3359035) (lf 8781397859094644441110) (lf 3359035) (lf 3359035))) (node (node (lf 1677893641) (lf 1117024658043895920) (lf 1677893641) (lf 1677893641)) (node (lf 1144019320927797406) (lf 1053942375476805676) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 58830516477995) (lf 675614717204676616) (lf 58830516477995) (lf 58830516477995)) (node (lf 3342697) (lf 855775194974240806) (lf 3342697) (lf 3342697))) (node (node (lf 10625756950164750401552) (lf 1116976278525132824) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 129206509478091) (lf 9150503894947532996662) (lf 129206509478091) (lf 129206509478091)) (node (lf 1007735) (lf 7231790286609372577804) (lf 1007735) (lf 1007735)) (node (lf 954846689523597323) (lf 972891882277961802) (lf 954846689523597323) (lf 954846689523597323))))) (node (node (node (node (lf 548899) (lf 100064618266652) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 8855392002071987912728) (lf 12013887651) (lf 12013887651)) (node (lf 12249124496039062568972) (lf 1053942375477198902) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 991351) (lf 7231817308207136849932) (lf 991351) (lf 991351))) (node (node (lf 42333143965709) (lf 1008906381149601846) (lf 42333143965709) (lf 42333143965709)) (node (lf 128654538793098) (lf 6845693980) (lf 128654538793098) (lf 128654538793098)) (node (lf 1531270608053633044) (lf 1144042956669141064) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195163) (lf 7305649324896429572116) (lf 3195163) (lf 3195163))) (node (node (lf 14161207443) (lf 1117009264881107028) (lf 14161207443) (lf 14161207443)) (node (lf 3691307031) (lf 1080956277062434856) (lf 3691307031) (lf 3691307031)) (node (lf 1925347) (lf 9372026982006338224234) (lf 1925347) (lf 1925347)) (node (lf 3195211) (lf 6125039693076896153626) (lf 3195211) (lf 3195211))) (node (node (lf 85231410240267290920763402) (lf 1143997876691763224) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 116555078336556) (lf 1613893) (lf 1613893)) (node (lf 7315497005) (lf 7453232278088559411208) (lf 7315497005) (lf 7315497005)) (node (lf 3506547) (lf 7305766430581369323562) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1089541) (lf 139647305891868) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 1143997876692369432) (lf 96218610196643) (lf 96218610196643)) (node (lf 6375989323) (lf 1008922871206674490) (lf 6375989323) (lf 6375989323)) (node (lf 16712122584) (lf 8781397853597086302220) (lf 16712122584) (lf 16712122584))) (node (node (lf 81605370723245044590002182) (lf 4832313355) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1053965465221333020) (lf 7449485359) (lf 7449485359)) (node (lf 1540295950055653446) (lf 9150666036628746534988) (lf 1540295950055653446) (lf 1540295950055653446)) (node (lf 3260711) (lf 7674728321559367811092) (lf 3260711) (lf 3260711))) (node (node (lf 117108257235091) (lf 123154362843232) (lf 117108257235091) (lf 117108257235091)) (node (lf 991287) (lf 9371900844932887904296) (lf 991287) (lf 991287)) (node (lf 65427989127239) (lf 5682227753418909384712) (lf 65427989127239) (lf 65427989127239)) (node (lf 3473749) (lf 972886381901168672) (lf 3473749) (lf 3473749))) (node (node (lf 1279039888305586188) (lf 83567715909656) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 113263053914246) (lf 1080992560946429996) (lf 113263053914246) (lf 113263053914246)) (node (lf 132507192090799) (lf 7305793433487435923464) (lf 132507192090799) (lf 132507192090799)) (node (lf 3539325) (lf 1071953475720249392) (lf 3539325) (lf 3539325)))) (node (node (node (lf 73735) (lf 1116985075625295912) (lf 73735) (lf 73735)) (node (lf 2751782921) (lf 1053934678895296540) (lf 2751782921) (lf 2751782921)) (node (lf 62128917192777) (lf 131948912361530) (lf 62128917192777) (lf 62128917192777)) (node (lf 140204243271870) (lf 909804097522712588) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1187857) (lf 139647037456442) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 918826688060948520) (lf 16040452263) (lf 16040452263)) (node (lf 12765696389844703002698) (lf 8855491114249139077204) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3309873) (lf 693636812295585814) (lf 3309873) (lf 3309873))) (node (node (lf 711652314142883974) (lf 136348502524006) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638576148511) (lf 9150638995239772962856) (lf 34638576148511) (lf 34638576148511)) (node (lf 66528037642281) (lf 7674512142180183867400) (lf 66528037642281) (lf 66528037642281)) (node (lf 3318163) (lf 7674728330355460833316) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 819738701910687768) (lf 12819095707) (lf 12819095707)) (node (lf 12101424440460528091144) (lf 981884780365283382) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 62129454063665) (lf 118756383375368) (lf 62129454063665) (lf 62129454063665)) (node (lf 83571943768088) (lf 972888583474593862) (lf 83571943768088) (lf 83571943768088)))) (node (node (node (lf 6198790635083801870468) (lf 136347495268363) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121808009) (lf 1008906378532012060) (lf 97318121808009) (lf 97318121808009)) (node (lf 1080987069898670224) (lf 1144030862041055304) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3293449) (lf 675621314945531924) (lf 3293449) (lf 3293449))) (node (node (lf 14026940553) (lf 136347495497739) (lf 14026940553) (lf 14026940553)) (node (lf 450611) (lf 8633895973994342301736) (lf 450611) (lf 450611)) (node (lf 8523603999) (lf 9372063002007264231514) (lf 8523603999) (lf 8523603999)) (node (lf 3506491) (lf 855766398881218582) (lf 3506491) (lf 3506491))) (node (node (lf 88520954929289) (lf 1144050653250650119) (lf 88520954929289) (lf 88520954929289)) (node (lf 1450145) (lf 128649974464556) (lf 1450145) (lf 1450145)) (node (lf 109412288167125515646877738) (lf 6272586614173472079880) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457387) (lf 7453376409769309945894) (lf 3457387) (lf 3457387))) (node (node (lf 10805780625) (lf 1008889885857742872) (lf 10805780625) (lf 10805780625)) (node (lf 129207314800843) (lf 954863183406465078) (lf 129207314800843) (lf 129207314800843)) (node (lf 1007699) (lf 972858892767887372) (lf 1007699) (lf 1007699)) (node (lf 1008889888475185176) (lf 118761215295568) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 1204357) (lf 9328607260) (lf 1204357) (lf 1204357)) (node (lf 3020234789) (lf 981868288496320536) (lf 3020234789) (lf 3020234789)) (node (lf 112713566560397) (lf 8855491097756464660534) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800631) (lf 6125039685380314759180) (lf 8523800631) (lf 8523800631))) (node (node (lf 80999653353768227677749252) (lf 1053942377423388726) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741897609229) (lf 1117004865827602460) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 8634031101774372962380) (lf 117112149942421) (lf 117112149942421)) (node (lf 3391773) (lf 7231889370199221420052) (lf 3391773) (lf 3391773))) (node (node (lf 1220629) (lf 1144030862041055243) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 8265060171711282511912) (lf 100617327796375) (lf 100617327796375)) (node (lf 15772442787) (lf 666609718919331852) (lf 15772442787) (lf 15772442787)) (node (lf 3375437) (lf 6272640667264605274138) (lf 3375437) (lf 3375437))) (node (node (lf 120407194820755) (lf 756688305114120216) (lf 120407194820755) (lf 120407194820755)) (node (lf 11953832472922519257092) (lf 1144030862041055276) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 62129856929839) (lf 8781397851398063046664) (lf 62129856929839) (lf 62129856929839)) (node (lf 3424633) (lf 891806191016525866) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630585349) (lf 92368305340456) (lf 4630585349) (lf 4630585349)) (node (lf 783718705347707014) (lf 9150666008041444212760) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7449862223) (lf 1117009263874179130) (lf 7449862223) (lf 7449862223)) (node (lf 1007707) (lf 7674611223571009454092) (lf 1007707) (lf 1007707))) (node (node (lf 1433745) (lf 119852807700491) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 131948912361500) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930389) (lf 981901273845153876) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244331) (lf 891794096388620308) (lf 3244331) (lf 3244331))) (node (node (lf 116558434312338) (lf 1080987063388209163) (lf 116558434312338) (lf 116558434312338)) (node (lf 991257) (lf 9150566937645734903848) (lf 991257) (lf 991257)) (node (lf 65427854647335) (lf 6493884492663606050824) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408215) (lf 936836690403262496) (lf 3408215) (lf 3408215))) (node (node (lf 4228128799) (lf 1008889885857513496) (lf 4228128799) (lf 4228128799)) (node (lf 113263053914246) (lf 1144046255204073516) (lf 113263053914246) (lf 113263053914246)) (node (lf 140203773485231) (lf 882780300064096264) (lf 140203773485231) (lf 140203773485231)) (node (lf 3441023) (lf 936853183077679166) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1122439) (lf 100064886702124) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 100059182366748) (lf 26940786647049) (lf 26940786647049)) (node (lf 101553901283135817486237712) (lf 1144042956669141050) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3187075) (lf 1071933684510949388) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 119856096297032) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672361) (lf 92365822197800) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698561690) (lf 9372026969911710318676) (lf 14698561690) (lf 14698561690)) (node (lf 3424565) (lf 720658410730946582) (lf 3424565) (lf 3424565))) (node (node (lf 1253401) (lf 139646433280011) (lf 1253401) (lf 1253401)) (node (lf 11732696719070832476190) (lf 9372062974519473537064) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 13282160193960348811304) (lf 5682272789415183171592) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3490145) (lf 7010528451209908797478) (lf 3490145) (lf 3490145))) (node (node (lf 53328528793629) (lf 9371765728147973521432) (lf 53328528793629) (lf 53328528793629)) (node (lf 50033081294923) (lf 1080963973643829302) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577312605488242360368) (lf 5534689831825006821388) (lf 13577312605488242360368) (lf 13577312605488242360368)) (node (lf 819738704393715736) (lf 936857580453101638) (lf 819738704393715736) (lf 819738704393715736)))) (node (node (node (lf 756688309946753158) (lf 100064618299446) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 96768366002312) (lf 1144014369366392860) (lf 96768366002312) (lf 96768366002312)) (node (lf 6107603027) (lf 1117012562409111624) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 7305604288900155785236) (lf 3211535) (lf 3211535))) (node (node (lf 7674638256168252833928) (lf 112157031759883) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959840787) (lf 92363809046568) (lf 3959840787) (lf 3959840787)) (node (lf 193520556818512) (lf 8855491120846208843872) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277119) (lf 7674728322658879438870) (lf 3277119) (lf 3277119))) (node (node (lf 119307817394325) (lf 756688302966538264) (lf 119307817394325) (lf 119307817394325)) (node (lf 5033746499) (lf 6845693996) (lf 5033746499) (lf 5033746499)) (node (lf 131407411765419) (lf 972865489569316872) (lf 131407411765419) (lf 131407411765419)) (node (lf 3260783) (lf 891803992664358950) (lf 3260783) (lf 3260783))) (node (node (lf 1008894837821472912) (lf 1116976278525247512) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8634058124478226456714) (lf 9371900852629469298742) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 679987) (lf 5682272791614206427148) (lf 679987) (lf 679987)) (node (lf 83569729011723) (lf 130856380121192) (lf 83569729011723) (lf 83569729011723)))))) (node (node (node (node (node (lf 155653) (lf 1116976279532273688) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 918817893713018904) (lf 11208532131) (lf 11208532131)) (node (lf 59928820162635) (lf 9150566945342316298294) (lf 59928820162635) (lf 59928820162635)) (node (lf 1859795) (lf 7231799293808627335180) (lf 1859795) (lf 1859795))) (node (node (lf 614411) (lf 918834388870463542) (lf 614411) (lf 614411)) (node (lf 32438613270563) (lf 131948912001052) (lf 32438613270563) (lf 32438613270563)) (node (lf 14295916691) (lf 1144037459110920264) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 6125039689778361270292) (lf 3195157) (lf 3195157))) (node (node (lf 3422773267) (lf 1144026463994478603) (lf 3422773267) (lf 3422773267)) (node (lf 303125) (lf 1144006672785031208) (lf 303125) (lf 303125)) (node (lf 15101264032) (lf 9372063005305799114848) (lf 15101264032) (lf 15101264032)) (node (lf 3162439) (lf 891795196571336726) (lf 3162439) (lf 3162439))) (node (node (lf 972865490711134356) (lf 918817891967795224) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15235326147) (lf 954875276826345516) (lf 15235326147) (lf 15235326147)) (node (lf 129207784521898) (lf 6493992579054663139336) (lf 129207784521898) (lf 129207784521898)) (node (lf 3408241) (lf 118758396641318) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1204363) (lf 6845333515) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 8634085116382599184408) (lf 1368103) (lf 1368103)) (node (lf 114362968211596) (lf 9372062982216054931510) (lf 114362968211596) (lf 114362968211596)) (node (lf 16712130743) (lf 6272631652368769122316) (lf 16712130743) (lf 16712130743))) (node (node (lf 112159649513604) (lf 1080963973643681803) (lf 112159649513604) (lf 112159649513604)) (node (lf 11068532859376786292748) (lf 1117009263874179100) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 117112082825364) (lf 8855446073854818779212) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211553) (lf 7305703368091958116372) (lf 3211553) (lf 3211553))) (node (node (lf 46731190542357) (lf 1080983764853276679) (lf 46731190542357) (lf 46731190542357)) (node (lf 855784546461073558) (lf 9371864816135868874792) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15168209060) (lf 936857582399258694) (lf 15168209060) (lf 15168209060)) (node (lf 3178833) (lf 765696605356900378) (lf 3178833) (lf 3178833))) (node (node (lf 18143888236565) (lf 756688307127386136) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289221) (lf 1053965465221333036) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438291535) (lf 765686709752250376) (lf 69826438291535) (lf 69826438291535)) (node (lf 3219847) (lf 118758665076778) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 92368037265448) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 92362869375004) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040714443) (lf 1117012562409111610) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 7674728317161321299980) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302663) (lf 9328967738) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 1144042956669141020) (lf 11879702695) (lf 11879702695)) (node (lf 123159866671256) (lf 8634085149367948017748) (lf 123159866671256) (lf 123159866671256)) (node (lf 3457325) (lf 936830093333495828) (lf 3457325) (lf 3457325))) (node (node (lf 3691192343) (lf 1144037459715145824) (lf 3691192343) (lf 3691192343)) (node (lf 32439015923739) (lf 9150593959243499175976) (lf 32439015923739) (lf 32439015923739)) (node (lf 66528037642343) (lf 5534689829625983565832) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391835) (lf 747687705076613156) (lf 3391835) (lf 3391835))) (node (node (lf 4228112407) (lf 1143997876691894296) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 1008906378532044854) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144045712696787118) (lf 891787499989942280) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 136348770959367) (lf 891820485338775620) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 40133852209157) (lf 119856096297004) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288670217) (lf 6845464604) (lf 3288670217) (lf 3288670217)) (node (lf 132506252353741) (lf 1080976068271767624) (lf 132506252353741) (lf 132506252353741)) (node (lf 3318163) (lf 6493929535256949604372) (lf 3318163) (lf 3318163))) (node (node (lf 5436219409) (lf 128652189450312) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849705) (lf 819747495050919976) (lf 132503030849705) (lf 132503030849705)) (node (lf 69825498701915) (lf 9371954915616207143002) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277113) (lf 738672808569372694) (lf 3277113) (lf 3277113))) (node (node (lf 1677910025) (lf 1144042956669141003) (lf 1677910025) (lf 1677910025)) (node (lf 17114325175) (lf 981884780365135916) (lf 17114325175) (lf 17114325175)) (node (lf 59930564976683) (lf 7305586267904576503816) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424615) (lf 792724800862027814) (lf 3424615) (lf 3424615))) (node (node (lf 87046200935750735069642768) (lf 83569729290264) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291179273090748661770) (lf 918834386387435574) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507124760752) (lf 6272559594774731063308) (lf 132507124760752) (lf 132507124760752)) (node (lf 918817891967762443) (lf 108858631241798) (lf 918817891967762443) (lf 918817891967762443))))) (node (node (node (node (lf 286731) (lf 1143997877564981272) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 9371864807339775852568) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531386436) (lf 8855446061760190873654) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023543) (lf 6051225687487578062860) (lf 2023543) (lf 2023543))) (node (node (lf 1663115) (lf 981884783385329718) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 116553870278684) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1744981) (lf 139646433280072) (lf 1744981) (lf 1744981)) (node (lf 3277079) (lf 972865490374623252) (lf 3277079) (lf 3277079))) (node (node (lf 14161191059) (lf 116555078336523) (lf 14161191059) (lf 14161191059)) (node (lf 4228309031) (lf 1008898681950765096) (lf 4228309031) (lf 4228309031)) (node (lf 7181492323) (lf 1144046255204073574) (lf 7181492323) (lf 7181492323)) (node (lf 3408201) (lf 118757322899478) (lf 3408201) (lf 3408201))) (node (node (lf 1269787) (lf 83569729044504) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 1117004865827602476) (lf 14161633475) (lf 14161633475)) (node (lf 7315742765) (lf 6494001586253917896712) (lf 7315742765) (lf 7315742765)) (node (lf 3391859) (lf 1071947978162110502) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597587) (lf 136347495137291) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1053925882802782232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6376005711) (lf 139646433034298) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161192) (lf 7305658327697637818380) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 647185) (lf 1144014369970962486) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 1117012562409111580) (lf 3288719403) (lf 3288719403)) (node (lf 7986733127) (lf 1117004865827815500) (lf 7986733127) (lf 7986733127)) (node (lf 3162407) (lf 855765300040679444) (lf 3162407) (lf 3162407))) (node (node (lf 5704491029) (lf 1144034160575987719) (lf 5704491029) (lf 5704491029)) (node (lf 1107989974220062870) (lf 8634031081983163662376) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 57731273482279) (lf 114357464531024) (lf 57731273482279) (lf 57731273482279)) (node (lf 3375445) (lf 118757591334938) (lf 3375445) (lf 3375445))) (node (node (lf 1279039888305635348) (lf 9371702677753190219800) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5302198343) (lf 128649974825004) (lf 5302198343) (lf 5302198343)) (node (lf 110621361574202983892762670) (lf 792708308187611144) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3441021) (lf 118759067729968) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074183301) (lf 1080956277062172683) (lf 11074183301) (lf 11074183301)) (node (lf 3288670247) (lf 981877083783626780) (lf 3288670247) (lf 3288670247)) (node (lf 53331750395977) (lf 1080987063388209210) (lf 53331750395977) (lf 53331750395977)) (node (lf 14093884496544365527102) (lf 891789698342109196) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1695903) (lf 136348502523962) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 819747494782402600) (lf 12819226795) (lf 12819226795)) (node (lf 1117015867454554264) (lf 1080980466318491732) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211569) (lf 1071938082557460500) (lf 3211569) (lf 3211569))) (node (node (lf 100615985504407) (lf 131950455947366) (lf 100615985504407) (lf 100615985504407)) (node (lf 11585104749883086422042) (lf 1116985074618515496) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66527500754985) (lf 7231790284410349322248) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539291) (lf 972874287541518372) (lf 3539291) (lf 3539291))) (node (node (lf 10805829783) (lf 7822239225953552613400) (lf 10805829783) (lf 10805829783)) (node (lf 57729259970569) (lf 1116992771199549494) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856913457) (lf 972891877848776712) (lf 62129856913457) (lf 62129856913457)) (node (lf 83572212072472) (lf 118760409989188) (lf 83572212072472) (lf 83572212072472)))) (node (node (node (lf 79791760605869319544422404) (lf 131948911886347) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318121824421) (lf 100060390408220) (lf 97318121824421) (lf 97318121824421)) (node (lf 1080987069898670284) (lf 1053958868151468104) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3178761) (lf 7674521155976508391444) (lf 3178761) (lf 3178761))) (node (node (lf 14026940557) (lf 131950724382792) (lf 14026940557) (lf 14026940557)) (node (lf 132503030800529) (lf 8043600163634562908200) (lf 132503030800529) (lf 132503030800529)) (node (lf 69825498701855) (lf 9150639022727563657306) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391803) (lf 6494019608349008805910) (lf 3391803) (lf 3391803))) (node (node (lf 2214797321) (lf 1117024657037197323) (lf 2214797321) (lf 2214797321)) (node (lf 1564849) (lf 1080963973643681836) (lf 1564849) (lf 1564849)) (node (lf 109412288176133265261609034) (lf 675614717875765256) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3359083) (lf 855775195645329446) (lf 3359083) (lf 3359083))) (node (node (lf 10805829785) (lf 1143997876692008984) (lf 10805829785) (lf 10805829785)) (node (lf 120410282221763) (lf 9371864823832450269238) (lf 120410282221763) (lf 120410282221763)) (node (lf 974947) (lf 7305577262904345001996) (lf 974947) (lf 974947)) (node (lf 981868290710913048) (lf 111057654497354) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 77978150488493595035746308) (lf 100059182235659) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 9150539907251877609496) (lf 15235113123) (lf 15235113123)) (node (lf 12249124497688531337228) (lf 1080963973644075062) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8121147447) (lf 7305604284502109274124) (lf 8121147447) (lf 8121147447))) (node (node (lf 42334217707533) (lf 1008906381418037302) (lf 42334217707533) (lf 42334217707533)) (node (lf 128654337392778) (lf 131948912115740) (lf 128654337392778) (lf 128654337392778)) (node (lf 186922681532436) (lf 1117024657037197384) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244315) (lf 7674584206371291693076) (lf 3244315) (lf 3244315))) (node (node (lf 12013756563) (lf 1117009263874179083) (lf 12013756563) (lf 12013756563)) (node (lf 34638307581975) (lf 1116985074618269736) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859779) (lf 9372063010803357253738) (lf 1859779) (lf 1859779)) (node (lf 3244363) (lf 7231844337501482516506) (lf 3244363) (lf 3244363))) (node (node (lf 85232590831888008332066826) (lf 756688303235072024) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734143692867) (lf 1053958868151468076) (lf 46734143692867) (lf 46734143692867)) (node (lf 1957999) (lf 972868788104249352) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 8781505956480817807402) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 92368305225768) (lf 872488965) (lf 872488965)) (node (lf 100616656707747) (lf 8855491081263790243864) (lf 100616656707747) (lf 100616656707747)) (node (lf 7449731147) (lf 116555078336570) (lf 7449731147) (lf 7449731147)) (node (lf 2040024) (lf 7010528436916257636364) (lf 2040024) (lf 2040024))) (node (node (lf 1187979) (lf 9328721978) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 1080987063388209180) (lf 3154468903) (lf 3154468903)) (node (lf 1540295950055653398) (lf 9372026965513663807564) (lf 1540295950055653398) (lf 1540295950055653398)) (node (lf 3309863) (lf 7453376399873705295892) (lf 3309863) (lf 3309863))) (node (node (lf 117108257235077) (lf 123152148201483) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120623145) (lf 8265123222106065813544) (lf 8120623145) (lf 8120623145)) (node (lf 57731273252903) (lf 5903588682303826657288) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490133) (lf 891800694129475616) (lf 3490133) (lf 3490133))) (node (node (lf 1302559) (lf 918817891967926296) (lf 1302559) (lf 1302559)) (node (lf 113263053914246) (lf 1117021358502264876) (lf 113263053914246) (lf 113263053914246)) (node (lf 140203907735759) (lf 7453367386077380771848) (lf 140203907735759) (lf 140203907735759)) (node (lf 3359103) (lf 7674737351848366751806) (lf 3359103) (lf 3359103)))) (node (node (node (lf 188423) (lf 1116985075893731368) (lf 188423) (lf 188423)) (node (lf 7046766631) (lf 1080956277062172700) (lf 7046766631) (lf 7046766631)) (node (lf 53331750363153) (lf 136347495743546) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114775742) (lf 972891878117212172) (lf 17114775742) (lf 17114775742))) (node (node (lf 1140957193) (lf 139646432919563) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 954855485616783400) (lf 16040583343) (lf 16040583343)) (node (lf 12765696389844703002650) (lf 9150639019429028773972) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326257) (lf 7674566193072293806102) (lf 3326257) (lf 3326257))) (node (node (lf 819738705199775878) (lf 136347495743499) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 69823216705591) (lf 9371999924124690235432) (lf 69823216705591) (lf 69823216705591)) (node (lf 62129453998121) (lf 972858892499451912) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375457) (lf 118758262423588) (lf 3375457) (lf 3375457))) (node (node (lf 12819095703) (lf 8633895965198249279512) (lf 12819095703) (lf 12819095703)) (node (lf 12101532526851584983048) (lf 1008906378532159542) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 13577312605488510992464) (lf 118756383457288) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 83572212203544) (lf 909835983359918150) (lf 83572212203544) (lf 83572212203544)))) (node (node (node (lf 684626317392527492) (lf 136348770959404) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 792726454291169416) (lf 100062403674140) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1080987069898653840) (lf 1008926169741606984) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3326217) (lf 6051225691885624573972) (lf 3326217) (lf 3326217))) (node (node (lf 11879587985) (lf 136348770959432) (lf 11879587985) (lf 11879587985)) (node (lf 483379) (lf 8855256902879259574312) (lf 483379) (lf 483379)) (node (lf 105785658228184424664121374) (lf 1080987063388258400) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522875) (lf 855766399552307222) (lf 3522875) (lf 3522875))) (node (node (lf 119307817394327) (lf 1144050653854679160) (lf 119307817394327) (lf 119307817394327)) (node (lf 12752126112) (lf 136347495383084) (lf 12752126112) (lf 12752126112)) (node (lf 109412288176132714901618730) (lf 693629115714191368) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3506539) (lf 7674737338654227218470) (lf 3506539) (lf 3506539))) (node (node (lf 123705863905425) (lf 83569729404952) (lf 123705863905425) (lf 123705863905425)) (node (lf 129207314768067) (lf 8634031089679745056822) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007667) (lf 666609716973174796) (lf 1007667) (lf 1007667)) (node (lf 1008889885857349643) (lf 114356189380688) (lf 1008889885857349643) (lf 1008889885857349643))))) (node (node (node (node (lf 1335429) (lf 9328721948) (lf 1335429) (lf 1335429)) (node (lf 3020201989) (lf 8855419023669752184856) (lf 3020201989) (lf 3020201989)) (node (lf 114912724033677) (lf 9150639002936354357302) (lf 114912724033677) (lf 114912724033677)) (node (lf 974951) (lf 7231844329804901122060) (lf 974951) (lf 974951))) (node (node (lf 81000833945388945089052676) (lf 1053942375476805643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403964965) (lf 981901273039798300) (lf 59926403964965) (lf 59926403964965)) (node (lf 119311307415701) (lf 8855392030659290234956) (lf 119311307415701) (lf 119311307415701)) (node (lf 3440925) (lf 7305676346494193844244) (lf 3440925) (lf 3440925))) (node (node (lf 1946329107) (lf 1008926169741606923) (lf 1946329107) (lf 1946329107)) (node (lf 105015642742935) (lf 918826689806041128) (lf 105015642742935) (lf 105015642742935)) (node (lf 15235326117) (lf 936825696562053132) (lf 15235326117) (lf 15235326117)) (node (lf 3391821) (lf 7305658335394219212826) (lf 3391821) (lf 3391821))) (node (node (lf 86871821664394) (lf 7527028270378879615000) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111747289283) (lf 119853613269036) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826572574823) (lf 6494019600652427411464) (lf 69826572574823) (lf 69826572574823)) (node (lf 3449251) (lf 891806191687614506) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 92368037019688) (lf 1409392645) (lf 1409392645)) (node (lf 819747502366670982) (lf 9372026936926361485336) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14027448523) (lf 1144030862041055290) (lf 14027448523) (lf 14027448523)) (node (lf 1007675) (lf 972870987395973132) (lf 1007675) (lf 1007675))) (node (node (lf 1695889) (lf 119856096297018) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 136347495743516) (lf 7449468967) (lf 7449468967)) (node (lf 123709622493337) (lf 8855419056655101018196) (lf 123709622493337) (lf 123709622493337)) (node (lf 3309867) (lf 891794097059708948) (lf 3309867) (lf 3309867))) (node (node (lf 954846693886673028) (lf 1117015860944044039) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1405189058061467672) (lf 9371927866530652176424) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 108203214782563847118798918) (lf 7231754255613330292744) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424599) (lf 6272640672762163413028) (lf 3424599) (lf 3424599))) (node (node (lf 6375612447) (lf 83569729175576) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 1144050653250650156) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144046262788374734) (lf 882780300735184904) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3473791) (lf 118760007254078) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1237127) (lf 3892674571) (lf 1237127) (lf 1237127)) (node (lf 57727649128485) (lf 4832198684) (lf 57727649128485) (lf 57727649128485)) (node (lf 101553901350691461298454544) (lf 1117024657037197370) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195139) (lf 5682272796012252938260) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 123154362794056) (lf 3288473609) (lf 3288473609)) (node (lf 11215841098488869093392) (lf 1053934678895329320) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698496154) (lf 9372062998708729348180) (lf 14698496154) (lf 14698496154)) (node (lf 3522869) (lf 6125057705276382412822) (lf 3522869) (lf 3522869))) (node (node (lf 18143619768341) (lf 1080992560946429963) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732696719070564040734) (lf 100059450884140) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 13282196222757367775272) (lf 5903633718300100444168) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3514795) (lf 765703203097755686) (lf 3514795) (lf 3514795))) (node (node (lf 18143888220177) (lf 918817891968040984) (lf 18143888220177) (lf 18143888220177)) (node (lf 50032947060803) (lf 1116992771199664182) (lf 50032947060803) (lf 50032947060803)) (node (lf 13577312604388730732592) (lf 5682263784414951669772) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 83571943882776) (lf 936857581124190278) (lf 83571943882776) (lf 83571943882776)))) (node (node (node (lf 1138699) (lf 100059450884107) (lf 1138699) (lf 1138699)) (node (lf 96768365985928) (lf 116553870163996) (lf 96768365985928) (lf 96768365985928)) (node (lf 5704933395) (lf 1144034160575987784) (lf 5704933395) (lf 5704933395)) (node (lf 3244303) (lf 972862191839690772) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 1053954472319729740) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1008898681950650408) (lf 12282388643) (lf 12282388643)) (node (lf 193520556818464) (lf 9150639026026098540640) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309887) (lf 882787997316579350) (lf 3309887) (lf 3309887))) (node (node (lf 119307280490633) (lf 83565836730392) (lf 119307280490633) (lf 119307280490633)) (node (lf 6644392003) (lf 128649974579244) (lf 6644392003) (lf 6644392003)) (node (lf 129207851638955) (lf 720650713478463496) (lf 129207851638955) (lf 129207851638955)) (node (lf 3285391) (lf 909818391173873702) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 1143997876692123672) (lf 1335331) (lf 1335331)) (node (lf 8634058123378647646346) (lf 8265123229802647207990) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13651140118577370775602) (lf 5903633720499123699724) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 83572212678680) (lf 130849266532446) (lf 83572212678680) (lf 83572212678680)))))) (node (node (node (node (node (lf 286725) (lf 1116976278524854283) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 8633995044390051610648) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 9371927874227233570870) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 7305586270103599759372) (lf 1859763) (lf 1859763))) (node (node (lf 1155211) (lf 954863185621057590) (lf 1155211) (lf 1155211)) (node (lf 58827831877675) (lf 136347495383068) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 128649974825032) (lf 14698569923) (lf 14698569923)) (node (lf 3227925) (lf 7231844334202947633172) (lf 3227925) (lf 3227925))) (node (node (lf 10134659219) (lf 981901273039798283) (lf 10134659219) (lf 10134659219)) (node (lf 169328146415636) (lf 918826688061177896) (lf 169328146415636) (lf 169328146415636)) (node (lf 15101198496) (lf 1080992560946430054) (lf 15101198496) (lf 15101198496)) (node (lf 3227975) (lf 7674755344256643710998) (lf 3227975) (lf 3227975))) (node (node (lf 972861642219094152) (lf 954846689523630104) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13624729795) (lf 1008918473160097836) (lf 13624729795) (lf 13624729795)) (node (lf 1071985919098699946) (lf 738665111987978248) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3457393) (lf 118758396723238) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335435) (lf 128652189450268) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 8855446045267516456984) (lf 56628540153895) (lf 56628540153895)) (node (lf 1695823) (lf 123151745351738) (lf 1695823) (lf 1695823)) (node (lf 17114783927) (lf 7305649320498383061004) (lf 17114783927) (lf 17114783927))) (node (node (lf 139275) (lf 1080963975456096310) (lf 139275) (lf 139275)) (node (lf 11068532857727317475340) (lf 1144030862041055260) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118761551593620) (lf 9150593979034708475980) (lf 118761551593620) (lf 118761551593620)) (node (lf 3244321) (lf 7674638249566820237332) (lf 3244321) (lf 3244321))) (node (node (lf 5704458261) (lf 1117012563415990362) (lf 5704458261) (lf 5704458261)) (node (lf 1107989974220161190) (lf 8043735271623384268840) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1605796) (lf 118760544362566) (lf 1605796) (lf 1605796)) (node (lf 3244369) (lf 891797394923503642) (lf 3244369) (lf 3244369))) (node (node (lf 18143888236557) (lf 8633832914803465977880) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758931077) (lf 1080987063388209196) (lf 13758931077) (lf 13758931077)) (node (lf 69826438291503) (lf 765686710423339016) (lf 69826438291503) (lf 69826438291503)) (node (lf 3375485) (lf 93465468452906) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000375941) (lf 92365822165003) (lf 10000375941) (lf 10000375941)) (node (lf 2751782949) (lf 92363808899100) (lf 2751782949) (lf 2751782949)) (node (lf 16040714439) (lf 1144034160575987770) (lf 16040714439) (lf 16040714439)) (node (lf 14093884496544902529118) (lf 7453376395475658784780) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433735) (lf 128649974464523) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 1117024657037197340) (lf 12819243183) (lf 12819243183)) (node (lf 1117015867454554264) (lf 8855446078252865290324) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3522861) (lf 118757188681748) (lf 3522861) (lf 3522861))) (node (node (lf 84022336846697872777953286) (lf 1144037459110920203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957909034) (lf 9371954888128416448552) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 62129454243913) (lf 5682263782215928414216) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440987) (lf 7674611236765148987428) (lf 3440987) (lf 3440987))) (node (node (lf 6375596055) (lf 819738698957897752) (lf 6375596055) (lf 6375596055)) (node (lf 57729259986953) (lf 100062403706934) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 8781541966586139164680) (lf 1974385) (lf 1974385)) (node (lf 83564762955783) (lf 909834883848290372) (lf 83564762955783) (lf 83564762955783)))) (node (node (node (lf 79790579942186610048679940) (lf 6845464587) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7046832169) (lf 131948911886364) (lf 7046832169) (lf 7046832169)) (node (lf 123709085556881) (lf 1117004865827602504) (lf 123709085556881) (lf 123709085556881)) (node (lf 3326211) (lf 7010438369321756573716) (lf 3326211) (lf 3326211))) (node (node (lf 9731940489) (lf 131948912115719) (lf 9731940489) (lf 9731940489)) (node (lf 16174686383) (lf 819747495990444072) (lf 16174686383) (lf 16174686383)) (node (lf 6510338127) (lf 1080983764853375066) (lf 6510338127) (lf 6510338127)) (node (lf 3309881) (lf 972868789043773462) (lf 3309881) (lf 3309881))) (node (node (lf 18143619751945) (lf 1144042957541720170) (lf 18143619751945) (lf 18143619751945)) (node (lf 17114325167) (lf 1008906378532012076) (lf 17114325167) (lf 17114325167)) (node (lf 61030076801067) (lf 7674521149379438624776) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457383) (lf 7305766428382346068006) (lf 3457383) (lf 3457383))) (node (node (lf 10625756950164884652048) (lf 1053925882802421784) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291233317385788735498) (lf 8633995060882726027318) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507124760752) (lf 6493920523659648335884) (lf 132507124760752) (lf 132507124760752)) (node (lf 918817896196046872) (lf 1071965570348073030) (lf 918817896196046872) (lf 918817896196046872))))) (node (node (node (node (lf 548875) (lf 2953019403) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 8043735262827291246616) (lf 12013854883) (lf 12013854883)) (node (lf 12248998395249496195084) (lf 9150593966940080570422) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523817079) (lf 6125012663782550487052) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155085) (lf 981884780365135883) (lf 1155085) (lf 1155085)) (node (lf 95668988559498) (lf 119852807815196) (lf 95668988559498) (lf 95668988559498)) (node (lf 186922681647172) (lf 1080992560946430024) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293463) (lf 8781370836397368541204) (lf 3293463) (lf 3293463))) (node (node (lf 10403111059) (lf 1053958868151468043) (lf 10403111059) (lf 10403111059)) (node (lf 4228309015) (lf 92365822427176) (lf 4228309015) (lf 4228309015)) (node (lf 6913024067) (lf 1144050653250650214) (lf 6913024067) (lf 6913024067)) (node (lf 3457353) (lf 82470352175126) (lf 3457353) (lf 3457353))) (node (node (lf 50031738724379) (lf 1080947480969052184) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235375299) (lf 1144026463994478636) (lf 15235375299) (lf 15235375299)) (node (lf 7584194637) (lf 7010510420318724866056) (lf 7584194637) (lf 7584194637)) (node (lf 3424627) (lf 972874287944171562) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597603) (lf 136348770959388) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 1080947480969658392) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449747535) (lf 1053954470104891450) (lf 7449747535) (lf 7449747535)) (node (lf 16712122584) (lf 7453232280287582666764) (lf 16712122584) (lf 16712122584))) (node (node (lf 385055) (lf 1144014370239397942) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 1144034160575987740) (lf 3288719399) (lf 3288719399)) (node (lf 6375923735) (lf 8855491109851092566092) (lf 6375923735) (lf 6375923735)) (node (lf 3211559) (lf 7305793440084505690132) (lf 3211559) (lf 3211559))) (node (node (lf 5704425477) (lf 1144034161180262490) (lf 5704425477) (lf 5704425477)) (node (lf 450601) (lf 8855392010868080934952) (lf 450601) (lf 450601)) (node (lf 61029942616135) (lf 14496522344) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391829) (lf 882793494874718240) (lf 3391829) (lf 3391829))) (node (node (lf 1279039888305635340) (lf 819738698689380376) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 6912811079) (lf 131948912361516) (lf 6912811079) (lf 6912811079)) (node (lf 140203907735787) (lf 855758702299824136) (lf 140203907735787) (lf 140203907735787)) (node (lf 3473789) (lf 118759067811888) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221666949) (lf 1080956278874701864) (lf 13221666949) (lf 13221666949)) (node (lf 26940786663433) (lf 1008898681950502940) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843418185) (lf 1117015860944044090) (lf 62127843418185) (lf 62127843418185)) (node (lf 140204310388927) (lf 891789699013197836) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1695919) (lf 136347495383051) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 92362869407784) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 1117009263874326612) (lf 1794139) (lf 1794139)) (node (lf 3244337) (lf 5903651740395191353366) (lf 3244337) (lf 3244337))) (node (node (lf 100615985488019) (lf 131948912361483) (lf 100615985488019) (lf 100615985488019)) (node (lf 94905178124557991190806554) (lf 1144006672785391656) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 57731273269289) (lf 7305577260705321746440) (lf 57731273269289) (lf 57731273269289)) (node (lf 3162463) (lf 792723700679311396) (lf 3162463) (lf 3162463))) (node (node (lf 12819112095) (lf 8043600154838469885976) (lf 12819112095) (lf 12819112095)) (node (lf 57729796874249) (lf 918834384642572342) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856716849) (lf 936823495592640520) (lf 62129856716849) (lf 62129856716849)) (node (lf 756688309341978648) (lf 107759119614020) (lf 756688309341978648) (lf 756688309341978648)))) (node (node (node (lf 79791760605869320014209030) (lf 131950724382764) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 92919941079177) (lf 954863182198259740) (lf 92919941079177) (lf 92919941079177)) (node (lf 1008921229322190992) (lf 1080980466318344264) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227913) (lf 972859992816402452) (lf 3227913) (lf 3227913))) (node (node (lf 10805715081) (lf 136347495497735) (lf 10805715081) (lf 10805715081)) (node (lf 16174686353) (lf 8264961092519480180776) (lf 16174686353) (lf 16174686353)) (node (lf 8523604059) (lf 9150666044325327929434) (lf 8523604059) (lf 8523604059)) (node (lf 3440955) (lf 7010528442413815775254) (lf 3440955) (lf 3440955))) (node (node (lf 88520954929301) (lf 1117024658312331376) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564833) (lf 1116992771199516716) (lf 1564833) (lf 1564833)) (node (lf 109412288176133265261609002) (lf 8781325793804024987656) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3391851) (lf 8781505954281794551846) (lf 3391851) (lf 3391851))) (node (node (lf 123705863954585) (lf 918817891968155672) (lf 123705863954585) (lf 123705863954585)) (node (lf 129206375243971) (lf 8043735279319965663286) (lf 129206375243971) (lf 129206375243971)) (node (lf 974931) (lf 7453151215494289850380) (lf 974931) (lf 974931)) (node (lf 981868287690473483) (lf 1071967769371410506) (lf 981868287690473483) (lf 981868287690473483))))) (node (node (node (node (lf 1106053) (lf 100064886702108) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 9371900836136794882072) (lf 1351717) (lf 1351717)) (node (lf 114912724082885) (lf 1116992771199909942) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800679) (lf 972862191302819852) (lf 8523800679) (lf 8523800679))) (node (node (lf 24740957888517) (lf 100064618659894) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941055131685) (lf 136347495497756) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 1144046255204073544) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277083) (lf 972867689397911572) (lf 3277083) (lf 3277083))) (node (node (lf 14161240211) (lf 1117009265149542484) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 1144006672785145896) (lf 105015642841255) (lf 105015642841255)) (node (lf 1859747) (lf 9372063014101892137072) (lf 1859747) (lf 1859747)) (node (lf 3260747) (lf 7305631313796454940698) (lf 3260747) (lf 3260747))) (node (node (lf 85232590957989897477251082) (lf 6715371531134182948888) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734412161093) (lf 1080980466318344236) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129856929895) (lf 747672311242735624) (lf 62129856929895) (lf 62129856929895)) (node (lf 3375481) (lf 7674728333653995716650) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1409359877) (lf 819747500218302504) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 9150638986443679940632) (lf 100617059377319) (lf 100617059377319)) (node (lf 6375989319) (lf 1053958868151468090) (lf 6375989319) (lf 6375989319)) (node (lf 1040507) (lf 7305676342096147333132) (lf 1040507) (lf 1040507))) (node (node (lf 1187975) (lf 116553870163979) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 1117015860944044060) (lf 4228243499) (lf 4228243499)) (node (lf 1540295949250248726) (lf 9372062994310682837068) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 3326247) (lf 7674737328758622568468) (lf 3326247) (lf 3326247))) (node (node (lf 83572884127876) (lf 1053965465221333003) (lf 83572884127876) (lf 83572884127876)) (node (lf 335897) (lf 981877084589342760) (lf 335897) (lf 335897)) (node (lf 56631493189671) (lf 6051162634893771505672) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539285) (lf 909815092638990368) (lf 3539285) (lf 3539285))) (node (node (lf 2214846491) (lf 954846689523761176) (lf 2214846491) (lf 2214846491)) (node (lf 13356253318) (lf 1144042956669141036) (lf 13356253318) (lf 13356253318)) (node (lf 140203907735727) (lf 7674728314962298044424) (lf 140203907735727) (lf 140203907735727)) (node (lf 3383707) (lf 891817186803892286) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 1144006673658003496) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 1116985074618007580) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843385361) (lf 1080992560946430010) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114710206) (lf 118756651810828) (lf 17114710206) (lf 17114710206))) (node (node (lf 2214731789) (lf 139647305891898) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 981877083783659560) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12765696388194831515674) (lf 9371999948313946046548) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3375413) (lf 972865490508840982) (lf 3375413) (lf 3375413))) (node (node (lf 819742003801809030) (lf 136348770959462) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 69823216705583) (lf 9150666016837537234984) (lf 69823216705583) (lf 69823216705583)) (node (lf 66527500509225) (lf 666607517949919240) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408225) (lf 90166933569572) (lf 3408225) (lf 3408225))) (node (node (lf 855771900802187414) (lf 8855256894083166552088) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12101532530700077023240) (lf 100062403821622) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13577312605488510992432) (lf 74773770780680) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 819738704125280280) (lf 8781560015069509140550) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 756683911430455428) (lf 139646432804875) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96768366002340) (lf 1080963973643681820) (lf 96768366002340) (lf 96768366002340)) (node (lf 1728595) (lf 119853613269064) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 6125012668180596998164) (lf 3195149) (lf 3195149))) (node (node (lf 14027071633) (lf 139647037456456) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 9150404808059149271080) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 1117015860944093280) (lf 1843297) (lf 1843297)) (node (lf 3162431) (lf 8781505945485701529622) (lf 3162431) (lf 3162431))) (node (node (lf 119307280507017) (lf 1144050653250650123) (lf 119307280507017) (lf 119307280507017)) (node (lf 4765294659) (lf 116553870278700) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962059) (lf 7305631303900850290696) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539307) (lf 972886382303821862) (lf 3539307) (lf 3539307))) (node (node (lf 15100813465) (lf 1053925882802536472) (lf 15100813465) (lf 15100813465)) (node (lf 8043708269824413548682) (lf 8855392018564662329398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 811091) (lf 666609717644263436) (lf 811091) (lf 811091)) (node (lf 1008889888743620632) (lf 1071971067906293840) (lf 1008889888743620632) (lf 1008889888743620632))))) (node (node (node (node (lf 1597573) (lf 116557292929052) (lf 1597573) (lf 1597573)) (node (lf 11342749859) (lf 9150566928849641881624) (lf 11342749859) (lf 11342749859)) (node (lf 114362968260804) (lf 9371999931821271629878) (lf 114362968260804) (lf 114362968260804)) (node (lf 7986798647) (lf 7305631306099873546252) (lf 7986798647) (lf 7986798647))) (node (node (lf 79174300680324) (lf 1053942377691824182) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941055082509) (lf 1008922871206674460) (lf 26941055082509) (lf 26941055082509)) (node (lf 118761551708356) (lf 9150539935839179931724) (lf 118761551708356) (lf 118761551708356)) (node (lf 3490077) (lf 7674611227969055965204) (lf 3490077) (lf 3490077))) (node (node (lf 46731190509587) (lf 1008926172627337306) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322663) (lf 8633995053186144632872) (lf 135802505322663) (lf 135802505322663)) (node (lf 1851588) (lf 76974069186572) (lf 1851588) (lf 1851588)) (node (lf 3440973) (lf 747682206847385626) (lf 3440973) (lf 3440973))) (node (node (lf 119857371897994) (lf 7822176175558769311768) (lf 119857371897994) (lf 119857371897994)) (node (lf 13758931139) (lf 1117012562409111596) (lf 13758931139) (lf 13758931139)) (node (lf 62129856897071) (lf 7010528434717234380808) (lf 62129856897071) (lf 62129856897071)) (node (lf 3473785) (lf 8781541985277836836906) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9463472261) (lf 92368305455144) (lf 9463472261) (lf 9463472261)) (node (lf 819750800968704134) (lf 9372062965723380514840) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 14027448519) (lf 1008926169741606970) (lf 14027448519) (lf 14027448519)) (node (lf 1007725) (lf 765688909446594572) (lf 1007725) (lf 1007725))) (node (node (lf 1302667) (lf 123154631229498) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 139646433280028) (lf 7449600047) (lf 7449600047)) (node (lf 136903762026649) (lf 9150566961834990714964) (lf 136903762026649) (lf 136903762026649)) (node (lf 3375405) (lf 7674755343157132083220) (lf 3375405) (lf 3375405))) (node (node (lf 116558232961156) (lf 1117015861950873696) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576115755) (lf 1008898682353614888) (lf 34638576115755) (lf 34638576115755)) (node (lf 108203214782563847118798886) (lf 7305541231908302716936) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473751) (lf 6494001601647080685604) (lf 3473751) (lf 3473751))) (node (node (lf 2080595991) (lf 1053925882802307096) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 100060390441014) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144046262788374702) (lf 7674737322161552801800) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3506559) (lf 1071961172301643838) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1368199) (lf 9328607276) (lf 1368199) (lf 1368199)) (node (lf 2751766537) (lf 112155286667292) (lf 2751766537) (lf 2751766537)) (node (lf 123709085573325) (lf 1144046255204073530) (lf 123709085573325) (lf 123709085573325)) (node (lf 3252619) (lf 5903633724897170210836) (lf 3252619) (lf 3252619))) (node (node (lf 5435957257) (lf 9060532296) (lf 5435957257) (lf 5435957257)) (node (lf 91882494582086001678942224) (lf 1080956277062205480) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 120410617757850) (lf 1008926170144309338) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178809) (lf 6272631657866327261206) (lf 3178809) (lf 3178809))) (node (node (lf 1677910037) (lf 1080992562758418538) (lf 1677910037) (lf 1677910037)) (node (lf 96114251522628260181950494) (lf 100060390408236) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13282196226605859799080) (lf 6124994647185017716744) (lf 13282196226605859799080) (lf 13282196226605859799080)) (node (lf 3539297) (lf 8781415882289246978086) (lf 3539297) (lf 3539297))) (node (node (lf 53328528777241) (lf 954846689523875864) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979623499) (lf 1144014369366540342) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507191877809) (lf 5903624713299868942348) (lf 132507191877809) (lf 132507191877809)) (node (lf 83566776221707) (lf 118760544124998) (lf 83566776221707) (lf 83566776221707)))) (node (node (node (lf 106507) (lf 100064886734902) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 119852807700508) (lf 1400875) (lf 1400875)) (node (lf 745555) (lf 123152148201544) (lf 745555) (lf 745555)) (node (lf 3260687) (lf 693635713455046676) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 1117004865827602439) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 92365822312488) (lf 12282388627) (lf 12282388627)) (node (lf 193520556703776) (lf 9371999954911015813216) (lf 193520556703776) (lf 193520556703776)) (node (lf 3350935) (lf 7674737329858134196246) (lf 3350935) (lf 3350935))) (node (node (lf 119307817394313) (lf 819738698689249304) (lf 119307817394313) (lf 119307817394313)) (node (lf 13356277955) (lf 131948912115756) (lf 13356277955) (lf 13356277955)) (node (lf 130857656139978) (lf 720650714149552136) (lf 130857656139978) (lf 130857656139978)) (node (lf 3309935) (lf 8781559997477323096102) (lf 3309935) (lf 3309935))) (node (node (lf 2617548835) (lf 7822338305145354944536) (lf 2617548835) (lf 2617548835)) (node (lf 8634058124478159274122) (lf 981884781170737206) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023651) (lf 6051207673089068548108) (lf 2023651) (lf 2023651)) (lf 1080947482513244184))))) (node (node (node (node (node (lf 548869) (lf 1116976279800709144) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 8855355973274968883224) (lf 12013838499) (lf 12013838499)) (node (lf 42336231399437) (lf 1008906378935009334) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 7453160222693544607756) (lf 1728691) (lf 1728691))) (node (node (lf 1269899) (lf 954863182198259723) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 139646432919580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 131948912361544) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 7305631310497920057364) (lf 3162391) (lf 3162391))) (node (node (lf 10403094675) (lf 981901276328181844) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 954855485617012776) (lf 1499191) (lf 1499191)) (node (lf 123709555343520) (lf 1117021358502264934) (lf 123709555343520) (lf 123709555343520)) (node (lf 3293511) (lf 972891878788300822) (lf 3293511) (lf 3293511))) (node (node (lf 972865490711134344) (lf 981868287690506264) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14161600707) (lf 1053954470104891436) (lf 14161600707) (lf 14161600707)) (node (lf 7584194667) (lf 738665112659066888) (lf 7584194667) (lf 7584194667)) (node (lf 3482023) (lf 91266445197350) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 136347495137287) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 9150593950447406153752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465227) (lf 131948912115770) (lf 5436465227) (lf 5436465227)) (node (lf 139654621749430) (lf 972867688861040652) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 253969) (lf 1116992772206690358) (lf 253969) (lf 253969)) (node (lf 11068532859376786243596) (lf 1008926169741606940) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6376022087) (lf 1053954470105104460) (lf 6376022087) (lf 6376022087)) (node (lf 3277089) (lf 972874286467776532) (lf 3277089) (lf 3277089))) (node (node (lf 1946329093) (lf 1117012562409111563) (lf 1946329093) (lf 1946329093)) (node (lf 1107989974220161174) (lf 8265096200508301541416) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 61029942616163) (lf 108859906392134) (lf 61029942616163) (lf 61029942616163)) (node (lf 3293521) (lf 891797395594592282) (lf 3293521) (lf 3293521))) (node (node (lf 15944730714125) (lf 8855193843688383250456) (lf 15944730714125) (lf 15944730714125)) (node (lf 14295801989) (lf 1117015860944044076) (lf 14295801989) (lf 14295801989)) (node (lf 110620845065368920025317422) (lf 8781415865796572561416) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3391869) (lf 7674728336952530599984) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074117765) (lf 92368305700904) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 918826688060915740) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 123152148201530) (lf 1712209) (lf 1712209)) (node (lf 14093884496544902529086) (lf 7674737324360576057356) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695879) (lf 128652189450298) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 1144046255204073500) (lf 16040468655) (lf 16040468655)) (node (lf 136354006204568) (lf 9150593983432754987092) (lf 136354006204568) (lf 136354006204568)) (node (lf 3506479) (lf 1071975468502990868) (lf 3506479) (lf 3506479))) (node (node (lf 87421443301523) (lf 1144037459983581280) (lf 87421443301523) (lf 87421443301523)) (node (lf 11585104751532957909018) (lf 1053934678895804456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 62129454243881) (lf 5903624711100845686792) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473755) (lf 972870989006585892) (lf 3473755) (lf 3473755))) (node (node (lf 6375858207) (lf 819738699897421848) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874309) (lf 1053942375476838454) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856946257) (lf 7674755336560062316552) (lf 62129856946257) (lf 62129856946257)) (node (lf 83571943637016) (lf 972891881875308612) (lf 83571943637016) (lf 83571943637016)))) (node (node (node (lf 79791760533807327459983364) (lf 9328967724) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128457) (lf 136347495268380) (lf 57727649128457) (lf 57727649128457)) (node (lf 132505178579089) (lf 1008922871206674504) (lf 132505178579089) (lf 132505178579089)) (node (lf 3482023) (lf 7305586274501646270484) (lf 3482023) (lf 3482023))) (node (node (lf 10805715085) (lf 131950455947336) (lf 10805715085) (lf 10805715085)) (node (lf 11879653521) (lf 7527091329569755938856) (lf 11879653521) (lf 11879653521)) (node (lf 8523620447) (lf 1117012562409209946) (lf 8523620447) (lf 8523620447)) (node (lf 3326265) (lf 747680007824130070) (lf 3326265) (lf 3326265))) (node (node (lf 2214797333) (lf 1117024657037197319) (lf 2214797333) (lf 2214797333)) (node (lf 17114325151) (lf 100062403674156) (lf 17114325151) (lf 17114325151)) (node (lf 61030076604459) (lf 972859992011096072) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309929) (lf 972881984257245222) (lf 3309929) (lf 3309929))) (node (node (lf 10625756950164884619280) (lf 1080947480969297944) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 120410416455883) (lf 8855355989767643299894) (lf 120410416455883) (lf 120410416455883)) (node (lf 16174940336) (lf 7010429357724455305228) (lf 16174940336) (lf 16174940336)) (node (lf 954846692946640920) (lf 1071965570348154950) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 286739) (lf 9328492572) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 954846690732048408) (lf 15235080355) (lf 15235080355)) (node (lf 12249124497688531386380) (lf 9371954895824997842998) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121147495) (lf 6272586616372495335436) (lf 8121147495) (lf 8121147495))) (node (node (lf 24740957921293) (lf 981884783653765174) (lf 24740957921293) (lf 24740957921293)) (node (lf 1053937981793255562) (lf 123151745351708) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 186922681647124) (lf 1117021358502264904) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162395) (lf 7231862348601457147924) (lf 3162395) (lf 3162395))) (node (node (lf 12013723795) (lf 1117009263874179079) (lf 12013723795) (lf 12013723795)) (node (lf 7986470967) (lf 1053934678895558696) (lf 7986470967) (lf 7986470967)) (node (lf 6913024035) (lf 9150666053121420951658) (lf 6913024035) (lf 6913024035)) (node (lf 3490121) (lf 6051252716781923729434) (lf 3490121) (lf 3490121))) (node (node (lf 50031738740763) (lf 1116976278524887064) (lf 50031738740763) (lf 50031738740763)) (node (lf 8338874188302428700867) (lf 1008922871206674476) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584194605) (lf 7305658325498614562824) (lf 7584194605) (lf 7584194605)) (node (lf 3473779) (lf 8781442906086034505770) (lf 3473779) (lf 3473779)))) (node (node (node (lf 7158066364012550996100) (lf 139647037456412) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1116976278525493272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 1117004865827602490) (lf 5302214727) (lf 5302214727)) (node (lf 2040054) (lf 747674510937079820) (lf 2040054) (lf 2040054))) (node (node (lf 647215) (lf 9060286522) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 123152148201500) (lf 4228259887) (lf 4228259887)) (node (lf 7986733079) (lf 9150639015030982262860) (lf 7986733079) (lf 7986733079)) (node (lf 3227943) (lf 7453367392674450538516) (lf 3227943) (lf 3227943))) (node (node (lf 83418980732527781374738436) (lf 1144034161448697946) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 450585) (lf 9150539916047970631720) (lf 450585) (lf 450585)) (node (lf 61029942616103) (lf 5460866824533992112136) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 7674737335355692335136) (lf 3424597) (lf 3424597))) (node (node (lf 1279038238836817932) (lf 83566776385560) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217785703672605851654) (lf 136347495743532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192090831) (lf 855758702970912776) (lf 132507192090831) (lf 132507192090831)) (node (lf 3506557) (lf 96764003336240) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221798021) (lf 1116985074618007559) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128487) (lf 92365822165020) (lf 57727649128487) (lf 57727649128487)) (node (lf 62128917192781) (lf 1144037459110920250) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114775790) (lf 8781541968785162420236) (lf 17114775790) (lf 17114775790))) (node (node (lf 7600842271574581133446) (lf 136348770959418) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 92363808931880) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 1144030862041202772) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260721) (lf 6272586621870053474326) (lf 3260721) (lf 3260721))) (node (node (lf 6715326495144419672198) (lf 131950724382822) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564735) (lf 8855491090059883266088) (lf 1564735) (lf 1564735)) (node (lf 66528037642313) (lf 7453151213295266594824) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277151) (lf 792723701350400036) (lf 3277151) (lf 3277151))) (node (node (lf 10671579287) (lf 8264961083723387158552) (lf 10671579287) (lf 10671579287)) (node (lf 12101532530700077023300) (lf 954863182198407222) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 62129722695761) (lf 936823496263729160) (lf 62129722695761) (lf 62129722695761)) (node (lf 756688309610414104) (lf 1071964470836527172) (lf 756688309610414104) (lf 756688309610414104)))) (node (node (node (lf 92919001391241) (lf 136347495268359) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824393) (lf 981884780365135900) (lf 97318121824393) (lf 97318121824393)) (node (lf 1080978823360118928) (lf 1117009263874179144) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3260681) (lf 675621314274443284) (lf 3260681) (lf 3260681))) (node (node (lf 11879456905) (lf 136348502523976) (lf 11879456905) (lf 11879456905)) (node (lf 1080961229026295952) (lf 819747498003709992) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8523604047) (lf 9372026973210245202010) (lf 8523604047) (lf 8523604047)) (node (lf 3473723) (lf 972881983183503382) (lf 3473723) (lf 3473723))) (node (node (lf 119307280507029) (lf 1144046255204073483) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819243169) (lf 1144014369366392876) (lf 12819243169) (lf 12819243169)) (node (lf 109412288176133265261412394) (lf 5903651732698609958920) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3441003) (lf 7674728331454972461094) (lf 3441003) (lf 3441003))) (node (node (lf 15100813471) (lf 954846689523990552) (lf 15100813471) (lf 15100813471)) (node (lf 129207314784459) (lf 8265096208204882935862) (lf 129207314784459) (lf 129207314784459)) (node (lf 1007715) (lf 7674512144379207122956) (lf 1007715) (lf 1007715)) (node (lf 981868290979348504) (lf 118761215213648) (lf 981868290979348504) (lf 981868290979348504))))) (node (node (node (node (lf 1138821) (lf 3892543499) (lf 1138821) (lf 1138821)) (node (lf 3020202019) (lf 8265123213309972791320) (lf 3020202019) (lf 3020202019)) (node (lf 114912724082829) (lf 1144014369366786102) (lf 114912724082829) (lf 114912724082829)) (node (lf 1040503) (lf 6051252709085342334988) (lf 1040503) (lf 1040503))) (node (node (lf 42334217805837) (lf 100062403674123) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055131661) (lf 139646433034268) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 1144050653250650184) (lf 119311307530389) (lf 119311307530389)) (node (lf 3375389) (lf 7305658332095684329492) (lf 3375389) (lf 3375389))) (node (node (lf 7748434236364146507923) (lf 1144030862645379156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 7822338313941447966760) (lf 105015642841239) (lf 105015642841239)) (node (lf 15772442819) (lf 118756383612936) (lf 15772442819) (lf 15772442819)) (node (lf 3342667) (lf 972865490777276442) (lf 3342667) (lf 3342667))) (node (node (lf 85232590957989897410068490) (lf 756688304174596120) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734143692805) (lf 1117009263874179116) (lf 46734143692805) (lf 46734143692805)) (node (lf 69826572574827) (lf 747672311913824264) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408249) (lf 882798992432857130) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483101701) (lf 819747494782369803) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 9371999915328597213208) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7449731143) (lf 1080980466318344250) (lf 7449731143) (lf 7449731143)) (node (lf 1007723) (lf 7453250294686092181516) (lf 1007723) (lf 1007723))) (node (node (lf 1302673) (lf 116557561364538) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 1144037459110920220) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422855913029654) (lf 8265123246295321624660) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 3195179) (lf 972886381095862292) (lf 3195179) (lf 3195179))) (node (node (lf 954846693886673028) (lf 1080987064931844192) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 991273) (lf 8634058103580927934504) (lf 991273) (lf 991273)) (node (lf 61029808136231) (lf 6272523563778688778248) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 972891879459389472) (lf 3359063) (lf 3359063))) (node (node (lf 2214846487) (lf 981868287690637336) (lf 2214846487) (lf 2214846487)) (node (lf 13826056326) (lf 1117024657037197356) (lf 13826056326) (lf 13826056326)) (node (lf 140203773485263) (lf 972885280778911752) (lf 140203773485263) (lf 140203773485263)) (node (lf 3408255) (lf 8781541996272953114686) (lf 3408255) (lf 3408255)))) (node (node (node (lf 581639) (lf 100059182366731) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 1144006672784883740) (lf 3288670245) (lf 3288670245)) (node (lf 101553310987325458780586000) (lf 1117021358502264890) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140204243271870) (lf 118756651892748) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 3288473613) (lf 112159514787912) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1008898681950535720) (lf 1450033) (lf 1450033)) (node (lf 14698561738) (lf 9150666041026793046100) (lf 14698561738) (lf 14698561738)) (node (lf 3391797) (lf 720658410059857942) (lf 3391797) (lf 3391797))) (node (node (lf 819742003734659206) (lf 139647037456486) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11732412989545260630046) (lf 9372026945722454507560) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 13282196226605860044840) (lf 666607518621007880) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3440993) (lf 1071946878650482724) (lf 3440993) (lf 3440993))) (node (node (lf 1318945) (lf 9150404799263056248856) (lf 1318945) (lf 1318945)) (node (lf 1663051) (lf 1053942375476953142) (lf 1663051) (lf 1663051)) (node (lf 13577312605488510795824) (lf 1071931485487693832) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 819738698689216523) (lf 972891882009526342) (lf 819738698689216523) (lf 819738698689216523)))) (node (node (node (lf 756688309476966532) (lf 139647305891884) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 92919873962120) (lf 1116992771199516700) (lf 92919873962120) (lf 92919873962120)) (node (lf 696403) (lf 1080983764853276744) (lf 696403) (lf 696403)) (node (lf 3162383) (lf 7231817312605183361044) (lf 3162383) (lf 3162383))) (node (node (lf 14027202705) (lf 954875276826345483) (lf 14027202705) (lf 14027202705)) (node (lf 3959840803) (lf 9371765736944066543656) (lf 3959840803) (lf 3959840803)) (node (lf 53332689952801) (lf 1144037459110969440) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244351) (lf 7453367393773962166294) (lf 3244351) (lf 3244351))) (node (node (lf 88520954912905) (lf 1144050654123114616) (lf 88520954912905) (lf 88520954912905)) (node (lf 5033730115) (lf 123151745351724) (lf 5033730115) (lf 5033730115)) (node (lf 131407411962027) (lf 7674566185375712411656) (lf 131407411962027) (lf 131407411962027)) (node (lf 3162479) (lf 891803991993270310) (lf 3162479) (lf 3162479))) (node (node (lf 15100813457) (lf 1080947480969412632) (lf 15100813457) (lf 15100813457)) (node (lf 8634004080183119200394) (lf 9150539923744552026166) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 811059) (lf 8781316788803793485836) (lf 811059) (lf 811059)) (node (lf 83571944243224) (lf 14496366686) (lf 83571944243224) (lf 83571944243224))))) (node (node (node (node (lf 1204359) (lf 119852807454731) (lf 1204359) (lf 1204359)) (node (lf 11342749829) (lf 9371927857734559154200) (lf 11342749829) (lf 11342749829)) (node (lf 114362968260748) (lf 9150666024534118629430) (lf 114362968260748) (lf 114362968260748)) (node (lf 974903) (lf 972865489837752332) (lf 974903) (lf 974903))) (node (node (lf 918813498284261508) (lf 1080963973643681799) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 59926672416781) (lf 116555078336540) (lf 59926672416781) (lf 59926672416781)) (node (lf 118761551708308) (lf 8855419052257054507084) (lf 118761551708308) (lf 118761551708308)) (node (lf 3522845) (lf 972870987932844052) (lf 3522845) (lf 3522845))) (node (node (lf 5704425491) (lf 119853613269003) (lf 5704425491) (lf 5704425491)) (node (lf 135802505322647) (lf 8855355982071061905448) (lf 135802505322647) (lf 135802505322647)) (node (lf 1851556) (lf 118757188919316) (lf 1851556) (lf 1851556)) (node (lf 3457357) (lf 747682207518474266) (lf 3457357) (lf 3457357))) (node (node (lf 119857170497674) (lf 8043537104443686584344) (lf 119857170497674) (lf 119857170497674)) (node (lf 14295802051) (lf 1144034160575987756) (lf 14295802051) (lf 14295802051)) (node (lf 69826438324327) (lf 7305676339897124077576) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506553) (lf 909820590197129258) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000343173) (lf 1008898684568207400) (lf 10000343173) (lf 10000343173)) (node (lf 819750800901554310) (lf 92361929850908) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040730831) (lf 1053962166686400570) (lf 16040730831) (lf 16040730831)) (node (lf 25502367852) (lf 8781415867995595816972) (lf 25502367852) (lf 25502367852))) (node (node (lf 1433739) (lf 9060532282) (lf 1433739) (lf 1433739)) (node (lf 91277957943850287122169894) (lf 1080992560946429980) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 136904298930329) (lf 9371927890719907987540) (lf 136904298930329) (lf 136904298930329)) (node (lf 3391789) (lf 909808495569223700) (lf 3391789) (lf 3391789))) (node (node (lf 116558434312324) (lf 1117015860944044043) (lf 116558434312324) (lf 116558434312324)) (node (lf 34638576115739) (lf 8634085125178692206632) (lf 34638576115739) (lf 34638576115739)) (node (lf 108203214755541699262988326) (lf 7453115184498247565320) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490135) (lf 7010510435711887654948) (lf 3490135) (lf 3490135))) (node (node (lf 4228112411) (lf 1080947480969183256) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 954863182198292534) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080995317913600174) (lf 972886380290555912) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3539327) (lf 7674737355146901635140) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1630343) (lf 9328721964) (lf 1630343) (lf 1630343)) (node (lf 7046766629) (lf 116553870049308) (lf 7046766629) (lf 7046766629)) (node (lf 132505178595533) (lf 1144050653250650170) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260675) (lf 6124994653782087483412) (lf 3260675) (lf 3260675))) (node (node (lf 3288604689) (lf 6845693963) (lf 3288604689) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 1116985074618040360) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 120410617757850) (lf 8855446081551400173658) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211577) (lf 6493992586751244533782) (lf 3211577) (lf 3211577))) (node (node (lf 18143619768329) (lf 1117021358502264843) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292335) (lf 918834384642424876) (lf 12819292335) (lf 12819292335)) (node (lf 1925227) (lf 6272568599774962565128) (lf 1925227) (lf 1925227)) (node (lf 3359079) (lf 972874287675736102) (lf 3359079) (lf 3359079))) (node (node (lf 53328528777233) (lf 981868287690752024) (lf 53328528777233) (lf 53328528777233)) (node (lf 58829979607107) (lf 8043699250522946633782) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175186128) (lf 6051198665889813790732) (lf 16175186128) (lf 16175186128)) (node (lf 83572212318232) (lf 118760544206918) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 221195) (lf 100064618414134) (lf 221195) (lf 221195)) (node (lf 32438747504683) (lf 123151745237020) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698586323) (lf 1080987063388209224) (lf 14698586323) (lf 14698586323)) (node (lf 3293455) (lf 8781343814799604269076) (lf 3293455) (lf 3293455))) (node (node (lf 1812111379) (lf 1117004865827602443) (lf 1812111379) (lf 1812111379)) (node (lf 100067571941522) (lf 1053934678895444008) (lf 100067571941522) (lf 100067571941522)) (node (lf 123709622460577) (lf 9150666047623862812768) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 972886381230080022) (lf 3547567) (lf 3547567))) (node (node (lf 720660063086346376) (lf 83566776254488) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13624713411) (lf 136347495497772) (lf 13624713411) (lf 13624713411)) (node (lf 130857656139946) (lf 6125057697579801018376) (lf 130857656139946) (lf 130857656139946)) (node (lf 3342703) (lf 972891879862042662) (lf 3342703) (lf 3342703))) (node (node (lf 2885984291) (lf 8043699234030272217112) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 8634058111277509328950) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 6272568601973985820684) (lf 2023635) (lf 2023635)) (lf 1080947482781679640))))))
set_option maxRecDepth 524288 in
private def p31371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c0a7415580b605520abc05b02ad01e602c8078813f021404f40a1810a02820a9c05b02a5054602d81508337021c0cd419f810e067a1dac05f07690ede02f83b687630e141d8513b808640c2801c05d200544e601e80e500e544de16990dea157144c1c7416d8396016c0b690aaa26b145c01746c38f0e1b0a899c0e7013b021404e513180b6072c0b8814ea25f0abc896c0df05b5443618586f6a1ff06fc02a831321fd0ece00f802b076542762d686548df71d4437d46f7857201540df910d0d5e4272007c311001d1abe35787930ded1c5e37e8716a0930104824468f8f421a3a895c0fd02b6051203ac05900e944a6083802ea05b010481651278396033a82ac149022d1ade35b828aa02b022480a501f8086407a344c0ed00e519f62a29054816319f4058467b81ee10f4067467780a202c402886770cf61e843c9866b0d1201940a28241060e08da892c7030cd541060289040a1ef43dc0f3511386f2444a85cd0b90161448e159909ca24303dc88f4ce999d20eb463d47118f461c4288fc0890582033a1fcc08b07f1447602880b10cee1e843358069000a427a1fec08b07f9446e02e82c3019d4466189800e992316546485041849a0b7c820909ca22f109c028837907860eba88ad11501611c8e3918458a22b19ec33680688d031a0405851138ace0f92888c29505b5443e33b80b0a1ab02c433b87a121a9427e84f82288f171ea43c585faa21b0d041ab510b8cda1b32854c05100720f2c03346b389ee116a007c05121861d443598227001e001485450c380a219c434690c2a17342e411646f98ef61be2856c0b1215a079a858c013016242c432d46bb8ea21aea884c2c70b851c063c987008e131bf43845107840a088233cc6790161441616385dea207012c880c203044143fe0808144850f0d0414350fd88fa1384269478580ba1e1287dc081050d43e63db86eb8f521baa87bd0bf0d4943d602c803f01de01d2863c08501d2431a879c1f50a0d43c61618236a1df18fc3cb87a90f4d19a633487328f0b0b0c3c250ed8f6e1d0e3d487428f331e6c3cc467f8cfe02c2875c73f0eb61ef2396c7a90e59192630b84e70c9143a60e88368a1cf0ce44e950e585ea0d4c1a350e381ce42523d9c7b50f6641f2870c4ed1739437e21f80cea1bb00fc03b466381ca198a35bc0b121621ada86dc2010a6e08ba86cc7930d5d435e352866d8f2619b286ac6c905bd1ba63da86e8a1a7032c1b446cb8d6e1b2c16e46758f4619d2868d09905b9405e2fd863f202e1e22867d0cb0c91433683e90cb8c7e405c3d950c7808e027285ec7a30d6d42e685e86ae8d5701548634663810a00f404e46598d561acc32c86630cd61c1c85c50c98cf602c285cd0b900d11c163c98704a18f080411450c582c6425a81ec03f2079197602980db04c6058c05886770cf6196432e866b0d12430e032800302891b2e3d186caa183022c21d80cea17742ec05850bf8f261a2285ec7930cf542ee33e903b02891b4633186d0a173001c1d75095810a4252343c7a10d0d42de029803701b2057c84bc0650162425c33546958ef61a52852d0a50d5542d60de814480e7016403950b38f421aaa038c05900e11a463d186908e071e8438150b18f4619e2857c6a103c507860f080b1215b425c350419d810e0672855c105029d1a2e345877b0d6142a60a28065214f1a1c852c7a10cd51a0e35187a30d05428e33186b2a1431edc3b6c7a90ed9427e35980b10cc619fa0d0c087034142761008226834304340d0509b85b6426605886c9212f1e8433b5095808a0272849c0b906d11e16101823680ef016403b46678cce1e12848c60d0c8e402e805862aa11f00740168220a11b010c811508b888e1072844c0870341421e228854f20a50836106820f0c1119a6334879ea10b01bc0c3508383ba13ea840c60f0a9218aa83fc18d035541f630690728daf1ea436b507b8c360eb42585079841200ba83bc6190c9141d639687a90ea941ce31a8648a06f1ecc3da86d48db318fc81b86d89fc30eb47f0478d8f1a17ea838c69b0e5f1e6c39747418e821ed434b506f8e921d6c378506d8e5641ae3da8740a0d3134c2fd87450f361e32833c4b120cb1cac39bc7b50e6d418e34d90618f361b6282fc2ed05ca033a82ec2cb0519416e164828ea0b30e8420e505787de107282ac6350c8a174c3d987b50f01414e315905189f211ce3cc879b0ead11ae23580bb08e5413e23b848ca09b006401583a8a0970814146504980b203bc1388070a08f05b40828134a08b372c1e08dbea0870b74820c6ab0f421b2237ac7a10de940fe05d80cb03f140f602c80ed02ee01ca81dc77b0d1540e606080c7005d40de3cd87aa8413081c10486088763017c22083b08773017c1dc503582161222819c0ed039605c40fc503181da01640be80728e9b1e843a6502f8c4218c2816c05901de09c403a502b858e170280ec08b06fe4072814c43d204f017c1be83b2a04b10f4238502380b203c403a502180b2406a80fc05901e201ca80ec41508760fd280dc43d07614066268863f0e82405e3da87a4a02b0b34148501384160a32808c2a1201f18fc36187870f59403631c83dd09a9402e3ca90098f6a1eca803c4bf0c6140162408483005d400e10582c9047d400631c84e108fa13427ffc58d08153ff622684511949) (ReplayFast.packedGroup 6 0xe441d088df11f2112c20651ed88fe47761d084a2908b237c44b89590c1a47cc499862b0aaa21142a7894d05d2179c8f684470722020c03e920312160e8447c91dd081a1c6c3aa5203a3da0e44901872b209d480e44b89590c1a47cc49988df0c56153c4a68555108a47f42c990092403139c32251ff84ea144416885c2a3fb0ba42f051f985d20dca8f6c51d23da14444a451f3a3e623e48fe91f90a3d47f644b89590c6a01f4040821510ca16448fdd00f054947e644b89590c6a020c04085090a2225242c491f78f1e1dc42b851f58c06147c28e804f07020ea28f9c89712b2183431588df0a9e15544a6884523e3118c8f7c2e90bcd47b629282150a3a1424041807d010221942c582a50ae21dac35e51eb87de13728f4c3a10a45479e24791d78e661e9a8dac5970add230608c807f010223048eb91b50d2d4796288857ca3c70fbc26b51e18e5a139c8efc75509f1477644b895909ce13e28edc515005d475e03f807d23ad473603f808308ea11fc8e651cf9292473c2b851d98d3e06ba8ebc1af1045475622791d38b1a103a8c3c515230d474623f84d6a39f162c43251cd89aa247a8e5c1d1033547262348504a38f16d406751c58b2221928e1c12b035d47060e89180a37f1dc43c751b98226066a44bc8652372225c2c5858f129225342d6864ea37b0b2c82551bb8a22147a8dcc07f010223048dbc63b0f2246d617986e9069543be877862aa367112c46f51b18e3e1d1a8d7c2f3069546ae041807d235546b63cc876ea357113c20748978c42254c3128331112d46a623c84d4a1d30b2c87451a780aa1c1c38290a3219246960058228a347020c219875aa3430064110519f8a7a46763b286c686bb0d041ae519b87f20ff41bf8422a3330de41e29197875e449403451958072036c13383cb00d1464e01c83bf075e44940335191807a027a8c7c2c70bba10fc2df5131821a44c28c6c1cf021a066a8c5c5c90a5a169a8c4c30d0289461e289802ea30b041c8c1c1c9033546060cd819d022a135a365c29503fe1b2a8bfc2ef019a11ba89ac51922690e261c483870c111ade04082b506821ada87fd0a504511a2e18990ff0d16089a8bed0e5075145ee2d9864ea2f317f43175177888a0ee28bac02302ad45ce0749094a2e316dc32750af8d0e42ba8b7c5110a3945b61859122a24f016c893516b819a11b28b4c5af019d459e0828156a2cb013c1d4513783a6016c89b5163804e0ee28b0c04100e9457e0e98150a2bb0064039515ba2ae0d1286bc31f062e18220f1d0d703c5456618890b49ca30bcc1a24e459c8a14cc728465fa076197a8abc6e90f21410e156852f0b96410c11447238eb61c8a8aac2d30b81454e36882dea2a314442c1514f8cda01a28a6c445204d452e082814ea2930b4c8a3c445019d1b2e15586cb0511451618891230d1642d28a1c73f0bf545060728074a27f03ac20d809ea25705a4032511380821a22887d0a700c943961c183810c11436e03290a72169433e8658644a19b1e9c85cc75909f142de07a846ca13f04140a850918e421e9a83bc04100e541060af90b49fff03ac04e432b808e44ca191c3230c020caa33bc05d0ced1ed602a909e8f63015485c47af8c6a433a3d6c03f00e51eae15690408cb3015c32c47a9836e42da143c081050d1ace21586b28f4b0abc16f47a38106444a3d0c05721b51e6e31a90cc8f2706dc895467b80be19ea3c6c63b21c91e1e31a90908eff18d483b406980a201a2032c05100c901ae028806a80cf0144033406d80a201b22b9c6370ae515be31b856e8ae318dc2b8456d8c6e15b22b5c6370ad5134631c84d0832301fc0c8422780aa089a144c0810511064e03f8192832f01fc0cb43af80ae0eba04cc07d01310f8e04183e2832b01fc0ca422b80aa08aa117c055045d08a602a8228845b0154116414580a605121f0c08307c1026e03e809a8efb113c7ff428b81020a2a1f2c08307c9191631a8644868b18ec1a244d58c721352269c63909a50d3631d834c869718ec1a543498c760d221a3c63b068d191e31a86468c9718d4325477b8f361e323b1c79b0ec51cee3cd873a8eef1ea43d2471b8f521c6a35fc7a90d7d1a663d486988dc31e4c37046858f261a123adc7a1221d1bfe3d087768de71bfc37946db8dfe1b6a362c6ff0d891a7e37f869e8eb31d6c3ac47498eb61d2239fc75b0e7d1cce3ad87328e431d6c390470f8eb61c3a34ec75b0d391dc63c387708ecb1e1c3b2471f8f0e1c7a386c7870e1919963da86648ed71ed43b5475f8f6a1d7a37ec6fd0efd1da637e87688e531bf439447518ea21df23b3c7510ecd1b963a886e48e9f1dec3a746e38ef61b8a353c77b0d4d196e3d1865a8c7f1ec431f47a78f5e18fa3d2c7a70c7d1e463d2863e8f1f1eb431f47898f5618fa2fdc7910bf51b1e3c785fa8ccb1e242fd42bf8d8e0afa009c6650025198633080128cbf197c009465b8cb6004a89ec341037e0ad41ab512380aa448a85ac10100a642d2878c05d21e143f631c90fc8c9318d4324505b8112416a82ec08920b9412e044904aa037017c80d502581e240921fac08b07e9028e04280a2846f017411b43f781160fda1fdc08b07f508fe02e823e8477017411d423980ba08e211ec05d04790a36044828c851f0224147429181120a42809c08920250a4e0448292829f)) (q (ReplayFast.packedGroup 6 0x2486045808924e52476045808709b62482483d263069e492c456c6210ca522a62cc82f522ea02fc05e8089068a1bb4397847506d218849318631097212fc48387ef111f048c47c44759eb20c44776408f87be02540478873105a223c23a887324ca25b42c7882d05ea063493d926712c1223e04580891202025c44782851239223e0428089010e383c0c68475a4c624a21efc08f07be025417a84750116022448e88730b160a1492c892924a6063441648898c3a142c80b4475811e0f7c4448095122a11d4439808b011245444b088a9111e22944bb828505ea18ec398872b0ee21ba433288ad068a182c936491da2a22582456c593050a162c447856c9153022c042848d0722108223ac08b010e11d423c84dd1251229617a889386a6456a444c08f07be21cc04a91751111223e28589549113240448a8941018202fc0598085004e005c044802511e60ea4236844b072a22247ca8e43046e0a5c14c8fa704d63d42444c44b072a3dbc1888ef89107021c042927924ae0c447668e5a90b311342e94815902a38242008e02902b10142038ef887bf02548ba80bf017a009404383df0c5e188411f83690f8219843fa83532496063441847f59de20c447b447c18f822474273892e8f83138427689468f2712f431946e58fde13843fa467982863b5c0b58d688cc33b441888f1c8cb7114492a4599817e009411f43df823a18ba1edc44f21990be61ca9234823b022c04385ff09bd025642c8095023a223c92c88890c76490c3d3873308ee123c095881485ef1b94330411d823a20520d6d20f09f504a68eb88f8823b06344498859248618ec93a4095811e22a48ba8087102a02540c6811d097218c431088ad09da3caa08ec889102a063442c80b30046005c043811d0c4218c425f87d9026e01cc0918d4502c6396a08ec8ad031a022404384ed1e460a1493d889c812b022c0438094811f45d4045808724ba4914198881511264904047809589b6223a047c88924861f0431d808500f60224043818d08f218fc3c8869f20d61dac8d484d3011e220c04b83db1c1e37e40d781ad050604a408e865f0f25023e218818d24861f04042807b0112021c93288a524f6227414283df1c1e3b3c929808f012a07142fb82f905ee15b432d85990cf1490692c888f031a490c045808905e6494c1429240a4fb4024323527b811602248a852799bf20c44706526b8bf61ccc2465245a48a497431d926b0662490c444879124b241ac4479277831a43f293ac79120d643f2939c5fd0b0549c62c98646a4d7497493587330116021c095848f08ea11e419884dd111d49be2c9926d869e1942935c63b0f4e0cc4921525d866221626fdd25d0346069c6fd52699d0206946ef51d9a3b218fa766c1a91d99499e1429252a4cb022c0428463083d498e045808709b549861ee84d0a4bf11e424752598116021c92c525d9cb637640d28e5ca0cb187c0a1812309664194247525b8db61cd292cc47f09b9495e04280871e2239d40d48e0ca4ab1e3c33385d2a4a718ec8ab834aa4a3162c142834b0ada493e3b886eea49b1dc42b6524b925e0d4c4475199885e46628dfd1bf0ad94926865864692bb1e3c33385d690db21b44ae858f10d121b62c3858b10d9456e31d915aa48f16343d3524586622052921c08b0112162c920d151113948fe238841ea47b19a4247523b85ae175a91cc08b010a107a91bc6670f1d48d68eb848ca2eb02f48ba4e1f834e387a919c2c9041608e2918d0a7028948be161820304d608e2916c6350b16167c3bb87b72449456e2c5828522b5084610882130c1148ae04082ab0cfd48a604184310eb5489e15c81c72191489630a8646a4470734067522189b2407290fc445076d4876160904a9b5748746d582511ec54876132824b04c6365a90dc59b19251ece3d98794a43310142008de8a42f199c3ce50eda1da134a009c71700254856222864ea42703d40738deea423159c3654191837a04040c8520f8eb21e9a906c0890596033a905c0fd0202376a144c04f005d07fe15581ff052a0a22904c4370a5a0eba903c0cd0176481611c9071803601d2772c5cd05bd25660e7810d02ad027e074809e92a712fc319493383ae13ea485c30d1dc923e623b848e904711dc41148df89ce192427d88978eb21ef2411c649091e1cbc3dc47f98c4618ba09fc107033504e609f801902711d762cb8646881b481448588f9104610344a9807f00fa1d7449984bf0ff2048c23b81af20e2123a3aec82300fe01f48e1889712b21a6c34f872f0e761d742738477209e237c27c5205904610344a9889712b201fc03e88f9097212f449987f909ce077484181ad0d321d52901c391091947ce301851c91bf225c4ac861709620eec46f51cf88fe12728e6c2cd209547162ff8630a36b1e3c33385daa3670dfc1d4494d8bfa147a47cc40d0c66254a460c4e309f5219623f849e908b161c8da440d908a1e5c2068933118223e434c889712b218d403f807d0eee2194411858f035a25340eb894988c6141248fc47f094523064228797112e256431a91c50eed10362068391108a1e5c44b89590c6a1ddc432858b22de2522206c083108a1e5c3a1807f11821c6c8e6890b2352247c3b6872d0102123423a85f5081a23e48f191ce881b21143cb871b010601f48d9840ca39b020c03e91cd0946) (ReplayFast.packedGroup 6 0xca292bc04122011e161358784a4a705548b38188a49703ac050512f852a44ba32cc7db0cb108be100822e9e2f012c09e4e1f9726163c6684e159c2a387c78b52459af6359c0ae8d52a487186c30886171a1949061e18fbe992349046488c8aa483166c2cb8c848aa349042a18551161949065898547191141164fc854313e53cfe79f90449eb3374c79fcf591e7d48e60958822a32307f415c822681cb03948c8522b88fe1362805c60d20161912907c9d9066228f282dc20b20b546ce15c830b0f6142be0de815f215e41028cdc16b01b201928cbc51707da15f22dec203047d16ee2dd80cd0b79464e1618238a2eb012404e4e6d9aa6058c736514f808601ca4a3c537128d450e23c848c848707f412151198f2e43fe396904ea1f7483c27e50b9a1f61aec9154e158352068c70a4fbf9f7e0f241e58fda9f7f3efc1e68fc2a0d300ec0d3812e8d271a1434950658186007c0cd4fe58a3a3e9e30184a29e2b0f0478a4f95803e005409e84bb0269078e0af81e300c93e262cd853a8e1f1c3c1e74f6f9f820f2c7ef4f69877e0f147e54f5987860f147f84f5184021ed2355c2b30d55090e1218df89b8f371c2038d409e7f3f5c1e68fde9e2b0ef46da470f8e1e1e7a786c2b922313b3e01990969adf35bc78a81a71c3935be0d481a31c25351e30686449a670fbc2be43e186f20f82698c13d02fd22fe45f8d471a5e06946a248bf917e34cc0d38d6e917f06a40d18d308fb7004400291968abb1d6447c84fb0232075c0bf414382861f6c31487f90c5e188478e88dd10fe3b3476780dd117e171478e844700ba3c347c3826900da19c43b3855c9e1b22fc02d85331e1a094418885e705d220d2791c3910a393b3e02e80591d9e3652790c47720f53b467688e5d80b6016472e4f19875a24c20a1c7f902853b3e02d80591ad237541888ece82873c640a14f1d80be016477a8fe3079a370278cc7db00b23bc477ac3c307823752778c05f00b601646e081631e01050e02f805d00b621fc0a188dd1dce3c042998f0c9ddb0dd48c94ee980b237423edc7db0c6539766bd8e5d02ce3b5e0b08d429cbb016c6bd80591ab7356c0ae8d469af705ac0b481631cb91f6e3ed815900b63b446bd816302d63b5a768c0c3016a07e26bdc05b00b235a40b08d7a9d9f14cc44a4e6586d20dca45fc0c7018a017c02e85c1115f22147c38f770a5a3e22442c8851fc614bc7f248858a6614dc7fd47db8fb612f43fc88af110a2252457ce5f1d9a017402d862f1cca1fd445783ad12ae0d4c45f48af9cbe017402d87f511ea0d4c4574e65869e3b3c1d689571cca24c2767c8f51cca236a766c05f00ba016c78083111eed399630587f1903a41ca3edce5f0fe220243fc87d50fb60d3c73247db80ba016c3fa83530fb539963bf881da1721ef23e3c81d0f8d398e3fb83ad0fc13986730832f065a1f32730c7d5066a20d272fc6210c5d221643f88911c12221272dc05d1cb6098c12e8f3c9cb7017402c8d8b04ae35fa721c61b228641ea704c47720f613e439b87529c07017402d83630645156e0fe870721461d9c11583310ab537ee00d82369bf30ab43da400f82c6003a32cc659045125f60ba815092cb07f44a3c2bb045124be8a787248e27010c03b47018e021c4a494c37f07e907860dc81e0924303fc0d38192923b1894328490784ca0b7a47dc4cf032d235602981c50cfd230e0e180fd02ba462245ec38d0c1108be159822e916f0e9c02585228fcf07dc3f348a9888615d41c683f69107062c1eb84da8e8f1dc43a3487da336107a43bc18d24a11f9e23285048f8f1f1c09587e6903b0484092881c90d3016c0a88023019d219e02e8239004a033a431c9ad012e25f2430c63905ea0634834485d8c1e18aa418c62506c6194a412c47f09fe13648c2886490330734906480f8c1a18aa3f2c51122a247342be47d387de10823e0c51f0a3a013c8d9477d8b22025c33cc78f0e3e104a330c4e309a118c6848877c8b331654285856a87bf0124051411d897a18c204ad0ff00d1023e0478095119e0cc443e4095811e16641ef8095023a18ba23ac30d1e7d047643e9175017e02f4310811d06d21f0418687f4812b1664047887d22ea030405f80bd08ea18c4310892111860da446a88c70b86167c04a4475811e0f7c45e887d22ea02f4059801708ea496425e88bb0fbe07e403984e10cf111d6047881910fa166442e91750046005c45b813d010a022423a812b1cbe3764730830b052e39941b78e6288eb02140438dfb11050f7e43e91750116008c00b8087103218cc25c84bf116e04dc3ef84770246050c8328e5b1cd2133c26d88ba812b3bd41858ee8811f45d404a83df011e166423a87d30c62248433088688fa7203c0458023002e021c25c84bf026e21843e984770246050c8328e5b1cd2133c26d88628cc3157c8ba80c1017e02f431088670b860da443b859f06a63bd41888f6c88eb16648ba80bf017a0224330927b104a0a143f286310c420da4418835308e91f960598023002e022425c84bf026e1f2c03981431cc205a46af46618b3245d405f80bd010e22a40c687e50c62188449083690cc223ec14284ed12c923ee04480871e320c2c79047e5810e021493c80970046005c04484b9097e04dc44184ff24f648e447d87e5050a050c76748a9920e22a4142927b1239))) (q (q (ReplayFast.packedGroup 6 0x4240858608a7a715445888c870a96324a9e8c2f305e22f0a35bc2010d6d4f3e24384d8a79b163487753cb865a4f2619789a8a78f18343098c20a38b471424f53c586fa0ed29e1c27920ee09d2938c60d0f6e49c29e0c61121dd4efe31a863719a94ef62ca92a4a7234e443c853bb898e140a876c61709da11f48768644a01b119422e80ce8e8f1d1c80653b98a1615b29dbc39b094543ae87584b2a76b17e42694ee39e820c4477153b386622bda85cc2ab21714ec62c9856ca4fb1cdc3ca45fb8c3e0bc42fd51b1a362102a3c0d27d0f014ebe178861f0ef54eb62f684d2a757113c87d53a988fa1dea8a3c05f228d4e9e0168488a74b0f7420553a387120ee29d0c51d273f013c110539d8c3e12ca9cdc0cb08d94e661d68fdea72f0b3432a53958222054a845c3d721154bee3aa87b725f54e4e16c85d4a72341ac26951e1a3c2413a9c7c4c30c654bee30b84e725f54e3627392b08ebf1d7c3c0538b8c6a18dc6895389872a413a9a3c6370eed485e9a39217257d4e1e2c9864e99331c7c3984b93993216442c48b92993332642c58b82a70b006c01683a8a70717b491a5381843e149270fce1f0b0e162c5ca537f8b1e43ba9bec515043a148a9bdc6190c8d4de622882d923694dde19b8b0aa6eb0b64150537397ee0cb4597537186622ba29b7c33115d948fe042808b0166030491f536d866226b29b5c60d0c26183c60b536982a20c8a8efd0fd09c2477a9b3c50b0b2a15b29b2c2d706e54d8e2268678a6c318e431b8ceaa5974b2c210535f85820a3a9aec3a126b70dfc1fb534186624d025dacbb50b16161c5dc53598672270a5c4c339241d2e1e5c385890b16161c5c4533ba676162c2c38bb6a6af4d5c2c4858b17154d5e5d98591195d4d562c5858716d54d4e273881d1a8d4d461988c00a69f17fc24a862ca69b10fc238534b8b0e162c5d2534989da351a9a3c59b0a86174a9a2c33118094d0e1048220a6830ce44e752cd88fa4b3298ec63926394cfe2278097081d4cf61c6851ca677343c2c78bb2976b34442c78bb4995b346c3be4bb189ce420a5c3cb87195a16445d8533983ba06b299bc37f07f52e1e2c6858f170d4cd625893338e761d12268c47d09a14cc62708c0ea1a70334869532f889613e2996c515043a147a995d0e308454ca623f9327809e012c2515051a0a2203a850d2ef21424c7a96bd2d70c554c96284851ca5f7191497d84f8a647046418253218f4e405c3998301091d4c7e2cf86150c894c7623c9234a5b70cdc5705105a20a4b6a98dc4ad1be54c663b38706a1e3006c87853178bfe194a98ac79d0eca14ea989c2f10c3a1992988d1790a394c3e285859f25493d667ac85dea3b7149428f83a523b544261988beea20b44142f34f59a212179a39fc7590e7e1ccc30b847709ce3d62986c2150a3d4c1e98387a6a61704944c052b7a56e0c12984c69d0ee54c1e399912aa60b0ba42f2530388c61402980c4630bbd4bfe17582e3019d4bf6310864ea5f7111c2c985dea5f3111c2c985e4a5ef011c05152f583ea140a45ec38b11794bce3c7877125dd4bc60c584d8a5df142c2cf856a8823025c2085271a4e2177a976c443019d4bae2ff84d8a5d30ea429152e788761412746d2a907ed39fe73f8e8d034a37da954c43b25514b9621d83f6a5c7475c24952e18256479a96fc4e703594b761c2844107ed4b6e22185c28e831d048d452d9882a10ec24e848108fe0ff296bc7970e86400296ac0bb07f946b621d85008b3316648d692bea5a70cc419b8a40a5a30cc419b8af2a59f0cc419b8af0a59b13b426852cb87fa10ec211447389f611cc31551298116127424f837f225141be837834aa3bf1d0c8ef52c9866e2cc2963c38d07f94b163128324a5870e341bf851ca5830cdc5a952bf8a86217281bd0370c8d4af62a7862aa577166c2a187868343073c0d052b9842a148a95bc5f9091d4ad621192b381ea11c2958c6150b361912957c2b9001d4ab6095812513213d6624684b1077613e279fcf3f1eb141b623c91a920da1232955c0e30e451d063a091c2a553110c2f25253a4a6061a953c339066e2692952c3ad0a7515ce285859f0ae54a8e3bd876f0ae14a8609588f8a53f1ccc3cf880ea53b04ac1d68eb6a5372b140958cd6a533140428281f5098d4a5e2cd9224a52b072406752938a66402a8fbc63723ed4a4631a87770f2e203a947c7970c554a361988339066e2652945c2cd0bc14a262739086a50f0d4c4115285a1f2191a8ecc12b23b14a0e2cd928189ce402a0f1c0d903c51ade0df86b6a15f03648574f898c2a3e22007c251001d241e1578906a483038c772522780aa489a1aec2b506b9462e21b918a8d170ae43455043849e410a834c0f10f591eae06d87aa9edf111c92040ff81fe41a278ac3c51e293da67b48f6e91f7070447d5189838646228d5c58d23550a1e15a82868d67038435947a581be1e923d1c42f0f451e8615b87a0a4af09b492b45998b0e16628a0c2d1047d00f601e9140a0270b24809527f82e640fa93cc5370cb149d603f8081235d49ce22784f8a4db18ec3c75267a01e0a8a895c12511f124761b1891ca14b0b0c11e423b840608ea3edc323114d08b63ed822a806b0c440b1825101fa00d48958145015a029c11690a500c944ae01a82510d1a40ec851866f045a02a4895525d8c0e) (ReplayFast.packedGroup 6 0x30c00f84a9124a20a48448f2b031a232a4a1c1631e1512a630b805d1f06016c785805f1fba12a44a190eb018a030c00f8015004204d484481591e5642d434690a3045e0a347d14ba9803e005409a48e788fe3b9a408c57f04fa46ba2aed0e710224f7c2ae8ba9066e239a5d4c92d11ea11f44ab8ba92101239e41f86290c4e182c43c834f10763c743f8483b80ba016446e883b257609e417488e690f3017402d83229023157441f85ff1dce189444a87970e860cc4445887924ee20429efc83f0aba4f7c31284e10662439c44547d586620ce43ea53e385e60d1a44ad3e311294bc697881aaa8bf016c02c8185030e461426c53e3a1020cc443f529388ee12c2875c5372525250e49b907d062243aa2aed46112864f8c2ae8625114e2444305946308ee517c47c872b0e6e0c4425a5463a8c2250c9f1805f00ba13047ba5461a7c625441d688ee8abb20fc4a193e312e63bc4488805f00ba51847c18fdd28c61edc2ae872d2256200aa31c60b0c8a14dc4a8546192864f8c260545f825620a22aec05b00b21edc3de872d0ab94f8e0a1862127bf3ddc873c5ff1dcd3f261df8fc89eef20fc27393de9e33139c4044f0189ce23d2778c4e712e5250e78c883f128625cc4778ef1075a2542778c4e71de2139c02f805d00b601647668f011b823ddc453825106460cec1a786dd0c92232c34390b30f6e42d489186eb235d3c6641f86210c4a23bc4a888a7075a3b3431085ff09c22494773d06509b1250e41f805f00ba016c0a18623127a0cbc273895711ea20241d684bd1eea0c4477f493d89ce22aa49bc05d00b624c6186830b1dcd2256198889491b704ac2494891827a061241fc931107e3c64448483f80ba016c191834f00b2439c41f827911b624f470182e912864aec49b53cd8c760bcc3324f1991b60cc449e4f03803e005409e48db9e06236c78c814321ce20fc02f805d00b212b449882791ef2151417489369e333c643fc88909e330c44781cf1921ce20fc02e805904f2017c02d8f0305d2236c4988545126d3c6678c88daa1cf439c19b87f9127948f691e862aa48316b48f250e7865a224285dc2cd04220a3a62cc2b124810d760df835c988b18d46224bf38c6a3162483c623200d222631b88888ab7097c2ad489d80a642ea44cc2af0cfe1b444834669a096506c16691e480cf0f2401c806688cb010483c43f987f2518209bd04d026d0fe69e683f917ca119422e889d1132515445643f997e60ffca2f846917ae30441db83ad1cbe19a45eb815921ce306ca348fdf1fc63ccc26383f928323c0c0af815b27c61eb475d43f99fc63c9c9158bff07f2133c7e9545fa8be2fcc1ff846f017216faa2fd2fd279b306c19c866897e7111c334843f08c210ec32792fd17ae30642ff860b183630442a783ad28be1e743ca870d0e6e0f5426b8bff08fa058c25a466997ae274ca318c1b28c21844a3584bb17e64f34230845d18322f9495e866927114f368738bc70c76227444c8c110a9251b41b3836528aa40342348be5279a3062a36c373231e1952a35d0e70a0551a62a48c10a8cf04640bf5465809a0ea2a31c621200d51868738504a8bf4204608545d81ea437a873d0e706da194aa2dc1f728a9516625d849ea1cf188460d81f521cd471e2d991c6a8af0f9c26b545586ce0d94067545389764bd2992c7890e5e123c91a830107224c9480b47b38f66203aa28c339066e26723bfc4e30efd513e042808b08415006043808b09b93da67b48db72802374aa26c3b120361072a25cff71fba0f146e8544982920ca2a23c2d10bc151162ff8601022d510e1d0851ca8830e949c0543f8a260e7c28e543d8a4a147c28983a8a8770e9c9c054398c0a17f4193543788f21242a1ac17b04f1390628887c11c8150ce27684e719c150c628a92e8a82f139c8665413888e14127c6c28505413d2e02582208d071a0c0974c598c7618dc62c4c458c7218ec6224f47873e12042514e41a806504a71dc08b282d389e7138f8d1c820a647a54e279c4e0a5414e8e3a9c4f389c14b8f46a85f15542a48b4ca85b0b04148542ba5860fdaa14c2c1058e15faa13c2c1051950961428344a73702dc9cd5423a4fa1782a10d27d27d1507e0e78150a7cf144428f93e7283b013c28e541b840a0a4a9d0c605040e4e82736ce6d02d205746b35419839e04340a751a180524682a0bc37f005d50561bf92a907e9504e8f2851127da4ba600d802d25d1504619b833913550e2e1c583f4a81f074ca06c11102ad457e25184a50bfe181c24190050976080c194915f0649502e0bf84c8a813164c2bf5407859e08e2a02c2d30b854fbe9f78bbaa80714448f28583040a4fb23d5cdd11f463eac3d58f82a8030ef46df53ff88fa11dc65e53fd8a962de29fdc59116454fa62f393e90bc14fe65898b4308962c829fbc591054d4fd6645854b16294fce9f691e4a7e30ca40888608a7df344c1428c5e9fe73f8c77a8ff2a7db160c9f5c5b105194f9e2888583220e147a17dc2fb27cd44fe024913ea4fb02e405d85c2975349f483d4b9f975213845cf53e9887e11b29f3c2fd005d4f964428f76a7c735ac2568dc2a7c30b4411c4cb789ce32da9efc94309c224b29eec47d09da41ea9edc607064932de2768cb6a7b3139c2768a16a7af138450f53d585fe18226d5cdab04d209941298d8a8213)) (q (ReplayFast.packedGroup 6 0x64a6a4ce6f1d5639a20c8c591078a0644857815f0c76187c877898e8757035473e84f50d063aa40da81e50d461a441d58d490202064c266901d1d7d35268328d428757015c06a8e7d09ea1a0c0eb8f011d5206d40f286a30d221a84814807d245640746a48ebf032606541d580fb0eb6054c1aa883115593afe75f83c51aaa3b262678d4e9d7f3b242678ebe9d97120c0a84eab899e05ac4c34ea9a0523aaa73ed0331dae3b2c7bb902903ae1a0c78081a5035213d473e81a9146e3aa40dd81b71cdd3aa60d48a37006640a406a908902be079c352866d21160f14754508b9d9212b475d50899cce41961e28e70a0673b5c7bb902903ae1a0c78081a5035235346a28a371f23350c2568d549eef075c78e42dba2160b6a7abd0bf23113aae6a28e7d9cf20f1473e4ea99a9a3aec13480649a93352475483c51d553c9612c80649d97075c7658f1d8936140a765c68303ae3c041d081a9034a3b2a78cc0b7019611ba765cecb13da025c4d84f0189760622778c43b26b53ba61eb84d69db7025c4e04ed783ae1412768c2f5068d3b2e0b58ecb146e3512766c1671d97075c6bd8ed69ccb0c6c1b9415b8562426462c40fd81fa056a6b9c02d00563992341c1d71ae603c4282415b836e056c0d4803b0d06079a732c2ff21c938ee0db90f7028936e604082ab052a426a6b9c1d7229e2ea625d850295670aac16f4ab186163b6a557c0f100f129fe10582c9046d28de086941e92e705540a980b722b925a629789650d6a1da42ac455b8a66156c1d7400da34e0ebc00680110f69255e66a8a37097633f22d5c4390b552546082815292970b4411e494383a6055249ed1ad09ad24ce16885bc924b109c22c48d188ee4a7c24748ab8c061362410c8d1149a190453f88ab15660ba44108ab50ff22abc31785e70bc229c42fe843f065e0d4c4c48793151e487c1d6821d14c22244558940505260a147c848918a3a4fb420a8e40907f467429d482185e60854410883f0c1a0cc419c8a7113120ba447791fd0bce164c21f8891069e0d7c323945d019e1edc07886d704f20c1418d946691230dcca2e8235112122ae53f8821149a20fc31a8925156a1834198833914e22624455821d043e29842c78933069e24f4111823504d6404c4778373155e07c406785430c1a4afc805879d09da1d94553853d0a12142c55883f10b0524f655a833913120cc45388821107e0c8c0a4802f287e2a7449bc477264924ce306892d8c6a4922492caaf0b3618543fc8a71065e0d4c4c492970f261edc3dc8a9d151e1bac39d876308ee15141d6878d1ca215048a284b4922f164c3c34911a55216bc2be48f58b5e15fa477c1eb11cf0d841b948d1949a232c55a860d0c82208441f8895156622ac4a6932d0a3e149428486050a22144c55785bb0a863d5c198830314e23b2c026802f020a0ca41938223069e14f491287650f75166684585988e1f1c3c31548cb929a18ba455c59b155d22861f984d6912b0ba42f385e10a3e10fc8ff489186460dcc819827891170cc4577482f809e38ea414c0512229084e148828d042615f23f5c5110afd031e2d685e0806b00d441787eb1c06229c1968851106a00d441787eb1c06229c4b4883f018e02d402f805d00b623bc238895108a220a2421c36f02fd20d602e805911151fae01a87eb107e0cc419b861100ba0164701883510fe210c84388a111170ba413c48438186007c270888b1077066c91547eb905e050c02d8059003e00543f5482f9cbe00d2414c3ad1dfa0c447b94823897a40ba3f5c4c111211576396870a828700d441f8e030faa208c1978803028640bc270855d0fd5208e41f88a7028640bc270888b0abb239c26144a981b601a201ac4a9006a157419c883f00ba016c02c8823064620a4404836d02fd20a61a7883f0c52139c32487bd0eb2132402d8059126605fa411c33100b6016449e87d502fe075c27d87570f3222522aec4a9006a1574198883f00be017402d8059104622ac19488d10c0e419447a882f09b23ddc496818d1e4a35cc1e191de90470ce419883370c22139c41187d5106a05e441488a1210e21fa414c0c501860ba4732482389ce017402d8323069e19243d987b90f32208c4149081107520a602e87f71296210c17494349047153c41d44a9904612a40ac8ed0904712a40ac8ba88fb70cbc45344a9806a157441f805d00b61f6c254814312e6208c453832306520d3c303864911961edc83286eb09b24f8c414818d1249208e4b986170232016476688231222126c47789370fe20f0c1dd8db8904725cc49b8822895312a401a87db107e007c00a8ef1097a04f23edc4a9107e017402d805902fe075c48b89731de213ec3a990090c920d3c49b87da922f016c02c817f006a20fc0a184bd09ce3c0448b84e703ae017c02d8059105e04ac47c87350d3e06ac0d889431a8612b46a6494380be016c06980331286399c1d689569287017c02e84ad1d2e094418890da8953250c41f4035907e016c02c84a9030a00d4736894390063c640a1403580b601640c2805f00ba39b44048f191dd23f747c18f0b1d8a43ac01a46318b1a18c2254cf030952157402e805b1e3a3ba47c18f0b12860c4440488ab06524194417860728be2344795818d12593c764738f768953007c00a84a902793b9e069803321b512a64738f770286) (ReplayFast.packedGroup 6 0x31668098de28da71b4c1328c588da714b41e082b10b9a038c21486c90da61bfc39485a908b6139c6f94f719bca0ac42e6824101c60f0c6fa91531ec71c1c3389209000e01a27aec1d302aa3b7c6978f4982ea37c276fc3c51be93b5681682451bbd3a868bd80ce9d333a646db83c31f8d3a661dd83bf1b9530fe31b8c3e9d1f3a3c74c82951d4138067a4823c9af335e40b18ed49bfb37f414c82951c0137f66fe82971dbd3d262de827a9e874ab450a497b92f604840928a5e92f726d4095897a987f18e431d8c3e9e7748647584ebd9e763af42038dee9e7710242008dec9e1f0abc414492f81ba24bc492420f841e4ba2766c37524113a0601683b89cff013409e492588022492739c99d025625e271fc1d1022d386602180749c2f10e43d4493192623d0c1348d7e9263097412f8d968feb24c43fa4a9f9316049454f4e15a85235ee2d885e0985718d431d8c2a9ab735ec7668d5a9c1f0f0c1dd8dba9b9b0f1c7eb4da791521f026d0cdcd078a3f626cfc4b90c6536761b88e5c91770dc4282407b9176367403d8337108d367603d854b1176152441e48bb811e20c445d88eb23f9253e0fa837291d749ec06080bf0b8522ee45d88eb00f615244a748c78c7618dc4634d9b825639fa6c0c285011602140448087012e38dc70783dd031a231a33ace150ce9212693d884891c30e84a2748bb80f6153c2a188e08f8718e431d88ba8e1f0dc42f3407b80f603048b1407b80f61c3c3e18873119e0bcc03089551b020ba413d821524f647f44b085930b16142c14292510ada1dbc3ba90610d8a20b418281a7054936063e18d9c9ae3025c2094d5f8b82160269cc3c51f7d1c3e3e1870e9a6f49a4739496d9c2e3c3c0d38e808f871fe4047470f80f609a442940d788fa134a03dc0bf004a023c6c0807b04721fe44298d6f0e1d01ee04787f91b0221cc4aa927b12c21f0c04780c1017e022c042807b0112021c467828512da34e46b88d371b42367c6cd80d70a5a10bc6d385bf1abe17140df889892db3604439927b12c2023c467828512aa030405f8085011238641368f3b0b7e25b42ca8f8f1c7e0a747a44f3b912a147c29285e70c4a0d8c302901f06e605c41934e1990e649ec4b0808f119e0a1406080bf1c3247f441885c29c33255493d8961018202fc04485bf12da165470c8f9c9b03023c93d80c1017e02246c087f905d225844aa88cf0b7e25b443982850b2a369c7ce826f1c3314cc7ae4dc58a6637126cec95512da15144794d81811e1fe46c04d89834e38626c0d27b12c2009405f8239119e21cc142887310a6005c0448025044208641298f3a9adf005c01282209a73367c2998d88875735bc1d54d359b02367469a82951a71367614b82991b05357e0448d9d0636357c2568da2907336242b38d989067212441982851071360669b8d81053a366a7a7c02d00560bfa792c5890c6e11f41ee93af0ede15aa78ec3a11f4e47a278cc6370b121dda789c48509ad3b5e27b81bb03cd2ade1f4857c9043208455b4ec9a24a01aa75fcab50256331a75cc12515453ace0a78eab805208fa754c5b50bc13a0e171823504f139f60958a4c9cf74f649eb8a2882b7038c0ad4e7585e639c6142834a9cdf186431a8353249139a64a590a50bc1386e192832903a64fc40a84e11808a028a706c3a1093935a62a293bc85b7079412c82da8e03138c6a343998c221384829437786ee0f8c38083989acf013424e4d63a09e358623b90669ab30d4c17a83449aab11f49304d4f820e042c26c4d4d8352068c7064d498bfe4f6a6a2c5330019350e21b9278951b194c2dd47c5859a0a3a3a6c43d076d1c3e387826504be094c79e470f8e1e091412b8f628e1f3d3c1258f428d9f138c804906b275a1912352d4550ca51a8e28080f50a051a863508f7b1fa614dc7f646a18d423dc42968f7c8d4314cc2978fd48d0b1a140d381a31c351a1670881a91e250eae1d58dea86ab0d546f0468384de399233acdf11cf6069474544af9cee069474243ab9d0e069473c43559cea069474141e980824d0a0f2c0371e49078e133806c832b1a9c367419182c205ac6b3416580524172097c029026903f624d81868137042409a403b83ae3c7401d409984220a3201dc09902ce03543418e7d013200ec24584f501fa05940c881d71e0207a44c786a50d461a1433a812f01fe026c07d83ff066e25e42829029032a05440e991f91e31065606a81e90d421d343e2807d1ad235646b181bb086a1d6c0cf84cd09e625fc0cd835503a235820c8c1d70321059627a80d5013200ec0eb86831e0239f40b281e90d4a19b40328337131e064625c850282073b0c1e18eba81333b5c3418e7d03ae3c0404c810302d62602081c1d70a06355424a90291a9a12b46a18a371a8a48ac9108ec9151902660eb86831e0239f427a8099146e140c25c81031f22040c1e28a372052422c7384103946e40a422383911a9a399c75c8033036e057c0f1898f0aaa12bc3874099a052075c3418f011cfa3aa404c8d4d24563ae480e8eab1d65026606a8e7d09ea1a0c75481b503ca1a8c33a87110d220eac1a781912456355480e84351a9e0de426783e503260654001810322b602620c8c3ab01aa39f427a868303ae3c0475481b503ca1a8c33a86910066026c04c8503245612e480e81911a92074c75f815101f6)))) (q (q (q (ReplayFast.packedGroup 6 0x7249058ddb218634640fd82030416377c6f18341148606c434f863f05360a1c7ab86b8a06340c46fb85cf103140c6697815f01b206cc33b9031228a00040018037113a377c15882b71bca48746f1514582be430c81880d9036645140328009246145163478051218606cc06c903121b6425c6ed82bd03a2379a6fdc0b7019237ea861d0c32065439e1328de4a187090405b80c9240940ce6fa82691a5d206606482388d1f05ac6ee81cb0d1b058c6ec4677886e10cc8a240a5848202940e681d11bba376c6f9867700fe057c46a8d2e814b09040d98de7057a0294071826f1bba37d46f285cb01be0c3416f86c90dea0d6e1ad81018c8637ca052cde7048234bc080807f000200240528ddb039237740af80650cd61a1c8c441019a5e058c6978de7057a1a3c6ee81c91bb637cc21c868d006e377c135810101b63792346cdf30c8610e40e4920b1bb60af412080530366425c06d8de5061a462434686fb06ba378c10594268d1f3acc6fa467783a2376c6f9807f11aa34bc38186770d1e206246ac43904de37d46f282b10b96037c8a988d48cef37cc21c81d11bb6482c0d980cb019234bc06c8703095a19dc6f547038e0637d2818c307019208f2759ceb31bee37cc2568f8fa43e37aa7bbd0411bb53ace697870304d2379c1868de71be6190c06c81b32186385e37d835a9033080c6ef47678b960b7a080c10100fe06cc186889c8e07032c05b80c9018634bc05482b7057a0ac46f18de71bca082c40c81d303a237746ec8ddb02be48746ef803704c2436c183823e8cef01fc33b86b3807247fa275c5671f1e37b222dc2bb04aa109421e84410b5237cc6f78ded079a03747bb84eb08b51a3e0e68ddd1c2e37ca339c0751a5d173e01691770ab34c6c6f5400f8556003c6f2453183a6055a294c07b0a52379c2988de3015e02a415480f7223619ec21f843b1bd637dc6f6852d06f2156469785cf14fe1e1412090e71bbd173e18d8dd902c644922acc20b08b114a615782bd0a5114c615582b70a5337946fb80f7087e446a22cc26f2325100e6f7901b1bd50cfe01b83cd209219c43b3833f1bee17242968558867f032c2148037079a412433987290cd61a3c38180dd0586110c6f68df3222e12b425385310a5237c46ec85cf08b21acc2018ddd02e60cfa2e7c0cb006e0f34824866f0d4e19ac34782c30b9e0cfc0b98ed71bb90cfe68c81511d6628dc07d831b1bb623ec6f3833f202d3b5e06e816b1dad40866f48375206525a6137837281c7038c930826d24f21492392c30d1bb1156e912902081c725a46f880e3206237aa071cdf11be644ec6f4896924c209046f08df500f603b402c8533077a0dd421a83af0e0e1c1485187250d56378c166931b1bb2072c893945d088637bc6f6855b1bca038c2e8892492d325a493cd13b1be149a66f79099a05237aa812c0430d1125a66f88df7204a37a46fa8de10a5e4984120817d2132377c4b48965078e1ad46f7876909fe155c889c629099142660be9112a04b37a46fa8de10a5e498412080ed0b8a17242e58def1bca09c46ef89650d6a1c246f8817d09fe37cc81284391bd60ef41ba909892d325a46ef526181da37c40be8078a35b46b4912c01d00e948861e591ff87720df46f451f9a2ee37da818d031003a45da8a4c07b0a6614bc6f591491bed17362e692aaa29f37643d4c31b1bcd003e07b8def229e03440778d2f01e637740078de1010202ec05c931b1bd6426c11c823f04821ea415a8de722630c5418e93a2801f06dc159800e829f05640af814f1bb142be25690ae9de307140e081bb1bb2376c6ee91311de234ba8dec55f051d46b690383b888af016407780ce80cf03dc6f780f31bba03446f4921900ce0f24339872908ae469e27b8df2a33b1d346f5517b83720abc3ad5125878a09a41d7912500d9458e0cd8ddaa2bb020415a90c8a1cb45743a690e4a2430ab41598de52242378a8aecdef229f10a421391459efa37aa872d08b1bd50a268728288a23b01740f280651bbe00c41018039005e43946f45099875e482429990991bed44560d981b7036a37646ed8175021a054287bc31b1bc143c61e08df49ee33d246ec4f0f8a6637d2778d06500ae37940718259006e01a433590b31e1e378415681fd1de2089c6fb8307088637cc6f69229038a07046ec89591bb53c3e8328de501c6096401b80690ce21b442128f711bee110c6f98ded010612b46ec8df102e63acc51b831b1bb6379c0df8f0e9ee3379412c80e305623dc42e6923305ba0a546f150e7806e4662857c1571bb141c6838909b81763a02845c4351be5412606e80688ab7422c6f8913b1bd20dd40be80ed20ca10a48248ddf0ab642666f0826f00e2006c9f0508b9be244ec6f4837502fa37dc36985c91bca41246ef825f206542266f99067895a3762832c3c3077634bc6f8913b1bd1414e16684430af20fdc016828e9bf737ec03a50338a5a37a41de9209263215627ecc26f21e201d27a8c0811ea13f5604080831bc637b421d920c9f7f093c6fa4fa78da637d2778c0e3057609341e18d428b4f1054778424381be06ec121429180f637d2121c5cb0a5e093c15682430102002c6f1822905961ad414886fd0abe169a121c2ad0f6a090c1008ddf1f2346f46f14f8f870a406a04ac001001602527bec3b11bd93dde04184272239) (ReplayFast.packedGroup 6 0x33c6f7843d087637ac6f98ded0a6e190c2678df101561de438a85ab0f46064e2af828f1bc502ae06e8def1be610ec6f684cf01561a543a7819309e613d40ef927f1bb908be6fb810d1bb601fc05681bf02ca378402a86770cfe1d44851802b1be608bc29b83b51bd508be32181651bc202b401485ab0abe0a3c6f1822f060e04346ed81651bc202b4014828f1bc60c2c15b42eb885a10dc20142b7837e015403f8341045e2f1c35890d90df243242d0835c82cb05946f58eab0636379c190810d1bb6044400f8023014a0adc06880dd019e37bc21d843f1bda137c6fb8df30cae133c3218ce8856f05946f58057021a376c755831b1bce06fc087811106421824183807f015a0adc6fb82eb1bde10a433f86fb005244f46f185770f890bae0868ddb1d560c1c18d8de702ca37ac15b8df7003e008c052945d087e033c07b8e64856f015c0df807f015a00a421b867f0df644f43924165821a376c755831b1bce06fc0888321060e01fc056802b22ee0ec41dc8df71bda109421e8def1be6137c32b80dd099e190c4958e170cfd04568de83e4815f1b443b340ad80520aa40b2823f060e02bc6fb84591bd60bac0b280ad01520aa407d80290472090408a8de5055e379c18d8dd9056e34bc13691ba856f058c0a2903b0cde3b7c0364115814a48bc1378ddf1a5e37d47ab85291bdd02be22c8deb02ca02bc05482a900520af41588de71bca04546f68379047e0c6c6ec823904de34bc6fa81630a5a449208ac165055200a411f82eb056e378c2bd82b11bca0af46f3816501520aa4014830705fa0c6c18e86091bb204546ed8239245e09041378ddf1a5e00dc0b190da88b3059405680a9055203ec0148f71060e40c46f3831b1bb2419c6fb82b70562378c6f2921d1bbe08e422c82411a5e058c01b910f0289419e0159176a06300ac15e91f89ee305941548eaa85d705941758df7056e416c6f142eb85d611146f58df320ce00a40b282a9047e0444190831b1bce42ec7b842eb82ca0aa400f802300520294067828f1bc60aac6f285bf05d608e20b2cde10572379c15981651bc540a615d8df7014a10fc89047298c9e17f42be445b8a5e0aec12a82290d6a1ca437e845a9eef014c02a90f71bb13d5e12080a51bea01ec7ab82e722353dc615a8de29eaf111419f8dea895309342544eb3888a0294163829108ad3a066f58df3095a3dc26fdc2c721bd001e35a90b30e1219ac1d7800700d5173e040829521a10a1e16783728493029415482b108ae37920d9c249049e377c8168de481bb037407085ce814b02946f580cb076d02960528de1263637640e98de705720a1c6f781cb1bba03840d98d2f078610a46fd82510cb137ee0528f0f1bc106ce0528de100aa0a1c6f7931b1bb2072c6ee80e10852073c6ed807f0366074c6f382b9219243646f881751bf60c1c4b94dfb814a378405b907700f2377c1209190850f02946f08df504a60a1a62cc01d00e50a1e06582871bb237cc2568818850f37c40528de103a6379c0e78ddb050e34bc05b80c902ea01cc886801b0e4b0a346f1468fa03e41dc292468b8d1637b2143c2871be91a2e1c29176850f02946f08255050e03646ee81cb039207346ec8ddb1bce0c4c3478dfb0d1640ec002866f1ead1c0e2ee8470850f43940528de104aa06cc1438deb0a660f1400682b92062379a143c68f076237b46f990e5050e42a4346d0291bd10a1e04180a51bc219ac3368687244e379c0e981d11bb245646ed40a5814a0a1c6ee80e303961a346974287814a0a1c0eb87031a5e09bc0b08dd903a60dca381c16b014b0a1c0d98f770d0e3a046f2826f1bea34bc052805118b2379c6f9866f0cda1a9c3928ddd01b2079c7598ed709ea37646f781cf1bb601fc84c85dd1bee1c0c21c90c8a133032c05b84708e4b072c3928dfa9d033a0435cc0df01b6173e6ee80e31a5d029635c828703a637640528df70b9e4502740d0990d9a19b462c8d2f21863a046f550c381c60b5c81883729d031ae406580c91d0208fa84cc6b9218642646ef90031bc60aac8885099840645046fa87671bed40c60e990889eef1ae414390c30cd61b2462c8d2f01c609bc1368ddd1bca377c8018de305560a54896476785621d9a62ccdf5050e430c62c8de504d6377c01b8f5698b3032c06d919503c637a41e28a43a04e37aa35cc287148634bc35c826b1bca37d406d8c590cd646540f18de9079a0f149344c59850e1ae413583070d0e37ec47346b9948634bc18390c31bbe00dc6fa8f570cd61a1c62c86b89eaf019403580dd07960f146f790991bd11ae65218ddf1bea34bc01b8307218606cc3438dfb1bba0364759919b1bb219bc0a586a70dc6079c19d84f50d7137ee0e581c91bb242d46ed4c59839a074c0e88ddd1eee376216dc0db055e0b6c14a8c5894870a1c071826f11cd20661db8dea8d7318a42648df0850f0a1c35c8d2f1bf6052c05b80788d730a1c0e58ddd02d61ae414381cb1bba03640288df303a6379c86181b3016e0324032866f0ce219b435386e30da2206411b8a7f0406378c6ef912f22ba379421c842b05de37dc2ee8dee90330a1c0e58ddd1be6430c0d9830702960cec0f384e71062504235cc0c9006e377c1018238850f0a1c40c429b82c634ba143c0b7003601d46ec8d2f050e40c46ec428782c620646ee81cd1bce)) (q (ReplayFast.packedGroup 6 0x1aa43688ab30f4a08bc6f141979e92065a1d9c15b1bed0d7605580a506ba37644be8df086eb1ae416f435d855a1ae41208df501c637740db835d1bd610a41e08d4486bb038c6ee81b7055a01546fa85d10d7209041ae90d5084e3df21aec0831ef90d66078855a86871ae40f3433d81c6377412dc1bb1be5088e22182c708ad082e07191a71bb907fe16b8df7088637b46f990f106f2020c0fd805701ba109405580a51a32088c101820b1bbe378c155829504b6173c33f90c92172174435d870503fe0ebc2b490af0956129c256919f1bb20cf43d4425b819a02941a08ef0806337942e886b9088a11046fb8ded0062080c1058ddf1bc6096c9084031888237b40418df3088a37dc35c80ab047e08e41208341006234bc0718ddd11aa1a0c6ec4031879a00c21a0c1c5038e453a018c05101060ac421285cd10524864018837d20710a469178ddf006e0a4422284411bee37b46fa83cd04c2172449793c51bd10a4614882eb814a0a2c88d42b7a45e377a14dc66b0d0e42d40c9428b81e637740b58df501ee37bc0798ddd245e377c0688261079a01b433786a71dae37ca117c20b20ba379a0edc5110a45070606c81c11bb906d60da815082cb01ec35c8de501ba37bc052806100d619ec8448dea80d734bc06c8ddd0d72379406e8def01a2033416382c3058237dc6f08de30a5e095435586b50e1201ac6f5816506f20dd46f68de9082a37c427f846c80d734bc06c8ddd00d607060cb81b582e637c20cbc0ab014a0542035cdd90d7237941618de104aa0b1c6fb852f0582378c35590b30cd61ac481d82c51bce03746f781632312000c03583cb0d19064e8e58dda82cb0f149044115814a017433886d100f6033c88d82d11bca37dc35c82670ecd02b607b8dfa815702ac6ec80ad0ab1040621e8dee815b00ac1dc80ad060e02ac6ec8029019a08fc1888de0815b0ecc6f980ab1bb210940e2843d1bde037407d80ad088237b4041889d02b202ec00c8073053502c612684a9000a089a04ac255012a1ec2055c02b016237dc15b80ab016237dc1638de505a2378412582d31bce0b346f1916d015602c46fb82d11bc201540868ddb05a6379c1668de3068208041638de50d720454066807f015a03ec01586ad21b242f434890c90516065c217855f020102c60b286ad015602c46f282c31bc20b146f382c11bc6064c6f5830b0f41064e05580cd076505960868ddb015602c46f282c51bce0b046f18341058637841008115019a02b407d802b217a1a4414581970abe159c080c4cd07fa37b2058c0ab019a00ac201810d1bb602ac0b28de1059e379c1648de30682045435c807f015a064c6978051086e02c437c810106b1064e05581651bc20b3c071936482cb02ac05c801902ca0904126867282cb00ac17580550d720454055810d1bb601fc056802b0cfe428c0b28de7022a04346ed807f0156033401583b91bd614dc8d94165819a0b2c6f18201128e100a08ac10d0326376a055c02b022a100c0e08df70686008c00f80a5022a033c06880ab1bce05946f0810d1bb602b429b843703b637740da822e83b70344071921320ca350c69741c18686008c00f80a5022a033c06880ab1bce05946f08055021a376c03f8111021e02b401581c1086a157c22c8ded03b60d74304857706d2378c183820122461ab486c90bd0e224324145818f09e5076e05280ab03b6379a22cc57503b6182221ac1c1022a02aca028de6845f01fc3d8800d060e3d720e0c3430046007c0528115019e03440558de702ca378402a810d1bb601fc088810f015a00ac32686091be607041178ded086248a426786810d921c5c27985bf0b8a417c16f8de488070ee46f54343804605946f081150a5237d2117c57508b1076e326831f06d104560b28de1037e05946f081db022a378c1008425021a376c03f80ad045e37ac2228df31bee07043da852f1be908be0b28de103b604546f18201084a01540868ddb00fe02b407d8d19045e37dc2218df31bda0704267837901621a043da86950e2e14d429c88fb07ca0d0c2538563202d08be212810d1bb602b46f9853703823d420edc0ab1bce0594086811101ba08bc6f7843b09be076c69780db01b237941b78ddc83b7376c06e8def087637b46f984cf1bee038c6ee8de101ba37bc21e8deb0a6e2aa40ed8e81143106fe7df8de504a23b546974115821a376c08a8193838237ca08ac42502ca378402a810d1bb601fc056867f0d021d4438b81151bee064c220843b1bd637bc0df855f231637d20dfc029051d064e0868ddb00fe02b421281651bc201543408717022a00a48f2828e822b10940148445088637ac6f98ded099e0de408a40ab82ca378402a810d1bb601fc05680fb005206fc055822f08061a5421a8425088a110c3408deb1be637b438b84cf11f60de41a0819307c914a6052824f04aa379422b8d2e886b02ac117810d1bb601fc05681bf02ca378402a802b02220d74340871708061a5407d80291be610d46f684cf11f60d046f1828f09e7157c1f28379056d10d66ed843508b313641fe443580aa157c2bc86b71bc5100e01580ab021a376c0df807f015a05946f08055045e02c41aecdf3086a0ade8bb8dea845f007c01180a501a20374067843f1bdd02ae0868ddb037e05946f080ad01f6007c0118029014a37dc11780d101ba) (ReplayFast.packedGroup 6 0x37b2057c0310592378c1688df700aa1ae40068d2f1bea099c2e580af1bbe1b2c06e855f0ace1b346f6866d0b4e46546f440af80aa00c46fa80af001a34bc13382d11bee1ae41d88deb0ece0f143688f62815f080c02a800d1a5e00c41648de305a237dc06680bf00ba02ac6f68567022a46546f4804f005e0df41c18deb0b0a0f142968c84806301540068d2f006237ac13180ae806300c46f7805d014a10f40678027203502be0068d2f1dbe00c46f7805d1bea015435c800d1a5e029403d80cf087e37dc0578f628063017402a86b905ae00346978051014a37d403d82670ba2033c21280311bd61b4c6fb81ff088608fc6f98ded0682020c2568dd9063622646f340dd8556056a02ac0551bc9029e1e1904880d7053c6ee40698ace111c219803907923af41bb40559bea003469780a500f601a402a80a71bc20174175922f1bbe03746f5852d1bee02b403540dd801a34bc1488100814f01a403d80a50a5e14cc6fb8deb058e451a034c069001a34bc02f8deb078a2372034c00d1a5e09a403d800d1a5e02940348de105d60b0c9178ddf01ba029c6f5867b052237ba0b2c20d0471029e0068d2f006e46646f6843b00d70cfc6f74069814e37dc03d800d1a5e029415d8165223e033c6f1806b0d5642cc33580691bd610dc0714069801a34bc910800d1a5e1acc0344165857601ec0068d2f014a033421280dd01c637ac33d8def0b92116c1008de3243a07f46ef40e3878a196206ec00d1a5e07040b240a780f6003469780a5015a0b1c6f780cf01ba109422284431bd637b46f9911701061c1c38290a300aa466401b8ddf245e378491386ab1f22379a02ac00d1a5e095413082b71bc100360cb80a71bee003402a80e31bc2426c9f040e39bea029c6fb8eb31bca01540788def0ba20ab412780e30e4e1b441ba40e39bea029c6fb8eb31bca01540788def0ba21ae422283b906fa0e146f48ded078e249202ac0a71bee11146fa807b00b2029406780e31bba029c6fb82d31bce06e41668de301023acc6f28df505a23784127805505521ae400683591bde17443d286c90eb6109c34540a79bea029c2968deb0a5e378400681950172426c11c41959bea0034053852d1bd614bc8d68de082b70a5416e40a985624322053c0a91bde37d40538deb001a42346f483bd001a03c46fa91611bbe097c58640a9814e37ac6fa86d31bca03bc2e4800d205a38646ef825f2041029e0538df5015200340d992071bc102a60718ddd1be610f46f784f7001a141459e40a79bea029c87380a71bea01ec05280ef223606cc6f040a79bea01ec05280a71bc202a46f280ef223502a600680a71bc241c46f98df50b960b5c03d82490b2600340718ddd00b2029421c81bb0152379c16780cf046e03c47bb8def0bc6212c0ad40a98872190c3d285a90dfe1b22053cdf500f609240718ddd1be606ec0548de7032a379435c85cb014e1e920cacdf30152379c32180e31bba06ec21c8df500f6092402c80a501de447c6f186ab1ea21ad406e86fd1bde13ac2d540a9887237d403d80e31bba02941218de5058a115a053c0551bea01ec02c80ab0d9a1b2486c91a3045225946f681fb1bbe0e14020802e801b37d403d8059014a09040ca8de504e209bc6ef8de1001a02a405380dd1bde02b46fb852f12ca1ac437c81970cf60b146f3830b06b5065e6f580a5015637cc2568dd91d020542006c1951bca09c46ef826f1bc207f407782411bea01ec02c80ab014a065c22b8425001a40a415d82b91bde37dc6f38eb3044645246f58ded1be60f041bc83af0e0e428c1158307215d00366fa807b014a06546f2819708ae10941378de10482038c6ee8059036e37dc0568eb31bde37ac6f983c10a6606ec00641b79bea01ec05281951bca065c22b842504de378402a82711bbe09040718ddd0a5e259486c81b7219244546f841b79bea3784297840c832f06546f2826f1bc209046fa80e31bba0aa416382c5058237dc6f38de30a5e06e433b8f50832b09046fa807b00b2029435c81971bde03c40ca843d019e0aa40db8df703ce09b46f080550a5e0cf43b38df30d9a1b4421c90d9234a19fa0f3cdf5036e37dc03d8059032e37bc07880a5032a10f406782d70482038c6ef81e7050e37820f3cdf50b960aa435c80e31bba14bc0fe82292086436414a86cd1bc61e941658de6836f37d403d8059032e37bc07880a5032a10f406782d31bce0b446f082cd1bc60904055910d22c506560cb8def01e21ae41208df500f6038c6ee8059014a37ac0f381951bee10fc06782d1059a0b4c6f08de31bce020410081b9211637e20cac1b71bd6065c6f782411bea038c6ee85cb0562408480f81591be606ec1ba8195068506de0cb8def1bd6079c27a81b683cf03c46fa807b00b20294299852d1bc237dc16890de836f37ac0db8dd9032e37bc120908b081a038c6ee81e71bce0abc02b80f10d7237d48bd86c906ea1d9c2e2934d1bed079e02b80f10d7237d403d80e31bba01640528fd5226e37dc2e582b1086e0dd4364825b0eb506de16b80e306e6038c6ee81b7032e37bc07886b9048237d402c80a51faa079c6f090290a660c4484587b083cf029402c80f11faa09046fa807b01c6377416780cf1be610fc46a8df6832f09040718ddd06ba37840cb8dd9036e05846fa85d10d72038c6ee820b03ce))) (q (q (ReplayFast.packedGroup 6 0xaae1798304855318d4094429b864e0ca4167816485230f743a3856a85170d4c5b94287806e180c8f5426f8b3e4ee20e1d1350b0507060e181c084db1384866426188fe478a018c511006e076c3e98205008e00c212dd07d04b31edc3758743276a0d1a124c4d7033d090e6da84051b6508de40a8ef6845f02346fe8edd053a3baa116c029005a476c9c2422b953e04ac0908a0e81cf039c05042298c761dda0b8c1710645089e1428068841b25a4191420b83e24212100c3ad262a42020ffc56d249e0d120fec51d22de144c96541fb9c42101c79641e787120ed20f2cca10b222e720f1c4e30d9e1d4c27d41c5a866340a0e1c253126107064988251048a361a0dfc02d051a0a4c1669196837b146401b41b782f641a203bc04100ed06d622785d283670e341fd419785c63aa20cac5b122d1064e1d184a282bf17b42f491e682b7012c0208184829f163417c4145889a4952091c12323cd0456015801d026904060928121154103e60928121153503ce5db8ba7089e2e2a071c08b00ba0b4497640df82422b12029c05300ae399a06ec0dd1cd605a46b240dd82ba058c6a840d199be139c67740b1a03a1402057c5ff0c0e0c9a055c339147502a61d68540814f3a641e48dbe814b16241ee91b11aa9025602e809480db06446bc406b8b22025c8fd40698b0e4d9a033c5f70a120e848f484a3042a4c8a031c5930fd501562c7863e80730a146ac403787de160a018c09d017203ac82b828e801f10747ff8420801b18142fe832480170b4c911400981be02a2001c5bb0b82110c2c1400180060c1c01c8de100623764000800b00121e146ef800f1bc60b9c53f4003806237640068d2f006e37740af80010016034405580551bca0abc0018de71bd637d41e2829b03c5015601c80551bc100e600080ab0572379c0c980311bb2000400580b5205237bc01c800d1a5e00dc6ee815f01a2456481d866f00da0f346fa4039801a40ca01bc00b01e600266f280311bb21564001c001055e379c1558de3055a378400580bb2262400a000d0e5001a34bc0008de100060904131825d1bca377c1019192800700c46ec800d1a5e058c00180311bb206f46ed80090156472a001c0090002378401c80311bb2002c068800d1a5e014484b8003006e22746ef8307015d00e6055807f032500060068d2f006237640b180090002019c3354001837e002c068800d1a5e019403180010071019e34380311bb202ac8ac819280c700c46ec81c51be500e60df800b01a202ec0068d2f00a21d6c86490970cd64364002806d04520eb440c40098062376400580d1001a34bc6f381c3001237940798ddd02be00e46f08f0d04aa37d201cc00900aa3792004c069001a34bc0048259049a02946ef82031bc1002600580d1001a34bc02880311bb2379c0e180092192436485f875b0cd601a405d80391bd201ac6f083131e1a02c40338063014e290a035c069001a34bc03580371bbe02be101800b017208fa035c0311bb2379c0e1800d1a5e014400580d10012431201cc00d1a5e00e4035400980d2379c0188dd9001602d40068d2f0156020404180010012378c6f680af1bbe08144178de9014a01ac335868702c64622052c00b017200346978241049a08dc6f0406b801603440068d2f0156029408a8065242601aa057cde7001a34bc0188dd902c600346978009006237640e1800b01a20c34057406980d2379a057c145214e0792034c06900fe376c05580a50335019e0188dd90016003469780ab014a484c0334069806237640e1800d1a5e0c1c034865d1bc90256101828880d3002c068800d1a5e01440188dd90386432485f83070156029407980679bba41048b140318016034405a80b3001a34bc05580a502ae0544183815921ca00c46f580671bca01a46f0831b06420c646f382af04c6447433786710dc61b4419d82df012a377c10182891bd23bb42a18df4812b056400682db1a5d01a60188deb1e1e019c6f282ad001a34bc12680311bd6439400580d1015d019e0188deb015602940ab815121ca0564183800b01a2003469780f71bde0f0c0338de706363784128806d0cd642cc787822c80cf00c46f580ab014a055c872830700aa3784787800b01a2003469782b901e637740dc80f71bde0f0c04a8df480ab002c006828b1a5d00c605580a502a243940ac800b01760034697803100d2409c3a680f900ce3df2018c0ab014a0544005800d0062484c0c44031815602940a8800b001a01540188de480ab003422380ab014a054400582d703e203e2018c0f30311002e05580a5001637cc0dd81c51bba06d46ec400b820237bc07180dd1bd6017c02a80311bc20ab40068d2f049a1ae4052814f1bc6056c6f4803907920454414866b0106002c8598ded044e1104906830b1bcd056e06e8deb06fa03746f583b9001a34bc02880550d7200c46f082ad01ba37ac2208ded049a37cc91486c9020237bc2228ee51bed053e0808def01c603746f5805500623784156800d1a5e093435c80510102432433681151bd20df48bb83b2822b00e41e49048820303748ce40e38cee37dc7c780dda1ca00c46f08f0f001a34bc02a824d055a1ae4057c0e31be901a60b981508063015401882d11bee02bc6f780691f4e37aa034c0af1bde00c41648de305a237dc066800d1a5e409c6f483b100d2) (ReplayFast.packedGroup 6 0x5401747d3802a40123e8c76d0ec11f365ea832f13e5121624292e48f8f0e4482747c580ba4f023d8c7b1065a0cbc4cc47b195ca0cd44e34507898e141a3d4c34f27c51e8e19c8331138d19ce095867305551de601493a68ecf063404b81ae871717fc8b8838a8aeb0e9c45b84a288eb028c1ef804509450d1e05183df008e076a121c3ef2382136a0a1c0150d762284017413b8c4211fc97e88ad245647442ba855b0c11031631084b9002a498c1a3864e80bf09f4031405d8c7630ac02e8e5f1851017631d8c2b10620cc45de40598c724062010c39b0939007e1218d3a802b00543e980210ef2031200ac7d30042007c00a8143027611d43e387670c4639843d4805f00ba01641b8827880bf1f4c02f8e5d0fee398c3fe85451d751d9e317802088eb00843f0832f0ff221fa217c50b1ad10316319802080b735ac0b58ed8806b11d45588ee0804300d400a801f0fa604d46ce80c50fa61f54701805d00b60084191834f006a0ba43e987c4818b005400f87d3026a1f4c401803500ba016c72e836f06461f6a061c16302c235f2010c7d3004102d62f485f124790086010842e806b1d9c0628035016a005400f8135004239741b988030f9a0d3c3ea88351c061f1205ac0c3016a13fc0fc4035818a1e8c0fa80348f47016c02c817f1f2a00d2217c7b110a1031602d8059003e0054062842f026a39b440140c5818a10be3d18034818b008406280b500ba016c02c801f002a04d421787b10f8e39b4139809d0fa2412c353442f803e005409a842f02851e9632683728ecf008402e80590ece00d43d2842f04f22142217c059085e017413c87b08f4b1d9c01a801f002a1e9409a47b186721f323b3cf0300b601643b387b1098206123d8c7670042017402d8059099639b413c87cc8ecf016c02c87670f621f842638e6c8f63017c02c8f3f098e1d9e02d805903ea05fa010c3370482008419687670f62229a3e9c03503ea016c02c87a31f2a05fa0dad38703691f1640187fd10124aec3fb47b584ba09447a047b186d621e2010c015004208823b3c76704a2396a3d4c0b500ba18cc17484bf27851e9625d87a380b601640fa81868f4313341fa47859f7a3db42998fb68f03162c44447798972050a3b3c0591cb609143a8c24b1b051aa63548f6a8e9f11dc93547478b0e16542e947279a66180c8f14725831a477a255c4ab1b9e3f247ed47178c1e184c57747159eb609446d240998afa160c166809886670ccc53544ab9ede12ac6e1470987423f92383c3d721411c0e2c688588dff1454101851e8dc71b8c69b46fd831a46da37dc33117b11be604392948dc725b40d481a31c151b4e04b80008da3193c1b443bd877a3732366cfcb1fbe0eec7f846cb91b604ac2b141fb83f63cd2364d0050945128627584a08d77121c242802e846f205411b8e0708123c1235cc51105811ade24c9034868f194c28183470a011ad678b8e7f0a451ace1558c4c8bcb11a42f246b18c6a18ec62f46ad97a60eb46034475862211d2355cfcf1f2e159c7e246a986223bca353c0011d3e0a5c75346a3910a3e1a34ac10102562632349c0f708e10b8e17582e28d23020403e8e348d1b118c2f3841f01d21a2e20f917508391a1e827855d079d1a0e285926a8d03383430191e88cff11f42708e428cf70bf482a46778c2a138c8394673a4b6497a338c4f90d9e1d4a337c6ed0cdb1cbc92f45cd8b9a1e5a335c44f0bb51976076916084b7138c12d465988860fd21edd2ad1e86048455242cf8056007409e425b831a096a057c0af059e0f6a2fbca6902562efa2f1ca87025630ea2e7d04d1cfd03e607c812b14191736396925e8b97172c0908eb88b97284c095898e81bf037c51c45c9a2ae1e322d5c7770eaa0e5422592e309fa06a433c45a9a2721c4c55784228b43118c2f345858b0a29ec092897e8b0b04ac09089dc8af730dc0958a828aef2a040958c348ad7400c11f82d10fd515a645484d68ac7496c182455b83a246e22acc5110a3e1f043f2453d89fa41d446d4539821e14c2294c47d09da12c228cc3530c910296270844b014913cea198cf089d704c4099802e868f03d41a342db8c2a0b6a256c617240112ae1e08e0e89530fac78944a78b163e32217c1f51e010f8621783e085bb03dc16e446581de3f6222dc17b0f59088e045822288b3190492144418c52490a21cc05908c910d61b2939688670cc49e5437d86fa0e1c251442998f6139c63940ff92421a4c07f4427809641e2210c135027201348e7440583d60dca201c3bd1d990f6e2ff925c814f3a640538fc083cf17f430281e6847b0b3c11e43b389ce1fc21d1c451270e49521c6c7910dd23b421c4c4e720a10e1611c922f0a2a147a1bbc4e706ed0ade2cd82b6870716341ed41b58b1a06d21bbc3530f5d0dd60c6939086bb473c2d391d086b7163c3c4435983a206721a3c43f00150d0e1b885e48683120408a93b6814f029c7eb433f8b1e4dd219ec6a308de1402190c12b03550c661988c1285d70bac684859f1a1d0bae2cb859b1a0d0b8e6868d150b2a344a069c07d00a2034c76742dd887e1c0a16dc50b0b3e14f20ddc1bb03721eca165d18109b50a9e04b900f054d0b2608782fe858b16443bb42c18b0615f416685c0856f1e042e942b189fe42da117c22f1bfa37fa157d1a11e2d04de026849b026d)) (q (ReplayFast.packedGroup 6 0x145411c800c84b718ec61d404186c225b201fc041007e0ba48fe88950bce4fa421f90b701e224bc93e82790a2245bc3f28e41062a0c7453f892882e7296c2c88a88829b14748b2851e814b1254304403f808200fc18f814d02e60c6c12d8603014a041424f40a58a2a17f4302860300f60bf414480a484b7147428f83a7234204d443281510196096c49493e6863701dc036903f216e1c3a12dc0cb27363d620b9c04108524e149cf804108524e1401f831f029a05cc03b8d2f0a3e46ec30285fd1b660d3c18d81c1231a22ac12d87aa8853010401f831f029a05cc03b851d22de149430285fd0a2a36cc6a2918d069e34bc455825b06d636ac3d5417380ee04e4736414d807e444a052d43f00f6109c17e403f814a0534020803f029205cc17e84390cba06240f893e906de0b94432804f220e46348808391287e0ed40a58d2f060e1bdc21487e11e7d0296020814d007e05240b982fd0872013c8c6851b0722052c24c9047014910e6a1f807b0a3a180c28a84a082e705248fa8ab1211e0abc9d0817322ca14720b9c07b0bfa145421c81729563149428f943d2862173c30285fd008605ce6d9818903e20dbc9f4403f82de147428f804f22020c8c1b6836b007e179a0b7c6051ad105360208629098205340a4814b02e6463417e816f0722125428d80a5a1ae34bc03d837305ca0bb43f085df032a48ac05283370f551f8631a884b24564f9c05287ab0a9631f45bc8c61058a4bea3d5c635160a2c345878c85161102962aa85491a6e2d1c59a80a5163505be31484c1029a05bc7f2425b8aaa152469b8afd149e096c59a42fd80f6149428f83a7105105360a693a105fa17f428e849b009e4404191836d06d605fc84685e6829b149428f84950c0a17f414d4041829a01043d58d8328824cb417491fd0bce10fc23380731d06170c389c511112101de03b87130a490c7e18f854b0aaa27ca18fc9990a92268a0a6c0410f56360c6bc8d871a5e053428d871300f60e741d282fb146e0c1c09c9101220e386c2ff831f0dee13645588d190a9208aa0a6c07b1b0e0e741d282fb0e264f141c88d830a3e1f8411685fd029a36cc1a7835f063634ec0e092711e7e43fc5834db3864a367611c93e105ca17826c3c5250a3a14546a2800d06c246840a84d83874247cc7064d7980821eac03d81391af20e741d293c50e260bec73682fd0bfa147c8d082210dfe0c8c1af83611a76066c2f38f3f218e0dbc33a89809af3149428e93a11ad317f417e4d67805e20a46b2c39d0a3932de03d8aa98a4a0e743f047aba22601063148d43098201041748aa923f9056e2708cf6808301ec020839d074a0bec0ad807b0a3e1f8430185fd1ac9056e020815b0cbb423481685e682b718a402083a500f60e748838d4309820abc194918d0296088437f8d2f05f64f1418381890cba17fc18f87ab1e7e1bdc0ad84288def3cac6e88fbb1f063e8c13486f68f5734bc1c886290982171403d8447082a117c26e87d50f5610a465b91e11a6d19761b683248653061432e818285fb0ca419381cd8dfe501a020c6291a86130403d85250a3a18142fe8041270220a417e8149046a495c0c38327030a438c0e68d3b0845010628e85fd0c0a180c03d8041105235960a4829a808318a46a184c10081056e8c684d880831494020804b0a3a145403d815b0312052c6a2800d06be0dbc6aacd3b0bcd35169f0922f0bc1350e03d8d3fa87e0e84384851d0a2a13aa69dc46708be033a69bc5550a922cf2697d42f27e934662148cef866e2c52674c4690bcd32162c483dd25e531ee9808463220a1a32639c851019e119c2f34c2b84fa01aa5dfc3391461290e174807b0bce47f421f8a42956701ec17485e10bce0dcc4a7843f01ea07bc06782d127852ac65418ec4955f0ce44d14aa99552179c1af88ef00f610fc067820b01e20c6c13c4aa985d223bc1b98aa91d060b440b84aa980f6179c40483728b03084c2c0403f8306061c01f9022954b11b485b80f706e52a7e25d90f2951b39f45934a8782fe38642514a83867239ea53fc47f0c1129ee87f87b692db052c19147db92da1f6a534c14b02e647240674a4388d2033a4bec1ed030d25b66b3849e884f109c251496987ae4742005c1f3001525962c882a6824711dc091493186be0b844a7492f85ce0dca17ec2fd28911dfe2c693aa8ac711dc0958563091d096617d860883570d4c3bf84e3031a096201dc1ab007606ba214c4ed085117260c685c891bb0a1446e421184220a4a495c1d12455249619789f892430a1495148fb913a0dca46ec3dd08fa063483784d486930d3c1a448d585ce0b840674651951a1942210cd4f084122de0b1815d1aad229e0e5815488130dbc329401f846e058c00f8dc70802102469f489d86c6023c40c48998b7e1952442c4b9205d21fe7a793a290f304ac98548598bba1952364c0e90141005600a86c88df3005437c46bb802a1aea250c0150941109e00a842689d700542754851802a4bfa0e1c015038508b600a822c832b00540ca484b802a4302144c015051120be00a882e815b0054056400b802a002a41ac0151d4120a600a91868d4b00543524819802a515240ac01528b5202600a945c900700548e347fd802a457a3fbc01520190bee00a82fa8fc300548ed47db802a44a23eac01520bd033e00a80ce805f) (q (ReplayFast.packedGroup 6 0x3e2a567c26304ba094479e483990723642255cacf095536966e48da50ace375a6d9c0f722fd36267fd8fa50ace3faa6c3c3c31fe935e67f38fd30ace3e6a6b4cced09da345269bc3a108d5034669b80d09acb487c97e49439286194a6a6cb2107ba2ce26a2c285172d34e62258cb081a3340427680d09a6f13840684d2f889a0e546b84d19a07e4aca682c545089a329e1ca868681d73c741d08f472596011c04e80bb01d60ff482c4c8d8056066a0afc15f21dd322e28492b8990f08541524c8591c23c748f48131026620a263ec353252d31de23e931298eb156c30448518d1a4c042d0844310a207b44a446958b122b42080c69502022842631c4510e8d0b0e161823e8d6f18dc2c587768a53185c294422d804a08b2107c203041d156e300855a87030e0435b45398a26359218bc3170a710dd631d837498c318dc8df426d8c7209b2028c051212d08062a4820085231624148438585860e1261dc591267d10be30d842e978b1cb43e34bbd9f9a3f8c1df8dd4975b47441fb80cb175704fc915455b8c0e156c26c4b7b887e11ba5b8d42d04e92a063fb85048aa318ec31b85511a3a2a0404b8c2c96a70d3c9b24b4f88fa13b41ba41d3a4a6074c0c34b478232247a368c43f0da12cfe1988a74966f06240828186966b0bc45e44b1d9c0209e21aac3551a9a36247884b1b8c7618dc57f4b11866200fc19b8aee961b291c2c48a5095fb0ba413d8279288e16f2490c863139107ce0f980ce901318d431b8c1c8aab162c58e454b85ea2482213d39b1011053657e854b161a0cc4213943f0a92155401f807b15de4cb43e9814d06722742586c54b066250fc2a48555007e01ec5398c0715de30445b3943b265a18dc2c587a7067200bc39089d10262350c5f1844b012e1df4207839107ba247c5fe45f5903250121aec5fd06b9152e2fa854b066200fc5ea854317b1152e2fa854b066200fc02e8bd716ba2ef45ea850b0b160a1457091be95fb152c198803f00ba2f5c5ae8bbd17aa142c2c582850a8646fc5ec8ae18b2647f22fac5490a9e152c01f8331178a2fc46098a7318222d9c31d82850256162c93691e70ee217d49d891fc8a972b84198803f15ca152c5ea4ae1807e15542a4888a8ab7156c3294ad986620ce44ea4acf9a723c546d883c71b792ace14280971c6d2a2617485e727d24e6c8fe843f01720da45524a43a7360da24b6c33115c924c631d863718a91e6e09c80008b5f16bc5448c8c8b5f161c2c78b7a8ad317c424641ab96a62cfc57f8a5103562cda052c51b0149154631d863716e10d7630185690c9d0d668bb864e854f1fac8a885b707e900fe418803e841b290c2d7403f867200fc2a78543126208341c883a113e631842c6854f00ba150c548879120120d648dd821516f21df42e882a686b316342a1854f1916017464887ab269231f463a84bb06ba1402106c551126200fc2a1854f0c5208348b7805d00f6322c4f98c9112da1eac2928c7d043e087425d87d3093908366a19044807f0ce401f855106b201ec8b78931287e4cb48dd821f0fa6210c1d08ab30a9227dc64a8b7d00ba318c275814d0292164463f84e725be1e6c0eb834f041a05fa559c03f06b245bc49893c5145a342c31a8ab286b30ce41ac4a698906210a3d5d0cb09590d6601f8a69007e24bc4988acf0a9232341ac83a118c600fc2a48c95126216246428c7708fe1eaa567c03f125e24c41ac93c51567321c1d08ab919520e441ef8bad0efa025c1e0844b1c9212ec679435992621544292821d00f6087c3e9943f0a3a0bec42184eb0292247c08b8359287129a65348a2c91070a1473a88830add24c655989310a9e150c6344ab39262153c220805d0a9e150c5bc8ab18b1e24da498c339007e2ac45678ab315b215248dd8551007e24c44fb4ad9959e2acc8dd8551007e28b4498c5111262412c0014acf956645bc01f8acf0a923254559916f159e152401f83910c2231fc273904f1ac61cac296900909592b3e01f83910c22342c67984e7209e358c396875509f20f046434ab3807e2ac45598549007e24bc3088c8d007e2a2449b4ab38c2200fc49785af126d2ac6665854918d91eae3c8876b0f552a262c58b7c94d315244fb4a438b0e163c5d549bf9466162c4df496d8b0e1634653492f8c6a18dc6884843843e087401747e18fa60532001c0030fd51eae77492ee8e1f0d7c1914551807e154237bc51d05121c2214dc0c9016e0bba144c5fd0c0a180c14d810502a203240e982888cbb2b742c58b4e8b5f34142c58bac8aa316bc31485511622152c64345af8aaa153c2a48b4889434fec570414d89d6516201fc03f029a10e645d85e6885307bc282442780320e9c17ec42705f9053601f8429007e118c223814d1a5e18d421c83910a4a46842134439887212842d7877d27fa2b3a2d7cb050a963182250ca450a962a42213d43f00f6147430185fd084d053601f84290299126674180ce885347f455982d306c2290a18fc1ed02fd0536214831f029910e62aa854915b2293c3be8b1a829b00fc214807b029a18142fe85151b3a05bc21c85e70bc211a489b8324887310a40a685151b3a0dac0064429807e18a403d93012606168463d84c7058e46ec2d78385205a29a4157884306450c7e016801d044250f218dce551ba23c2c7738f2a862b48cc9f0857e8513) (ReplayFast.packedGroup 6 0x4e421bbc61706ed19fe31c867e9dc30d8c9624143a4c6050a35cc0cd0d710ece30b83b284031844100442188422192646cc8d25c93b7e975864e818f490406385ad05ca0bb42ef884b06ce4272571c2f105e62b8a468c8d116553b7692580e70a093b662cd87029daf03c49f448bd9e9e22f276ac6c92496179a5dcc3950ad12e365dc8b8c9da30fc48e845e9a39e247c27584c88ad315a43cb862b0bd24e0a2b4c72d0ad130d631d863718693b3e5c387769d9b0e7c24e4ebd83de239a75cc1e7278a148a759c1090d693abe28f83850019381e2c592a68d2b1a544188eaf23762e1c6d28e069d5f1a5441891bb1b4a22545f984410c561e5c3bb82c5866e0b12755d3c51e7d05be0b7851e8ca30d8c328417182e20dca250c33709412efe407885d177d39768098d4895a30cdc5684c51866e269a5dcc5910b1a2ee2625d4512822203c3cb872d2286124c0928e5c970b0dcc19181f503de054257fcb8515fd310631c863b17811c066288c41189631742cf8700949323e49e6872a948f291c522839514912e162c7858d16bd2bee19b936e926318ec57d46959262369419b833115ce2b2c2c88ae30c764f022aac58d0b1e2e12162c2c50d2a2b6a162c63d058a155264cc0ef00f2386403a84bb1931216642c8504993304cc2524c2d83ee0652581c63b16052f1e64c8410926324c444a82e9032e4cb413a4bad90ca473c1cf8bac90130cc44044931978e46ec5c38da512624f025e3cda5178e30b431592bf0c262f8a616c79723762e1c3bb82290c6e30b25e3cda50c2218ac8dd8b870f2e08a478c8331178d3aa64978ea1970e43ba74fc11517593a061b68654971318a45c44a7d94fa017268bc1eb03e23a0253ecd171a4a0f0c6944a4b8c7629f2524ca4b228629220e5c189030a072c0ab4d3387de34cc1608de71d3310fc3454c1999960eb463645698ad21dda5b4d35516d2163c60c4da5a376053212ac2551ebd26fe4df85871b493a16052891e8caf195c1494e81a4f639f26d7ca1d07ba282252ec43f0ca90c4e1898dae94b7269c227899a87c3297c52e938914b50de647c8ad280270de400983e09cfb16e42db80ce9ce30bd47384c9b850a456c9378c60836b1e0c0da409f808e027a5c1cb83193616445ca4b838b1e16345c14e7b848a3c7a73bc34b23522f9e13e8b6b87ae454257fcb6b0b222f9a54dc47708fa2a6a566cacd0d6e2bfa148c18d08fa0a42732c61f0c363052075d1ed01d52b465688add0b222c7a731c03d226606222a5c58b0a952b5656b8ad524ee2b32730c0cb033539768278a0c9cb745bc0a648998192032c1b388989cab22cc5c5858d176d2b462c7858d15a110d621a904a9c870eb464b4e3f83324f3a71ac477092138861d285229c3733341d68c6e91eb23d49f94dbd9bb203346de4233846608d46ec4e178b0615f42dc904a86ff0a9c1bf91508d0b2e5c64e8097154512be34284af000136066c084a49c1f18ec31b8c56898b054c2624657851a41742dc8656898b13149224e0b833a074432948b38b22163c65846e391661b8a022d2cb008a3ffc04e841d01764b1a703cbf31c0711048774dfd987e43ba6fdc1950afd09ae13585e08e8f182c87745998b321d1a6fcd1e304864c5a6fbc9b724be26d2143c27d03160a1a6fad27d0bc9040e0818d569be718d431c8cf09be3164c3934def876245342be4ded946a28e42cb8a3c9bd7487c3a685de9bd348ac4944de3a05a378a674d077205a33a213ac23f04e935166698d45187113ce297852d1ec906fe28b81bf09e5379e05c80bb0b81370631a90ce9b4336841e68ef51b812e6666c858f17311b3631a863918090ef636683bd1f8e0f047e042c39b5e3ee41e18fb484ef09ec16182769bcb160c1c7857c9b1f3ff46c74de380de4fa26f0c0b502bd377e68684e719e907ee11b816103f508be69a8163045d37761dc9177076203342c04ddb8c7218ec6214dd9851a000a15bc615056d13ce1f68582838b071427084f29bab11445f34dd1933616449484dcf850a2a126e6cdc70d25361e7f38d871bad0cce1998a9484a322fc12883549b93162c8774dc7819a02ec1774dc5812e4fda123c247117d35366a68b509ad73ce41e18f3288bf179c2f0846708be0b4c89b8e3f019d2bc65788d6a9b330eac45f83bf0d0a00046cc81a51ced36f649482c09b6f3af479d8eae9b333a141df8e8691c7238c58542ad855a36641e383c91ba536666e583cb1fe1363e6498c65089e3202371c9f713da113c4f842478dc6091c1aa4d8189fe12aa578cf0907923bea189cd6b0626365a459c8b3144a1134500490b8762487c8f248f591ea0fd2471c4e7162923668708bba91af28742768a3c9167112c2288a0685bf0b7c6c7852d1b31217e6ea82511f0d206e1228d94871f0b3414642ad9f963f1c1e68db680cb0ab403242df8a5e371215dcb3d165247845a642b991c6235c459885f1036360446c40d581aa42b20d5c1ab15e1036e06d831106163bba06dc90b1ecd019606d824d05be442c03242b385660aec15c8f928187487c1c7405b8186016a6d2ca330b1e26f20fcc0b903f135e68699099212611c20fcc0c903f11aae6d286ab077e35e221ec43d0d2520e62858595107d1c5638a8da504a620e26dac26904a23de41e18f808e2b09a412887151f16159c7bd4d9184a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x206e00487f90ca2206c22885530b8a155472a846b1a56154c9bc893197760adc5d7455584820e8464285550e11206e12085c508fe132443291cf1c1a43742358eaa8ca31fe44188df3038a1144328476d8b1e4de2328c4f9219a1d542c7874314ce2e7493b8b728aab45bc8818d9085ef203c3cb876d0dd60bda1c9c03f1e1e478c01b834f1cb90bde2cb8882801300243fc82f716862b5c2c7803f0c2224c487742f780120bdc2e286110ff20ce41c985552696163c5d189b9257a1e5c39680c3171e4a8453040c38a220e84642937d043e1f4c00a80c309d50e4e01f8393098220c4948844119ee43bc1d686371a4a242c67e43938b8a0e4c328803f0ebf3e4c7014393807e20c41c987770c6a18e467143938f2e110431542f780121fe45d3858f0ebe331c4188477127e24ec1838d030c6a185c67a9235260e04a47ae839707260cec08f850f05ed1d7e3af85c508fe206c328c62505f6194240dc5c51a0618d467a87770f1215147ad83ad0ec2418469c80671f111d7e4188d03038a185c7b58cf48dc34ca49a1400990621b8400485c50ebe163c96d84e71e291d7e00486e1007e2b3c9e04757a8222a0c82846e1801211443fc8adf0b1e318c4188b588be315143af45e987424df425485e8801320c400445db842a0aac62143e3901e1e7433383e325750ade228881a801311442e28009007e1104843862b0f2e1e743cf86670eb213f40eb82b70b1e139c5da8b8d173e17662888d3287c7166c1a793650bb10ade01f85d30bb6164c16b837306be1ddc5f98c450fd61c9c825869480130adc0ac84510ff20c1c19d86df0dc21c44004858f1e7500262288f790be2377c2a28f5b1c861d7c27484e51a26002466d8687121613041c9839507c632d41f78fd0801325c44ba8f790b8a11fc8e883b123c611ac65a8d230efe495400491b48be313e486687570c6a17c439d907b1a190ade22887f9056e163c79d844125124d6279dcbbb1a222eba15bc4511e7600fc19c8bbf0f2e1e743cf82290cce1d642ed84fd05ae075c1b9834f13c60adc4f54f3b8ff2132479d8fcb0c6a4e2c6868e43121634927e5c451219a377c2a28f5b147a4c1c66d4f79838a37cc8664f3b899211442e28f8b08d63de469491cf07224f147eb8f3b12d218c27c5c0210d0229a470644538b1e151c2cd8f8a83c3139c39f8d8f1c121ef439c873b08a6112425686490e5a1d5c2d288f909f604ac0f04f9d8b1e3e2e91b93929a23139c44b4a7f850a3e720a1d16f237629fc10f904d02852b6e0f393c50a3924be30d892f1a22142c7ae4a7f8a7246ec8f184871085225e27c8897256119f62cd867c92f7138c866431584060c5240dc5451eb50bee23f851114fe3b9c2ba82fa820325ec2c781008f6b05ac6a847518ea21ed440d465d8cba163c2c38ada84b3188c1d38495073e09626c8c5bb05c63e2c6c8824b1bae40b47d841c180ea07027e4c123165d3ebe1258fae9f6316ec1718fb09f8b0a6c4774fc198ae2b047748cd29f7f06542ef4fbd8f7e1922408c2f30c2e18d40c6847d21da49dc2c987450e961dec379850910213eee560812b19a53ee6666812b15753ede52a8f5f165d3ed631a85f319b6158c5644b0382562cba19fc78f0cce1b0c19f82d916053e9e5cb812b14cd3e6e62d8f97958a0dd46764f958d96263a6c5c3351471361619a89f89aff0cd45134b0384fa50242ea4acf8c6a2c0a3a8c7b51b09095e12b8acf0ea235fa12bc257048a09746c5437d822a0df26afc0c1017e022c0448d5e9d3306349f1458181760fa474c85809d8b20c40e28ec49f2718d431d8c4e9f230ba47c7d42123f93e3622c92489f032e9c4e081dd14cd170606580c90b8216041fa802d0a2e37627bec0cf032a4aa42c04f79838a11ac69c84c91fdd3dde0f793ba9ee30f9c1654f6f89921082796c0bb07d2117434548e786e6239c7964f6d838a3fda7b5c59b1b813d9e399904e9ecb07d446a8f2d129d3d8e97384da9ebf11dc9704a93992a48e4549425b8c6a096a631c635282d29ee53d84ac8ebf1d7c6314f5d88ee4c827adc6350b3649527abc12b256d3d4623b861b24d53d3e30a83ad09ce358a7a4c6350b361eaa3afc75f085d363e23b84e720f525f60a5897c9a73363c67f8d3919253d0e7218d0c9e7b32946178a9924ee328279dc3ad19551fbe6738cab089609b23efcd8f23691f2e05e808b05961f0e78983390f861fbc3ef8b4f0f953ce619b833913253c461308f109e6b07d44a788ef1e5b0d7c5404a3f91aa253a1bcc33706f22b4c0958a3e9e2b2b7478a8ad69e5703dc067846105dd3c661f485809e2b18448434aaf866e2aba01ec03d22c203c42114c5186723142789c33910150e6e5418fdd21d63e0a18fc14b063d030e1cd919707da030a55bce7d156d3c4625d8a9f25b24742787cdf10f0d38be71785371c993c367da85371ed53c2e17885629e131f9c3524a4b8c72292a782c3f9183930b60f78c2c966b0bcc59a45cd8b9a203a63ac47f06ba31d2781c6350f112b9e19b833115cd3c0619b93b29df70cdc59e4ef7818e053277ac331138937860958de09de70b3c1da4ef188fa0dd2100c59b040110a617382e1019e11bc2144eef81e211ba776c02905253bae19b88549dd30bcc2b14ee788fe2282010c48100411bde1d086f69107162c4414ee58c72) (ReplayFast.packedGroup 6 0x107e01f86110bd21a5410f821d1d520fce28891d107e600bc1198dd902921c3a0a1c6110c561e7c7b781428237002401e803f0c2218ac3cf87590f2a1cdc80487970e5a1b5c3fc80d1265e046c17d841f098213e422384491fba0ec420ed3c50839112660c83bb209d0bee17d8ca8883f0e8464280c326fa085410f801502320aac3808c5485f732cc9ee8c9e82371844315879f0eb2034499784c902363e2c0a1c33914761cfc508411b8672281a01ec831007a1fe40048cff156a2e9c08d8143168635fc10c82fb1036331a17dccf5168615341d68d030c2e2e9c62682fb19f6162c2cf82850a164c3c3e8856c85f711fc5d38b4304322ad448591e3068e32941b0809709b238940f1d1a10335050e3fc8143024f17a417d411b807a1fe4670847d038a002467f8d030c2e2ad431a8ba7127e24ec67a83ad03c62d0c10c8c4d05e6063426987450e96418439d877b0de61acc25b850d0a1e4f8c08d81270cbe230a0f1c7f9038a2e9c56d932d05d222548fe85e71f52087c2ab8fff1f320a5c72540598a16318201ec8310ff2016419a81e308921554260803d0482159410c8fb5083e0b347e0858b0bb62b2466d8ee918bd176e3bb87a70f6e139c39f931f1999107e19a841f196a343466d844b072a15347218686883f0c7447f88fd193a078465542cd8a22478c01880370e4e0fbc24383a51cfe48cc1668e63008234ec20f4565977621c44378b9703c22eba2aaca3d1002201450981e1145d138e0758361175511263fc8059066a00f423f844904820d84915819b231a46840b7436186c21014020922f1d5d11263288a3d0992383418e8a0883c700f402c80090ff2362c68a844903c6350c2aa403d9062138c02c803d060315943fc84c1173e09040e28677060219cc7a945658ff213045cf81c50cc20c0612084c1038a4ffc6f986770bb63d4c7e082af2836162c7628fa306020a142f184590f2237042b286648cef097c7b646618a2209048dd8315280601047c183e904961f547d5403d80b21fe40e28661007a37cc33b93570f224334835844b1e7919de02c84e30ff20714330803d048246ec339c511211e500c18a83f50082033405d8671a09637ea01ec241074232146a1803d211e0ed45de4661866a19442648a3d063a360c50444e38ff200246768d1509c611f45628c5b10224cec7cb405990620162325c46b1fad06167598eb680b301643fc818515be192c33046698b2216aa330cb2f16b218d47db831d0e7e162c59087bd16a237c4256464b8ff201645ac8adf09ce0c745908b4b08fe2d648f18b5109ae162c383431d8b22112c631418580b20c743fc80090892050e99684c105d222548fe85e7042a087c7ff843f0d76155c2ed864b11de13648c6813f0596050c1058185280a038c0b8464b8b9604e435345db972e299c7748b728aaf4fac80a44499a2a112466b86350e7e1ef43d384ad1be24cea18ec7f900b217a4004844905f70ba48fe8f910bce4fa421f82fb154a03c418e8278889334540f1cd391caa318a02cc8310ff2078c56f8a5516b22ce427183070892056419d86dd16b22ce46f9884f00b2162c5a888111601016623e861709c64b7c3d78dc100b206e40ef82bd234511264d4908303ba04843aa869920fe2c02108cda11fe5078e3fc800903c6084468a8cf115920ba444a88ef18be08540ce84490ce6336a224c21f043a50fc27587d30cf6210a108c7f90012078c18381590676176c37387690dba1bd4108858b171a138c22482e9112a47f42f38593088e13e43aa87530e86402436786450c9644f42f686150cc2155c1eb86691f4911260ac896712d622cc99d8d090186078466b42119be6112417481c5042111263bb87b70eaa259c4b58ced158a138c4608d09219a077c0ec86150cee11243ad82bd1b81176e5db8bbb173a0ba48fe84e314ce2dcc2f38593031a111c33842118eee06b486687b703ae111c10841e38ff200240f185db0b22162c5c6889109c625ec2658b9f8b9604e476248919a2a32d44488d12971b33b40f28ceb11230ba444a91fd0a22179c10e9443112125ee4bd82e923fa50ec2f38593087e3ffc22384f90ea64024325834f154a29861d081fc92f722cc4b8c4c91f15176e2ed8d1519e228f4564889503ba048462f821520fe418c15545db9be61e24830897119da287455588950242176a4b8c7770f6e1d5427188c1219a075c223821105d228e48418ac484230dcc1a787af0c9617b42c993051f35078e5db8bbb173a47f45338f8116e6164c0c681e28013002419b82108fbf321434a421180121fe410887df174e331c10c8ab510373ba462647df842200243fc881b0fbd24c61f793e6903720c422885c51036163c72a933b17762e5c1f791510d72412c292839123c1206e2a989310d624de23efc8310ff2002410884510fbe163c5dd8b97173a11e427184f90eaa1cb47d3848e8fbf37cc228855326f237cc5dd897b1739194619a89c0842300242a982410b8a1fe43288d7f174e086416c881b08fe1f7c31286e1189a0bec6428cfb042234e423582851e891f7e3fc8d7f174e0b642c78d030c6a1f7a40dcba70b1e171467086391062340c8da87912866111c69c906b20b20f5c26847df8b8a15543ef46e188fe1b82328c7f9001219442a984510b8a206c312891d0b260bec99d8e0f24a9)) (q (ReplayFast.packedGroup 6 0x1ac425343e5920e514c41886b109c6395422c8c93176e2b1468a8d091962335c62d8617075a0e549c482f31ac63d4439884ed09de142c286871f07ca104222cc459192e343466d8cb51e86341222cc4590f4e1ccc287859b0941143e6448ccd271232aa271c90710621ac419484a785c6134c99d84a689a70b8c3588d15192e343466d8c5f1a263d0c921854508ee0bcc25bc50b107d129e22c84a1176e34246878cd718b6142c142847705e6493436344a183ea1e3c9248667069e14144a7844724750ca641885111e5a08cc0208f6480d3002441887f900d2131c09c85cb0526157c288890b1d6e386c1948e551e5a34cc16093ff07ae123c395906b0942163c5c68d6909a1128646c84d117390ca609c84c70b960a4c4858eb71c36347c094429385c616ec7634069801201a43fc8e5501924cea034c00910620a4c76e87f900d2345464b8bbb147a34345648cb5075a04842268097000204541da8e491c8e13fc0db80df9c3a05ac69e406990620a4c76e87f900d2324c5db8ac501be342465883ad012e000408a83b51c9204dc19482e30b76393a194c51103b64df4421810502e101a63fc84590c6a0904183863f0f1e1bcc3b287710cce128419482e31b8249240e38069094e314c68384ed1106339a253c5451852089c647406980d232243818caa80d301a46478ed9195d0ca628891bb265a0ca46ec80b920ed12865bf8b8b175e11262a28ed885271fe441883a106824df435883b5019203ac17185bb05261124239cc93176e342462d8d0f075a29fa224c7e7212a108c96584471a9e49544218cb681930e849be88310a22076c6ec8171043e032484f87fc885b0cdc19c8dd0883f282409c85cb01421b4c4c743fd8c7e1b6c1f9c2ab13d10de63288ade869318e427083828603086477442c58502362c2c7865085032d542c78ade83772d6419a8a3c801320c40048281058a4ddc01f8cef2502164c27381bb20a2111c2ef41e383c61e5a166d21d0fd506ee41881bb058b002402e82810ff22c4c6408b7f11e223b46c28219058a17144188c892486325c54a84e70736323c1bc830109820b341a4859118c90e6e2cf858b1b810de66408c97152a2c4c10c805d06f231942c887ab00be01aa1bccc81192e2a541fe8c29102231e21a4c4e71b821ebc86692df0b26168c2d281b901c21fac6158722858b00243fc8b7f05022c4c10c805d19260b642c7877720221e3c3c1827d0d8630a42538c8f0fd6164c9e985d485030d24162406985b601a414086af22450b161bc82c5001231fc418839a82bf04ac0af439b99062ddc2c78393807e4a421bcc83106920b140ddc00903750af6315879d0cce16620ddc03f00ba11040dd8c9526fe2e020ddc441007e0de402e84e727821ecc805847320a2163c2c882bd0376038421688e511d21c8a1bccb7d25062de21abc9f7271a27ca162c0090ff20b146404281844e01a41408356858b0b141a4c7f902350b1641882c486533764119942904f10b163fc8009192e324c6448b7f0b1e3d220b8c2330e1e3762068d38b26761ddc3db82e3095a00f668993ef00b23432004c03d01a200243fc88311df6184401f862b02e21e5c3968337164e4a845264171866e184401f862b0f2a1cdc56b8b4527ba2ccc1fe8b190b221d7a004c7f90012046e418811a8013034401e8009067228944188d0119e6183c01f885d0f2e1e743ca86eb0e5a1d9439b930f27ba33e466f83490d2a328c10f821d27120fcc66240d1906203420a5c3370cb9050e99694411acd000e288800281a300f401f84410c561e7c3cb8143058a03440a584a10e5a0cdc1bc85910e7e2c5a0a5d0ef066e2b3a068c14b01a200f40a182c5007e1104315879702e22fcc3bb839b03c71cb419b8379083e162c0f141718ff2130401e851107260b34a08414b8ff20b1426080d1028600f401f8329029605c2194c4410c561e5c622877707360ca410a841f8e5a0cdc1bc8acd0b160bcc595856314a10e6e96d858b25810ca6220862b0f2e1cb419b837909ce162c7a981e3860623420a5c03d007e050c06887f9058a1304220862b0f2e31143bb839b0f2a40243a1833723760abc194940302960f5c1f481e28737312c541875707360eec1b0c90b1fb90b163fc8143007a0b141fe869523424ca420f83611075107e264813510c90ff623f8e0d23c6138c26442c5807a00fc06884410c561e5c0a18c4521de0ff41628171807a1a5484783b50ff21444339831502e10ff601e8143188a110401f90ef07420e24075839b190a04cc847800f25960ff405d90948737381c79c4389874245ba0f1c7d503c6400459d41e389ce0e2497c8d4682e35044264839b155d050e06887f90235049e69f897082374cb417491fd0bce10fc08d87130b8649f4a0282351d0605c49e1411b912a087c17485e71ffe049ca1f91fd265a155c5308f910a2223d2068c009007a046c01f8c510ff203440f18fc50285078e224851127ce0fbc3e041439a7e48ac0f1869481a31844315879f0eb21e5439b80d1265e3fdc17d8d3f0981046e004803d007e1844315879f0ff2046c0a1841f098212dc224890b27311126308862b0f3e112425bcccb0e7e342a224c44919b22ed449744498c2218ac3cf92910e7e387a1a4c511006e0fbc8f1827d09b617fc303818b04660e4c192834918b9) (ReplayFast.packedGroup 6 0x11bc15c85010a0a0dbc0b780a51b0105be04280890d2a201c117887282a3005c0598073017e030405e8869099239b4403880b0ffe4aec3fd414b808e4b2a054c59b08ee0eb430d904f1ac61a1c398872b09e21154386876520121cdc1e980a9252e4abc25a41498b3629ea080c4511c1103260b387b4815f18dc8eb40ab89c23822034c3ad1c99010669690ee807f12ec3f087d31d99003625d8f8a801302ac0648041015e003434a800900d2040415791a1042a07d401f880f25221e5c36b872d029240b418f87d503363d8c3398b93066e4adc0958a46829300fc4a781bb069e245c2f24041815e00340648695001202ac034883102020abc0fa92db19de4b2402083d72806040c172902d063e3cac2824103906237d40dd4041866e295c0208b2282032a7c23481bb05ca0732064c0090156040c03440ab9062002403480af001a00fca2980ab15a2110431580c90f2d02ae055800d015e00240348f351b8e40ac0a582cd237502ae0068441015e00fc0558931188a43ba057c00900d202bc17485e708d206ea057c00900d200340578695043a0854418844128a600fc31587970f2a1b5c396873701922e1c5c192b70a2204ac0b88dd904660f840b9814906be35242c8858f05f6228442140c9a5221ddc31d825b0bc602d2057c00900d20ca4418800d0882514c0fa803f0c561e5c39680ab176a387c10680af0192162c9508abe81934a8453240afa8260f8a055cbf3088202ba034c831001a01a40559411007e10b479c40ab801a02ac00486290192131c98140c9862a472414488e6815f00fc87740ab801a01a479c8c510b1e0e4ca0840698012003403482e91d7a02ac34a85e719d211a424c40ab801247c4034c009001a01a434a80c90156087c10e86bb007e18a42638387127a2efc3cb80af17e63b3a057c629098e1a5410e85111bb202e483b846f14fa02ba064c009001a01a40558695007e11040648bf31d41032610e85111da208cc6ec842901724f0a055c00d00d2311405580af8d2a085401f84410c5643bc3cb8b8302021b5c39692b6815700340348695188a087410f803f0fa6110475085110b8236f425384a280d30024006862900d202ac7bb8f7111aa17642dd80af06e60d7c3fb8506815f23540fb836d019e08d45c28eed05a902ae004800d00d200fc27a8f8b0742098448f8441177e12843ce8765015e02ac19c8a2d13ee4c3c51940af888202bc5df879d0eca122c064833913f6255c2178a3081932efc3ce86670eca1e5c36b80c9192217545a98786819311fc19c8067019208044f182f7145503264de930f137502be19c89be80d301a40068c45091600fc2208bbf21de1e5c080872d11f101a60068009015e01a419c8a10815f0024622800d007e1104034862b0f2e1cb43bb81010b1e0ce46fb4069874203241a092cb01d645cc87188e6808316449c48395178d003641880af001a01a4004815102de06ec17281cd041e0104795800903fa0032107c20f047107f60fa8504839b2a7c25d8c9912fa3caa0ddc1f51d7a253c1af825c82df02bc004800d03ea47220a8c0af00120034081c1f5129102be0048069001a514c3fc80af03ea39540818db30a09040e358894f0ab20d3c1718f8d09a502be0048069001a514c3f380df015e0abc554814902dd037e04e8019008e2aa2057c0090ff2003403487e71f8a02bc7b880cf06be253c757911b234235240cd84d8815f07d4a2987e715b614e435881fd074a38640bf814915521224414910700f20b5c6e3902b05de50a499d82e30a0a11cc223895c80f3435c4a7400d8ff2002400693bb00d21fe4004800d015e04e42e5837903de07dc06f833b01ce00041b884c700f239b47538151053a468474a40df8272172c231868b098e01e41d88ec11d6e354c1e18d85162502be2e581bb0c6a0de416280af135208641fe40af837618d419a8fc914a9003600480af039a098c17682891dba0dac3fc80690012040c006922b146e138a006c37919320bb414480cb076e037c28285dd287e0e1475783f5001a0c8c6a491a1243a479451b8575026a1c541288ac089c70e1419140df935229545a58b2116260eb404b80de820701a4081428988c60e8421190c7212a3c72131cebd06e60d7c8e4825d819e118428241cd815e01a43fc82c504ba1bdc1b581bb00ee098c0e68daa84c718d45a58b5516420514589425d86e60a6c081c3731d5e0e148d09368815f0dc41b680690ff200240f7810303ee01e418a8edd09c60de40578289213e0c8c91991031bf634d41178e9f04ba098c46b8f4c815f00240fb81ef0bce118427f80cf093e3b2c05744e386f226a452a81211642025c000836d06e2427c1919233220608ba18ac1f708c60e8421184e3212a03aa081c00903ee1fe403481bb058a040c0fb83791b160b6403c8d850aa60dc47d88dab0a220c548dd41038c6a26a45808a5502422d3c59c882516aa2d2c5898079070e151437b8103095604dc79f44e388c60d0e6168342870f0ec41da838709ad10761d8874d083912662308498828b15142cd814480d3002403482e91d7a20c48fe85e708c211a40ca80cf280a08d44a793c28527131c2e581390525129e09a909f005205c2250c8252655107e33186c907cb4bdc13d433b883e2702034c00904820c1c034815906761b7c38883e488b3))) (q (q (ReplayFast.packedGroup 6 0xd4c64b82b908de141215cca5d117506ee14982590292048c632858d00122f6c17888f304660a4402e8c29152a025c3c7879122b61c7c3748c8f1ca206ec13e83d70fd647542218c810852253a149c2590292048c632858d00122f6c178805d069e0a4c6408b7f152a491c3c880970e421ba48ea83d7185206ee8ad8e510376323a149c12305222dfc1a78259029231942c6800917b60bc402e8c2928a631bc23b87890f22456c9d786e9191e1424728827d0f8245420a4c29300120ae41988bcf14d601740a48f5e85871cbc950414980120ae4198814904b10ae6091829318de11dc54a812b04b20174247872f06b62dfa149c12304660a44004825900ba23846a1800d018617a42d787c517b639945bf8c8f18f23224178835b0a164ea2148c0090f4600244928bda851700243d8428980122f4c1968b0a84c7266425e8b068293163c5ae4123801209640a481230f6e1ef4396875904c60cbc1448d9f22562f3a144ce5f00120cbc5ee8bd3176229aa131c62f0c1617f472f89c713e627ec17882631b3e27c42739273288627b2131c72d00ba27bc23b878b0a1627d43e3916e8247052472f825900ba048c4fd835713e2367c4c089ef136211dc12ec58f25c1048e72f800900ba0cbc5ee8bd5271a2f4c6cf8b5d14d62f3c2c7812282931e4c4a9862f0c16397c12c814918e231a46338b750b36139c2c78dc08293254c317860b0bfa397c12e82630b1e14745bc8b7707220522131c47700ba4b84548805d0c5e11dc72f860b12a609749708f49151d097602e8ab11701096e2c68f4884b3096464980090df509660048e5f192a2f64613835304b227dc3c9863318da12fc5498c7e84b300241978bd8849f486c644423986a607fa11bc1e3237508d601c8353250908ce11982078012081a119c337001225b2117c0cb0ce1081e5ed832d162503f69e48af4817b0cb45f4408b811602f496180fd07f60fd405d80cb1f7d03f605e85e7017a03f46d385de833335ac6be40fd845e4ca4917809f042a081c089821105ae02f404585df088622a428e914d205a0dc43ea82e9231a066410080fd026908060bf8d5b0466080402e89ed136225944c04201864636d411b82010626153411a4237939224844e7844b1a8108ce567899312f225944cd422f817a147c45485de840f22ac91587c084031aa412982691b1907261458b6c822710e405ec211087608bc288916f237624a405e84690f82385423f922b10960724089850309720802101c2070591043690e85e0817b08bc8b791bb087624a4288808b0f8242dc236847f245603c405e8203105e1f6c083810d0ad60964a0540bd801208bc8b7843b0a2246ec49487c108fe48ac089846d01ee03c485b80a5273608444ac8627163a02f4319849b097a08ca05ed22b12b208dc24d84bd1ab636ac05e89a0846f48ac23f87db0052066a11ac9e306a628c2119c7f51b56356c4ca41138c120824089882e845f4b942d3933c8423427496183f708861952107cdb702ba08da100c0090c4d078e102828d243a35eca0d41c580620e845fb839103c6308c3938593038a29ec60641e394ee305439385b70a2207148f1803108fe121c8138bf70d6a2f6c260929c839b18ec5e541c59bf217641f7868c837709f48a84173a2a21ae4825414f88ee053a0b8c87f077105be4e0828513d105461968c0c81a31de410440bf849e36a205ec4e71355029605c916a81132be45828b0f148a0a445844087876e0ed405d8c58810b0df41da407593f60eb45184071a8362dc2013c3a10a49005e78e869480130024013927b014a021400b8089004a01c43fc822100ea499434a8901119e2584429882d10e6025c14282191c4501d641880a50012030405e80b3017e219c00b8025044201d43fc927b00f6021c3088eeb0c56078c9484087919e214c4168915060221ca03ac7f9001202cc00b88e124b21a54418807510a607143a840718012009c93d88c7018202fc2df891d00e2241c0fa9453010d01c6004802724f602fc06085bf123a0294059801700ea01c2052c009014a49ec06880c1017e24741b185bf05d2253a068c00924f6231c05281f50ff2030405f85c328a647f4043c86d010e184403d90ee810f008c00b813d018202fc2e18085010e25dc48a82eb1b3620b2052c0090ff220c4060927b017e170c8fe886d118e01ec9e080d1128101c605980c108e202fc2df80bd10ce005c044802502a22124423884d10aa210441e88330b3e11447d04027801202cc00b802700e2030405e80bf10ce009443483230ff20294110836b04ad0546177822104ad02963e7833910a5009e41880090046005c09a800924f6030405f85c323fa21b405286070ff2021c04584dd02de002406080a50c0e009a052c0090046005c4188135014a17fc004927b018202fc2e191fd10da1fe4043808b09ba05440b7c7c30525054600480c1014a17fc013c08701160c1c12087f902a2137400b80b300e649ec05f85c323fa238423782b90a0a0db400480c124f602fc2e191fd004e0ee43fc807b1b0e084416182e30c863c4a0a8c017016601cc05f80c1017a21a40458085010e132473684df0dca0c6a052c009017e02cc06080bd10d20c9c1a7927b0b8647f4436802707721fe40a880a50f960a4a052c017016601cc05f80c1017a21a493d88e124b2) (ReplayFast.packedGroup 6 0x8dc18a89f9010a1514034408787fe016c20f8591012e397c6cf813900020f6c166822b0c6a0c0c0a28d9f00b6025c1ff801100123c2c4f78a0f14220eb457e8ed512e6021c7028e250622495c715405b852218d42c8802d00220cb48eb805a852300b4008832d1352397c4d5405b9352367c4cc9389133900b6314800900220cc4190869513924bdc43189ad0b220a44308805b005a2b62190c01100120cc4314834b135a47c44ea858f138a08a43cb89d121020a4218ac5cb0f3503f619a8009251a03f2072c0e507c908fe00482ab1795016e2a78d1d21dd004619c8010805b33a418a4011865e00b4092812100b604e4004823717b6131c1d680111d6d016e0168125047e00241978121046e2f6c04283ad00b63aec2a28c1f05d20a5e57e943b0bce11a4039405b805a08dc197800917b60eb411f808512a20a5c24d832115fa12ac60f84ff0a8a016a190d069207a141214bceff02c605846df903d1e6108fe197802d00124a3419a8af4824b0cbc004833914ed00b60048d9f0c5e17f409c832f005a29ac5398a6d075a049419a801114823aec2a28a7505d22bf428e901f0bcd00b60048e5f1b3e0cbc1b781210c660c8414b802d1826305c5f8863508ee4b842c78b66805b002472f8d9f02720cbc1b781210c6618bc3058321052e17fc1d680111d7615145fa8c2108ee23e439587350e6e1a7c9ee84b518020584978401180124f14043874d076e0ed490f80cd019600b40aa823f01ba00440b188b7078e352a190cd9f065e0dbc317860b0bfe397c004833515de2ba457b888f075a11dc39587350e6e1a7c9ee84b506422baa14bc13900120ba457e85a12272021c14b8b5f16c22d9c1ca83ad1d5a44ec1bcd01f0a090a5e17485a10002025c5f183ad1d460a7414b8e911d3647f410e855686df04e40048123059a0cd45728b5d05d22bf42d091390da62f321afc72b20121cc43b285450b36191c18585408643058426c818b06410d5e35186431e190d2e004928d0866275a1a2c7450dda39da194c3911cb50c9e00492d0813b4b2c04e92d5001d0c8e30883a11cb60e6496b844707ae416218fc00915b1064e317863315fa17fc26180730f5a064a18dc62f0c6617f4a2184c2862b002457e928c862742341754301875a2a520e8c1d1171d0b461ee8fd283a300245f782d118620744662858f04521edc6608c7d1cbe33220e8c00917de0744168c331198d07461808c3105a2330c660800905d22424319862f0bfa2bf470a85e7122203c40db83b718ce130c7be83ad02fa10140e88a9d0cc60eaa168c00917de0b444528cc886030c040048bee86030cb459342d19cbe331c418910880bf163c10c8f9d00be4042135c5bd05a209aa17ed419272a136211cc58b050a0bd411c415182a22d0a17dc2f310ed0bde7e78e59080e3fb205fcd93017e374a177c4cd20390bae2f3902d0a3d042e09c81350216127216ac21523750a1e30c83530c8e1edc3758d59050e1e32166c87913de04845454057801209da009c0570106004a149c6b502fd09d681b8304846f09d411b8cab001230544aa832f1a7e28ba11bc3ff052608dc0048c15065a2d2c162c2e90bce4fa40788afc85272aec5d7823719ea34241498cab012e113c23582c507220f7c65642c5852608dc2358c89001230541788d0919ea32ac2278baf1576025c2c782750a4a085497b8d1b0f1241841828119123e1fba149c275175e34242c78237157633d40048c1512aa314c31d87a70e920cb45a585e924ee339a013c3a105fa46840134275999a2aec5d78009182a0bc47dc88f90ac61cbc13a8cab0b220b340944275975e09d41498d0884eb08645a58215001225541628143112a0ba42da802904e90a4e5d782cd06b508de11b8abb001230545d78c53052632ac04b832f145e514c6738abb18a606346668fb9238619b434d4293846e339c55d818d001230541788baf12aa0cb41978b4b145e00346668fb90ac6497c39587350dd21a7c1a58299238508de149851105aa3cb41f780371bf208dc16042d598a618ec65582eb001230541979453145d0a4e0048c1505aa0bbc788829285df314c6838baf050a0b540048c1505e22aec4aa8ccd1f720cbc23b8a2f03ea158c24782190e562d2c37488511ce20d1422c818b069e22647b18a3e85ab341c31b8cab05aa0bae6668009182a0bc455d8e6508ee32241ca856324d60854172c5090a3d0b565d78abb1956025c23f8bad08ea12ec5178e9f02420002166c63b18a508d630c8234859309f45b584d482370ba42d0811a858b08648fe8b4a85270cbc517424f94ee04ac5fb41bb89ce2074256412f8c06181408b401195e200446ae852f1ad900461e683cb1df1001e00d812e800b10dc29b8007128e00440028ec9075d06660cc81bb078a0f046bb41bb9e5e0f346ba415f8012023a0a4c0ad0a09048e12c800902460a44119814903760cc434a8b5d179a087410f821514d61634440805d012e01ac4b2878f0e3e199c127844f0ba22f4c01f815f179d093e13e858d23a60f5c8a8814d17ae159c2e941bb82462dfc14981490246319412c805d03760b14640824f06e6075c3bf424f80ba09640a4812318ca16340dd82c50f1e199c69c829305ae175c2c9824f0caa325a127c123049d0b16149812300122f6c0a48233052207d44a782e71852)) (q (ReplayFast.packedGroup 6 0x9441d588bf06aa00140444193866629120aecd99033205740c9823682bb05340ae86ab06ae2b0a0ccc16d15ce053417b41958086058c0bf80090a61015e0d0817e809305ac25f822b009e1a5411b80490a2612eca3281e7022606cc28a804302c605fc0d080571b3a04dc0c9ca5515822aac54c8a95060215341684191a83a147a0b5c1630a05010e115816302d6064428f85250c0a17f40218ba922f906460b18113205a17842f3846108d200241b9808f0be905b65608aab15323c9453b40bd817a2c820b5c16319d20de4292416996a20cb460d416797e20cb4594416383ea00420b0c5130a45027e04f834a822749ec089846306862524089415d866e293a0a9caa315320c046534137848e03e41d541278b221e22092c563152d044e8dd81130fc904865048edb131d044e09085e124f6179c23481950a22147408987c112565052090c12106d6044a090c511237648742c1410d821a1faa07ec615073503e611b83ad1625037e10280a881bb29dc1968a548193065c63940a9851e4d7c945409f82b203f2043c2e906e6179c2f0836705a619340788834805b007c008802d065e02160049341144d00b600f80111cbe0cbc514802d06a62782016c011003e0cbc72f8a29065a2684510802d010a288c28589b904722782042c01f065e00443178a2113e20eb42ff832d1342397c514804d144a4a5c2a287b90f761cec33385291db2285c8f18a00809b18bc2fe801100120ba457e85e7122203c40c9846c805b164c2cd91fd1449007e0088009005a007c19c8c0d0022002400f8b65003e0024008802d066a2bb43178e5f181e18d42fe8c070c6602143bb93070f060744a218bd317c201348f7844918150216004859106362f8202dc1c5180501065f5844f1841007e020802d0012007c31786330bfa0134034812300b602144b980a90a3902160048041003e00b4319862f0bfa0134034812300b6021445380dd026e1472042c6330c5e17f4026806902462b6c28e813701920662034c62f0bfa00443198e5f001237ac28f851d0bbe179c1758215026e24cc16b82e906e2027c1b591a102a60802026c01100124e6c28e8155026e407c6ad903f0561007e020802d0022002407e82c5005a01040438011001211ac091805b003e037c03480f91d820214026914b02d602dc0398dca81f305a40b38dcb204a3cda06fc01122de037c07c913909920ab207cc0691f8e394c2038fe880d30044264401f82460044235802d010e007c89c80a922de01a410780dfa5ba13241de4069a2de44e4091801108d600b4004903d0f5a02eca15806903f502a6021807301da02a409b80df1da6057474440df82c2059c73540a99e0e058479b401f802211ac016808701ba046400f81370322021200fc123002211ac016916f09564b74708801e810f002419c8be8810b002479b8ec102da40f478381631b95016e2258dd4808300b4008831b01fa0044020923f02860064016812503ba049c02d40699cb608dc2a28c1e80b700b40928011001204e409084cb1d1607e41b8868916390106016801100120c6c07e82e92882179c2338084805b002401689d30c6e01a44eb814d00b64f02016c0090022273c03489d70c22016c0168511288627244e384c908960104631854f13b23bdc4ea4069801200b403489c922f2510a034c009138e397c4ec8011139e139c02d844b265e06ec3aa87530b261c6c804806913a645bc8f2839107ae102a034c009263e274202dc02d0012016c4e98511288627242c889ac80b700242c589ac805b0044004802d0696132c4eb89c700b60ba42f380690a922742034c9ad13ae1f646968fad00d2164414f89c91cae119c06f4069a1de183c4e8405b939e271c4ea854f1a5a26b42c790ef2522182c1d189d8805b4e3c008c009002200b402d89d71cbe367c31789d9138e272c2ff85fd0c1627441d68f231ac6021c27689d5139a135c28e87c1082a515c8f18f5880b70044016805b131e18bc2fe80690a3a0e444c0898b075a182c6cf89851cbe26440438d63131a13b43468c7b07de261a034c01100b600b44c789810c5e262c1d6860b0bfa17fc6cf89851cbe26444c183951ac613b4034898680b7004402d80a91cbe367c31785ff0bfa182c07c8a03141627f423b89b305220e448b78a05245a0c243c04291802227b41d689fd1ac613b403489fe81f302a431785fd1b3e004417880f904562844143d30d0ac508ae2d08463117503e605480111b3e04e472f80f9141e26ec1158a310b1e0aa207cc5c50246151472f83ad052226d450a858f0c6a166c56d89dd1fce3aec2e485bb050e03e2148c5c502460eb42a282f10256158c75d82151d71051610a856281530024008802d00b628241a591f105e202a490789e90c7628e44e0858f100e050c00c932d0a720a4451a8145061e0a5c384944307421f4c08384d900890a5e008802d126e284a148c5111bf245bca218a1d07224c745094145805a00448ad89e8815327a431d8a391382163c320861906a6172450e85d9146a509487c875c810f1514054405b87fe00b4008805b1382397c6cf862f138626c44da85ff0bfa182c4dd83ad072a358c27689b700d31f0426b405b805a004402d808700d228e41748097005a0ffc20f831500120a5a042c07315f901a602d83ff083e021c04b802d0022) (q (ReplayFast.packedGroup 6 0x1401689af0c3a139c1cd413b9cbe042a026c04d021727a40048ef4814f042c252407786a64dea036c06d04ae01a604f8069000a081403b89ab014e266c4d1805d089a0eb42a28ca7110a2672053c9a300d201dc4d5801900ba107444283ad0c42267c09c89791ce6265c705818d1cf101de0348005040a185c03b899b00ba16a409d84b9074200848e7944d133e268c05381c309da111c33e413b80d200141028635133a11dc4c9858f25c225e203bc069000a081431a8077133a053c02e407780d20014102858d07fe185c25c805d089a01dc33e89a280ef01a400284ed0a020cf44cf843b23a101a603b8069098501de034899d013e268403b82050c5a40bc23b85fd13564bec28e872d240501de03b85c51342296c04f89a31a2226ac6b2805d08d60eb47eb407793460174034899d013e26842f889a508a238240b384e1135622b4121899e80d3268409d89ab013e017427389a302ce01a403b8adb2895059e2288d108277027c4d0816700d2070c02e845104da267c115813b134908ae02e89a10be2268a0e1c58f1325059e817809e80d30814012c7f9004a08ac15e87f915b639a402e83ad063601a427384470376164c9f24025857a185c27387f9097a18bc2ff85fd25f6147428f81910e5a1d0c1c89107211e08848d0904f075200940b38ad307362cac0e191e307ae400459242bd9cbe1fe457b82f1057a12f43178b310bfa147c10a856314ad0af619789aa84572bbc19789a2840b08ac5a082bd0232083c1028b2d11f21cac39b8b4904b2363c72f8b56840b083c1028add04562d0441184bd023a2d5c2ff8e0d04b20c7458f42bd864e2d540048af3058a0cbc15e89a6858b083c72f8b2d04562d04529812b11f21cac39b825916ae363c5a44205840a269a15ec4bd23890036470800c8563002478042ad80122e2214fc591082108be065822e852f23847c5429391c234fa148c6111cc9008e011845e8517056426240d580fa0352144c6370a9509ae31a87aa84c7163433542518b2235c2123c589274908be06686d0845708144d381f5041e12fc281420f864e2d52102c32f00122bca0fdc00926e10176119820500ba12fc145405d83f62c545858a45041e2c1c095805d0c2e238c09488f90e561cb480487550c8a13e42c984470b8e177c12c420f840a08cc25e828a840b18cc11941fb9cbe08ca092c009024600140928241066e0cb4103828b03f60a22092c123001204944408ae5003e47f4102820195fa01bc1004205824a00240918ae5040a47f48f78005088e164c5ed8bd326a62f72102c123003e00140048bd303f718bc72f87930bfa2f740fd8bce824b048c0028331065e04941038b0b1cbe18cc3178263162a17f40fdd2fb03bb2f1428e412585e2048c0ee81fb0c5e397c2fe851d0a3e0e4410a904f0ac61cac804800523fa164c41084ad024907ee09181dd065e0cc400488f313f247f46148a9502562bf403781fb0403021c0f5880283f700146409287192d0776091832f0662001400481dd11e627e463782e91a7e4fa40378afc83bb048c002862f0c66397c2fe851d03ba130c02683a11f210776091932d0c5e17f428f80570a3a182c72f80050f26319c6348c7116ea139c0ee839b0fca31aa086c10d2375077617491ef04f203c434784151bc506ce30d854d2549066e31c835a82e7002457d40bb8a22500c96183f5019a02ec11741138b1e1e9a07bc009065a307a016c009178600b41988c4d0c6612f40e887f90c5e397c5e18c470bfe17f407b872b1e46413a07bcc4f0c6a074423b8c250e6e4c4c9ee850b187a31248f18e412376038e3e0817281b738bc72c40c5a6ba247a00cd263036603140f7881503ee0b2c06788ad0ca619542dc85ff09b246148c1802b07ee006428081f501d6131a00cc1b3018a07bc1659263102a19540fb80cf0b72194c2ff84d9230600ac1fb8019230a182c2da80e3115a20c40fa82fd09fe169c03980db1cda27544eb83f913a2396c15e40c5836614140628edf0caa0d9c44e819b0fce00a4089905d0fd5031628281dd0fce0d7405b80f101ee156c2818831018a12ec4a7864d0c12121ca068292818b07743f380f70a06031426387a518e9079e2a1854904b103160ee80b705961f9c1ae80c50f81077607b81b311f503de28281b324c6177407b80ad113237e423741b3819606cc282843b059506ce06582cb08863a020d0c5970375066622191d0832b20c40474193a3d21a520b5c629013d05a62c68d2e82bf11ac68d415d8c42131a089cc8d230102a60048168800b02a4002822b0206135a054d2c30151040e23f91f4815308ac0b1811325ca1412044c3ad191d01e61968c0280af36743fc826a808736bc51a4005802205ac25d822b23ea00142fe851f0a3a41340c883a90086058c02b4005845605ac25d91f50086058c002851f0a3a064482683a900af3c5c0bf908f05d2253c03c8530808f194c18b8608800b010c0b1800500ae011a002c16b097608ac002943d0a2a010c089813d0442008c174810315f9011e0b584bb04560014021804680930bc47a84047a87a145428991f5008e057c01740478cf62bf4110400582c6010c3028515003201249c08525009636740238057032a0c943298515022602a46ce816b03ce08ac0d98509097e056402181630a0a0dcc2ee815d0326) (ReplayFast.packedGroup 6 0xc5203fc03b02422704504898f009a28d42c486370c7e1a7c3c7871f23b206bc509811908fe128c1c88125089a094202ac04d0076136426d84850a0900ee08589c10076006403f403b80aa27040728341131e013451a8a1d031a39d4378869d035e00ec04692ca81cb263c0268a35142601fc00c8a1d010706343378e7480ff013451a858b147a00146f6807e80ab013408c80eb0b950136026810d042a020c0868215131e013431d80e51472015450489c102420044513814f00d61c8413e8b6b23a9015613786db009a18ec0728a3900aa2702137c3410742043410a880707e6046404f8a690945043608681db0722013431d80e5147209bc1d08125141204849b1426f821a013431d8a130b9604a20f1c18d286e1cbc1a2410d81ca28e42c789c080ff39bc03f40e5800a289c0728a09024a112c04f851101ca28248fe851d0b5a27041c88a3d0b22048431a867881cb0b541c4804d01070bcc5098f9501030e448b7407f8012275a03ec58b04dd019e2c39346806f0024184800900fe00dc08680e50602087c0338037010601f404091ef03c63ffc71e8e37203a396a086c2cd001200dc19887d681cb00dc00487df0662019c4468887053e204a03fc06705ee00dc03f800905fa22340728da50c55039631c807d0102085442b858f23f501fe01b861300fe002443d407f801249d43788749006e184c2f6806700fe020c26a888c80cf0024072803700fe020419888a310f6019c42b40e58012020c03e808106120ba48f791fd265a04341c78e3d1f3e105c0724309806e0cc41848836821b47f48f78037029a369472d8511126637bc89f840d021a0fbc1874309866e00da180c33111450bde3cb800905ed0bf6198803685ef1bac93a8037066221ea17ac0191a650b0e270900108fa186c1d69334853f01fc041807d0e81019e2c791b6806f00dc0338633097212fc14f82cd0fd10a7e31984bf053e0b343e4429f853e0b0c34d429f80fe01f48e14067806e20ac033895f000a25ac14f89130b0e18dc03f807d23b10a7e415887100ce257c01b800512d6161c03f808300fa02044668e750dde1b0c38f8771053e0a94645857080cf20ac438803700fe01f404088cd24ea1bbc37886c30e3e1a748e18913000a0a7c4b581db0b1e321a01bc067006e0bd44938083200200dc03382f50e961bcc93a88cc85eb01fc17a82f7059a43f43a586f324ea1f7217bc2f5059a1fb217ac63300fe01f425e82f5120a22e493a86f10d3a470c40f42f58c6612f417a874b0de649d417a87450e7622d445884e11e42103217ac0832001019e01b807f0106246c23e84d50e9600b43799274806f0bf418080370c66019c01688d30c6a0bd417b88b5097a1f742739339102d0bde03f807d23b2205a17ac58f10b5019e01b806700fe01f404092750de21a748e191b70b1e2032033c63300ce074425e82f680cf00dc00480670c6649d4377871f23560bd425e8261059a1f8a17ac0370b8a176447b40678106020417a92750dde1dc4033890d108a2462033d2750dde1c7c8d586f30f7e1dc437690610106020423f830912c6240c2c380670ae10c260418081108a146444d42f5810602044a2893524ea493c4224037861200dc4b7893911920bd400488a285eb01fc04082f506a60d3418bc6f31f790c3e206807d01020c5c1878e291c56414c2968e30862f1034086807d010238f482980da861f01f429785331c9e15e4348410d810601f47228e2c806f04343fc91bb0b6214440f19403006e022c3e0892b06d10c26184808301020c3c4a2802d126a49d437787710ae61032187c30f11a623143fc887b0c321034273839b10b50c3e187807f010246da187c30f12c6162c43a430fa4ea1bac97d430980fe0204464895b236e162c4354301905624fc17e89750c6a01fc03e8871060218fc3d391d90d3e1c8448981af053e2d1a180c87112ea162c2c8895f11fe00c44788391074210347a7891285fb01fc03e8e5f119a49d437786f10e3e1a7441591c3035e244c08c891f10e20a7e1c88083053e0e8447f42f7859a1fca169c0cd1e310b3619782cc80e3416c03842d19842303c2f88c1c859b056400f42cb8afe19642c142c58c7231da15ec61b0c3e2bba12bc63508a5090e1d8921f0af9070e6f38b7a8377114402e4133982e0cb45a6409d87ee135a010c02101d60e8409991cf013906861a08044829f18ec089413b80122bb2053c4e70c6a0e0c05385c509ce04ec1a98009024611440b381a1037613e42c987550e8649dc5fe8727182104ee2e283b308a2048a053c5c5024611440b383b306a600245f1404d821604ec4f582570c46278c4e2824313ce070c02689e50b3e142c12b814f0276029c4f1802d13d6182c25687b90ec614ec136c3ad0249095e317810a8487029c016813b13d6139c09d89eb014e00b4092822b88a2225a053c24313ca00144f385870456029c12b89dd027627ac31a85850251095e08584b90742473a053c2430456042c12b84b9074203ac340804b014d095e4bf824313be279409d89eb0c6a277423c800513ce161c9704243800a279c115813b13d618d48b78391074227744d78f67022508ae09289db027627ac0a7800513ce16342268f5b13c5070e1968068829f042c0a78e5f13d5053e085812513c615144f3854d00d21fe44e2804d13ca))))) (q (q (q (ReplayFast.packedGroup 6 0x351403e4181a09a4e1417f40519cfe13040c04037806e0142107c0372161081e6578b8b050a30ba0e2cd5b02fe004a0dec72d0eee123452f858f154106ce14b8005052613220a2c6e920d6063416491ae80bf07442b18ab4803f007c19b805e803f397c1208145003e1e4c0d981518c5e17fc2fe851f0a3a06448478221220e0ea40de84d707ce169c7ac401f865a007a0a2c12302a20cd4004832d038a27544ec8635028a26b20e2c12302a213d419680090f2606cc0e28bf91842154c2288c1705a20eb42888ca71a662faa0e2c1510f26048c1968335001218d4273821b028a08ac5b34151865a0cd4004815113b2273c004832d066a26b44e88257000a27520a8c633065a00243c984bf03a22d9410c832d00124f442b18a7080bf0024196805f16d9049e18b8e5080bf002402f832d066a06cc4eb405f8482002402f8151065a086410b833513ae049c5fb820714ee093c33481c517d105162a9876c80bf0904196821700120cd44eb800500aa051410380190aa6308c5b682d900be3e742cb8c1a824f0cb40048a7704820024a298151040e0cb410b847f024e128c1c8820e824f090409382178c7602f2093c32d00122db410c811904462fa410b812684470cb40048b6d043204640e2c1c51836162c3c48217a0c208fa107c3a117d2112c3be8b6c83670cb40a2c1b325ea0cdc0d986330482085c0a28633041d086e0048bf51842304c44f81ba841f08cc0048bcb09c211f411b8a7720f64ccc93b41e180120e6419181e083670cdc0d941e188962b9a0d9c32d041e09040f081450012081c5e581b3181a13041498be908961c9453b41b3848206cc0fa8009047a42941b9420f83c2083c1968145048213b40048337184608f402142178012086a107c1e1041e085a10dc1731819085e19b8236841f07840a284e109da0904004832d066e04946068c230a9a12ec0218bf706ce2f2c1798a77033a063473d856283c305141208009097e397c0f081b3065a13b499841b3841e094c12281b31ea9083e7c3825f04d209947a08d95205a3d820f0c62f0bfa002411d851e828b0cb40048337180607846008bfd0a8e051416689cc828b00245fe8633180212f425f8bed02462fec2f883ad08a22ffc343851107222f0429182f3028a29ba0f0c00903c20cdc60141e19cbe04340048bfd000a18bc00f879317f617f45f6851d17a20e447a741bb806e07820d9c85f1f0e40b47d741ad821a188480380108337397c08641998b160bcc64d4187846e2aac6218cbd27fe186c0958a4882df00249a84157801204fe19b833115d50486506832f17d904360908cf1021a1e4c3fc862f197e30142fe82f10a3e08542b18aac824300249a2410d859a287a085c10b049a099c7c2410b84aa3eb207bcd971b8614dc6eb40e9803e0cc4009409da11e0272026c14d21dd010e021804d1cbe031403c800901d213840a8407980f22ce2021ce5f0086031402a800901d20544026808f017a195411b894b0216151c07b829b1b8e0b1c22b885e81ef0dcc0eb80f682172ce452a82811de103de6ed8009065a2db42c781ac81d3397c021809f001207d41b9808f0536052432a40e78c22002407340c580860c9c0268009066e1c5c06280e78c561e641988aeb03362b2a072c009111503162a18b108087397c0268009052203140738e5f013e0024072804d0085039e0048e5f013e03940a882370522013405e80e716722bd452a847d09c2218428580c70151039e72f804d00120a4406240e583ea21641b940c5866e0014004823702a2081c2a683ad00f211f427082c320f60f5c39c873d24821afc3b280a90a1606cc29f85610ace092c112824505422db203cc00900f102e652a8adf017235340548ab3160102f60048bcb065a2c0205cc0090179015607b8204809b015405c804d1cbe07c400c84c1018a147c2fe8652818b00248b091a1055e072a05cc04d00aa07ac0f8847f24b219540cc8e7d09b2135c8c280c480ab22b404f404d809a397c04f404d80aa0064026808d9cbe1302026c37300124c5c0264055801201541b9407f94820cc452a405588fe006432a84d909ae0b744ac804d00aa03bc22d8a8680ab05fc24d813f22e6108c108829a809b13644ac818721ea060a021ce5f013e010c0f581f103ae05cc38b86551a2e0534315808f0f3e200c3ac820f037613f2021ce5f06e6027c32986550bfa147c28e8191042a431c90e91a1008616b49f3837f0536088c1d081571a61010e16b8717029a2c6c8c790ef0c5619743cb85b30d7e1d0c43e8ae7161a371456a403b859a004e009803b12d201fa01dc03b144e015451c808d1412013451a85890c6e010c3c7871f0242475202ac98f009a28d402a804d146a27040b7808d1412013451a85890c6e01ac63082190b2647f44d4408d802600ec2648d828027013451a89c10b1602341ff898f0272172c03f803b142618dc31f87890db61cbc1f982170436132c970925f11b611ec50e8013072212a4a268eb6811b270450481390b96263c03f804d012e0cec18a80b901d20f7c92592f70146006c1478e8f08023a4c75282951d3901fe0268a3502de013451a89c10b1647dc02ac50b046d00ee01d8121009a01540218a09146a162431b8005147204942269091081d015602a80051471015601d812100fe062c02a80e72456) (ReplayFast.packedGroup 6 0x6645f2403380de2fd2017c02f005600240478103010d00be01980650d2a10d484782a7187e05340158b87001205cc57383270eee06d2015c0a300ca17fc03f802f00561a542fe8e170f8212ec058849c8057010c017869500fe001430585fd00ca4bdc039802b022a3d1c0cf815d0cea0294525814d1d4101ce017807f000a182c2fe806500e60a9c0ff814d1bf901ce01784350d29010e0b1807e805f01fc31285fd00ca023c02181ef03ee07d41b8819d02aa14741d0839d074a04e4039815d288a00bc06f816b01db0874118827281bf07bc3fb8500808717f428e807f0c4a023c062839d129a008e008804306e6210c17382e1205a0ae401180ce818b0d941b38a8080ff182c2fe80650c52028c063807f06ca0d9c326819d23ca1fac825828d1b4a1a540c981db00a200a435a839108320db433a8a4b01bd01fe051806501ee03bc05180c70bfa01fc2918e1706560fa495a407f8146031407780ed121606fc063927b0c4a18042ff80650c520e84260810b016e07c407a819d02aa04e453e807e821718a42fe80a3018a0e8426080ef01da242c0df80c724f618042ff810b08e2195453e85b91a2e1be4893813900ff045c4218da500fd042e0658ab681db03b48b783a500e6345c32a40ef818a028c2fe810701de147c1388372820f019407bc695086a0dfc8b740ef818a028c06386250bfa17fc314890b06e60b9c170858108e245bc07783a1098103be70680ef03122cdc35a40ef81de079c79f87cc81df29f403f40df953606f494740c5814646ec21a87eb0c9a0312051c0a30c4a02fe1668629011e027c07440a38c4a019461f80a2812b142c1624087810e2bf2032c065003218a42608094817318ac3cb872d25a6007c95081fa816b02d404ec09d278102d631d8637186a15dc05a409580ca025405c814c812b019404a80b98a2246ec70b83ef23761444052c7c11c2d025604a8009011e34b404f80a3813a013204fc033040247f204ec33116d10136308804c812b18a4046c2cd01d101fe00482cd063e4f042c7936c80cb01fc210806500ff0064036829308d61f7c23f808d175a025403f891f02f6135c96e84ab0245025623f91a1013a3984915408d8fbe45bc773808d0fbe496410e807f09d62192046d32908fe4d0c88387eb0c9a010a03fc7df0936146c1cf806d24b208744218e3f00fe002470b856b008e0fc446a827922760dca03fc49b07420f7c0a68b87245615448dc87471d090196314801909910096002801d0c661fe403287930c5e17f428f851d042a0e4400f802515c61b2c10c4065803a0176166801f00d1015e16f80f6809f013c3c2401d85d20072011c14703aa041c0bf401d800a17842f3801d0c66015c07881b70d1e4fa472f862f02fa23ac2ff86010286008c1b94057803a4cb413c805704f5007600e80330bce00143fc862f271e17f4a2180a51486017200ec0330bc21fe44a585e7088e00143c9863302a218bc00e8c450bfa182c0c8851d06260e441d484151b564f9c15d81ab004a2b8c285874e80bb00cc2f385e1087e001404580a527ce170a00ec01d211e50fc29c943c80a3130464284c8809f13cc786404985e2142c3c0819908f2310a019c05d011a028c04a806d018e001456d8e5f0982012479f913f01ea027c0ac81eb003e130479f85c5009e374c7c28e5700a200cc03285dd1f59013e03d814d100608dc07c8fe10a5e3dd2024cadb011a028c04a800900da031c00284c11e7e44fc1c8804f231e007c028814d01f208dc57a8b2f1a4a3dd4295804880a33f7c7c28ff901f214dc072404f898217842da9015009e042c05f404f811e130405c8e272342423c027807f0752355478b84c1051619d403481cf00a102e6565833115bd0236292908f0a3a17f41ac80a300da001402e808d1ed1017600f805c814702e428e85fd014502e684685e70bbe16cc077889d0085028e292851d0c0607a204ac6ff1b390096002802503a101b606381e107420e7c03685fd0166025405140b38a3e00148168ed705d5028e03685fd0a3e189400281e10742031c99b80df0c420e9c05180b30172053409f40b38c4a2bf2036c0c703c20e841cf806d012b08448e8406d8ca60d9c1b18217032a072c17685e701e22bf40f083a7018e025400283a10166065410b865306c60d9c0e5806d05da179c07885e10b26382c9e280a32686059428f86950a1220a40978943023a04dc0b6406d85da179c078836706c6126c8b38afd1c02074c9a1806c8397033c401822f0bbd02ce08180b3018222743294103881217842f385b5084d02561cf83a10c06181c9a7810309060e0424a851f032a210c04a8ee10626072c04f42119d1a0dac108422580964d0a10cca4d000a00920f0c21906c6078411285250b66227428e860301e214542518afd1e95089610c81e10b6606541b387d50bcd088e24090aa8433194c2fe851c83c314742fe864e8173007c05c413f803e05cc02e81e1027d085e1b285b50ca907fe1658b8681ff388434a406f8cb60742023c511043a41741b387eb1cfa345c326806f02fe503c023407d954601f411b8b97042a20c48fe8bf70b2616b461c8d4505e2334c2c5850b0ada07fc928876f0eea0d440c690610d8a0cbc15580ff054901f610e91ef23fa1c4c66d8635172e334c2c587910ed6334c66d8b97046e)) (q (ReplayFast.packedGroup 6 0x740d684770c6612fc31a82cd130e09744db401d80ca00740ac812500d201cc0128923033606ec67240738336049400e806500d218d439f816702262e6a034c793004a32ec65c8e5f02ce0432032c01d0f2604945538bfb03a2187c09588f919ba0eb40128e5f19be0d7c086401d833601942738125059a007c0348a190456007450d4065859a285a02fc3c90249016e1e18124809b0f340924047878a0492022c30d273900ce288851f043a00be8fe871323dd00ae10f80fe8047005c310803b0056008c93d80330b6e16e4022802f0a090116011802b0032011c0229150808f008c01985fd0af2385c8dd40338056008c00c91e50066011680e916e806707f4015402f83da07ca011c0170056001400c8621046e4d840178d0f0a16188401580050032008c11b93ff0c4a307c989872b253623e2017c02b003218849b0802f006600ac310801927fe08dc3128b6d0a16182c178878b0ec210bc5bf40338c422eca017c02b0032188411b86250c8200bc7828c030b2a188411b850b0c4a29dc17d8bca805f00ac00c862127fe08dc01182f1005e1e046578c8f01123412017c02b0c4208dc0178595191e022420e854500321884675800511322b040ce8c57031a3c9a017c2f10c4208dc015801927fe182c0179361024a33ac2a283ad096d00be015841d05e20064310936127fe08dc002860b065e004c0178545075a20fc2858961113207d4560819d18ae03140c683730a0a02b4794402f85e21e0464740238056006431086250c16001400b823727fe32f45fb8cd70c720bc40118cd30a161e2c3b0842f18dd008e31080170c4a2fdc015832d165e006465e891527fe17f45518c39028a1b54197801303ea253410a8e170556046402392c3004500ae00b86210c4a17f42ff802b008a016ca2b802f0066013403280730b0e188402f823680e71714a00823719f613046478387011211442a286871fae0e4423892b309ae136429180f107d625644218d4f03890196026804500b600bc310823700e60742026c02b0c4217f4032804d19ad0196015804500b601f401786211c1e019203ec5ff280200bca2b8621046e142c68781431c7e0322032c0330c1617f41788f230e9d017e1788477111100ce022805b099a188411b86250c1617f45fb803308ee18dc2858bcb05e63c8c935405b8c42189402d8bf717d2017c60f86210c4a01941ca8bda80cb1634310862508ee073491a405f8c4218942fe851d018e0e449ab8c1b015e413a02dc62100b632940328cff0b1a074423b82f1046e17f45d3807d19f62ad402f83470256025c10a80010b9e148a03ec2f11111016e02d80658056188431285fd065e004c28f8de315f9016e310823700b6335c032807399a617c463740658c42016c64e8cd7089e130470d890b0c95016e02d806500e611dc1788621046e1894305807d24d64f14260846b1a724e147eb856b0a6a3dfa03ec621098211ac69c8d2880e7019402d847705e218843058237098211ac69c93c51fae34a4341808880cb016c23b86211caa48d42608d2080b711dc1788621046e0e4472a8055111245bc6574055872a0492026c07d0a3d011602281250c4213049b093ff005608dc312860b0bfa0154026851f0a3a065c6f5807d072216f4246872b0e661cdc02d83ad20f63f7c7ba84e10a5617ec601405b981a338404a8cfa80ab4d849ff854500aa303467d83ad05e220e202ac4510be2334c0558cea809b343c67f8c1f19da142c178867e808b188411b80450982242c0638ced04b233fc1d684e11fb90116310804503a232f427084c11c360d82022c621046e4ffc260890b009a01140928b9d15560eb42c78d2525c101162e28044809b188467093ff156a04ac47c872b028a00b2022c4e10202048a017c5ff23c500ae01785ef0c7a00aa019c05b183500be01780330c4208dc31285fd008a46ec10a804d05e2158c06e404d95ea2db42a3858f067d011601780330b8a1884312933b08ee4b8406e402f805e00ce310862526e500be017862100a900be31082370c4a182c2ff80c7005e0bc400f8b4315be2d441198b0108ee142c144867f07ae135c59c402f803e2bd2015c6210c16007c05e8b2f0c763d72010ce5f011a345c3f584352375005e019802f00ca002401080bf0a26053400b851b016a01140754017802e0132010c02f0066008405f802b009a064c0758297043a042424b93d4809b053405a40218012019401780330042005c026406f803e039c193404d8c22053405c40178326321400b83a103410086019802f0056468402680eb009604d41128497004101368478033005e00ac03280d104420e940a54033801200cc0ed83910a22064c6d280c700ca1844198804d167e05bc59a8bf5179204ac0f1404d988218ac9bf879516b62d8c52c804388fa0512019c03300ca00ac0688511288600ba019c02f0a22510c01785111c2e0fa493d802b1e1200cc032802f037e1224088802b0a22195c3f58eb30c5213040468d17030500ce015802f0a22182417f810923ba46841018e1707d249ec31486a50fce1304105808c805f00ac0328695001200bc2888e17071622f41048657054d00be0178005006500be083802f00da00ce0328c3f170e0132017c065005600bc0048123270e2e1c61f814d21de17ac2f686130066479c17c85f716be) (ReplayFast.packedGroup 6 0x5ce2ca815482e3076c1c892e282df02e4182416d818a03c41a980b4811f0024047409f9f0e3dec2678f1e811f0094047809f011902e617982f1017101e61ee807c801b003403c416b801a3afa017c00d005d0126006804882d300341034167801a1a120b2c00d03890586006824e82bb003458140f9801a03e20a9c00d02a5055e00681c882ab003411b4151801a4fe201ec00d0079053e0068e1a829b00347d3414b801a4a6a0a3c00d1a71050e0068e54827f00343584139801a172a09bc00d05c503ce00680f2826b00349f7412f801a4d5a091c00d104d0486006886e823b003449d4117801a245208ac00d193904460068be8821b00345c5410b801a32c2084c00d1949041e0068a548207003454c4101801a2ad207fc00d158903de0068a6681e300345fb40ef801a2d0a075c00d16b1039e0068b9681cb00345db40e3801a2e9a06fc00d177503760068cfe81b3003460640d1801a3452064c00d18bd031e0068d02818b003466d40bf801a30ba05ec00d16e502ee0068c5a817300345e540b5801a30e2058c00d16d902be0068a84815b003456440ab801a2c82054c00d15bd029e0068af4814b003453b40a3801a2cba037c00d154501b60068cd6803300344874013801a028c7dd8cd31766004c002806d0e5e23e2009c00d01463eec62b82f30026344c67d8009183601bc00c8619015222548fe82150b2609d2051c00d0146001467d8125014a06cc05440a5801a2ecc0098d13063a32ba051c00d011a2b0462b80131a26343ca2980a719f501b6006801327160d6c6874019801a004c6898d0f2676049415b82368027003462b800d0146004c0368d0e80270034560801919f6004c00e92770e92053c5d94013801a028c0048c1b059a004c00c8cfb158225845d9806d23a2343c1eb814f065a1c845a88c3b195e03ac1d084a926fa13aa051c00d0012306c30f82f30c762b046698fbb11f211dc2b1872b042a0b943324019801a2b0400c801d011a315c0c6945319a63eec01188f90e561ba43d48652813b0e740b0409b88fe0072033ccd500ce336204ac627117902269939342801b00240064087923e0072042c4d7003901f6915801c806f036401b40799f4e35140958dcf1f7501be60d8c5706a6344a020c44502e100fe00c801c805f187c53b401785da508a006c62900de00340468017052601b4015c0051511005e0378079001a005c015932d066200fc0178c1c807f00340378ae1001a01e403783310056203c3cf87590f0e0d3c8f78447265a00148fe91ef05d20dcc38981d709fa3022015c017112a0854198802b101e4a443cb858b0dae1cb45b08f5714b100ae00b8bf916de29e42c58de0801b003403c809d002e2022006c06f24f61444020800d0d2a00ac00b851101c500ae10e802b007e0042006c04100de1444015927b0c5201f40c9800d0742087400a80170c4e026a03ec079002e01f41988c2117f22dbc53c858f1bc101f6020807900fa183431587970e5a0cc459f8bf511b604ac1c885cd006300c400e407d8c1a18d4198937f16c22964095807d0b9a007203ec51105e901061988079024a010400b807d15fe4a445fc8bb917d501f6020801700fa01e4092808517f22dbc2c78569072200c4366936b26fd0216407879f2522163c5b0873f16c9010603e927b00de0b3431481250082030c04289d1135a005c228858f242e0ab2020c07908d62bfc9488aff002e2dbc6078beb00820d1c53c80971a36380a03ed27b00f201bc1668125063e005c19893c7184218d4315879700fa030c57f877680fb0cc410d8c0a80f304942a7854906320534314808d1b4a01bc0028afd00d2378a037c08f00de4b3c00b82b10c1a0534315879d0eca1e5c00f80e50b3e0b6c3c3830b0d6e2b2a037c01f024a01bc2a480e480df005c158860d003e0494315879d0f2a199c39b806f00f201f4130801d27ba039203ec62900ba1f7c00b807d064e189c37080ba80fb2b9c00b82b1003e049422480e480f3007c0fd406f802e0ac4306862b0f3e0494037873f02e501be00b82b10c1a18ac3cb872d024a00149c48ae700de00c41c8911880e703342c040718dfe15aa032c545024901262cd823680771134092401d80120074039807900e6007401d801d00e601c46508065173a163c6018aab052632f40958c4300fa04340118ddb05e21e248308305042a46ec11b804919d501f62c782f11e06224c8308ceb05aa0c12038c073003a2e7455580650b8a0ffc04b807d19c2113c6ed846b0efa0e446218b9d22de107c0388ceb050a38e203ec01d00e601f45ce407f82d2049203ec01d00e601f465e9453007501f6092801d00e62aac032812b02d20e5438e872f1c6901ce00b810d00ca049430686350a9e0cc49bf8b6280cb00740328c0319da0bc45ce807300fa01b40868c43112633ac034807880fb01cc00e8b9d180601f4086807923fa01a42c98ceb046a310a03ec0c719d608dc285818680e700740028ce1155632840f28073197a376c2d5812480e700146708b9d194201b4086831d0249019600b810d00e605bc198800514de2fec5b1806517bd01ce0b78017021a183431a8073066205345b18dc917fd01ce0ab80698a22510c0194065824a18d42c8844b0efa0ca4948401d80ca18cc00e84bf059a009450d40658c66007425f84b90242))) (q (q (ReplayFast.packedGroup 6 0x3dc2888477091e1cac0a2803f032e0b0200cc05500f201bc00c802100d606dc01c863b00ee113c3c886e90f1241843c7866700460e0c3bf84e909ca077c418864f0ca603c42c9834f0bae39440c3801f034636e41554079836e00e431d805505e6008c23b923525c20e44329916f069e004c8ad80f680ef04540c7812880d7023c02a806d08ee00e431d81b725c203fa02ac05508fa00842708039036e023c1ba80ff0692040a02ac039004213d431d81b7011e01543c4906100d6043407b80e501e604840e982ab0012030400f809104521e0c04d84f50c7611ac3bf838303b2069427291b7030e01f4042915d1b720c348c683d707621c1413185d71dfa100c318406b807218ec0db808f004213d402a878920c208a43aa8077020601ac15581a9028e13f2035c1b7007218ec3c886e9053201ac8d74077836e00e431d808f004213d402a878920c208a43c1809701fe113c0e982ab042a0a742eb91bb02e6004a02ac039011a008427a81b7011e08a438580550216040c03b8119010e0e440a3803b02a9015631d926d0e3e026c23a84f500aa03fc03b8119010e0e440a3841280ef18ec31f869f035e01ae0c5807c80ab026c27a81d323aa00041eb81310492066201dc26d00ca0722010c08f0042042c06e803f00720bcc23e80e501fe025c0c688dd001a06bc00981450d2d00860108077059a03a4006803f002600e4a29803b021a03dc07383dd031a0154836403b8072004c03c803b00d61dd43b9869f0e421d9c123805500dd01e60818083022901de01c80090042004c0db810901c64f4406c828500ee05cc0808097016e0a9436086bd20c21ba43b582ab235e15bc0b5818b00f102de04b8013050a085418180b705ae50b436482a31c66000435e830d0ed637fc2b7856d231a0414284852100f239fa05bc37303ae05540d89309044d01de010801300720d3ca1286ef0ee2010a035c0130072010e11381548043010c035851124f600fc16680e90012008405b9453033a04340738edd01ee008c03b80551d6612ba03bc0231ae641340c0812280d7010c01c803f059a03a4a29802302aa144493d8021016e067476e8eb3121601dc13683ab0205010e01c810901c6040404b819500d6010c38c419581c604240808097011e0d1c0ca8155076e01fa0afc147017f019492a407f88d6051c1368e4680d700ec12891d307220f5c1ee801322a2076c8e691e4807301fc05f80bd011e02ec16680e9007200b40069453007611f405a805509221cc438f8251015d00e601c81b7017e023c05d92470e4201fc05e80af18760f74035801280ff00e4047803f017602f401680bf02261c840578c3b07ae01fc05a809b010900e631b8013068e02bc01c808f017602fc31c803f005a113c0af41d38f4e1c8408c809b09460e440a3840b07ae02120e6c0230c9d06de047814282b713b40ad41a7840a00ec05541718f124184182821502e1064e2e78000831f04540958102808301040624189818202920b4cd511d86011c75a4167811e005c0c493e882c705440f140a7860a007c17880a682bb133c6d18d95032636b20a7c1550c3605261368d6280b3055402c801280ef00fc23e8155001a05241ff80768293063404b81450d2e06ba03bc01128a600ec03281488093012403b406b8f1e46ec38f821518762f9c0354139815e04ac05a412d87ba05a202cc13700b1048e0d08608823f110c3d0411781c6060c0724111840a166c075410f827e04a2060c0b1012e0442049c0df0b1e034201cc0390179018e08786088073025c05f400d82c60034017c953002100360e78139007200340958831005e02bc1798123025a047c01f8639011e052c0a681d303d20734081834f007601548a1874f0e621cac38f86e90816104c9f18e5107b20dec049818f04fe0a0c1074039801a010409580af0c6a073c0a681d30c7e1bcc03180130072053a031c1cf029a074c31a863f0de600240b083531ab2186413e80631259010609580ac801b073c0ae814d03a6045c062863500de010417482d7016a059c0d3800d018240aa0b3c1cf029a074c31a863f0de61e340a7c00902c100360a6926704fa1fac006411782ba010417381cf00de045c09c8119007e008c05b819d11aa48540f4814f01420eaa020c1cf00de04e40a68119129e0d3c05a81ef011e00fc011883106ce3a640ce818d0dde1c7c94c81e90c9e111c117924b1dde04540b3804104a222fc0db8e1283df073c05a814d03a60314002814b001205840f6c0491cdd074e2c78005029502de06580b703a507a601192990fce194c22e889c82bb073c02e8953003e041e0ae8106839f367c0e741e783ce016c0dd8d7c83cf35d40268f3283cb002401541e3815602a43be810683c3026c24f41d580ca06d410240c789da138406341d383ea20640e641cfa8a602320e6c6531752008a0e5c197033506562db81950e5104961e8812483930f3c09241c587aa04920dec3bb024906ee1e08124836f0efc09241b58a9a04920d9c3c7024906b61e5812483570e5c09241a1899a12220cfc4cd07f50676266819c803b136400e419b89b600720ccc4dd0039065e1f7801c832b0fc400e40c181960302061d27b0185064e00f910c83230e7c1114153811e22520a4c15302490306060814883130ba411041878c760e320c1c4510249) (ReplayFast.packedGroup 6 0x10f434982dd1b9a4604066842500e6084c120819b0c5e4e3c2fe81590a3e16f4816802300ae22bc35084cf0052011c78d852f1e5100a6457804f038e027c06d82b301a5008e001862f0c16003c0ad820d08fa008c6b191430e5641ac39b84d101ae12cc0ae8141008e1fd46c48c108037001400d80290279009e2bf8e1e8047001466781d117e20ddc619401d84ee08b49be40198306344200bc02f000500562738148800b001400583a107bd00160018633001612f46cf8005203e002402e8afd1a6d004e00187f915f900160018633097a017400482cd00160e840028003001618cc89d84bd1b3e07e4008c371163900160018633097a002c9e2849b1b3e003c8f78004801f397c00140058dc6003c00880750c6a09b40028a2d14420e0c50140119d6a391c0d48f2e801f260c4c5898d1322096c4c4400ba622000a003c007009a06cc0dd8db0800f001c6dd81bd1b85001e02f805b1f85001651084e71461000e001802b000a002c174808f000e3e3a005c08d0016003c1498018801f0014008800b07422384642937d043e00542758009012a003a008c007000604dc009863702aa04bc01e815f04d60372003c1cf0015000e04680050016030c0058007076a005c00894530012005c0a3801902aa000c03280d101ba050c6314003802e051c2358007076a00140aa800305ae0b9c0a180a104da01fc00e8d2323690076072810b012e03fa001c0190c4e005c0a3846b000e0ed40aa801d019a032c28883470006400c136807f1ee60624188830b1dfa3ecc298940d00c5007600b800b000e00646af801d00460dcc8aa87eb21d201f43d091e48047001400383b5002207c40f5817d019e03b42b58278803b00140058007076a005c00c8d5f002200740f881eb019e008c0f084eb02ee03b2011c0190f421ae200ec01706e600648aa800b0fd645bc8f290e91bd100460aa8011099211ac0a3826d1fad005e002801903c9001e0058517000e090c0c8400787da00640048094800b008c0168005002e0074003804b1ade46844149443001500760168005001600740288680803b00b40118005002f007c05480eb015603bc0a8859118c5001e0038023005a002c09f8031072200143848163074e147c8dd8515002e36740e04007805a002c01883a70e1250fc8d0851b220e02cc00393e70fd6022c08f91cb00f9001e016800b004604fc0038709000a005c9f4800b0e1250fc0028027013600741b8918d02c9009e013801280633f940054027833e031c7f5812d1f49001e00281550016001c38480331fc9001e0058005004e00c40038f4b0a4a00ce1c881b502c500c6005802700f650fc00284eb0a2a06d47918162805b008c01691bb0b7604dc75c815503aa09b47f3402d8046423c1da802b003e05540ea811101f2069c7f381c31fb500ae00582930119008e005801928860e8430185fd01121492005c00b006602f2005c033015e02d400580230be6158a011c033006204e41ad9061001205ba005c033016a04e4005802305520322011c033042a00fc016803100160064011809d03060554032864f0b2645dc0159254807f01040068033001600fc05a86390251010601980b50016003408740338062002c019804300820024022804901590116005863b0066010c0048041008a04a40b64045801618ec179803300861e443748e9927c6062c02a8045284a072c00940558c76002c3c886e91ca20bcc31f86db0066010c1828215008a509414c8013068e064c0ed4045801604a40734043801a05aa020c019008207a4005863b0f4e1a743c886e920d602340ac803303a20474080847920fe1bf40c68e991dca13540dc82b523b210c406a4041801618ec019803f02520742019c00b0c7600c417985c5008a00cc062804102e204d402c4033808a18ec00587770f6e010c0048032808700240188043001601260f680a48087002c31d80310f1e1dc400480490026165c737804301610126179863b001604ac0b84045804618ec00580310c9e164c0aa8183017d00ce01880c5009203c2018c03100aa47f42c98045043e4cb40028215011e002c019801302aa23ac0b3850b023602e40348305029a010409c823902c101a609f86d880ab00c40228215011e002c09f86d900a9011600f803102a6028c23b8031011e03ac31a800b020e479a018c0bb00da18ec00587a70e66052c47c402b8c7200fc260826d1a49002e005801f001206dc0a180310b2200ac0554031803e002401580a880430114324400b8016004c2c58021011e037c01880e301ce03dc91c800902ad008600580130b16008407240318016004c2c58021000a0392005c5110a3a0084034806d00d600c493d8391209e1cac835806f07ae0fa417792cd01a2008c0e686530a0a002c046406f8a220084034839100da413c3958737073a00c46f28029034202640aa802304da14a404940318a2200c2035c02100d201b4288806b0063065c2c1827d00620e44827872b0dd2072c0c591af017501ae010806900da020406e84e1029d01a603481bf076a0014260808f0a22002400f862701f2041c0c240558012007c08380a6804305542c7802109ea17140a185870026045c2888d1101be008c759814d037e3774260826d1d6d00e6827855d007500862c780e3001a163c05e8587002617140a18f2d01ce)) (q (ReplayFast.packedGroup 5 0x1cac39b801b02fe050401086cb042a0072010c009002e17e417886ad0969006e001801304820034002801703a20044000800709261cac39b80090c5e182c007882102b20b3c00d83b504ee079c10a8f1701c21b2c07d85f905e21ab471d84b4800f00141c881b300be001c7798d568023004c120800d00120084008801b04ee085401380298722002a013c00f0026005c1208821000a074400680250012124c365873105e21c34603803b1815004600881691d8635449e281ad1d6100860108025804a000a010c061002e009c39880210e1a33cc005826d07220492013c013002e00140e88241001a23e2010c00f002e1cc4397870d003e019413681c4803f33dc5d0863506b50006001863302ea00240028017003e18bc2fe800b072200040c181d109261cd436d851f042a4f441824001800618cc0bd8175003e004c22391ef00164f1402983910c5e182c331800102b2002400280170482003c01081d11042302c6798d01174a11dc24982f104da18d493587330ac6358c7338e871d7614ac293829d053210ac278830d057e0352010c0210015008e178930d0d950086001801f0c5e182c2fe8009000a003c1c893c5004230645fa8e670622147c92b8e96804323e423b872b004609b460980211a15008e6b184f71d0d007e0018013048200340c1844700120014007862f0bfa182c00f83730bce0d3c869857b00461924093915509ce1edc3dc827d0f5e1cb439d8027209e06f4949401f8026090400681830606002400282e9205a119400f812b17ea0dac01a401f8026090400681830046139c18180091dc629d2009c05d0006007c002800f005a004c5948b31003200c2009c003005a007c007802911f24a84012801314ae293c68882048053000c395873708ee00b4014861f060e007c0ac800f004204cc13684b5062200bc018c025040900be23b872b0e6e09b425884e509d21cb43aa87310eca1c340328183007615040e284fd0356167401b40218e6e40242738020805b000c014861f003e00144a9800f167a00340e88b4504da11dc247872b20121cdc25a8025061a4a5c10240298006007c4a9813b003e003c002800915d22bdc5778a41057a139c1368d612541008e007800519b204ac563400d801a003c00281d102562082009c00d000a08140c18a8c80230024001802301ea18cc27f8029002611c40668d1902fa0042015c00521f60742009c003000a18cc261817d002500a60018025000618cc011801f001e2b3c00284ff01ea075c223847108d610fc169865d21f607447af8a4c8047000c0128003005e000c007800508d642640058391083610540048d7906e6) (q (ReplayFast.packedGroup 4 0x400b8005271d000600b8005000e074400780250002075c004800b17ea336401088de8017005c002800703a200040eb8025001e00640c18b99199e00ac032826d00364efa003c0030c5e17f4003800103ae002c0018477002a004c319800102f2005c120800f001a123c397801f15b6004200ac003002618bc2fe8001000e075c0128009002e0904007800b1042302c17882868017139c27d81dd0ea9001e00180250012003c31785fd00160e440038ac700463082003c00300164f141c880130c6600040bc80170482003c003800d19ee0046032826d1d75001e00081d7030614f40084001805200740028015004a004c0078b9519b2332c00384e701fa3344013800100121444996807104f20b846ec4027800a003c66c84e7199600245fa861d0fe200861a98c36803b001c0c18015000a003c01280191732333c032826d00761c2c3bb80670037242c69340198306001400c8c630b1e2e4200ac003000e0094007862f0c16006c0088ab9002a2b1a008c183001e413c01c8733157a0044531401b8006001c00d862f0c160094004800f11b61b2c396872f0be60bc43aa801d03060d6c27c84e716dd007661080151825006e00182151195004631a8112800f000c0098009000a005c120800f001a0744410862f0c16004400080070926) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31371 : (runProg 6 (evenMask 217) (s31371,get4 s31371 0) p31371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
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
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h43 h44 h46 h64 h94 h96 h100 h107 h111 h114 h115 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s31371 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4041,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),Z4852,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z5485,Z1925,Z1925⟩,⟨(R u121 Z2957 121),Z6906,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4324 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1027,(R (R Z4975 u78 78) u93 93),Z1027,Z1027⟩,⟨(R u121 Z2117 121),(R Z5691 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3390,Z7068,Z3390,Z3390⟩⟩,⟨⟨(R u1 Z398 1),Z4548,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z5113 u93 93),(R u28 (R u26 Z1291 26) 28),(R u28 (R u26 Z1291 26) 28)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z5851,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,⟨Z3635,(R Z7275 u111 111),Z3635,Z3635⟩⟩,⟨⟨Z594,(R (R Z4739 u78 78) u100 100),Z594,Z594⟩,⟨(R u65 Z1694 65),(R (R Z5257 u86 86) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6794,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3826,(R Z7625 u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4096 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R Z4884 u115 115),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5507,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z3045 121),(R Z6944 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4358,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1098 u30 30),(R Z5018 u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2186 u122 122),Z5730,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3469,Z7120,Z3469,Z3469⟩⟩,⟨⟨(R u26 Z452 26),Z4636,(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1387,Z5146,Z1387,Z1387⟩,⟨(R (R (R u114 Z2610 114) u116 116) u122 122),(R Z6615 u44 44),(R (R (R u114 Z2610 114) u116 116) u122 122),(R (R (R u114 Z2610 114) u116 116) u122 122)⟩,⟨Z3677,Z7334,Z3677,Z3677⟩⟩,⟨⟨(R Z651 u93 93),Z4761,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u114 Z1755 114),(R (R Z5293 u86 86) u115 115),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2839,Z6823,Z2839,Z2839⟩,⟨Z3866,Z7681,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4164,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z970,(R Z4906 u78 78),Z970,Z970⟩,⟨(R u71 Z2016 71),(R Z5563 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3211,(R Z6988 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4403 u93 93) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R Z5052 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5769 u115 115),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3530,(R Z7163 u44 44),Z3530,Z3530⟩⟩,⟨⟨Z493,Z4668,Z493,Z493⟩,⟨Z1461,Z5175,Z1461,Z1461⟩,⟨Z2638,Z6726,Z2638,Z2638⟩,⟨Z3733,(R Z7498 u111 111),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z720 7),(R Z4782 u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1824,(R Z5423 u93 93),Z1824,Z1824⟩,⟨(R Z2876 u115 115),(R Z6866 u111 111),(R Z2876 u115 115),(R Z2876 u115 115)⟩,⟨Z3914,(R Z7799 u44 44),Z3914,Z3914⟩⟩⟩,⟨⟨⟨Z141,(R Z4216 u86 86),Z141,Z141⟩,⟨Z986,(R (R Z4930 u78 78) u86 86),Z986,Z986⟩,⟨Z2064,(R (R Z5658 u100 100) u115 115),Z2064,Z2064⟩,⟨Z3325,Z7041,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4496 u100 100) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u96 Z1213 96),(R Z5072 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u43 Z2402 43),Z5821,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3583,Z7206,Z3583,Z3583⟩⟩,⟨⟨(R u28 Z552 28),Z4716,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 Z1585 96),(R Z5212 u86 86),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2722,Z6755,Z2722,Z2722⟩,⟨Z3786,(R Z7585 u111 111),Z3786,Z3786⟩⟩,⟨⟨(R Z779 u32 32),(R Z4819 u93 93),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1893,Z5457,Z1893,Z1893⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6888,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨(R Z4002 u100 100),(R Z7829 u44 44),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4046,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z4857,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,Z5490,Z1937,Z1937⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6912,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4332,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R (R Z4991 u78 78) u100 100),Z1046,Z1046⟩,⟨(R Z2131 u107 107),(R (R Z5700 u100 100) u115 115),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3425,Z7077,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z421 65),Z4564,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1342 28),(R Z5130 u100 100),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2507,(R Z5866 u115 115),Z2507,Z2507⟩,⟨Z3651,(R Z7285 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R Z598 u92 92),(R Z4744 u78 78),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1701 65),(R Z5265 u86 86),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2780 62),Z6806,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3833,(R Z7631 u111 111),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4114 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,Z4888,Z940,Z940⟩,⟨(R u7 Z1984 7),(R (R Z5530 u93 93) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z6959,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z305 7),Z4364,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1129,(R (R Z5031 u78 78) u115 115),Z1129,Z1129⟩,⟨(R u43 Z2204 43),(R Z5744 u115 115),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3473,Z7138,Z3473,Z3473⟩⟩,⟨⟨Z458,Z4644,Z458,Z458⟩,⟨(R Z1391 u92 92),(R Z5152 u115 115),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2616,(R Z6675 u44 44),Z2616,Z2616⟩,⟨Z3696,Z7382,Z3696,Z3696⟩⟩,⟨⟨Z663,Z4766,Z663,Z663⟩,⟨(R Z1760 u100 100),(R Z5297 u86 86),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2850,(R Z6835 u44 44),Z2850,Z2850⟩,⟨Z3875,(R Z7715 u111 111),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4176,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z974,(R Z4911 u78 78),Z974,Z974⟩,⟨Z2035,(R Z5568 u93 93),Z2035,Z2035⟩,⟨(R Z3234 u64 64),(R Z7018 u44 44),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4411 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5056 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2293 u100 100) u107 107),Z5773,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3545,(R (R Z7170 u111 111) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z522,(R Z4695 u115 115),Z522,Z522⟩,⟨(R Z1471 u30 30),(R Z5184 u115 115),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2674,Z6739,Z2674,Z2674⟩,⟨Z3739,Z7511,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z733 71),Z4802,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1831,(R Z5428 u93 93),Z1831,Z1831⟩,⟨Z2884,(R Z6872 u116 116),Z2884,Z2884⟩,⟨(R Z3975 u78 78),(R Z7810 u116 116),(R Z3975 u78 78),(R Z3975 u78 78)⟩⟩⟩,⟨⟨⟨Z164,(R Z4240 u86 86),Z164,Z164⟩,⟨(R u28 Z990 28),(R (R Z4952 u78 78) u93 93),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2076,(R (R Z5667 u100 100) u115 115),Z2076,Z2076⟩,⟨Z3337,Z7047,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z363 71),(R Z4503 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u96 Z1226 96),Z5092,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u43 Z2408 43),(R Z5831 u115 115),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3589,Z7226,Z3589,Z3589⟩⟩,⟨⟨(R u28 Z560 28),Z4722,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1605 u93 93),(R Z5218 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2738,(R Z6761 u111 111),Z2738,Z2738⟩,⟨Z3800,(R Z7602 u111 111),Z3800,Z3800⟩⟩,⟨⟨(R Z784 u32 32),(R Z4824 u93 93),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1900,Z5462,Z1900,Z1900⟩,⟨(R u57 Z2938 57),Z6893,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4011,(R Z7833 u44 44),Z4011,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4062 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4865,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1949 u46 46),(R Z5499 u115 115),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6924,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z262,Z4342,Z262,Z262⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R Z4997 u78 78) u100 100) u115 115),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5704 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3443,Z7088,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z428 65),Z4582,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1349 28),(R Z5135 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z5870,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3663,Z7294,Z3663,Z3663⟩⟩,⟨⟨Z620,(R Z4750 u78 78),Z620,Z620⟩,⟨Z1712,(R (R Z5272 u86 86) u115 115),Z1712,Z1712⟩,⟨(R u62 Z2792 62),Z6812,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3840,Z7653,Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z35,(R Z4120 u78 78),Z35,Z35⟩,⟨Z944,(R Z4897 u115 115),Z944,Z944⟩,⟨(R u7 Z1992 7),(R Z5544 u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6970,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4375 u93 93) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5038 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u43 Z2210 43) u44 44),Z5750,(R (R u43 Z2210 43) u44 44),(R (R u43 Z2210 43) u44 44)⟩,⟨Z3503,Z7147,Z3503,Z3503⟩⟩,⟨⟨Z470,(R Z4654 u115 115),Z470,Z470⟩,⟨(R u28 (R u26 Z1398 26) 28),Z5156,(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨Z2621,Z6715,Z2621,Z2621⟩,⟨Z3712,(R Z7470 u44 44),Z3712,Z3712⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4772 u86 86) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5307 u86 86),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2855,Z6856,Z2855,Z2855⟩,⟨Z3879,(R Z7732 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4182,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z978 28),(R Z4917 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2047,(R (R Z5578 u93 93) u115 115),Z2047,Z2047⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7025 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z334,(R Z4418 u93 93),Z334,Z334⟩,⟨(R u71 Z1174 71),(R Z5062 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2316 u46 46),Z5783,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3550,(R Z7185 u111 111),Z3550,Z3550⟩⟩,⟨⟨(R Z541 u107 107),(R Z4702 u115 115),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1565,Z5188,Z1565,Z1565⟩,⟨Z2684,Z6743,Z2684,Z2684⟩,⟨Z3756,Z7541,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z745 71),(R Z4808 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1840 u44 44),(R Z5446 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2897,(R (R Z6878 u44 44) u111 111),Z2897,Z2897⟩,⟨(R Z3982 u86 86),(R Z7819 u44 44),(R Z3982 u86 86),(R Z3982 u86 86)⟩⟩⟩,⟨⟨⟨Z188,(R Z4247 u86 86),Z188,Z188⟩,⟨Z1008,(R Z4959 u78 78),Z1008,Z1008⟩,⟨(R Z2081 u100 100),(R Z5671 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3357,(R Z7051 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z367 71),(R Z4507 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5098,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u43 Z2420 43),Z5837,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3595,(R Z7262 u111 111),Z3595,Z3595⟩⟩,⟨⟨Z577,Z4729,Z577,Z577⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R Z5231 u86 86) u93 93),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2744,Z6767,Z2744,Z2744⟩,⟨Z3806,Z7612,Z3806,Z3806⟩⟩,⟨⟨(R u96 Z801 96),(R Z4842 u100 100),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1911,(R Z5468 u115 115),Z1911,Z1911⟩,⟨(R u57 Z2943 57),(R Z6897 u44 44),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z4022,(R (R Z7844 u44 44) u116 116),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4068 u78 78) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z875 26),(R Z4878 u115 115),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1957,Z5503,Z1957,Z1957⟩,⟨(R u57 Z3031 57),Z6933,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z268,Z4354,Z268,Z268⟩,⟨Z1082,(R Z5010 u78 78),Z1082,Z1082⟩,⟨Z2171,Z5713,Z2171,Z2171⟩,⟨Z3452,Z7110,Z3452,Z3452⟩⟩,⟨⟨Z440,Z4587,Z440,Z440⟩,⟨Z1381,Z5141,Z1381,Z1381⟩,⟨(R u121 Z2551 121),Z6031,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3671,Z7320,Z3671,Z3671⟩⟩,⟨⟨Z638,(R Z4756 u100 100),Z638,Z638⟩,⟨(R Z1735 u50 50),(R Z5276 u86 86),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2829,Z6817,Z2829,Z2829⟩,⟨Z3860,(R Z7670 u111 111),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4136 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u115 115),Z4901,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u7 Z1997 7),(R Z5549 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6977,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4391 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R (R Z5048 u78 78) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2280,(R Z5763 u115 115),Z2280,Z2280⟩,⟨Z3521,(R Z7155 u111 111),Z3521,Z3521⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4663,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1410 26) 28),Z5170,(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2633,Z6720,Z2633,Z2633⟩,⟨Z3718,(R Z7481 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z713 7),(R Z4777 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5311 u86 86),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2866,(R Z6860 u111 111),Z2866,Z2866⟩,⟨Z3883,(R Z7789 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4196 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,(R (R Z4922 u78 78) u86 86),Z982,Z982⟩,⟨Z2053,(R Z5583 u93 93),Z2053,Z2053⟩,⟨Z3318,(R Z7036 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),(R Z4484 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1195,(R (R Z5068 u86 86) u115 115),Z1195,Z1195⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z5787,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3566,(R Z7200 u116 116),Z3566,Z3566⟩⟩,⟨⟨Z546,(R Z4707 u115 115),Z546,Z546⟩,⟨(R Z1577 u32 32),Z5192,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2689 u50 50),Z6748,(R Z2689 u50 50),(R Z2689 u50 50)⟩,⟨Z3762,Z7569,Z3762,Z3762⟩⟩,⟨⟨Z762,Z4812,Z762,Z762⟩,⟨Z1873,(R Z5451 u100 100),Z1873,Z1873⟩,⟨(R Z2903 u64 64),Z6884,(R Z2903 u64 64),(R Z2903 u64 64)⟩,⟨Z3992,(R Z7824 u111 111),Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z4314 u93 93),(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z4965 u78 78),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u57 Z2089 57),(R Z5685 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,Z7061,Z3384,Z3384⟩⟩,⟨⟨Z386,(R Z4535 u115 115),Z386,Z386⟩,⟨(R u57 Z1254 57),(R (R Z5103 u93 93) u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5847,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3610,Z7267,Z3610,Z3610⟩⟩,⟨⟨Z585,(R Z4733 u78 78),Z585,Z585⟩,⟨(R u1 Z1672 1),(R (R (R Z5253 u86 86) u100 100) u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2761,(R Z6789 u44 44),Z2761,Z2761⟩,⟨Z3822,(R Z7616 u116 116),Z3822,Z3822⟩⟩,⟨⟨(R Z806 u78 78),(R Z4847 u100 100),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1921,Z5472,Z1921,Z1921⟩,⟨(R u57 Z2947 57),Z6901,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4031 u115 115),(R (R Z7851 u44 44) u116 116),(R Z4031 u115 115),(R Z4031 u115 115)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4042,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4854 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1927,Z5486,Z1927,Z1927⟩,⟨(R u121 Z2961 121),Z6909,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4328,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1028,(R (R Z4976 u78 78) u93 93),Z1028,Z1028⟩,⟨(R u121 Z2119 121),(R Z5692 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,Z7069,Z3413,Z3413⟩⟩,⟨⟨(R u1 Z404 1),Z4551,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 (R u26 Z1302 26) 28),(R Z5114 u93 93),(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z5852,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,⟨Z3642,(R Z7276 u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z595 u92 92),(R Z4740 u78 78),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1695 65),(R Z5258 u86 86),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6795,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3827,(R (R Z7627 u44 44) u111 111),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4103 u78 78) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z917,Z4885,Z917,Z917⟩,⟨(R (R Z1976 u110 110) u118 118),Z5508,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u121 Z3048 121),Z6947,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4359,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1100 u30 30),(R Z5019 u78 78),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5735,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3470,Z7121,Z3470,Z3470⟩⟩,⟨⟨Z453,Z4637,Z453,Z453⟩,⟨(R Z1388 u92 92),Z5147,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6635,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,⟨Z3689,(R Z7340 u111 111),Z3689,Z3689⟩⟩,⟨⟨Z653,(R Z4763 u115 115),Z653,Z653⟩,⟨Z1756,(R Z5294 u86 86),Z1756,Z1756⟩,⟨Z2842,(R Z6826 u111 111),Z2842,Z2842⟩,⟨Z3868,(R (R Z7682 u44 44) u111 111),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4170 u115 115),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,(R (R Z4907 u78 78) u93 93),Z971,Z971⟩,⟨(R u71 Z2019 71),(R Z5564 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,Z7011,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4404 u93 93) u115 115),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z5053 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2290 u100 100) u107 107),Z5770,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3531,(R Z7165 u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u43 Z503 43),Z4670,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1464,Z5176,Z1464,Z1464⟩,⟨Z2671,Z6731,Z2671,Z2671⟩,⟨Z3735,(R Z7499 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z722 7),(R Z4783 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,(R Z5424 u93 93),Z1825,Z1825⟩,⟨(R Z2877 u115 115),(R Z6867 u116 116),(R Z2877 u115 115),(R Z2877 u115 115)⟩,⟨Z3966,(R Z7801 u116 116),Z3966,Z3966⟩⟩⟩,⟨⟨⟨Z156,(R Z4224 u86 86),Z156,Z156⟩,⟨(R u28 Z987 28),(R (R (R Z4932 u78 78) u86 86) u115 115),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2070,(R Z5660 u100 100),Z2070,Z2070⟩,⟨Z3326,Z7042,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z344 7),(R Z4500 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1215,(R Z5088 u93 93),Z1215,Z1215⟩,⟨Z2404,Z5822,Z2404,Z2404⟩,⟨Z3585,(R Z7212 u111 111),Z3585,Z3585⟩⟩,⟨⟨(R u28 Z554 28),Z4719,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u96 Z1586 96),(R Z5214 u86 86),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2729,Z6757,Z2729,Z2729⟩,⟨Z3787,(R Z7586 u116 116),Z3787,Z3787⟩⟩,⟨⟨Z780,(R (R Z4821 u93 93) u115 115),Z780,Z780⟩,⟨Z1894,(R Z5459 u115 115),Z1894,Z1894⟩,⟨(R (R Z2927 u116 116) u118 118),Z6889,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,⟨Z4007,(R (R Z7830 u111 111) u116 116),Z4007,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4048,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z4858,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1945 u46 46),Z5491,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3018,Z6918,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4338,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,(R (R Z4992 u78 78) u100 100),Z1049,Z1049⟩,⟨Z2136,(R (R Z5701 u100 100) u115 115),Z2136,Z2136⟩,⟨Z3427,(R Z7078 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z422 65),(R Z4571 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1346 28),(R Z5131 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u57 Z2518 57),(R Z5867 u115 115),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3653,(R (R Z7287 u44 44) u111 111),Z3653,Z3653⟩⟩,⟨⟨Z599,(R (R Z4746 u78 78) u115 115),Z599,Z599⟩,⟨(R u65 Z1703 65),(R Z5266 u86 86),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2781 62),Z6807,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3835,(R Z7632 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4115 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R Z4894 u115 115),Z941,Z941⟩,⟨(R u7 Z1986 7),(R (R Z5531 u93 93) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6964,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4366,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z5034 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2206 43),(R Z5745 u115 115),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3498,(R Z7143 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u26 Z459 26),Z4645,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R Z1392 u92 92),Z5153,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2617,(R Z6683 u116 116),Z2617,Z2617⟩,⟨Z3707,(R (R Z7392 u44 44) u111 111),Z3707,Z3707⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4767,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u43 Z1770 43),(R (R Z5303 u86 86) u115 115),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2851,(R Z6837 u116 116),Z2851,Z2851⟩,⟨Z3876,(R (R Z7727 u44 44) u111 111),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4179,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z975 28),(R Z4913 u78 78),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2041,(R Z5569 u93 93),Z2041,Z2041⟩,⟨(R Z3235 u64 64),(R Z7019 u111 111),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4414 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R Z5058 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2294 u100 100),(R Z5780 u115 115),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3546,(R Z7172 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z525,(R Z4698 u115 115),Z525,Z525⟩,⟨(R Z1472 u30 30),(R Z5185 u115 115),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2675,Z6740,Z2675,Z2675⟩,⟨Z3741,(R Z7518 u44 44),Z3741,Z3741⟩⟩,⟨⟨(R u71 Z736 71),Z4803,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1834,(R Z5429 u93 93),Z1834,Z1834⟩,⟨Z2885,(R Z6874 u44 44),Z2885,Z2885⟩,⟨(R Z3976 u78 78),(R (R Z7813 u44 44) u116 116),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨Z165,(R Z4243 u86 86),Z165,Z165⟩,⟨Z997,(R (R Z4954 u78 78) u100 100),Z997,Z997⟩,⟨(R Z2077 u100 100),(R Z5668 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3351,Z7048,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z364 71),(R Z4504 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1227,Z5094,Z1227,Z1227⟩,⟨Z2411,Z5833,Z2411,Z2411⟩,⟨Z3591,Z7227,Z3591,Z3591⟩⟩,⟨⟨(R u28 Z563 28),Z4723,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5219 u86 86),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2740,(R Z6762 u116 116),Z2740,Z2740⟩,⟨Z3801,(R Z7603 u116 116),Z3801,Z3801⟩⟩,⟨⟨(R u96 Z790 96),(R Z4825 u93 93),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1902,Z5463,Z1902,Z1902⟩,⟨(R u57 Z2939 57),Z6894,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4018,(R (R Z7840 u111 111) u116 116),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4063 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z4866,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1950 u46 46),(R Z5500 u115 115),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z3022 57),Z6925,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z263,Z4344,Z263,Z263⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z4999 u78 78) u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5705 u100 100),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3445,Z7090,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z430 65),Z4583,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1358,(R Z5136 u100 100),Z1358,Z1358⟩,⟨(R u121 (R u114 Z2541 114) 121),Z5871,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3665,Z7299,Z3665,Z3665⟩⟩,⟨⟨Z621,(R Z4751 u86 86),Z621,Z621⟩,⟨Z1714,(R Z5273 u86 86),Z1714,Z1714⟩,⟨Z2825,(R Z6814 u44 44),Z2825,Z2825⟩,⟨Z3854,Z7659,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4124 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z945,Z4898,Z945,Z945⟩,⟨(R u7 Z1993 7),(R (R Z5546 u93 93) u115 115),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z6973,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4376 u93 93) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5039 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u43 Z2212 43) u44 44),Z5751,(R (R u43 Z2212 43) u44 44),(R (R u43 Z2212 43) u44 44)⟩,⟨Z3505,Z7152,Z3505,Z3505⟩⟩,⟨⟨Z481,(R Z4655 u115 115),Z481,Z481⟩,⟨(R u28 Z1403 28),Z5165,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2623,Z6716,Z2623,Z2623⟩,⟨Z3713,(R Z7472 u116 116),Z3713,Z3713⟩⟩,⟨⟨Z705,(R Z4773 u86 86),Z705,Z705⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5308 u86 86),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2859,Z6857,Z2859,Z2859⟩,⟨Z3880,Z7777,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4184,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z979 28),(R Z4918 u78 78),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2048,(R (R Z5579 u93 93) u115 115),Z2048,Z2048⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z7027 u44 44),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4419 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z5063 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2318 u46 46),Z5784,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3551,Z7197,Z3551,Z3551⟩⟩,⟨⟨(R Z543 u107 107),(R Z4703 u115 115),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1566,Z5189,Z1566,Z1566⟩,⟨Z2685,(R Z6744 u44 44),Z2685,Z2685⟩,⟨Z3758,(R (R Z7561 u44 44) u111 111),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z748 71),Z4809,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1842 u44 44),(R Z5447 u100 100),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2899 u64 64),(R (R Z6879 u44 44) u116 116),(R Z2899 u64 64),(R Z2899 u64 64)⟩,⟨(R Z3984 u86 86),(R Z7821 u116 116),(R Z3984 u86 86),(R Z3984 u86 86)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4248 u86 86),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1017 u92 92),(R (R Z4961 u78 78) u115 115),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z2082 u100 100),(R Z5680 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3359,Z7054,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z368 71),(R Z4508 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5099,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2425,(R Z5844 u115 115),Z2425,Z2425⟩,⟨Z3596,(R Z7263 u116 116),Z3596,Z3596⟩⟩,⟨⟨Z579,Z4730,Z579,Z579⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R Z5233 u86 86) u93 93),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2745,(R Z6776 u111 111),Z2745,Z2745⟩,⟨Z3808,Z7613,Z3808,Z3808⟩⟩,⟨⟨Z802,(R (R Z4844 u100 100) u115 115),Z802,Z802⟩,⟨Z1914,Z5469,Z1914,Z1914⟩,⟨(R u57 Z2944 57),(R Z6898 u111 111),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4023,(R (R Z7846 u111 111) u116 116),Z4023,Z4023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4076 u78 78) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z881 26),Z4880,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1963,Z5504,Z1963,Z1963⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6938,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z269,Z4355,Z269,Z269⟩,⟨Z1083,(R Z5013 u78 78),Z1083,Z1083⟩,⟨Z2177,Z5714,Z2177,Z2177⟩,⟨Z3454,Z7111,Z3454,Z3454⟩⟩,⟨⟨(R u26 Z446 26),Z4623,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1384,(R Z5143 u115 115),Z1384,Z1384⟩,⟨(R u114 Z2596 114),Z6083,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3672,Z7325,Z3672,Z3672⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4757,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1743,(R (R Z5287 u86 86) u115 115),Z1743,Z1743⟩,⟨Z2830,Z6818,Z2830,Z2830⟩,⟨Z3861,(R Z7671 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4142 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u115 115),Z4902,(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u71 Z2007 71),(R Z5550 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6978 u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4392 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R (R Z5049 u78 78) u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2281,Z5765,Z2281,Z2281⟩,⟨Z3524,(R Z7156 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R Z490 u90 90),Z4665,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R u28 Z1419 28) u32 32),Z5171,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2634,Z6723,Z2634,Z2634⟩,⟨Z3719,Z7489,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4779 u86 86) u115 115),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,(R Z5312 u86 86),Z1819,Z1819⟩,⟨(R Z2872 u115 115),(R Z6861 u116 116),(R Z2872 u115 115),(R Z2872 u115 115)⟩,⟨Z3884,(R (R Z7791 u44 44) u111 111),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4199 u86 86) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z983,(R (R (R Z4925 u78 78) u86 86) u100 100),Z983,Z983⟩,⟨Z2055,(R Z5584 u93 93),Z2055,Z2055⟩,⟨Z3319,Z7037,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),(R Z4486 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u32 32),(R Z5069 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),Z5788,(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3570,Z7202,Z3570,Z3570⟩⟩,⟨⟨Z547,Z4711,Z547,Z547⟩,⟨(R Z1578 u32 32),(R (R Z5208 u86 86) u93 93),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2690 u50 50),Z6749,(R Z2690 u50 50),(R Z2690 u50 50)⟩,⟨Z3763,(R Z7576 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z769,(R Z4815 u93 93),Z769,Z769⟩,⟨Z1876,(R Z5452 u100 100),Z1876,Z1876⟩,⟨(R Z2904 u64 64),Z6885,(R Z2904 u64 64),(R Z2904 u64 64)⟩,⟨(R Z3994 u93 93),(R Z7825 u116 116),(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨Z194,(R Z4315 u93 93),Z194,Z194⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R Z4969 u78 78) u93 93),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u57 Z2093 57),(R Z5686 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3385,(R Z7064 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z387,Z4540,Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5108 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5848,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3611,(R Z7270 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z587,(R (R Z4734 u78 78) u86 86),Z587,Z587⟩,⟨(R u1 Z1678 1),(R (R Z5254 u86 86) u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2764,(R Z6790 u111 111),Z2764,Z2764⟩,⟨Z3823,(R Z7621 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z811,(R Z4848 u100 100),Z811,Z811⟩,⟨Z1922,Z5481,Z1922,Z1922⟩,⟨(R (R u57 Z2948 57) u58 58),Z6902,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨(R Z4032 u115 115),(R (R Z7852 u111 111) u116 116),(R Z4032 u115 115),(R Z4032 u115 115)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4043,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),Z4855,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,Z5487,Z1928,Z1928⟩,⟨(R u121 Z2962 121),Z6910,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4330,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1032,(R (R Z4977 u78 78) u93 93),Z1032,Z1032⟩,⟨(R u121 Z2126 121),(R (R Z5698 u100 100) u115 115),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3415,Z7074,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z415 65),Z4559,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z5127 u100 100),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R Z5863 u115 115),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3645,Z7278,Z3645,Z3645⟩⟩,⟨⟨(R Z596 u92 92),(R Z4741 u78 78),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1698 65),(R Z5261 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2771 u125 125),(R Z6803 u111 111),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3829,(R (R Z7628 u44 44) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4108 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,Z4886,Z926,Z926⟩,⟨Z1977,(R (R Z5525 u93 93) u100 100),Z1977,Z1977⟩,⟨(R u121 Z3057 121),Z6952,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4360,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1101 u30 30),(R Z5020 u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5736,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3471,Z7123,Z3471,Z3471⟩⟩,⟨⟨(R u26 Z456 26),Z4642,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z1389 u92 92),Z5149,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),(R Z6639 u44 44),(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122)⟩,⟨Z3691,(R Z7380 u111 111),Z3691,Z3691⟩⟩,⟨⟨Z654,Z4764,Z654,Z654⟩,⟨(R u114 Z1757 114),(R Z5295 u86 86),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2843,(R Z6827 u116 116),Z2843,Z2843⟩,⟨Z3873,(R (R Z7685 u111 111) u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4171 u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z972 28),(R (R Z4909 u78 78) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u71 Z2022 71),(R Z5565 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3232 u64 64),Z7016,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4407 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z5054 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2291 u107 107),Z5771,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3534,(R (R Z7167 u44 44) u111 111),Z3534,Z3534⟩⟩,⟨⟨Z514,Z4671,Z514,Z514⟩,⟨(R Z1469 u30 30),Z5177,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2672,Z6732,Z2672,Z2672⟩,⟨Z3737,Z7507,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z723 7),(R Z4799 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1828,(R (R Z5426 u93 93) u115 115),Z1828,Z1828⟩,⟨Z2878,Z6868,Z2878,Z2878⟩,⟨(R Z3973 u78 78),(R Z7806 u116 116),(R Z3973 u78 78),(R Z3973 u78 78)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4235 u86 86) u115 115),Z162,Z162⟩,⟨(R u28 Z988 28),(R (R Z4934 u78 78) u86 86),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2071,(R Z5661 u100 100),Z2071,Z2071⟩,⟨Z3327,Z7044,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z361 71),(R Z4501 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u96 Z1217 96),(R Z5090 u100 100),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u43 Z2406 43),(R Z5829 u115 115),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3586,(R Z7223 u44 44),Z3586,Z3586⟩⟩,⟨⟨Z557,Z4720,Z557,Z557⟩,⟨(R u96 Z1588 96),(R Z5215 u86 86),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2732,Z6759,Z2732,Z2732⟩,⟨Z3789,Z7598,Z3789,Z3789⟩⟩,⟨⟨(R Z782 u32 32),(R Z4822 u93 93),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1897,Z5460,Z1897,Z1897⟩,⟨(R (R Z2928 u118 118) u128 128),Z6890,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩,⟨Z4008,(R Z7831 u111 111),Z4008,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4055 u78 78) u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),Z4860,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1946 u46 46),Z5492,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z3019 57),Z6919,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z247,Z4339,Z247,Z247⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z4994 u78 78) u100 100),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z5702 u100 100),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3428,Z7081,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z424 65),Z4575,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1347 28),(R (R Z5133 u100 100) u115 115),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u57 Z2521 57),(R Z5868 u115 115),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3656,(R (R Z7290 u111 111) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z609,(R Z4748 u78 78),Z609,Z609⟩,⟨(R u65 Z1704 65),(R Z5267 u86 86),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2786 62),Z6809,(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3837,(R Z7639 u44 44),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4116 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,(R Z4895 u115 115),Z942,Z942⟩,⟨(R u7 Z1987 7),(R Z5538 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6965,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),Z4368,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R Z5035 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2207 43),Z5747,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3500,Z7145,Z3500,Z3500⟩⟩,⟨⟨(R u26 Z460 26),Z4646,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u28 (R u26 Z1396 26) 28),Z5154,(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨Z2619,(R (R Z6695 u44 44) u116 116),Z2619,Z2619⟩,⟨Z3708,(R Z7466 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4769 u86 86),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u43 Z1773 43),(R (R Z5304 u86 86) u115 115),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2853,(R Z6853 u111 111),Z2853,Z2853⟩,⟨Z3877,(R (R Z7728 u44 44) u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4180,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z976,(R Z4914 u78 78),Z976,Z976⟩,⟨Z2042,(R Z5570 u93 93),Z2042,Z2042⟩,⟨Z3255,(R Z7020 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z332 71),(R Z4415 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z5059 u86 86) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,(R Z5781 u115 115),Z2295,Z2295⟩,⟨Z3547,Z7173,Z3547,Z3547⟩⟩,⟨⟨Z531,(R Z4699 u115 115),Z531,Z531⟩,⟨Z1473,(R Z5186 u115 115),Z1473,Z1473⟩,⟨Z2676,Z6741,Z2676,Z2676⟩,⟨Z3750,(R Z7519 u111 111),Z3750,Z3750⟩⟩,⟨⟨(R u71 Z739 71),Z4805,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1837,(R Z5443 u100 100),Z1837,Z1837⟩,⟨Z2888,(R Z6875 u111 111),Z2888,Z2888⟩,⟨Z3978,(R (R Z7815 u111 111) u116 116),Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z166,(R Z4244 u86 86),Z166,Z166⟩,⟨Z999,(R Z4956 u78 78),Z999,Z999⟩,⟨(R Z2078 u100 100),(R Z5669 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3353,(R Z7049 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z365 71),(R Z4505 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u96 Z1228 96),Z5095,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u43 Z2413 43),Z5835,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3593,Z7229,Z3593,Z3593⟩⟩,⟨⟨Z573,Z4724,Z573,Z573⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5220 u86 86),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2741,Z6763,Z2741,Z2741⟩,⟨Z3803,Z7604,Z3803,Z3803⟩⟩,⟨⟨Z791,(R Z4838 u100 100),Z791,Z791⟩,⟨Z1903,Z5465,Z1903,Z1903⟩,⟨(R u57 Z2940 57),Z6895,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4019,(R Z7842 u116 116),Z4019,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4064 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z864,Z4867,Z864,Z864⟩,⟨Z1951,(R Z5501 u115 115),Z1951,Z1951⟩,⟨(R u57 Z3029 57),(R Z6928 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z264,(R Z4350 u115 115),Z264,Z264⟩,⟨Z1077,(R (R Z5000 u78 78) u100 100),Z1077,Z1077⟩,⟨Z2164,(R Z5706 u100 100),Z2164,Z2164⟩,⟨Z3446,(R Z7091 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z431 65),Z4584,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R Z5137 u100 100),Z1378,Z1378⟩,⟨(R u121 (R u114 Z2542 114) 121),Z5872,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3666,Z7300,Z3666,Z3666⟩⟩,⟨⟨Z623,Z4753,Z623,Z623⟩,⟨Z1723,(R Z5274 u86 86),Z1723,Z1723⟩,⟨Z2826,(R Z6815 u111 111),Z2826,Z2826⟩,⟨Z3858,Z7662,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4130,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z948,Z4899,Z948,Z948⟩,⟨(R u7 Z1995 7),(R Z5547 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6975,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4383 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5040 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u43 Z2213 43) u44 44),Z5752,(R (R u43 Z2213 43) u44 44),(R (R u43 Z2213 43) u44 44)⟩,⟨Z3506,Z7153,Z3506,Z3506⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4659,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u28 (R u26 Z1408 26) 28),(R Z5167 u115 115),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨Z2629,Z6717,Z2629,Z2629⟩,⟨Z3715,(R Z7477 u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z707 7),(R Z4774 u86 86),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1815 u100 100) u107 107) u115 115),(R Z5309 u86 86),(R (R (R Z1815 u100 100) u107 107) u115 115),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨Z2860,Z6858,Z2860,Z2860⟩,⟨Z3881,(R Z7780 u116 116),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4188,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,(R Z4919 u78 78),Z980,Z980⟩,⟨Z2049,(R Z5581 u93 93),Z2049,Z2049⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7031 u44 44) u111 111),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4420 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1177,(R Z5065 u86 86),Z1177,Z1177⟩,⟨(R Z2320 u46 46),Z5785,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3563,(R Z7198 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R Z544 u107 107),(R Z4704 u115 115),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1568,Z5190,Z1568,Z1568⟩,⟨Z2686,(R Z6745 u111 111),Z2686,Z2686⟩,⟨Z3759,(R (R Z7564 u111 111) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R Z754 u111 111),Z4810,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R Z1843 u44 44),(R (R Z5449 u100 100) u115 115),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2900 u64 64),(R (R Z6881 u111 111) u116 116),(R Z2900 u64 64),(R Z2900 u64 64)⟩,⟨Z3990,Z7822,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4251 u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z4963 u78 78),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2083,(R (R Z5682 u100 100) u115 115),Z2083,Z2083⟩,⟨Z3373,Z7055,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z369 71),(R Z4510 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),Z5100,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,(R Z5845 u115 115),Z2454,Z2454⟩,⟨Z3606,Z7264,Z3606,Z3606⟩⟩,⟨⟨Z581,Z4731,Z581,Z581⟩,⟨(R u1 Z1663 1),(R (R Z5248 u86 86) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2757,Z6786,Z2757,Z2757⟩,⟨Z3809,(R Z7614 u44 44),Z3809,Z3809⟩⟩,⟨⟨(R u96 Z803 96),(R Z4845 u100 100),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1919,Z5470,Z1919,Z1919⟩,⟨(R u57 Z2945 57),(R Z6899 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4024,(R Z7848 u116 116),Z4024,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4082 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u114 Z894 114),Z4881,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5505,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z3033 57),Z6939,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4356,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1088,(R Z5014 u78 78),Z1088,Z1088⟩,⟨(R (R Z2183 u110 110) u122 122),Z5715,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3456,Z7113,Z3456,Z3456⟩⟩,⟨⟨Z447,Z4624,Z447,Z447⟩,⟨Z1385,Z5144,Z1385,Z1385⟩,⟨(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),(R Z6095 u116 116),(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122)⟩,⟨Z3674,(R Z7329 u111 111),Z3674,Z3674⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4758,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u114 Z1744 114),(R Z5290 u86 86),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2832,Z6820,Z2832,Z2832⟩,⟨Z3862,Z7672,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4144 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u115 115),Z4903,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u71 Z2010 71),(R Z5559 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z3181 62),(R Z6980 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4396 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R Z5050 u78 78) u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2284,Z5766,Z2284,Z2284⟩,⟨Z3527,Z7158,Z3527,Z3527⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4666,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1458,(R Z5173 u115 115),Z1458,Z1458⟩,⟨Z2635,Z6724,Z2635,Z2635⟩,⟨Z3721,Z7490,Z3721,Z3721⟩⟩,⟨⟨(R u7 Z716 7),(R Z4780 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,(R (R Z5419 u93 93) u100 100),Z1821,Z1821⟩,⟨(R Z2873 u115 115),Z6864,(R Z2873 u115 115),(R Z2873 u115 115)⟩,⟨Z3885,(R Z7796 u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4200 u86 86) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z984 28),(R (R Z4926 u78 78) u86 86),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2058,(R Z5585 u93 93),Z2058,Z2058⟩,⟨Z3322,Z7038,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4494 u100 100) u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1205,(R Z5070 u86 86),Z1205,Z1205⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5818 u115 115),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3581,Z7203,Z3581,Z3581⟩⟩,⟨⟨(R u28 Z549 28),Z4712,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1579,(R (R Z5210 u86 86) u100 100),Z1579,Z1579⟩,⟨(R Z2692 u50 50),Z6751,(R Z2692 u50 50),(R Z2692 u50 50)⟩,⟨Z3764,Z7577,Z3764,Z3764⟩⟩,⟨⟨Z771,(R Z4816 u93 93),Z771,Z771⟩,⟨Z1879,(R Z5453 u100 100),Z1879,Z1879⟩,⟨Z2914,Z6886,Z2914,Z2914⟩,⟨(R Z3995 u93 93),(R (R Z7827 u44 44) u111 111),(R Z3995 u93 93),(R Z3995 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4316 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R Z4971 u78 78) u93 93),Z1023,Z1023⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z5688 u100 100) u115 115),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3386,(R Z7066 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),Z4545,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z5110 u93 93) u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5849,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3613,Z7273,Z3613,Z3613⟩⟩,⟨⟨Z590,(R Z4736 u78 78),Z590,Z590⟩,⟨(R u65 Z1689 65),(R (R Z5255 u86 86) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6791 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3824,Z7622,Z3824,Z3824⟩⟩,⟨⟨(R u1 Z814 1),Z4849,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1923,(R Z5483 u115 115),Z1923,Z1923⟩,⟨(R u121 Z2955 121),Z6903,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4044,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),Z4856,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1931,(R Z5489 u115 115),Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6911,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4331,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R (R Z4978 u78 78) u93 93),Z1044,Z1044⟩,⟨(R u121 Z2128 121),(R (R Z5699 u100 100) u115 115),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,Z7075,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z418 65),Z4560,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,(R Z5128 u100 100),Z1341,Z1341⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5864 u115 115),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3649,(R Z7283 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R Z597 u92 92),(R Z4743 u78 78),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1700 65),(R Z5264 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2774 62),(R Z6804 u116 116),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3830,(R (R Z7630 u111 111) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4113 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,Z4887,Z938,Z938⟩,⟨(R u7 Z1981 7),(R (R Z5529 u93 93) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3069 u107 107) u115 115),(R Z6955 u44 44),(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨(R u7 Z304 7),Z4362,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1102 u30 30),(R Z5029 u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u43 Z2200 43),(R Z5743 u115 115),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3472,(R Z7124 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u26 Z457 26),Z4643,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R Z1390 u92 92),Z5150,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2614,(R Z6647 u116 116),Z2614,Z2614⟩,⟨Z3694,(R Z7381 u116 116),Z3694,Z3694⟩⟩,⟨⟨Z657,Z4765,Z657,Z657⟩,⟨(R u114 Z1758 114),(R Z5296 u86 86),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2848,Z6828,Z2848,Z2848⟩,⟨Z3874,Z7707,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4172 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,(R Z4910 u78 78),Z973,Z973⟩,⟨Z2030,(R (R Z5567 u93 93) u115 115),Z2030,Z2030⟩,⟨(R Z3233 u64 64),Z7017,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4408 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5055 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2292 u100 100) u107 107),Z5772,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3542,(R Z7169 u44 44),Z3542,Z3542⟩⟩,⟨⟨Z520,Z4672,Z520,Z520⟩,⟨(R Z1470 u30 30),(R Z5183 u115 115),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2673,Z6733,Z2673,Z2673⟩,⟨Z3738,(R Z7508 u44 44),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z725 7),(R Z4801 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1830,(R Z5427 u93 93),Z1830,Z1830⟩,⟨Z2881,Z6869,Z2881,Z2881⟩,⟨(R Z3974 u78 78),(R Z7808 u44 44),(R Z3974 u78 78),(R Z3974 u78 78)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4236 u86 86) u115 115),Z163,Z163⟩,⟨Z989,(R (R Z4935 u78 78) u86 86),Z989,Z989⟩,⟨Z2072,(R Z5665 u100 100),Z2072,Z2072⟩,⟨Z3335,Z7046,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z362 71),(R Z4502 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u96 Z1225 96),Z5091,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u43 Z2407 43),(R Z5830 u115 115),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3587,(R Z7224 u111 111),Z3587,Z3587⟩⟩,⟨⟨(R u28 Z558 28),Z4721,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u96 Z1589 96),(R (R Z5217 u86 86) u115 115),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2735,(R Z6760 u44 44),Z2735,Z2735⟩,⟨Z3799,(R Z7601 u44 44),Z3799,Z3799⟩⟩,⟨⟨(R Z783 u32 32),(R Z4823 u93 93),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1899,Z5461,Z1899,Z1899⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6892,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨Z4010,(R Z7832 u116 116),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4056 u78 78) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z4863 u115 115),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1948 u46 46),Z5493,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3020 57),Z6920,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z261,Z4340,Z261,Z261⟩,⟨(R Z1072 u86 86),(R (R Z4995 u78 78) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z5703 u100 100),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3441,Z7087,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z427 65),Z4581,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1348 28),(R Z5134 u100 100),(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨(R u57 Z2522 57),Z5869,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3658,Z7293,Z3658,Z3658⟩⟩,⟨⟨Z615,(R Z4749 u78 78),Z615,Z615⟩,⟨Z1706,(R Z5270 u86 86),Z1706,Z1706⟩,⟨(R u62 Z2787 62),Z6811,(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3839,Z7642,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4118 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z4896 u115 115),Z943,Z943⟩,⟨(R u7 Z1990 7),(R Z5540 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R Z6969 u116 116),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4374 u93 93) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R (R Z5037 u78 78) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2208 43),Z5748,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3501,Z7146,Z3501,Z3501⟩⟩,⟨⟨Z462,Z4648,Z462,Z462⟩,⟨(R u28 (R u26 Z1397 26) 28),Z5155,(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨Z2620,Z6713,Z2620,Z2620⟩,⟨Z3710,Z7469,Z3710,Z3710⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4770 u86 86) u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1788,(R (R Z5305 u86 86) u115 115),Z1788,Z1788⟩,⟨Z2854,(R Z6854 u116 116),Z2854,Z2854⟩,⟨Z3878,(R (R Z7730 u111 111) u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4181,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z977,(R (R Z4916 u78 78) u115 115),Z977,Z977⟩,⟨Z2044,(R Z5571 u93 93),Z2044,Z2044⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),Z7021,(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4416 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R (R Z5061 u86 86) u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,(R Z5782 u115 115),Z2310,Z2310⟩,⟨Z3548,Z7176,Z3548,Z3548⟩⟩,⟨⟨Z540,(R Z4700 u115 115),Z540,Z540⟩,⟨Z1553,Z5187,Z1553,Z1553⟩,⟨Z2683,Z6742,Z2683,Z2683⟩,⟨Z3754,(R Z7520 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z742 71),Z4806,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1839 u44 44),(R Z5444 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2890,(R Z6876 u116 116),Z2890,Z2890⟩,⟨Z3980,(R Z7817 u116 116),Z3980,Z3980⟩⟩⟩,⟨⟨⟨Z184,(R Z4245 u86 86),Z184,Z184⟩,⟨Z1002,(R Z4958 u78 78),Z1002,Z1002⟩,⟨(R Z2079 u100 100),(R Z5670 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3355,(R Z7050 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z366 71),(R Z4506 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u86 86),(R Z5097 u115 115),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u43 Z2418 43),Z5836,(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3594,(R Z7261 u44 44),Z3594,Z3594⟩⟩,⟨⟨Z576,Z4727,Z576,Z576⟩,⟨(R u96 Z1640 96),(R Z5221 u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2743,Z6764,Z2743,Z2743⟩,⟨Z3805,Z7607,Z3805,Z3805⟩⟩,⟨⟨(R u96 Z794 96),(R Z4839 u100 100),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1905,Z5466,Z1905,Z1905⟩,⟨(R u57 Z2942 57),Z6896,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4020,(R (R Z7843 u44 44) u111 111),Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4067 u78 78) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z869 26),Z4876,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1954,(R Z5502 u115 115),Z1954,Z1954⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6932,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z267,(R Z4351 u115 115),Z267,Z267⟩,⟨Z1079,(R (R Z5001 u78 78) u100 100),Z1079,Z1079⟩,⟨Z2166,(R Z5707 u100 100),Z2166,Z2166⟩,⟨Z3451,Z7100,Z3451,Z3451⟩⟩,⟨⟨Z436,Z4586,Z436,Z436⟩,⟨Z1379,Z5138,Z1379,Z1379⟩,⟨(R u121 Z2550 121),(R Z6015 u44 44),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3670,(R Z7303 u44 44),Z3670,Z3670⟩⟩,⟨⟨Z625,(R Z4754 u93 93),Z625,Z625⟩,⟨Z1727,(R Z5275 u86 86),Z1727,Z1727⟩,⟨Z2827,(R Z6816 u116 116),Z2827,Z2827⟩,⟨Z3859,(R Z7665 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,Z4900,Z964,Z964⟩,⟨(R u7 Z1996 7),(R Z5548 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6976,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4384 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z5041 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2215 43),Z5761,(R u43 Z2215 43),(R u43 Z2215 43)⟩,⟨Z3519,(R Z7154 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R Z488 u78 78),Z4662,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u28 (R u26 Z1409 26) 28),Z5168,(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨Z2632,Z6719,Z2632,Z2632⟩,⟨Z3716,(R Z7479 u44 44),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z710 7),(R Z4776 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1816 u100 100) u107 107) u115 115),(R Z5310 u86 86),(R (R (R Z1816 u100 100) u107 107) u115 115),(R (R (R Z1816 u100 100) u107 107) u115 115)⟩,⟨Z2865,(R Z6859 u44 44),Z2865,Z2865⟩,⟨Z3882,Z7781,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4195 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z981 28),(R Z4920 u78 78),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2052,(R Z5582 u93 93),Z2052,Z2052⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7032 u44 44) u116 116),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4472 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R Z5066 u86 86),Z1182,Z1182⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),Z5786,(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3564,(R Z7199 u111 111),Z3564,Z3564⟩⟩,⟨⟨(R Z545 u107 107),(R Z4706 u115 115),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1574 u32 32),Z5191,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2688 u50 50),(R Z6746 u116 116),(R Z2688 u50 50),(R Z2688 u50 50)⟩,⟨Z3760,(R Z7566 u116 116),Z3760,Z3760⟩⟩,⟨⟨Z758,Z4811,Z758,Z758⟩,⟨Z1871,(R Z5450 u100 100),Z1871,Z1871⟩,⟨(R Z2902 u64 64),(R Z6883 u116 116),(R Z2902 u64 64),(R Z2902 u64 64)⟩,⟨Z3991,(R Z7823 u44 44),Z3991,Z3991⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z4252 u86 86),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z4964 u78 78),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5684 u100 100),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3382,Z7060,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z370 71),Z4515,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1253 57),Z5101,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2463,(R Z5846 u115 115),Z2463,Z2463⟩,⟨Z3609,Z7266,Z3609,Z3609⟩⟩,⟨⟨Z583,Z4732,Z583,Z583⟩,⟨(R u1 Z1666 1),(R (R Z5251 u86 86) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2758,Z6788,Z2758,Z2758⟩,⟨Z3818,(R Z7615 u111 111),Z3818,Z3818⟩⟩,⟨⟨(R u96 Z804 96),(R Z4846 u100 100),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1920,Z5471,Z1920,Z1920⟩,⟨(R u57 Z2946 57),Z6900,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4030 u115 115),(R (R (R Z7849 u44 44) u111 111) u116 116),(R Z4030 u115 115),(R Z4030 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4091 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z906 114),Z4882,(R u114 Z906 114),(R u114 Z906 114)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5506,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6942 u44 44),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4357,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1092,(R (R Z5016 u78 78) u115 115),Z1092,Z1092⟩,⟨(R (R Z2185 u110 110) u122 122),Z5729,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3458,(R Z7114 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u26 Z450 26),(R Z4631 u115 115),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1386,Z5145,Z1386,Z1386⟩,⟨(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R Z6155 u44 44),(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122)⟩,⟨Z3675,(R Z7330 u116 116),Z3675,Z3675⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4760,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u114 Z1746 114),(R Z5291 u86 86),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2836,Z6822,Z2836,Z2836⟩,⟨Z3863,(R Z7676 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4162,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u115 115),(R (R Z4904 u78 78) u86 86),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u71 Z2013 71),(R Z5562 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6981,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4402 u93 93) u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1151,(R Z5051 u78 78),Z1151,Z1151⟩,⟨Z2287,Z5767,Z2287,Z2287⟩,⟨Z3528,(R Z7161 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4667,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1459,Z5174,Z1459,Z1459⟩,⟨Z2637,Z6725,Z2637,Z2637⟩,⟨Z3722,Z7492,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z719 7),(R Z4781 u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R Z5421 u93 93),Z1822,Z1822⟩,⟨(R Z2874 u115 115),(R Z6865 u44 44),(R Z2874 u115 115),(R Z2874 u115 115)⟩,⟨Z3886,Z7798,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4208 u86 86) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z985 28),(R (R Z4927 u78 78) u86 86),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2059,(R Z5586 u93 93),Z2059,Z2059⟩,⟨Z3323,Z7040,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4495 u100 100) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1207 u32 32),(R Z5071 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R (R Z2347 u111 111) u125 125),Z5820,(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3582,Z7204,Z3582,Z3582⟩⟩,⟨⟨Z551,Z4715,Z551,Z551⟩,⟨(R u96 Z1584 96),(R Z5211 u86 86),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2719,Z6752,Z2719,Z2719⟩,⟨Z3784,(R Z7584 u44 44),Z3784,Z3784⟩⟩,⟨⟨Z773,(R Z4818 u93 93),Z773,Z773⟩,⟨Z1888,Z5456,Z1888,Z1888⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6887,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,⟨(R Z3996 u93 93),(R (R Z7828 u44 44) u116 116),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1025,(R (R Z4972 u78 78) u93 93),Z1025,Z1025⟩,⟨(R u121 Z2115 121),(R Z5690 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3388,Z7067,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z392 1),Z4547,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5111 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2498,Z5850,Z2498,Z2498⟩,⟨Z3620,(R Z7274 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4737 u78 78) u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1692 65),(R (R Z5256 u86 86) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6793,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3825,(R Z7623 u44 44),Z3825,Z3825⟩⟩,⟨⟨(R u1 Z817 1),Z4851,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z5484,Z1924,Z1924⟩,⟨(R u121 Z2956 121),Z6905,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4040⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31371 ok31371)
