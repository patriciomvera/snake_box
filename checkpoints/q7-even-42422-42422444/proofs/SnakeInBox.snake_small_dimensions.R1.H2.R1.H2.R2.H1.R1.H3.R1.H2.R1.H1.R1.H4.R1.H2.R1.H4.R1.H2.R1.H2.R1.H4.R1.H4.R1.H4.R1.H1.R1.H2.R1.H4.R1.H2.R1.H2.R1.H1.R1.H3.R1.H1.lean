import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s36031 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 90117) (lf 90117)) (node (lf 12013838499) (lf 8634040080386325397528) (lf 12013838499) (lf 12013838499)) (node (lf 14564253833) (lf 8486511182484352008250) (lf 14564253833) (lf 14564253833)) (node (lf 9003074083391570215076) (lf 8781415878990712094752) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1155085) (lf 3424633) (lf 1155085) (lf 1155085)) (node (lf 129205167038635) (lf 8633995046589074866204) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 8634085150467459645526) (lf 14966972619) (lf 14966972619)) (lf 61030076833839)) (node (node (lf 14161240211) (lf 1144013270459334708) (lf 14161240211) (lf 14161240211)) (node (lf 16174686353) (lf 8265105209906579554348) (lf 16174686353) (lf 16174686353)) (node (lf 103367511405016791359471638) (lf 720650714149552136) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 8121147479)) (node (node (lf 119307817394327) (lf 8264843990133075312664) (lf 119307817394327) (lf 119307817394327)) (node (lf 11732696719070832541742) (lf 9150611980239078457396) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 630813) (lf 8781587004781436207116) (lf 630813) (lf 630813)) (lf 3293449))) (node (node (node (lf 1335431) (lf 3211601) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 9150620972045170425880) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893214411) (lf 8412679180088710447180) (lf 13893214411) (lf 13893214411)) (node (lf 131407143297191) (lf 7969786163542802956324) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828892453707908) (lf 774702707851493400) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1351104630041640972) (lf 8412724189696705167388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16174948559) (lf 9150621011627589025888) (lf 16174948559) (lf 16174948559)) (lf 140203773485231)) (node (node (lf 99516071190661) (lf 1008918473160097803) (lf 99516071190661) (lf 99516071190661)) (node (lf 3557187621) (lf 8264961099116549947444) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571222) (lf 7453376393276635529224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577781943)) (node (node (lf 10537361555) (lf 9150359763266782461976) (lf 10537361555) (lf 10537361555)) (node (lf 14161584323) (lf 7822338321638029361206) (lf 14161584323) (lf 14161584323)) (node (lf 17114587343) (lf 5903651740395191353366) (lf 17114587343) (lf 17114587343)) (lf 3195163))) (node (node (node (lf 10000375941) (lf 3457381) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 6715425576528734748700) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436448837) (lf 9150666036628746534988) (lf 5436448837) (lf 5436448837)) (node (lf 61030076604459) (lf 999890383721447462) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 819740903148535836) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 9150666010240467468316) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 9372063010803357253738) (lf 14295916739) (lf 14295916739)) (lf 1657386792661942320)) (node (node (lf 84022336846697872777953286) (lf 1144031962157006934) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 7896125296833490157620) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384981) (lf 5682263784414951669772) (lf 14564384981) (lf 14564384981)) (lf 17181868268)) (node (node (lf 2214846491) (lf 7896026202248525037592) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 8486466144289054965814) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345375905) (lf 7674593214670058078230) (lf 141302345375905) (lf 141302345375905)) (lf 3260715))) (node (node (node (lf 9739988966106397196292) (lf 3260783) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11812520100) (lf 8486322014807327686684) (lf 11812520100) (lf 11812520100)) (node (lf 1695823) (lf 8634103163766457532500) (lf 1695823) (lf 1695823)) (node (lf 15906726117) (lf 999906876395864132) (lf 15906726117) (lf 15906726117))) (node (node (lf 14026940553) (lf 1116987274648551468) (lf 14026940553) (lf 14026940553)) (node (lf 1369121227842879504) (lf 8633895976193365557292) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 119311307415701) (lf 7231799291609604079624) (lf 119311307415701) (lf 119311307415701)) (lf 2007251)) (node (node (lf 18143619768329) (lf 1080990363466727526) (lf 18143619768329) (lf 18143619768329)) (node (lf 171531867439128) (lf 8265105214304626065460) (lf 171531867439128) (lf 171531867439128)) (node (lf 16711884953) (lf 675616914080448524) (lf 16711884953) (lf 16711884953)) (lf 2105599)) (node (node (lf 10805813401) (lf 8412634115505134338072) (lf 10805813401) (lf 10805813401)) (node (lf 12027736550504384708614) (lf 9371999931821271629878) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15504007331) (lf 7969885235038023893014) (lf 15504007331) (lf 15504007331)) (lf 3522869)))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 8412724187497681911832) (lf 15235080355) (lf 15235080355)) (node (lf 14564335753) (lf 9150620990736868098106) (lf 14564335753) (lf 14564335753)) (node (lf 61029942616103) (lf 87967910051872) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 81000834017453136398098442) (lf 3187075) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 837765199746654370) (lf 7896161312436369653788) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16040845519) (lf 8486529212276024311894) (lf 16040845519) (lf 16040845519)) (lf 110621361578709332299202606)) (node (node (lf 46731190542357) (lf 1008906381149601846) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959873587) (lf 8855446056262632734764) (lf 3959873587) (lf 3959873587)) (node (lf 135804653084887) (lf 8191102041038283653128) (lf 135804653084887) (lf 135804653084887)) (lf 8523800631)) (node (node (lf 119307817394313) (lf 8855139800492854706200) (lf 119307817394313) (lf 119307817394313)) (node (lf 17248428193) (lf 9150620987438333214772) (lf 17248428193) (lf 17248428193)) (node (lf 69825498701855) (lf 5903633724897170210836) (lf 69825498701855) (lf 69825498701855)) (lf 3211535))) (node (node (node (lf 1597603) (lf 3473749) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 9371999915328597213208) (lf 15369347237) (lf 15369347237)) (node (lf 15772262603) (lf 8634085144969901506636) (lf 15772262603) (lf 15772262603)) (node (lf 1071983720075411622) (lf 891803990382592038) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 385035) (lf 918817895927611416) (lf 385035) (lf 385035)) (node (lf 97318390243469) (lf 9150593952646429409308) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353741) (lf 9371999954911015813216) (lf 132506252353741) (lf 132506252353741)) (lf 9372026984762366017710)) (node (node (lf 117108525670533) (lf 963886877550231636) (lf 117108525670533) (lf 117108525670533)) (node (lf 134152566751396) (lf 8855256909476329340980) (lf 134152566751396) (lf 134152566751396)) (node (lf 1777753) (lf 8781541966586139164680) (lf 1777753) (lf 1777753)) (lf 8121147497)) (node (node (lf 1286173) (lf 7822230218754297856024) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 8633995060882726027318) (lf 15235342531) (lf 15235342531)) (node (lf 6510338137) (lf 720658407912374294) (lf 6510338137) (lf 6510338137)) (lf 3178785))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 7896017197248293535772) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 8486466160781729382484) (lf 114912724082829) (lf 114912724082829)) (node (lf 1630361895557480490) (lf 792726999885283370) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731785) (lf 963856091224653852) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 7527082324569524437036) (lf 7449468967) (lf 7449468967)) (node (lf 14430134419) (lf 5534653800828964536328) (lf 14430134419) (lf 14430134419)) (lf 1153054011731837136)) (node (node (lf 84023517546408279781031942) (lf 1035951066443415563) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617260679318) (lf 8633995059783214399540) (lf 100617260679318) (lf 100617260679318)) (node (lf 123709622509721) (lf 6272559594774731063308) (lf 123709622509721) (lf 123709622509721)) (lf 1720444884563640382)) (node (node (lf 2080595991) (lf 8633895965198249279512) (lf 2080595991) (lf 2080595991)) (node (lf 13758931077) (lf 8486511180285328752694) (lf 13758931077) (lf 13758931077)) (node (lf 1153045214564843680) (lf 8781397859094644441110) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3457325))) (node (node (node (lf 1188963496839159814) (lf 3375473) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11812503688) (lf 9371765730346996776988) (lf 11812503688) (lf 11812503688)) (node (lf 7449747535) (lf 8634112170965712289876) (lf 7449747535) (lf 7449747535)) (node (lf 16175177933) (lf 8781623065464292442182) (lf 16175177933) (lf 16175177933))) (node (node (lf 7674638256168252833928) (lf 963869285364187188) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 8264979109117012951084) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 7969669054559328321544) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2023603)) (node (node (lf 48929945346057) (lf 1144040758250029158) (lf 48929945346057) (lf 48929945346057)) (node (lf 1414164371814629418) (lf 8855401024664405458996) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14966939803) (lf 7453205258689818394636) (lf 14966939803) (lf 14966939803)) (lf 17248952545)) (node (node (lf 15100813469) (lf 9371864807339775852568) (lf 15100813469) (lf 15100813469)) (node (lf 14430036163) (lf 7822338323837052616762) (lf 14430036163) (lf 14430036163)) (node (lf 1876069) (lf 8191327228716233981974) (lf 1876069) (lf 1876069)) (lf 3277113)))) (node (node (node (node (lf 548883) (lf 3293511) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 9150593950447406153752) (lf 1351717) (lf 1351717)) (node (lf 118760544960648) (lf 8265096220299510841420) (lf 118760544960648) (lf 118760544960648)) (node (lf 108203214782563847118798918) (lf 8781559994178788212768) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944579064422562) (lf 8634031075386093895708) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12396644407632502292496) (lf 9372026971011221946454) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 132507192090831)) (node (node (lf 99516071190675) (lf 1053942377423388726) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 9150611975841031946284) (lf 12148170899) (lf 12148170899)) (node (lf 122609976631447) (lf 765686710423339016) (lf 122609976631447) (lf 122609976631447)) (lf 17114800375)) (node (node (lf 972861642219094152) (lf 6715389545532692463640) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17181311136) (lf 9371999930721760002100) (lf 17181311136) (lf 17181311136)) (node (lf 15101321431) (lf 7969669061156398088212) (lf 15101321431) (lf 15101321431)) (lf 3326223))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 6641602571436743295004) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772246211) (lf 8486529206778466173004) (lf 15772246211) (lf 15772246211)) (node (lf 66527500755045) (lf 8191237165519779430438) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 81605370723245044590002182) (lf 1026904286984699928) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 8855464061865049227292) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 15101206673) (lf 9150621013826612281444) (lf 15101206673) (lf 15101206673)) (lf 9372022478413690945710)) (node (node (lf 7822122132367603810436) (lf 1117009264881107028) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1499191) (lf 7822257255745224917044) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 8781559980984648679432) (lf 66526963769431) (lf 66526963769431)) (lf 1153058410315284696)) (node (node (lf 88521223397525) (lf 8486313005409049673752) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 8265096208204882935862) (lf 1613893) (lf 1613893)) (node (lf 53332689952801) (lf 7674566193072293806102) (lf 53332689952801) (lf 53332689952801)) (lf 3162407))) (node (node (node (lf 188423) (lf 3309929) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 8633886960198017777692) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 9371909876321398472788) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407411765419) (lf 1071950177185366058) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 1035913685262712860) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 8486313016404165951532) (lf 16040468655) (lf 16040468655)) (node (lf 5973385299) (lf 5903624711100845686792) (lf 5973385299) (lf 5973385299)) (lf 1153054011731607728)) (node (node (lf 118209782145171) (lf 1144037459715145824) (lf 118209782145171) (lf 118209782145171)) (node (lf 135252212498582) (lf 7896161325630509187124) (lf 135252212498582) (lf 135252212498582)) (node (lf 15101272277) (lf 7305577262904345001996) (lf 15101272277) (lf 15101272277)) (lf 1153061708850118878)) (node (node (lf 6375596055) (lf 7527109335172172431384) (lf 6375596055) (lf 6375596055)) (node (lf 125908377247941) (lf 9371954895824997842998) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181475939) (lf 909809593067487254) (lf 7181475939) (lf 7181475939)) (lf 3244337))) (node (node (node (lf 10268844169) (lf 3482023) (lf 10268844169) (lf 10268844169)) (node (lf 90067113590792198824411146) (lf 8412553052910864777244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 8855491114249139077204) (lf 6375989319) (lf 6375989319)) (node (lf 15906480301) (lf 8781623067663315697738) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 1026919680147488820) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 7896161321232462676012) (lf 16174686383) (lf 16174686383)) (node (lf 52232775720983) (lf 5903651732698609958920) (lf 52232775720983) (lf 52232775720983)) (lf 1108019663920054450)) (node (node (lf 5972893717) (lf 1144046255808168048) (lf 5972893717) (lf 5972893717)) (node (lf 12550815898) (lf 8486511179185817124916) (lf 12550815898) (lf 12550815898)) (node (lf 14899822746) (lf 738667311682322444) (lf 14899822746) (lf 14899822746)) (lf 3195139)) (node (node (lf 15100813457) (lf 8486457120597125791768) (lf 15100813457) (lf 15100813457)) (node (lf 15503909063) (lf 7896161328929044070458) (lf 15503909063) (lf 15503909063)) (node (lf 1603338648727339044) (lf 1071939182069088278) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 9150611964845915668504) (lf 11611185315) (lf 11611185315)) (node (lf 12175202411205714526218) (lf 8855392030659290234956) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407143526567) (lf 972865487422292000) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 774704907479523460) (lf 3506559) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 24741897609229) (lf 8265105201110486532124) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448525) (lf 9150612004428334268512) (lf 14027448525) (lf 14027448525)) (lf 140203773485287)) (node (node (lf 117110136283283) (lf 1144014369970962486) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 6863008549512073887796) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068439) (lf 891787497708175368) (lf 135804653068439) (lf 135804653068439)) (lf 17114783975)) (node (node (lf 85231410240267290920763402) (lf 8264916047727113371672) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033730115) (lf 7822257256844736544822) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862871) (lf 7674755343157132083220) (lf 140202833862871) (lf 140202833862871)) (lf 3277079))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 8264916049926136627228) (lf 1368103) (lf 1368103)) (node (lf 5436448843) (lf 8855473095452583051340) (lf 5436448843) (lf 5436448843)) (node (lf 1621361843598311524) (lf 8191291208715307974694) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1433735) (lf 1080947482513244184) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 9150620974244193681436) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 9150639029324633423974) (lf 1728595) (lf 1728595)) (lf 62129856716849)) (node (node (lf 7822230220957885309060) (lf 1035945571099918422) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228309015) (lf 8855274923874838855732) (lf 4228309015) (lf 4228309015)) (node (lf 53332287332377) (lf 972852293282758664) (lf 53332287332377) (lf 53332287332377)) (lf 140754200461528)) (node (node (lf 87971467575444) (lf 9371756720948718764056) (lf 87971467575444) (lf 87971467575444)) (node (lf 13758931139) (lf 8855392018564662329398) (lf 13758931139) (lf 13758931139)) (node (lf 123710025179345) (lf 8781370837496880168982) (lf 123710025179345) (lf 123710025179345)) (lf 3309863))) (node (node (node (lf 1237127) (lf 3441003) (lf 1237127) (lf 1237127)) (node (lf 11208532105) (lf 7527091322972686172188) (lf 11208532105) (lf 11208532105)) (node (lf 936861435992506508) (lf 8855446078252865290324) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1071986469458493610) (lf 8781623053369664536624) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11879456909) (lf 819749693805658119) (lf 11879456909) (lf 11879456909)) (node (lf 1071953480082866342) (lf 7527091331768779194412) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5973385237) (lf 5682272789415183171592) (lf 5973385237) (lf 5973385237)) (lf 811059)) (node (node (lf 963870386017198214) (lf 1117018060974129252) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 8120623129) (lf 8634031088580233429044) (lf 8120623129) (lf 8120623129)) (node (lf 14564368537) (lf 8191020978444014092300) (lf 14564368537) (lf 14564368537)) (lf 140204243271902)) (node (node (lf 10625473221738958618640) (lf 9150422813661565763608) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8412670172895966150788) (lf 8855473083357955145782) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789635) (lf 82470351912982) (lf 15369789635) (lf 15369789635)) (lf 3375413))) (node (node (node (lf 106507) (lf 3424627) (lf 106507) (lf 106507)) (node (lf 102816082665643) (lf 7896125283639350624284) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 9372026969911710318676) (lf 14027448519) (lf 14027448519)) (node (lf 69826572574827) (lf 1071971067906293840) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403111059) (lf 1080962875676033076) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 8634031084182186917932) (lf 16174686381) (lf 16174686381)) (node (lf 47834326425623) (lf 7305631303900850290696) (lf 47834326425623) (lf 47834326425623)) (lf 2007221)) (node (node (lf 5972893705) (lf 6715317487938654404632) (lf 5972893705) (lf 5972893705)) (node (lf 69823216705583) (lf 9371954894725486215220) (lf 69823216705583) (lf 69823216705583)) (node (lf 794701) (lf 7969786150348663422988) (lf 794701) (lf 794701)) (lf 3178761)) (node (node (lf 2885984291) (lf 9371900836136794882072) (lf 2885984291) (lf 2885984291)) (node (lf 14564253893) (lf 8855392020763685584954) (lf 14564253893) (lf 14564253893)) (node (lf 130307497435301) (lf 720660609754202138) (lf 130307497435301) (lf 130307497435301)) (lf 3211583))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 8855401009271242670104) (lf 15235063971) (lf 15235063971)) (node (lf 14564335813) (lf 8855446063959214129210) (lf 14564335813) (lf 14564335813)) (node (lf 1099008066820014244) (lf 891800691847708704) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 24740957888517) (lf 3449251) (lf 24740957888517) (lf 24740957888517)) (node (lf 129204361715875) (lf 8855355975473992138780) (lf 129204361715875) (lf 129204361715875)) (node (lf 16040714443) (lf 8855446079352376918102) (lf 16040714443) (lf 16040714443)) (lf 69826438324303)) (node (node (lf 7748434236364146507923) (lf 918834388602028086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 9150548925446248644652) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 8781370829800298774536) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8121147447)) (node (node (lf 119307280507017) (lf 8412417942723020161048) (lf 119307280507017) (lf 119307280507017)) (node (lf 11732696719070832541726) (lf 9371972909123995729972) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1826911) (lf 8191327223218675843084) (lf 1826911) (lf 1826911)) (lf 3326217))) (node (node (node (lf 1597575) (lf 3244369) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 9371981900930087698456) (lf 125906229436579) (lf 125906229436579)) (node (lf 129206509478091) (lf 9150548943038434689100) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805189808295) (lf 792723701350400036) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253969) (lf 810731504870522904) (lf 253969) (lf 253969)) (node (lf 1351106279510409228) (lf 8486511165991677591580) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15101206733) (lf 9371981940512506298464) (lf 15101206733) (lf 15101206733)) (lf 140203773452495)) (node (node (lf 117108257235077) (lf 1035940071326973963) (lf 117108257235077) (lf 117108257235077)) (node (lf 3557072917) (lf 8412535051706494795828) (lf 3557072917) (lf 3557072917)) (node (lf 9076770979996205891734) (lf 7674737322161552801800) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16577650871)) (node (node (lf 12550643867) (lf 9371720692151699734552) (lf 12550643867) (lf 12550643867)) (node (lf 15235326147) (lf 8265060179407863906358) (lf 15235326147) (lf 15235326147)) (node (lf 140202699579599) (lf 693636810148102166) (lf 140202699579599) (lf 140202699579599)) (lf 3244315))) (node (node (node (lf 11074117765) (lf 3539301) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 6862999529118679597084) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 9372062994310682837068) (lf 44535388872717) (lf 44535388872717)) (node (lf 1630363545429098570) (lf 8781650069469870669862) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1140957193) (lf 918820090991050759) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 9372026939125384740892) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 9372063014101892137072) (lf 14295916691) (lf 14295916691)) (lf 1657386792259289136)) (node (node (lf 84023517438318590189256710) (lf 1144031961552699403) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730988573316399126) (lf 8265060178308352278580) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136903762043093) (lf 5903624713299868942348) (lf 136903762043093) (lf 136903762043093)) (lf 2089087)) (node (node (lf 2214846487) (lf 8264961083723387158552) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 9150548930943806783542) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564909264) (lf 7969741119849947774998) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3375405))) (node (node (node (lf 9739988966106397196292) (lf 3285391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96768164659336) (lf 8633895967397272535068) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 8855464092651374805076) (lf 5436465227) (lf 5436465227)) (node (lf 15906726093) (lf 8191291226307494019142) (lf 15906726093) (lf 15906726093))) (node (node (lf 11879587985) (lf 819754097288069172) (lf 11879587985) (lf 11879587985)) (node (lf 1369155862660497452) (lf 8855256905078282829868) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 1098997070630109380) (lf 7305586267904576503816) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2007219)) (node (node (lf 2214797335) (lf 1080990361923141643) (lf 2214797335) (lf 2214797335)) (node (lf 171531867422744) (lf 8412679166894570913844) (lf 171531867422744) (lf 171531867422744)) (node (lf 9150593986187843240088) (lf 7969669056758351577100) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 17249018097)) (node (node (lf 123705863938201) (lf 8486421091800106762264) (lf 123705863938201) (lf 123705863938201)) (node (lf 12027736550504854511622) (lf 9150666024534118629430) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15772442819) (lf 8191246163922941165590) (lf 15772442819) (lf 15772442819)) (lf 3424567)))) (node (node (node (node (lf 286731) (lf 3211591) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 8486511163792654336024) (lf 12013887651) (lf 12013887651)) (node (lf 118761216065732) (lf 9371981919621785370682) (lf 118761216065732) (lf 118761216065732)) (node (lf 57731273252903) (lf 1071944679626883104) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95118293082253) (lf 3219847) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053937981860438178) (lf 8265096193911231774748) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1712209) (lf 9150621006130030886998) (lf 1712209) (lf 1712209)) (lf 110621361574202983892762670)) (node (node (lf 46732801155093) (lf 1026920779659116598) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 9150593961442522431532) (lf 12282405043) (lf 12282405043)) (node (lf 122610110881943) (lf 747672311913824264) (lf 122610110881943) (lf 122610110881943)) (lf 7986798679)) (node (node (lf 720660063086346376) (lf 9150287705672744402968) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1441952) (lf 9371981916323250487348) (lf 1441952) (lf 1441952)) (node (lf 69825364418639) (lf 6124994653782087483412) (lf 69825364418639) (lf 69825364418639)) (lf 3244303))) (node (node (node (lf 873787397950718084) (lf 3490133) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12148056197) (lf 9150666008041444212760) (lf 12148056197) (lf 12148056197)) (node (lf 13893198019) (lf 8855446073854818779212) (lf 13893198019) (lf 13893198019)) (node (lf 1108012517094375590) (lf 972868784883220518) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 385055) (lf 954846692946640920) (lf 385055) (lf 385055)) (node (lf 130304007577741) (lf 9371954881531346681884) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085556881) (lf 9150666047623862812768) (lf 123709085556881) (lf 123709085556881)) (lf 8855513644349823500462)) (node (node (lf 117110136348821) (lf 1008922873824018516) (lf 117110136348821) (lf 117110136348821)) (node (lf 134152566751380) (lf 9150404814656219037748) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348821) (lf 7674755336560062316552) (lf 53332287348821) (lf 53332287348821)) (lf 8121147481)) (node (node (lf 15944730714125) (lf 7896017195049270280216) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 8855355989767643299894) (lf 14161633475) (lf 14161633475)) (node (lf 6510338129) (lf 7231844335302459260950) (lf 6510338129) (lf 6510338129)) (lf 3244321))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (node (lf 12282355879) (lf 8264952078723155656732) (lf 12282355879) (lf 12282355879)) (node (lf 130305886871749) (lf 8634040113371674230868) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407546245323) (lf 1071950177185021994) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473609) (lf 1008892084880637959) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 7822230229749414133804) (lf 7449600047) (lf 7449600047)) (node (lf 1728707) (lf 7674476113383164837896) (lf 1728707) (lf 1728707)) (lf 1153054011731837104)) (node (node (lf 100615582834835) (lf 1053965467167572064) (lf 100615582834835) (lf 100615582834835)) (node (lf 135252212596902) (lf 8855355988668131672116) (lf 135252212596902) (lf 135252212596902)) (node (lf 16711885015) (lf 6493920523659648335884) (lf 16711885015) (lf 16711885015)) (lf 1720444884563509310)) (node (node (lf 4228112411) (lf 8855256894083166552088) (lf 4228112411) (lf 4228112411)) (node (lf 15369674949) (lf 8634085132875273601078) (lf 15369674949) (lf 15369674949)) (node (lf 1153045214162190496) (lf 765694407004733462) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3522861))) (node (node (node (lf 10268778629) (lf 3408241) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 7527109337371195686940) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 8855473099850629562452) (lf 5302214727) (lf 5302214727)) (node (lf 16175177901) (lf 999907975907491910) (lf 16175177901) (lf 16175177901))) (node (node (lf 1204243) (lf 1008905279020367879) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 7822338316140471222316) (lf 11879702701) (lf 11879702701)) (node (lf 1098997070629994644) (lf 8191029983444245594120) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1859795)) (node (node (lf 5972893719) (lf 1144040757645852683) (lf 5972893719) (lf 5972893719)) (node (lf 1414164371814629402) (lf 9150548929844295155764) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14161633435) (lf 7674566187574735667212) (lf 14161633435) (lf 14161633435)) (lf 2105585)) (node (node (lf 10805780625) (lf 7896161310237346398232) (lf 10805780625) (lf 10805780625)) (node (lf 15503777987) (lf 8265060181606887161914) (lf 15503777987) (lf 15503777987)) (node (lf 55531981545509) (lf 972859989864153110) (lf 55531981545509) (lf 55531981545509)) (lf 3309881)))) (node (node (node (node (lf 548899) (lf 3342663) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 9371954879332323426328) (lf 55528894341157) (lf 55528894341157)) (node (lf 118761216065672) (lf 8412670172889455689804) (lf 118761216065672) (lf 118761216065672)) (node (lf 108203214782563847118798886) (lf 936836690403262496) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112710479093893) (lf 3408255) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 8855392004271011168284) (lf 1417261) (lf 1417261)) (node (lf 12396716465226540220432) (lf 8486529217773582450784) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 132507192090799)) (node (node (lf 117108257235091) (lf 1080963975187660854) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550856883) (lf 9150620983040286703660) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 8781415865796572561416) (lf 118211661586583) (lf 118211661586583)) (lf 16712130791)) (node (node (lf 972865490711134344) (lf 7527046284777389129752) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 17181311136) (lf 9150666023434607001652) (lf 17181311136) (lf 17181311136)) (node (lf 15101321423) (lf 8191029990041315360788) (lf 15101321423) (lf 15101321423)) (lf 3162391))) (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565637) (lf 6715389547731715719196) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053955576194228418) (lf 8855464088253328293964) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66528037642343) (lf 7969885243834116915238) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187975) (lf 1035911486239457304) (lf 1187975) (lf 1187975)) (node (lf 1062944631225090188) (lf 9150611967044938924060) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16174948497) (lf 9150639028225121796196) (lf 16174948497) (lf 16174948497)) (lf 1974385)) (node (node (lf 7822230220957885309074) (lf 1144030862645379156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3691405351) (lf 8264979113515059462196) (lf 3691405351) (lf 3691405351)) (node (lf 53332287348761) (lf 936823496263729160) (lf 53332287348761) (lf 53332287348761)) (lf 140754200477940)) (node (node (lf 88521223397517) (lf 8633886957998994522136) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 8412670160794827784246) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510288977) (lf 7969714098252183502870) (lf 6510288977) (lf 6510288977)) (lf 3211559))) (node (node (node (lf 319495) (lf 3342697) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 8855247889082935050268) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 8412724220483030745172) (lf 114912724033677) (lf 114912724033677)) (node (lf 129207851638955) (lf 882802290967740464) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 1035913683047514123) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 8855247897879028072492) (lf 11745452199) (lf 11745452199)) (node (lf 5704933445) (lf 7674512142180183867400) (lf 5704933445) (lf 5704933445)) (lf 1153054011597390000)) (node (node (lf 819738705199775878) (lf 1035953267681312868) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1107986125593821334) (lf 8265096207105371308084) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930389) (lf 7453151215494289850380) (lf 136904298930389) (lf 136904298930389)) (lf 140754603131118)) (node (node (lf 6375858207) (lf 7822257240352062128152) (lf 6375858207) (lf 6375858207)) (node (lf 117111747289221) (lf 8486529194683838267446) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181492323) (lf 936831191234363414) (lf 7181492323) (lf 7181492323)) (lf 3260721))) (node (node (node (lf 10268844169) (lf 3539313) (lf 10268844169) (lf 10268844169)) (node (lf 90068884478223274941366282) (lf 8855274910680699322396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 9150639019429028773972) (lf 7449731143) (lf 7449731143)) (node (lf 8855504637150434525356) (lf 972891875701358672) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10403094675) (lf 1035926879402246196) (lf 10403094675) (lf 10403094675)) (node (lf 1450157) (lf 8265096202707324796972) (lf 1450157) (lf 1450157)) (node (lf 48934106488855) (lf 7674539163777948139528) (lf 48934106488855) (lf 48934106488855)) (lf 2040053)) (node (node (lf 2214797321) (lf 1144050653854679160) (lf 2214797321) (lf 2214797321)) (node (lf 12550750362) (lf 8634085131775761973300) (lf 12550750362) (lf 12550750362)) (node (lf 14094516378) (lf 7969759128750899150860) (lf 14094516378) (lf 14094516378)) (lf 3252619)) (node (node (lf 1008894837687255184) (lf 8634031073187070640152) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 127008023044291) (lf 8265096210403906191418) (lf 127008023044291) (lf 127008023044291)) (node (lf 1603336999258325028) (lf 720660606935629850) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473723)))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 9371972893730832941080) (lf 12148056227) (lf 12148056227)) (node (lf 99740291179273090748661770) (lf 9150539935839179931724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 127008828350631) (lf 1071944679627227168) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 918820095555379332) (lf 3539327) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055082509) (lf 8412679153700431380508) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573325) (lf 9371972933313251541088) (lf 123709085573325) (lf 123709085573325)) (lf 131407411994831)) (node (node (lf 86321931657349) (lf 1035930175722176523) (lf 86321931657349) (lf 86321931657349)) (node (lf 12550824083) (lf 7527091336166825705524) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 936823494652968968) (lf 135804116066455) (lf 135804116066455)) (lf 17114783959)) (node (node (lf 10404098780955983101962) (lf 8486276976612030644248) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 5033746499) (lf 8264979114614571089974) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862863) (lf 8191327227616722354196) (lf 140202833862863) (lf 140202833862863)) (lf 3293463))) (node (node (node (lf 10000343173) (lf 3375461) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 8855211860285916020764) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535388921869) (lf 9150621000632472748108) (lf 44535388921869) (lf 44535388921869)) (node (lf 1621361844068098150) (lf 8191327237512327004198) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1695879) (lf 1116976279532273688) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 9371981903129110954012) (lf 3288719399) (lf 3288719399)) (node (lf 5839167571) (lf 9150666050922397696102) (lf 5839167571) (lf 5839167571)) (lf 62129454063665)) (node (node (lf 1237015) (lf 1035945568885194763) (lf 1237015) (lf 1237015)) (node (lf 3691307031) (lf 9150422829054728552500) (lf 3691307031) (lf 3691307031)) (node (lf 66526426865689) (lf 999873891047030792) (lf 66526426865689) (lf 66526426865689)) (lf 2105589)) (node (node (lf 87971467575436) (lf 6863008534118911098904) (lf 87971467575436) (lf 87971467575436)) (node (lf 14295802051) (lf 9150539923744552026166) (lf 14295802051) (lf 14295802051)) (node (lf 123710025179297) (lf 747680005676646422) (lf 123710025179297) (lf 123710025179297)) (lf 3326247))) (node (node (node (lf 1368199) (lf 3457387) (lf 1368199) (lf 1368199)) (node (lf 11879637129) (lf 7822239228152575868956) (lf 11879637129) (lf 11879637129)) (node (lf 1062963875027697804) (lf 9150593983432754987092) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1062978719843958954) (lf 1071953475720249392) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 14026940557) (lf 819749699241558060) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 7822239236948668891180) (lf 1450033) (lf 1450033)) (node (lf 5704818709) (lf 5903633718300100444168) (lf 5704818709) (lf 5704818709)) (lf 1666396739890462770)) (node (node (lf 963870385950048390) (lf 1144039658738401380) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120606745) (lf 8855392017465150701620) (lf 8120606745) (lf 8120606745)) (node (lf 136903762026649) (lf 666609717644263436) (lf 136903762026649) (lf 136903762026649)) (lf 17249067257)) (node (node (lf 10625756950164884652056) (lf 7822338305145354944536) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1630279) (lf 9150620988537844842550) (lf 1630279) (lf 1630279)) (node (lf 15369789603) (lf 1071939182068744214) (lf 15369789603) (lf 15369789603)) (lf 3391797))) (node (node (node (lf 221195) (lf 3252619) (lf 221195) (lf 221195)) (node (lf 129204361732267) (lf 8265060165114212745244) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 9372062998708729348180) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574823) (lf 1071975465952804952) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013723795) (lf 1116991671687872519) (lf 12013723795) (lf 12013723795)) (node (lf 1450129) (lf 8855392013067104190508) (lf 1450129) (lf 1450129)) (node (lf 52232641372183) (lf 7453205256490795139080) (lf 52232641372183) (lf 52232641372183)) (lf 2023543)) (node (node (lf 88520954929301) (lf 7526974227183351070744) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216705567) (lf 8486529193584326639668) (lf 69823216705567) (lf 69823216705567)) (node (lf 794653) (lf 792710507210866700) (lf 794653) (lf 794653)) (lf 3211529)) (node (node (lf 2886000675) (lf 8265105198911463276568) (lf 2886000675) (lf 2886000675)) (node (lf 13356277897) (lf 9150539925943575281722) (lf 13356277897) (lf 13356277897)) (node (lf 1099008066820260036) (lf 972862188887408666) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244351))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 9150548914451132366872) (lf 11476983971) (lf 11476983971)) (node (lf 14027366537) (lf 9150593969139103825978) (lf 14027366537) (lf 14027366537)) (node (lf 1892455) (lf 909815090625626144) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3473785) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167055019) (lf 9150503880653881835548) (lf 129205167055019) (lf 129205167055019)) (node (lf 14966972615) (lf 9150593984532266614870) (lf 14966972615) (lf 14966972615)) (lf 110620845065368920025317422)) (node (node (lf 1220629) (lf 954863185621057590) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 8412724198492798189612) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748119) (lf 747672309095251976) (lf 119311441748119) (lf 119311441748119)) (lf 8523800679)) (node (node (lf 88520954912905) (lf 8486204919017992585240) (lf 88520954912905) (lf 88520954912905)) (node (lf 11732696719070564040734) (lf 8634112153373526245428) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701911) (lf 972854492306014220) (lf 69825498701911) (lf 69825498701911)) (lf 3195149))) (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 8855491081263790243864) (lf 12148121765) (lf 12148121765)) (node (lf 13758980291) (lf 8412724216084984234060) (lf 13758980291) (lf 13758980291)) (node (lf 1108016365720846534) (lf 972867686445547556) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 385041) (lf 819738704125280280) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 8634085118581622439964) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174948557) (lf 8855491120846208843872) (lf 16174948557) (lf 16174948557)) (lf 140203773452463)) (node (node (lf 117110136316053) (lf 1080976068271767559) (lf 117110136316053) (lf 117110136316053)) (node (lf 1387137825643986964) (lf 8486322028001467220020) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061472918) (lf 7969885227341442498568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9372063017957162926262)) (node (node (lf 12550627475) (lf 6862999526919656341528) (lf 12550627475) (lf 12550627475)) (node (lf 13624729795) (lf 8412634131997808754742) (lf 13624729795) (lf 13624729795)) (node (lf 1144037465621446862) (lf 7453178242589612261398) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3277083))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (node (lf 11745419427) (lf 7527082315773431414812) (lf 11745419427) (lf 11745419427)) (node (lf 114912724082885) (lf 8265105231896812109908) (lf 114912724082885) (lf 114912724082885)) (node (lf 1630363545429098538) (lf 1071947978162110502) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731789) (lf 918820090991050763) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 9372062967922403770396) (lf 7449468971) (lf 7449468971)) (node (lf 1761491) (lf 1103463281961631756) (lf 1761491) (lf 1761491)) (lf 132507192107217)) (node (node (lf 84023517546404981246148614) (lf 1026943869403299936) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 100617327796375) (lf 8412634130898297126964) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441764505) (lf 6051198665889813790732) (lf 119311441764505) (lf 119311441764505)) (lf 69826438225983)) (node (node (lf 4228128799) (lf 8412535036313332006936) (lf 4228128799) (lf 4228128799)) (node (lf 14295867589) (lf 9371909859828724056118) (lf 14295867589) (lf 14295867589)) (node (lf 1013431976446263456) (lf 8191102048734865047574) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391789))) (node (node (node (lf 1188959098322862084) (lf 3309935) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11141415048) (lf 8855256896282189807644) (lf 11141415048) (lf 11141415048)) (node (lf 5436465223) (lf 9150611997831264501844) (lf 5436465223) (lf 5436465223)) (node (lf 15906726061) (lf 8191327255104513048646) (lf 15906726061) (lf 15906726061))) (node (node (lf 14027071633) (lf 918833289090400308) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795126800) (lf 9150404810258172526636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098997070630109332) (lf 7453160220494521352200) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2023651)) (node (node (lf 48930482233367) (lf 1117019160485757030) (lf 48930482233367) (lf 48930482233367)) (node (lf 1531963) (lf 8486466143189543338036) (lf 1531963) (lf 1531963)) (node (lf 14967005387) (lf 675616916899020812) (lf 14967005387) (lf 14967005387)) (lf 17249018081)) (node (node (lf 10805813393) (lf 8855355973274968883224) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768159698950) (lf 9372026953419035902006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15772442787) (lf 891795196571336726) (lf 15772442787) (lf 15772442787)) (lf 3178809)))) (node (node (node (node (lf 548875) (lf 3227975) (lf 548875) (lf 548875)) (node (lf 15235113123) (lf 8634085116382599184408) (lf 15235113123) (lf 15235113123)) (node (lf 972891882010476680) (lf 9372062984415078187066) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 56631493189671) (lf 7674737335355692335136) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (node (lf 1053944579064430763) (lf 8412670146501176623132) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 62128917192781) (lf 9371981935014948159574) (lf 62128917192781) (lf 62128917192781)) (lf 132507192090855)) (node (node (lf 46732801187861) (lf 1035927978913873974) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 9371954890327439704108) (lf 12550840499) (lf 12550840499)) (node (lf 119311441649815) (lf 8781397851398063046664) (lf 119311441649815) (lf 119311441649815)) (lf 7986798647)) (node (node (lf 7969714099905612644488) (lf 9371648634557661675544) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2097328) (lf 8855491096656953032756) (lf 2097328) (lf 2097328)) (node (lf 12913288357932668928030) (lf 675621312126959636) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3260687))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 9372026936926361485336) (lf 15369412773) (lf 15369412773)) (node (lf 129206509461699) (lf 9150593979034708475980) (lf 129206509461699) (lf 129206509461699)) (node (lf 1108016365720617126) (lf 999890383050096678) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 647199) (lf 963853892201398296) (lf 647199) (lf 647199)) (node (lf 792728653582860428) (lf 8486529180390187106332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178579089) (lf 9372026976508780085344) (lf 132505178579089) (lf 132505178579089)) (lf 9372026984762365821102)) (node (node (lf 117110136283269) (lf 1035944471588290644) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 9371765743541136310324) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882133) (lf 7969903241739952013320) (lf 66526426882133) (lf 66526426882133)) (lf 8121032793)) (node (node (lf 1946378261) (lf 8264952076524132401176) (lf 1946378261) (lf 1946378261)) (node (lf 15235375299) (lf 9150503894947532996662) (lf 15235375299) (lf 15235375299)) (node (lf 53332690018385) (lf 7305631311597431685142) (lf 53332690018385) (lf 53332690018385)) (lf 3277089))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15503581351) (lf 8412526031313100505116) (lf 15503581351) (lf 15503581351)) (node (lf 112713566560397) (lf 8855401042256591503444) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962059) (lf 972870984980430890) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957257) (lf 1008892087498440732) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 7896017206044386557996) (lf 11879702699) (lf 11879702699)) (node (lf 1728659) (lf 7969624018563054534664) (lf 1728659) (lf 1728659)) (lf 1085498367919390896)) (node (node (lf 118207768879251) (lf 1080987064931844192) (lf 118207768879251) (lf 118207768879251)) (node (lf 135252212596886) (lf 9150503893848021368884) (lf 135252212596886) (lf 135252212596886)) (node (lf 14564384921) (lf 666609714825691148) (lf 14564384921) (lf 14564384921)) (lf 141304358887647)) (node (node (lf 6375596059) (lf 9150404799263056248856) (lf 6375596059) (lf 6375596059)) (node (lf 14295801989) (lf 8855446061760190873654) (lf 14295801989) (lf 14295801989)) (node (lf 1859683) (lf 882787994900611094) (lf 1859683) (lf 1859683)) (lf 3178801))) (node (node (node (lf 10268778629) (lf 3441009) (lf 10268778629) (lf 10268778629)) (node (lf 58827026571307) (lf 7822257242551085383708) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 9150621005030519259220) (lf 6375989323) (lf 6375989323)) (node (lf 15906676941) (lf 8781650087062056714310) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 1008905281637974068) (lf 1543675923) (lf 1543675923)) (node (lf 1450159) (lf 8265060173910305767468) (lf 1450159) (lf 1450159)) (node (lf 1761367) (lf 675614717875765256) (lf 1761367) (lf 1761367)) (lf 1859763)) (node (node (lf 2214797333) (lf 1117021359509012586) (lf 2214797333) (lf 2214797333)) (node (lf 1414162721943142426) (lf 9371909858729212428340) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14899888330) (lf 8781370831999322030092) (lf 14899888330) (lf 14899888330)) (lf 2105569)) (node (node (lf 123705863905425) (lf 8265096191712208519192) (lf 123705863905425) (lf 123705863905425)) (node (lf 14430101703) (lf 8855355991966666555450) (lf 14430101703) (lf 14430101703)) (node (lf 57731139018789) (lf 8781623039076013375510) (lf 57731139018789) (lf 57731139018789)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357404677) (lf 8486529178191163850776) (lf 55528357404677) (lf 55528357404677)) (node (lf 118761216049288) (lf 8486457149184428113996) (lf 118761216049288) (lf 118761216049288)) (node (lf 108203214755541699262988326) (lf 8781587015776552484896) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112711552835717) (lf 3441023) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 9150539909450900865052) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396716473473078771728) (lf 8634103170363527299168) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 140203907735759)) (node (node (lf 99516339626131) (lf 1080963973643681803) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388643) (lf 9150666019036560490540) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068487) (lf 7674638242969750470664) (lf 135804653068487) (lf 135804653068487)) (lf 16712130775)) (node (node (lf 972865490711117960) (lf 7822194189957278826520) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1597507) (lf 9372026952319524274228) (lf 1597507) (lf 1597507)) (node (lf 17114603743) (lf 81370840285204) (lf 17114603743) (lf 17114603743)) (lf 3211543))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436549) (lf 7527046286976412385308) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 9150611993433217990732) (lf 1679437) (lf 1679437)) (node (lf 66528037642341) (lf 8191246172719034187814) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433745) (lf 1035911484024225803) (lf 1433745) (lf 1433745)) (node (lf 1062946280693858444) (lf 9371972895929856196636) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353681) (lf 9150666049822886068324) (lf 132506252353681) (lf 132506252353681)) (lf 62129856913489)) (node (node (lf 7822230218758660702340) (lf 1008923973335646294) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691405335) (lf 8486340042399976734772) (lf 3691405335) (lf 3691405335)) (node (lf 66526426882073) (lf 8781587002582412951560) (lf 66526426882073) (lf 66526426882073)) (lf 1153058410315284696)) (node (node (lf 86322065875085) (lf 8855247886883911794712) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953868503918561476612) (lf 8486457137089800208438) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332287299617) (lf 8191075027137100775446) (lf 53332287299617) (lf 53332287299617)) (lf 3227943))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 9150395794262824747036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886822541) (lf 8486511196778003169364) (lf 130305886822541) (lf 130305886822541)) (node (lf 1071986469458690250) (lf 7969930285327948841008) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 9731940489) (lf 1116978478555529244) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 9150395803058917769260) (lf 16040452267) (lf 16040452267)) (node (lf 5704933397) (lf 7969660047360073564168) (lf 5704933397) (lf 5704933397)) (lf 974947)) (node (node (lf 963853893275631750) (lf 1035953265466703883) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3691421721) (lf 8412670159695316156468) (lf 3691421721) (lf 3691421721)) (node (lf 123709622493337) (lf 7674512144379207122956) (lf 123709622493337) (lf 123709622493337)) (lf 140754603131102)) (node (node (lf 1318945) (lf 7896044216647034552344) (lf 1318945) (lf 1318945)) (node (lf 125907840311429) (lf 8855464076158700388406) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 972859988790198294) (lf 15504023779) (lf 15504023779)) (lf 3309873))) (node (node (node (lf 1187977) (lf 3359091) (lf 1187977) (lf 1187977)) (node (lf 90068884532267569981440010) (lf 9150422815860589019164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 9371999948313946046548) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 8781623070961850581072) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 1035926877187244043) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 8412670155297269645356) (lf 16174686381) (lf 16174686381)) (node (lf 52232641470535) (lf 6125039683181291503624) (lf 52232641470535) (lf 52232641470535)) (lf 2007269)) (node (node (lf 48930482233353) (lf 6346382606463792283672) (lf 48930482233353) (lf 48930482233353)) (node (lf 102816283967642) (lf 8855446060660679245876) (lf 102816283967642) (lf 102816283967642)) (node (lf 122059885199514) (lf 765688909446594572) (lf 122059885199514) (lf 122059885199514)) (lf 3318163)) (node (node (lf 1335331) (lf 8855392002071987912728) (lf 1335331) (lf 1335331)) (node (lf 8486466157489704943750) (lf 8412670162993851039802) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603338648727093284) (lf 7305631313796454940698) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 8634112137980363456536) (lf 15369281699) (lf 15369281699)) (node (lf 12175328513094792527882) (lf 9371900864724097204300) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 135805726941383) (lf 7969759141945038684196) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 918828891648401540) (lf 126452897726475) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1351106279510458404) (lf 9150548916650155622428) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132505178595533) (lf 8634112177562782056544) (lf 132505178595533) (lf 132505178595533)) (lf 131407411994799)) (node (node (lf 99516339658901) (lf 1116994971229945914) (lf 99516339658901) (lf 99516339658901)) (node (lf 6863008549520194945170) (lf 7822239241346715402292) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061571270) (lf 74773770518536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114783927)) (node (node (lf 10404224882845061103626) (lf 8633850929201975492632) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13356277955) (lf 8633913996089433210934) (lf 13356277955) (lf 13356277955)) (node (lf 14967038159) (lf 972858890352525332) (lf 14967038159) (lf 14967038159)) (lf 3326231))) (node (node (node (lf 11074084997) (lf 3391845) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 9150359765465805717532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5167996997) (lf 8855491109851092566092) (lf 5167996997) (lf 5167996997)) (node (lf 1621361844068098148) (lf 972868785957175334) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1695919) (lf 1143997877296545816) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 8855491083462813499420) (lf 4228259887) (lf 4228259887)) (node (lf 14430150867) (lf 9372063008604333998182) (lf 14430150867) (lf 14430150867)) (lf 1657386792662138960)) (node (node (lf 47830836387863) (lf 1080981567373705302) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307680295) (lf 9371783757939645825076) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769369) (lf 1071931485487693832) (lf 66526963769369) (lf 66526963769369)) (lf 2105581)) (node (node (lf 86321998758028) (lf 7527091320773662916632) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369543875) (lf 9371900852629469298742) (lf 15369543875) (lf 15369543875)) (node (lf 141302345490641) (lf 7231871356900223533078) (lf 141302345490641) (lf 141302345490641)) (lf 3162411))) (node (node (node (lf 1630343) (lf 3539307) (lf 1630343) (lf 1630343)) (node (lf 11879620745) (lf 8264961085922410414108) (lf 11879620745) (lf 11879620745)) (node (lf 1062962225558880396) (lf 9371954912317672259668) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1071985919098699946) (lf 118754235842622) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10805715081) (lf 819749693805658123) (lf 10805715081) (lf 10805715081)) (node (lf 62125695688749) (lf 8264961094718503436332) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544182333624451366932) (lf 6124994647185017716744) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2023669)) (node (node (lf 1253401) (lf 1053968765702455398) (lf 1253401) (lf 1253401)) (node (lf 171527438237720) (lf 9150539922645040398388) (lf 171527438237720) (lf 171527438237720)) (node (lf 16711950553) (lf 8781316788803793485836) (lf 16711950553) (lf 16711950553)) (lf 17249067249)) (node (node (lf 10625756950164884619280) (lf 7896125281440327368728) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12027664488512300269574) (lf 9371981917422762115126) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772475619) (lf 7969876227838769135638) (lf 15772475619) (lf 15772475619)) (lf 3424565))) (node (node (node (lf 352267) (lf 3375481) (lf 352267) (lf 352267)) (node (lf 102815948431523) (lf 8412634117704157593628) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 8412724221582542372950) (lf 16040730831) (lf 16040730831)) (node (lf 69826572574799) (lf 1071978764487688286) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14161207443) (lf 1116991672695062580) (lf 14161207443) (lf 14161207443)) (node (lf 1974449) (lf 9150539918246993887276) (lf 1974449) (lf 1974449)) (node (lf 103367511432038939215151174) (lf 7674566185375712411656) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8523817079)) (node (node (lf 119307280507029) (lf 7822122132363240767512) (lf 119307280507029) (lf 119307280507029)) (node (lf 69823216672815) (lf 8634103146174271488052) (lf 69823216672815) (lf 69823216672815)) (node (lf 696397) (lf 8781442889593360089100) (lf 696397) (lf 696397)) (lf 3227913)) (node (node (lf 11208532131) (lf 8412679151501408124952) (lf 11208532131) (lf 11208532131)) (node (lf 14564335815) (lf 8265105217603160948794) (lf 14564335815) (lf 14564335815)) (node (lf 1099008066820260004) (lf 8781623041275036631066) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3277119))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 9371909843336049639448) (lf 12013854883) (lf 12013854883)) (node (lf 14564237449) (lf 9150611983537613340730) (lf 14564237449) (lf 14564237449)) (node (lf 61029942616135) (lf 936836688792502304) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167022243) (lf 9371864809538799108124) (lf 129205167022243) (lf 129205167022243)) (node (lf 16040714439) (lf 9371954913417183887446) (lf 16040714439) (lf 16040714439)) (lf 110621361578709332567638062)) (node (node (lf 29139004497941) (lf 963870384875814966) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 8634085127377715462188) (lf 3959857203) (lf 3959857203)) (node (lf 122610110881991) (lf 7305658325498614562824) (lf 122610110881991) (lf 122610110881991)) (lf 8523800663)) (node (node (lf 119307817394325) (lf 8633778871607937433624) (lf 119307817394325) (lf 119307817394325)) (node (lf 96114251522628260181950494) (lf 8855473082258443518004) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701903) (lf 1071933684510949388) (lf 69825498701903) (lf 69825498701903)) (lf 3162383))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 9150638986443679940632) (lf 11611185285) (lf 11611185285)) (node (lf 129206375243971) (lf 8486511192379956658252) (lf 129206375243971) (lf 129206375243971)) (node (lf 1108016365720846502) (lf 1071946878650482724) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647185) (lf 837753102634795032) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 8855446047466539712540) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432081) (lf 9150639026026098540640) (lf 14027432081) (lf 14027432081)) (lf 9372026984762366017742)) (node (node (lf 99516339626117) (lf 1117004866834595916) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 8633895980591412068404) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 8191246156226359771144) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2039929)) (node (node (lf 102265051635858) (lf 7527082313574408159256) (lf 102265051635858) (lf 102265051635858)) (node (lf 14161600707) (lf 8486421108292781178934) (lf 14161600707) (lf 14161600707)) (node (lf 1843297) (lf 6125039690877872898070) (lf 1843297) (lf 1843297)) (lf 3293467))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (node (lf 12282290339) (lf 7822230220953321111580) (lf 12282290339) (lf 12282290339)) (node (lf 130306155323595) (lf 8412679184486756958292) (lf 130306155323595) (lf 130306155323595)) (node (lf 1630363545428901930) (lf 7969786166841337839658) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473613) (lf 954848891969896476) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 6715425585324827770924) (lf 4228243495) (lf 4228243495)) (node (lf 14430134467) (lf 5460866824533992112136) (lf 14430134467) (lf 14430134467)) (lf 132507191877809)) (node (node (lf 84023517546408279848181766) (lf 1035951068658057312) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968320663) (lf 8486421107193269551156) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272279) (lf 6124985642184786214924) (lf 15101272279) (lf 15101272279)) (lf 1720444884563640414)) (node (node (lf 6375612447) (lf 8486322012608304431128) (lf 6375612447) (lf 6375612447)) (node (lf 15369609413) (lf 8412724203990356328502) (lf 15369609413) (lf 15369609413)) (node (lf 1153045214564909216) (lf 747680008495218710) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3440941))) (node (node (node (lf 1188963496369373188) (lf 3342703) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11812520072) (lf 9150404801462079504412) (lf 11812520072) (lf 11812520072)) (node (lf 6376005711) (lf 9371972926716181774420) (lf 6376005711) (lf 6376005711)) (node (lf 16175177957) (lf 972886378143219782) (lf 16175177957) (lf 16175177957))) (node (node (lf 14027202705) (lf 954862086109429812) (lf 14027202705) (lf 14027202705)) (node (lf 1369155862660497424) (lf 7822257251347178405932) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9002984002601856041108) (lf 7674521149379438624776) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023635)) (node (node (lf 1677910025) (lf 1117019159478976523) (lf 1677910025) (lf 1677910025)) (node (lf 34638576050203) (lf 8634040095779488186420) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967005339) (lf 720652910354235404) (lf 14967005339) (lf 14967005339)) (lf 2105593)) (node (node (lf 123705863938193) (lf 9150503878454858579992) (lf 123705863938193) (lf 123705863938193)) (node (lf 13893165251) (lf 9372062982216054931510) (lf 13893165251) (lf 13893165251)) (node (lf 8634112179769926238370) (lf 8781541974282720559126) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3227961)))) (node (node (node (node (lf 286739) (lf 3260743) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 8855446045267516456984) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362498449544) (lf 7896161338824648720460) (lf 114362498449544) (lf 114362498449544)) (node (lf 61029808136231) (lf 7674755349754201849888) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 1053944578930204834) (lf 8486457122796149047324) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 62128917192721) (lf 9150666042126304673878) (lf 62128917192721) (lf 62128917192721)) (lf 140203907735787)) (node (node (lf 86321931657363) (lf 1035927976698888203) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170915) (lf 8486529189186280128556) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631495) (lf 7674611221371986198536) (lf 122609976631495) (lf 122609976631495)) (lf 7986667575)) (node (node (lf 972865490711134356) (lf 6641602569237720039448) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 2097312) (lf 9150639001836842729524) (lf 2097312) (lf 2097312)) (node (lf 12913288357382309134366) (lf 7674521155976508391444) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3293455))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 9372062965723380514840) (lf 15369281669) (lf 15369281669)) (node (lf 15772278987) (lf 9371954907919625748556) (lf 15772278987) (lf 15772278987)) (node (lf 62129454243941) (lf 91266444935206) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647215) (lf 1008889888475185176) (lf 647215) (lf 647215)) (node (lf 1062946280693907620) (lf 8634103132980131954716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16175079633) (lf 9372063005305799114848) (lf 16175079633) (lf 16175079633)) (lf 9372026984762097385646)) (node (node (lf 6641530511650192507012) (lf 1035944469373550603) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 134152566636692) (lf 7527109350565335220276) (lf 134152566636692) (lf 134152566636692)) (node (lf 48934106603545) (lf 909801898499457032) (lf 48934106603545) (lf 48934106603545)) (lf 1693419988264484952)) (node (node (lf 1946329101) (lf 8412526029114077249560) (lf 1946329101) (lf 1946329101)) (node (lf 8338874188302428700867) (lf 7896161326730020814902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 7453205264187376533526) (lf 53332690018337) (lf 53332690018337)) (lf 3195173))) (node (node (node (lf 73735) (lf 3228009) (lf 73735) (lf 73735)) (node (lf 15503646887) (lf 8486313007608072929308) (lf 15503646887) (lf 15503646887)) (node (lf 130305886871693) (lf 9150548947436481200212) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411962027) (lf 8781623050071129653290) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 1008892084880637963) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 8264952087519248678956) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 5534689829625983565832) (lf 1744981) (lf 1744981)) (lf 9445818464107209818288)) (node (node (lf 118209782161559) (lf 1117015861950873696) (lf 118209782161559) (lf 118209782161559)) (node (lf 1107986125593821334) (lf 9371864822732938641460) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136903762043033) (lf 7231790286609372577804) (lf 136903762043033) (lf 136903762043033)) (lf 140204310388959)) (node (node (lf 4228112407) (lf 9371765728147973521432) (lf 4228112407) (lf 4228112407)) (node (lf 15369543813) (lf 9150593966940080570422) (lf 15369543813) (lf 15369543813)) (node (lf 6913040483) (lf 891795194289569814) (lf 6913040483) (lf 6913040483)) (lf 3211569))) (node (node (node (lf 1122437) (lf 3457393) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 8264979100320919928860) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731147) (lf 9371981933915436531796) (lf 7449731147) (lf 7449731147)) (node (lf 15906676909) (lf 1071965570348154950) (lf 15906676909) (lf 15906676909))) (node (node (lf 1812127763) (lf 1008905279020367883) (lf 1812127763) (lf 1812127763)) (node (lf 16174686383) (lf 9150503889449974857772) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721031) (lf 8781325793804024987656) (lf 52232775721031) (lf 52232775721031)) (lf 1728691)) (node (node (lf 1677893641) (lf 1117024658043895920) (lf 1677893641) (lf 1677893641)) (node (lf 12550815914) (lf 8412724202890844700724) (lf 12550815914) (lf 12550815914)) (node (lf 14899888282) (lf 7969732107153134878732) (lf 14899888282) (lf 14899888282)) (lf 3187075)) (node (node (lf 15100813465) (lf 8412670144302153367576) (lf 15100813465) (lf 15100813465)) (node (lf 15503843527) (lf 9150503897146556252218) (lf 15503843527) (lf 15503843527)) (node (lf 1603338648727339076) (lf 999881587628425238) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3391803)))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 10773348927598900822020) (lf 8855464059666025971736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 8634031101774372962380) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 8191327234213792120864) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552966797) (lf 3473791) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 9371900838335818137628) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716473473078755344) (lf 8855464099248444571744) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 140203907735727)) (node (node (lf 117108525670547) (lf 1116992772206690358) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 9372062976718496792620) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 792708308187611144) (lf 122609976533143) (lf 122609976533143)) (lf 16712130743)) (node (node (lf 1269787) (lf 7895981166252251250712) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 9372062981116543303732) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162959) (lf 8191246162823429537812) (lf 123710025162959) (lf 123710025162959)) (lf 3227927))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 7822194192156302082076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 9371972922318135263308) (lf 44535388921925) (lf 44535388921925)) (node (lf 1621357445551800420) (lf 891803992664358950) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1695889) (lf 1053925884748972056) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 8855473069064303984668) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 9372063007504822370404) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 62129856913457)) (node (node (lf 7822230220957683957892) (lf 1026938371845161046) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309031) (lf 8633913994989921583156) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769429) (lf 8191327221019652587528) (lf 66526963769429) (lf 66526963769429)) (lf 136905708437720)) (node (node (lf 88521223348365) (lf 9150395792063801491480) (lf 88521223348365) (lf 88521223348365)) (node (lf 11953940561512599404548) (lf 8634031089679745056822) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 12986944728738332016672) (lf 720658410730946582) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3260711))) (node (node (node (lf 1122439) (lf 3391851) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 9371756723147742019612) (lf 11879637157) (lf 11879637157)) (node (lf 1062963875027697860) (lf 8634085149367948017748) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1071986469458690218) (lf 972874283515314224) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10805715085) (lf 810742499986800684) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 9371756731943835041836) (lf 16040452263) (lf 16040452263)) (node (lf 5973385285) (lf 8781316786604770230280) (lf 5973385285) (lf 5973385285)) (lf 811091)) (node (node (lf 7896026202252887867526) (lf 1080989263955099748) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120623157) (lf 8486457135990288580660) (lf 8120623157) (lf 8120623157)) (node (lf 16711885013) (lf 7969660049559096819724) (lf 16711885013) (lf 16711885013)) (lf 140754603065566)) (node (node (lf 53328528777233) (lf 8264979098121896673304) (lf 53328528777233) (lf 53328528777233)) (node (lf 125908377182341) (lf 9150611981338590085174) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772459235) (lf 999881586957074454) (lf 15772459235) (lf 15772459235)) (lf 3326257))) (node (node (node (lf 1253513) (lf 3391859) (lf 1253513) (lf 1253513)) (node (lf 96218878664867) (lf 7822338307344378200092) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027448523) (lf 9150666041026793046100) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929895) (lf 999913473465630800) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161191059) (lf 1053941277911760948) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 8486457131592242069548) (lf 11879686289) (lf 11879686289)) (node (lf 52232641470487) (lf 7231844327605877866504) (lf 52232641470487) (lf 52232641470487)) (lf 2007253)) (node (node (lf 5972959257) (lf 6641530511643681980440) (lf 5972959257) (lf 5972959257)) (node (lf 69823216705591) (lf 9150593965840568942644) (lf 69823216705591) (lf 69823216705591)) (node (lf 794709) (lf 7674638245168773726220) (lf 794709) (lf 794709)) (lf 3482023)) (node (node (lf 2617548835) (lf 9150539907251877609496) (lf 2617548835) (lf 2617548835)) (node (lf 14027382981) (lf 8486457139288823463994) (lf 14027382981) (lf 14027382981)) (node (lf 130307497681061) (lf 7674566195271317061658) (lf 130307497681061) (lf 130307497681061)) (lf 3162431)))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 8855473066865280729112) (lf 99517413499043) (lf 99517413499043)) (node (lf 113813212455107) (lf 8265105227498765598796) (lf 113813212455107) (lf 113813212455107)) (node (lf 135805726941351) (lf 765702103586127908) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 918828892453732493) (lf 702645113813434392) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1351106279510458380) (lf 9371909845535072895004) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15101206735) (lf 8855473106447699329120) (lf 15101206735) (lf 15101206735)) (lf 140203773485263)) (node (node (lf 117108525703317) (lf 1008918473160097799) (lf 117108525703317) (lf 117108525703317)) (node (lf 1482805) (lf 7896026217641687826484) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 1071931485487349768) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16577781975)) (node (node (lf 102814874558611) (lf 8855211858086892765208) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624713411) (lf 9150422830154240180278) (lf 13624713411) (lf 13624713411)) (node (lf 17114587351) (lf 1071938082557460500) (lf 17114587351) (lf 17114587351)) (lf 3162395))) (node (node (node (lf 13221568645) (lf 3424613) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 9371720694350722990108) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 42336231399437) (lf 9150639015030982262860) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925227) (lf 8781623047872106397734) (lf 1925227) (lf 1925227))) (node (node (lf 113261375783046) (lf 810733703893778460) (lf 113261375783046) (lf 113261375783046)) (node (lf 7449485359) (lf 9150638988642703196188) (lf 7449485359) (lf 7449485359)) (node (lf 1745107) (lf 9150666053121420951658) (lf 1745107) (lf 1745107)) (lf 1657386792662138928)) (node (node (lf 47832447000599) (lf 1117010364392734806) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 7822338320538517733428) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509781) (lf 5534689831825006821388) (lf 123709622509781) (lf 123709622509781)) (lf 2007277)) (node (node (lf 87971467526284) (lf 7822239225953552613400) (lf 87971467526284) (lf 87971467526284)) (node (lf 117111747289283) (lf 8265105215404137693238) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025113761) (lf 7305658333195195957270) (lf 123710025113761) (lf 123710025113761)) (lf 3195179))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 96768164659336) (lf 8412535038512355262492) (lf 96768164659336) (lf 96768164659336)) (node (lf 1062963875027648652) (lf 8486529211176512684116) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175177963) (lf 1071975465952673854) (lf 16175177963) (lf 16175177963))) (node (node (lf 11879456905) (lf 1035922479140667403) (lf 11879456905) (lf 11879456905)) (node (lf 62125695672337) (lf 8412535047308448284716) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311307530389) (lf 675614715057192968) (lf 119311307530389) (lf 119311307530389)) (lf 2007267)) (node (node (lf 1677910037) (lf 1053968763756265483) (lf 1677910037) (lf 1677910037)) (node (lf 171531867439156) (lf 9371900851529957670964) (lf 171531867439156) (lf 171531867439156)) (node (lf 15101272217) (lf 5903633720499123699724) (lf 15101272217) (lf 15101272217)) (lf 17249067233)) (node (node (lf 10625756950164750401552) (lf 8265060162915189489688) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12027736546106338197510) (lf 9150639002936354357302) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504007363) (lf 7674737329858134196246) (lf 15504007363) (lf 15504007363)) (lf 3473717))) (node (node (node (lf 614411) (lf 3408249) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 8486421093999130017820) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198023) (lf 8486511197877514797142) (lf 13893198023) (lf 13893198023)) (lf 69826438324327)) (node (node (lf 12013756563) (lf 1116991671687872523) (lf 12013756563) (lf 12013756563)) (node (lf 16174686353) (lf 9371900847131911159852) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151126) (lf 7969714090555602108424) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147495)) (node (node (lf 88520954929289) (lf 7895909108658213191704) (lf 88520954929289) (lf 88520954929289)) (node (lf 11732412989545260630046) (lf 8855464075059188760628) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 696349) (lf 7969930265536739541004) (lf 696349) (lf 696349)) (lf 3260681)) (node (node (lf 11476967587) (lf 8486466127796380549144) (lf 11476967587) (lf 11476967587)) (node (lf 14027382921) (lf 8412724206189379584058) (lf 14027382921) (lf 14027382921)) (node (lf 1099004218327990436) (lf 7674611234566125731872) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309887))))))
set_option maxRecDepth 524288 in
private def p36031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ca7f2c05902fe054a7f1c2bd1fc3033c17047cf8eda0e323dfc7cf0f7d3f7e3b68e8a8ff301ec0e58367058e07ec1a087f89fbb19c422b47f984ea1efc44587f89fb716ec0f943f580ba0fd27eccf2d0ff53f5e2d28f87898a15ca3ffc8350ffd3e160658f869ec70b1c02981cb1ec63e127eac33b0f711ed63da887b0ff52076400881c9fa7129422b479f91121e7a7e8c02707b13f3e1f885229f5305dc0ee478d80a63ea2058c78d01611fe63fc8f849f9b157c2e54fcb81ce3f2623c80be9f8f039c7e2c47b017d3f0e06f80be9f83121c05f4fbf895e172a7b1cf630ff53ef60278f029f771ae42494fb990121de27dbc6b905cd3ed624a857909253dae7b581dc9f670e6c7c74fb1809e05cc030800504753ca679480b09e0f0b047834faf81ce3eaa7d6c80b102f222c40b4fab859a02fa7d4c33704851e1e02780b10f0e22243bc8065000a3c227d3c0e303e53e8e022809a8b1f1d142c74f2b81ce3d3a406c0b11e56050a3c5c0b10f0e1e2c444887b0ef220347d183dc9e9f016c16780be80d301a47a781dc9f4b013c7d1c00700c93e861a087b89f3f038c05f4f9d894e02fa7cdc0cb08d61dca79dc463009e3cea7ccc04f07bd3e5e05887871112207c2494f95895a02fa7c9c2d50521018e027800700c51e463c880b09f23013c0b081429f1f190420e4773809e1dca7b6c1611ed93e363c380b09f17013c0344f8981621e1c444877900c93c26784823c9f0f059c3dc4877911a21dc36d4f81809e3e027c2c36706fd3e0e3be87d09f0300cc0304f7f82c2032415d87b89efb013c0314f7b809e00d40314f198b6212523dcc04f1e6a20d43dc823b001e001478c4f35809e1e043cd8f349e533ca41204f798e8a0e123fec8630ff91e8e79687a29eef01642858154900f21ec40348139002204a3c4c78901613dd616886c89ee73d3c0ec427186ce09c27b8c07d04e13dbe44987ef911a1fba7b6c04f0192070c0ec81411ed73cb43d54f4581b20aa47a24f6983c206e27b3c20505a60a4244cc899020e042c548489993e604344c34881910622023c7c78f016120c641888391131209e44688269ecb092c1a54f6390f61ed47834f618e0e16143a54f5f8696095c1c64f5d93920d6c5934f5b90de0e4a7acc30906ee0daa437c0d710dd223e448888f1dd93d5e0728f5588fa02fa3d8c0d50f611ef644487bc9ea707ec30782429ea321ec3da4f4f8f561df643d877c9e9b05840ec4f4b80a202c479581488fdb22443f642e58f7e1f3c172478591161e127a4ce8510753d1e2f88f138db63c4c41d4f4580860262794cf290f693cf60f483929e4b014c79e4abb808a02723d8c03901311dd633c8aba8edf1ec43dc876f0eea1de44088f249e871e2c058477381621e1c3c5876f0ee61de44068f259e4a01927a0c87b10193cfe3dc883510213cf60fd823c9e770e6c1ef4f39873613ec1f24f3782ce3c0a3cbc0510196059c05887870f161dbc3b987790f2e3cd6030800302813cce3c287cf91161f3a798c477017d3cbe79580b09e4f3c9c0584f2d90f61e5a795c7971e5321ec3c54f278f1a3a9c0a047d58eea1f52792c00707bd21be0db886e8f2722243c94f2380a200cc06481611e0701840588f030ef11e9643187a49e2b3c543d84f218392050278fc8890f611e8644587a0901322244044f1d83b202c478187a89e3703c40a947998f32218c3db4f198282018478bc7931e2b22243bc4f13912221d2788c7750f713c3e0f485c89e1b224c42bc88d10ad3c2e06881d89e131ee405887750f1d3c1e0fd823a9e0b0b8405887cd1e0722243c3486f808202623bbc77710dd3c0637e87491d0f3a1c3974eff8916115a77ec22d06513bee37b83c509c53b6e76d87ec9df3081c10486f09d6b1c443798eb48e631bcc2ab87309def07ac77ac2fb07253bce03b82669de301cc0f581929ddf053c1a74eed8dfa1d2a3edc88d0fb53bae08e8ee98df20c2c1954ee78e2e3b52772c6f30ec61cc2771c54d0a453b86101802a9dbf1c243a54edd8dee12f42a2811f09c93b6e44887d895eb15dc57a4ed98dee0c34092832a9daf1c542a58ed58ece3b3243cc8790db53b4e25686ce9da31c443a94ecf81ca0e4a766c6f30e613b2e0f485ca905b22444164ec986e20dcc18c828a8fbb220c3ee4ec786020bc405f4ec5804a009c2f34ec38e1e14cc09f84fe9d831b7c3a04ebf85a60a2a75ec66d07a2115a75dc6630852115a75cc7470d7a223c44888689d6f1bd42714eb58eb61cca759c5170a1e040a194c6f906513ac60bd80f1025d30c66188c39987218bc31a8c3a987331043188c38986330d4619863318611ce63b287389d5f1ec444487cc8fef22243fb4ead8ec21d02755c0b703e53aa64078ea790c61e626cdc30d0651365e05d802a8407080410186f09b27366c6c984f31b2d3a963b387388e6f1c4c39b4ea381ba05fc0f94ea181e204c274fc55d0e713a7637987388e6b1bcc38887348a4b0b44357451f8a4a1b9c28f45c18b821d022dec5bd0e813a6e0f98e998eda1d0274bc3f70a3d088e11a822300553a5637087409d270b541464e91840a0a22747c87f107b223441e4e8d8dc23a2e33887409d13188473f44b1893e12c405f4e8790fa3a16448888e9d073a0c62c852d19053a0e298853718993a0626084c3005539fe10282d304a9) (ReplayFast.packedGroup 6 0x1f2c1508211042623d4095832ca167047c27250b1a14e25242ca807b00fa42c485d89230afa160449788d3097e15bc0d1891b2182429c4a485952162258c85d89230afa24bc37b84bf0ada1fc444090b30e82192c3a850b38df61c6c38e87111276243c4b390b9216542ee21490bb0ad942c64af8755217e248c4b186e90dba1bec38d871d0e2224ec4878967218624bc29690b12179430e38889670e3a243c38d893b0df61b7437390bf1246258c8538949217242cc858c87f10ae42c285fd0a7129201ec03e857d0b0224bc4698595097e15bc0d1891b217e43061b683090eaa1c7448750bf92c601fc03e87f10fe6220442a86470c92426c33a86d512aa1d4485a86e90e3a1c44294890f12ce42f6397863506ae255477e88f4a1771b847fa50b98c6a255485bc551216b0f2c27150b38e5e14a429a835709ca22d409288f4a163426c7b98954a15f122c856c5510b8542ae1408656a14f42642bb90a6a153175c2fe50a7925e429637b8740a1470a041b750a1861a0dba84fc30706d94276331866d12be255484dc07f00fa424284cc07f00f201f42bc857b0aee248c469892f0ce2198c33688df12be25542e8864910ba1f2c1508211042623d4095832ea12f220442c509585e60e32849c07f00fa199c32f895512be42462e886488eb31c6c3ac508f80a620447a08f111e86002c11e508d80fe11bc41c508b86ce0e1a6bbc0cd0186032c6bb50898736421e1ef90859f720192754c0e51f8921d602884fb10ea3aa40a45083857a0dfa840c03520ff032c032507d8bba195283dc78f0ffe0dfa83cc03507be41de7dc8f7ca0eb00e404d507385a21b1c23e86aa9fcb03e47f250718b3a41be262856ca0db03e40d3506b8ce21172834c5dd0d59419e35a86070d09419619c81408b8b157c2e25063838a3fba830c1cf0682050282fc4c50b2215b282ec15302b6142c0ca505b81e606c40d350598e5a18ea80ec6612039415e0d381010ad9415614a81f904e53fa62f28fe88c3b185c30e86f0a0a721bc0db804105560aa481686f7208141461a08fec874f0ea41d386f088a31144820504f90260f72826cf150479412e34a8750a0930c2c1945047890a0fd2822cf1f2075166638d875f0b321d52821c783104a1252820c3890e8140fe331865aa07b175c2fd503b866e3c1a81cc059017d0186061802f00c140de2e785f2a06b030c0178f7ca0671d843a950318cd21d02817c36703960662816c131027203d4194502b8a8212f477d5029872e0f72813c691017d40963bc8f8aa04703c40ad502180260f7a80fc331048140762eb865aa03717743154ff99ff23c1a80cc30706d1405e0608f8aa02b10d41db501389f60522808c73d0725403e08a821b005540363ea82e6a017196c2eb85e5046d40261ce83f4a00f1d841c9500589da18141fa5003840608da800cf110f023e2a7ffc60b1e723c927fec47907e93fee33282ae9ff31edc3f4835c9fef12bc36942e5894a1b4a139c2b905ca09ca7fac6630e813fce01280fb065608da7f8c3c70cda3b042fd4fe78f563f8e3be8f8a9f9719941584fb382de3df27d8c2e11e461f427cdc0e503e53e6678b8f7c9f230e8c1d086f08e6b1d6c39a4e9d8ec63a72790c1611e413e3e1498fe29f1b01040db8fe69eff05747c5435182aa1c8c1a5434986921ba41a84f5384823ce679f83de9e531cb41b04f238efa0192034c04f00d13c260298f089e33014c7944e9f81923ec2448c07f1f351dbe02a876e911b070c791427180fa09c2445c4671e31222615e82e6910701fc7c7487b80fe3eca2c7c4750b1d21e602a8f5290eb11b479c487180ba3f2a433c1c31f2121960e18f7e90c711947cc485f8de63a7a032c04f00c9019e0278066833301ec0cc423b80a608ea139c07d04e5066e03d819a833b01ec0ce43e180aa0f821efc05507bd106e03f841a87bb01541ee43e580aa0f921f1c05507c508fe029823e8487014c121423d80a608f2120c053048105260288148828701440a1414580a205120a3c051028d05060288140883301fc20c408780f2021a044c079011109d603e8274883b01fc20e485b910621e2424c883109120be441882e8fc7220c3f1483f910620fa3e2c88d0f89213e43d884e8fcf21ec3f3483991123e3240ac88910bd200e44488148feb200c3fa47e190061f823e5c8030f9520ae41c882a90ab21c442d484b90e2212a420c87110811b6e44886da90a7224442a484591222112400c80110cd21464008852904b20044124835906a2192419c83510a11fae41a87ea900b218c41947e990c61fa23d6c8630f59005644580148f5f222c402477191161eba36dc8750db500563b880149fdf0324030c04f00c13fb61b381cb05860dfa783c0531e0d3c8607780511e411cc638987308e731bcc39c47378de61cda752c6f31d4917f637a85fc865b1be41964e8980b63a2212ac05b04a9139637b84e482a701640a9415980b205620adc05902b5055e02c815682ab01640aa45fb8dea17ea301c6f50c0517fe37a85fe8c031bd430044eb8dee13aa273c6f709cd138e37b84e289d31bdc274432b8df20caa197c6f9065d1cce37987329b371be46cd4e7f80b639fa7f5c75f0e813dce336874080c33dcc0304f1b80b205ec78d40698b6a01a27f4c5e300551f2643887c89fcf035c04d80991fbe)) (q (ReplayFast.packedGroup 6 0x208a403c419076a201c40c504b8eba412a8e5c69b0bba189278ec1c51e39472638e8752a38f035c0d98098a38b131c8e1c3ad0de105ee0bd81548da30b0412146cd8d9a1cf436851c181fa144c0ad51bf839e05228dec42120e146ee2a385c3226a12c28dcc4830c9a0eb421951b78b2a46828dac89f1156043445151b3a36622fc08588c6a367042408388e6a36326440428978a35f271c31889c4a35b1c643a851ab8dfe1cba8d4c4bd234f1c8c3784ffd88223ff420a51a58aae3bea8d1c5d10bdd468638e915ca33f190c7868746a33b1bf4397519b837606e4020809ca33310a422e51978baa17ea8cac7230a39464e39e842308b5243e33c85d1121e190a8c8c6770ba6190a8c7c671012e0ac28c6c3bd079e00aa7e8c0191fa1462e2aa829ea3130e3416d86bea30f20fc43651858e2645da8c1c225055946063b3855b1d9941368268064a2ff01dc134517d905a13fa8bdcddb066e3722716cdd7067638b28bcc767071d36d609f8db502e633aa8bbc7670e6545d616d82a2916b152c45a517383de063a8b8ce850e91392e1bb8e4aa2df199c3a0516d85fa1b4a8b5c55909c945a603b854d07e210428b3c0770325459642087dea2c714fc87f51618ba217c28afc4bf0ae545763b08754a2b709bc1b6864522b321543f9515790aa1912844c46b21111fae3f58780a2ab07841c7454f8e2a153c76a420b84160834378515381ce12da8a8c46f0736183c1f2514f8c1e0f8a8a6c2c703a63d0a8a5c121065d45263828748a28f112c3a05145859a0a948a1c1ff0511223e447887ca2830fa4015513580b244d289fc4c5219d44f62e885f2a27710ec21b8d4ea2731afc89bc777110941de83b83dc82d3355c0b48d3ea26b017428f4de781ca035c6aa4de59bca379c3048dbea10b119484283e2a0ab190482a5133805e021e21d8086a263011c09a512f8c4209520ccc1c901de0662896c6630cad44ae07680ef1a812036028880ca253012c0154f7185720b843df8f70a24f11cc30383dea24b03e40ad4f2f83863cbc0a342ab8556448e06c809c9c9709bc33c8e4aa2430c4c1b7511f812e06fa88ec55f0b8d446e2448524a233158475250f983de0e3a87bc3391b85436e2e785f0a197184c422883a9e8f173c7a3496b844a0ca24b3c11d06552526092832a925f13142b7413981e6069a099c139003204ca491c6790e91234e1e385fa8aa70f2c2fd41e792d6234c0f389670afe16042bd892f124625242a9909aa1731bac2fd496b83ce259c379896b12bd426e25f8efaa1330b6c1c6496ba13243e24b1c4bf09c5257e3b3874092ab197c3a0493b81b612da48dc4e30dce3b32487c5ef107e216247ac7630e81237e37285fc916b1c5476641e783ce24bc86588df116a156414fc4bf09c9079e14f895f0afa248c2bb894903ce0b94296893a91bf432c1ac835b121d079e47a8955123621fc0f3896b0dfa43da362c4a305eb07bc3b685ca85cb10a482f429f853e248c362829f1246432c25f84e50aa215e44a4429f91ea255484d8859107e174448d887f03ce25ac37e90b9125e0a7c39784d70bdd0a7e47a89550c6a258c33490b9125e426c42e87cb00f201f42bb89490ed20b9416d82f5053e237a85cd0cb21d9246e47a895510ae246c84d895e9237246c86d894921b2234c2c0857f2172248c49783c51d75436e86590daa1db12fc1e284e89237432c48d894921b715dc49784bf09d215e4876491ba196246c49186c5097e42762a884e4923723d44aa89630c6a215c41e90cb03ce427448d892f097e13a41d885ef0b9a10a432d86550ada0b542c986ae9237215c84e891b076243ea48dc8f512aa18d403d87ef107a01f42f7857f0db2234c1b690db1235445e25f84e8a22b0c3419551138bae08a42fe5111897e0f44274510f84c2175c16b86b0a21b0c2c87451098e460d32881c76b05fa1b2a47ad1031292442447a88b50ab215dc4975109a206432c885892f0aee2522881d1092205442e1e584ea91eb432c47a5109a196157c8845103a196440c884c8b511eb0d6c47a9107845a0cba882c76d0b853efe3b48fbe921f23d4774890ea20707bc865910180ee065287fc4bd09c943f642987c2a1f7128c75d50cba19624bc2bf88d30aee43e686c8948a1ef1cbc31a89630ed243d633482fd05c943ce0d190ef885215ca865d0cb11a615ec4a484bf21de43c62a884e2a1df432c469858121db0f1449150eb87a21802874c723029e0d32873c76d21cb1be43a050e38b0615ba870c6790c8d437e3b48740a1bb175c32a50db83460dc43718e98a1b31db486bc1e9071d4356214856ca1a71c8c0a7854d0a414346391814f0a8a1482867c1a30add43362ed802aa19704ac08f88f506b622d2864c0770829431e3b582fd072520863d78820a18b08946cd50c3844a4122860c76b0e81079e3b081e6a17f0ec42f750bd825213a2858c5db0bb200aa853c4a708b5227625f856c8d8b15f449744b58dba1d020f3d0b1214e25242ca889d0d8a234c3ab86970d2a02fc0f384b50b91424e34b80be8d8b1b142bf892e8d8b42c437b90bd2162429c4a485950dee424c3a886950d2e22740f385c90d8a1d020f3c1e7017d424e37486f72162424c85ec8d3217a1d0285cc4a9217142f633490b98b02248a849c6f700f201f43a086670cd6424c4aa88df10ba) (q (ReplayFast.packedGroup 6 0x1af2951c6e522ed4a86179822905694a7e382867b0e8d4a760c481f2a53731c433d8c68a53319e433f8c9ea52f19e433f8c6aa52b19e433f8b86a5271324378529181e20d3a7cbc0d31f2d23d637988f4a447488c0c9528f85ee0ad24afc6f312bd4a3633b8c6ea51719e431a8e86a51321643245287a33a1cbc3808b6ca50b04ec27f52838cf23c02940c855112e1d2293fc4a701d149f625185c8a4f719ec8a4527986ae2f1a93bcca706ae2f2a797c0511e5d49d63058e86a4b714c492d5273a12e46aa938c1d5071549be17982b4a4db0d5c52f526b8eae1d5438c876ea4d30d5c5db52678e221d52932c35714c9498e440872ea4c314c44f5525f92620d5c482525d9ede1d2292dc67b0b0a3a1a92cc2d50d59473606691cca01f08ac8074069819a01a27f9c0f11fe5418e0b99062a19718bc86551f18e0a47c2031c0cd00c5434e26290d29f6f034c7db514d80a6453292bc47b0b494216066908490eb074443a508b8586422a833c47320cd3e1615d8f849f6700c47d952038cca480a92ac1cd033946a637b91a8a29f11cc8a75065839e41927fbc7691fed09c61618270911703444455253819e2222441c46f110521ee235887a8b1f074c2c74879858a21e2905c463241544be31790da90bf0b5c89747658eca217a8e4c7612391437633090dc9da31d6c7684e9185a63a42928c043046d493e0f28390a49b10cc25f839f09d1492e0c08eaaa493183c31e5247834615c2922c73d2159490e244924185aa02fa91fc6e906dd0a8610982a0a47b068c908523b86260d2a48dc73d123548e62a084e2a46f15444b1523590d61afa919c54d0a3d48c638d9032a45f20e400683dca45b1c841a7922b8dda18aa914c5d70cc217f2076c33b02ce03b40189229028202ac05182411e2a3df2914c0310f363a9c788877f048202947d95227861a0dc2912c39707c1488e0ac902303291dbe24182d50ca21aaa31ec63d0edd1b460fd86d0a443167c497521f8ebe1d5290ec047026d486e1d9913c999f1c2c3808707197905c60b88ccea43317d48c386bea42f16d424a5215815e02b411d8799028d484e0fb82c7047541d606a9074a42312fc2b7520f8bc200aa743c6fd1d0e1d1a906c9cf13720d5c51746cf8ed61b3a905c399086e106275fc2051d7d482616383371e310ede01b85ed076d481e33185e3084e1952902c6290c4a0d1c38f815a8d5307f412a46a78d4e02f4354520385020aba865c5cf21b619ec865520183c236463b0838e808b011404c4cd599aa059c6c851ff8a5e14cc29a8c5a925347fc4958531125147fe29b852d126947f6457805d00b214ac29b88ad1176147c2c185b6a39f183c8e74e77817602e43348e76a3f7074427d8142a3f31bac27451f780ba016c38f862aa3eb0d0443251f383ee08ea8f8c67b0c2147be0fd8f089e4b0b0479251ed8cd61d028f5c165038607728f4c01f002e1be437b8134a3cf068c8e951e38baa17f28f0c6eb0dca148a843c8170f653c0e2e785ee8c5b0b1c7d046298c5a1b943144e7d805e3c0a735c7930281398e37e87469cc310a432a4e438ce2025c22f4e418176008c4534e318736106269dc71b1cf924b610985f4914f19a432f84328c7b004c00290868b6f478c2ab892d0ece478c2db8727236a1ccc38987111b1234ec7358e3123c218f44534e318ac2229231ec0cd1c861acc245805b0046005c2328e311cc239047c587810f0620cc412863d092617a421a83d89cc3390c05d80b900ba398c358865f22d938c6730860b1c6139ae2b088b29a77122c02e80570762103a453c05b00ae229c6844d27806a3df41db87af0ef505b602c805702d933ae09581f2925b1d9c8f191b50aae016439987131b12349c73588a7125a182c0b38dee925b24b42bb8946914f016402b8ceb1a760cec4534d2780ba016402b8d2702ce378a8f2c66f0e81478e2db848b00ba015c20950798e2e477a834c39720f138e605d805d00b238e42d24e7d80ba016425e85229b1302ec38a8d889cef198c3554e6d80ba016402b8d3719d613cc69345b78b6e3a9271cc4c50a45362638885a499a305ac66d416d9b1233440b68163199d334602c8d8900ae336c0af8cd09b1305cc0b781671b1136d612187990291229e305890c8b6f36d445385571d6a02ec2a585a51cd614a402e805b00ae46d483485b71c72398c36382668b6f02ec2d2805900ae16da6dac8a71d6a02ec2a585a50aae14a402c80571c8646d483485b7921a251c49689391b6a12ec0ea85b69cd7016c02c80571a12059c6e24e43817602e402e805b0c0a1abc7318e411c6a181c7214e639cc639ac3048e6c9cc7182c3078e7c9c73017402d8e771cc6182c71c48a78ac2229a834c0bb0172017402d87130e6618ac316876320d1478602e805b00b2378c19d8e34914f3ad405d88bd236a22943b391770dd21c542d280b300b601647168377114e0dc41c781a303e546d638b9176906f005c010866d0ce208da2dbc5b7106e3b0a8d9d1b32369477e02d805906160d3a8eec05d00b6476e2ea862a906f20b441b477180b601641a4421783ee202c40887711e2220cc10b823f06ae18e2031c77f101e018c1ee5083838a420a8ecc2bb1e113f560b38fd48edf1dbc11e51d78dd61bbc10751d58522474e1898370a3a307dc8e7c2c9047947362488f239e46) (ReplayFast.packedGroup 6 0x160c867541f83460dc239ac5610e694f761e293aea647168421085709f3b12647ce532180ba3f028afc1a322bd4bf605b85a491a7068c469942f278a4f7499192fd03464c8437a94310e2a153c262859d0de215cc18d941ea8631d9c0d185a5090215cc3738732a85f068c913542d86b227d2a15c3eb0c493bfe20b8efea8531bfc4b45427861a259aa12c22d0bfd508e26386f0a843105c1d88456a83f10cc00e813527fd50762c2929ea8370f3c2ff4c2f98ba15f461754198afa30aa9fcc6771945234e33688d2a74f0f1c22b52fda7ba4fe497e93a7169a15f45ae53a7a74e4f749fc92fd282f15dc2bc8b3ea74f068c9fc92fd23a62c844768359274e26b439e81e107260bec8cd52fda7f24f7497e9413a65a15dca0954158cf21c243a354138af2306a996cc5b0afa30b297ed3f9265a068c8e993dd0aee15e497e532da65a068c8e993f90afa4dd2996c1a323a64f749965411890210caa07d3a3226e4ad2a06c6670bf54e9e1b893a706320c6c8c6540b8baa17faa04c3f125b9501e0f090c6a8031c84a0054058cce478aa01c6670c0550061f8862aa7ff06e40de80d701394ff61178602a7f7167c89f53f98cda068c469d32111a54fde62e853d13f13a5e78d8e96a7eb11ec9f9c42108ad4fc624085a4a7df4f1c1b753ed86ae22929f5c1b9224a063a9f4c05900ae06429f3c357121126461ab899097bb1bf438186ff17b94f960aa8348a7c7015c02d8266a7bb0f2c9ee475b8902120c3ad53dda78a4f729f0cb2106b226b29efc5d30cee191258fc7030e022c7a9eec4bf247a068c2718573090215042d253db8c56189412686aca7b304ac19553d789c61cf485c53d3a7a626d29eac9b106b22c929e9c35916514f3602b805d016602ec9e653d1a7a226b429a8b60a7a314f429889aaa79f0b6c1c553cd896e103a9e5c6791d0d4f269e38370960726842998b02a78f0c6418d802aa78b068c764c3710dd23b229e1c2cd05154f0611785fe9d931d847648373277f0b543a953bd8dce45729ddc91727730d5445d49c986ae0d6c4e453b7873e10ca9dac6791cc54e661ab9398a76712f491c49a386b6268a906c35b24194ec62ab8ea4a75f047c9d6c55909d54eae37e867b0c663ae29a3c11f268d4ea6390824f0baa189a9d3d3210bf54e9625c84e2a74719ec31986bca7430f2c9b652b18cda4ac29cfc5850a623a1a9cec35514214e6e1ab8bd0a7330d6c4e15395a73215dc9ca5309a2421c8c984539998ae15ec54853978f62103a9cac57f15494e4e2e7912f107621047428845110a4a7c8f884ef25694c0e0c3838e8eb71d6c981526ba4d61d8491f539182a6149a540c57b0af22a029c7cc290b022a928d2c4bf23491b6636c8324a71b1c842f086f0a7170dc43748624a71306d4274538786ae4e161ad89c4a7071bdc860c66921814e06747872ea6ff0c4c8d4537d8dda0dba9bdc581169917ce3ee883f064a4dac2f9537986aa2eb2530c35714c14dde1ab835b12f149162579244a6eb0d5c5d153738af623529b8c5db043a17f29b7c57915454db63339196a6d70ec408284e8a6d32ddc2bd8a54a6cf4d9c542857915514d9e2c0857b18594d9665792f719414d8e9b185790af629f29b1cc250b022a829b0d361185e160455553618af215ec5434c37993615e461b535f866e21644248612a6bb4d745a1858114954d762bc857b14894d6e5a2858114994d6625f804b26af011c27453558cd223d29a9c67f25ee3c348a4535184f2463a9a7c6431e1a398a9a6c31306e94b16962851ca4e74bdc3189272a6974bdc7869344a6930d644d7534783c206fa9a2c67f0e0a1d1a9a1c35715b94bce12792f2a68301dc209533f8b022baa99ec58118254cee59f8581148d4ce62c08b3ea66f15f4540533590662042999c57f14694cc62c28746a65f15dc52e50cd860a1c3436d43d58c0617f41ea90cca65b0d5c5d8532b8ed64ca617e838ca64f15ec5a953258af631727bacf750da54c8e0d192d90add4c863768370a63f092c1a4531d86264c6e390834ea63313148ca456b8ad61bc298bc57715514c561ab8a5ca6274c2489053118e46053c290530f85fa1b3a986c7170e654c2e38f83f10a394c2675f923aa60f1294364530596f219fc5b853038e221d42980c04301414bfe1ab8bb2a5fb0d5c5d052fb8756470a97cc52d0a6e31f297bc5d30cfe190a97ac483017d4bce390923aa5e31b9c2b74a77a5de4bc453b857915154bc62bd858118214bbe2be85770afe29ea976ca950b02306a975d16506494ba631891aaa5cf11dc2e152e584520aba971ce8f233941d6134907505694b868c685faa5bf11dc21952dd8e3e189296dc3a508fe10ca96cc6ef06e148fe91f8754a5af14b454c4d818dfa1c146584c818a5a32026becd811afa1aec6c352d5888a258a969c71b0de14b4674084e309ca0e7c08b802aa59f464484b92b4965b26e41ac8b2ca59b0d6459352cb87a642f2964c35717a94b1e82d85c6a4cf1d6c933497192e225342c2893ca4fb1db40f4927ca58b1bac31252c3898e00aa960c14f24654afe37a90c0a57b1d843a852bb8946441295cc4c900554ade1ab8bb8a56b18cc8d552b38dd61b9428e52b1878e465a957c67b0c663c02956c6350d7d4aae24186aca553034c15e8f04a4d71d8493552a78452180a952c85710d6)))) (q (q (ReplayFast.packedGroup 6 0x5282a56c721292a1bc2a55c39d293552a61a794a781fa1bc2a52d4950695528e59d826f171d3036660826f1819528608a832aa93f1c8c949549d822a00aaa4dc30f062200aaa4ac315292952660a5818ca92f02d405b86b0a92b0c5c0155493834215caa48c5770af23072a47c72309920c5c378548d9d0200ac08b84e4a917025c22d5489829e0d22a43cbdd0e5d521639286f081eb03d407b86f09f9b1bf47e65483862e0d2aa40c307060a2e6aa3fc08b037551f6266856e991b1bfc646547b8cca3a62a3cc0170046015c02e83d9082151de2428412a8df51bc296853b140151d629a89f4a8e751cc296853b132d51ce5788535132951be625853513e551b61f48412a887054c2914c918dfa1c046484be58dfa1c0c5f253fba24a06e25c3c6310c6a2e1a9fcc1a30ae54f963738efaa7b31c1464553c5846e09829dfc4170c914e16589821317114d963748ecca6871744321530989461032982c3f10a8e104297fd39d065144e633c91392339113e226844f251707a4863444fa83e1b8c226844f24f319cc74c444f8dc61bbc22681e90eda113c3a052778426510a227c1a3089e15ca934c0770abe10527e6c7070e122f0a76bc4a31f993b269df836e893712ac24d80be92db0d6c50448d386ae2dba226c44d11a625b476b8c991d92507a91cca090a6a31f2764c30d062649e45b74c2d86b228224b6cec9283e0c4c186896d089a234c91c8577283e0c4c186896d089a234c61652399dba430260dc531183543068609385164543061ab9348985b4bfc5aa4c1b8a7a27f24c8c531188d25b6469844d1dae25b45c093c5283e1bbc189844d11a63b5c5eb8c1b286a3b741aa8a1892db0c349ec444d9dae507c186831312da113493b8b72889b43049e28c2d132225b4a0f831306061bbc0d190cf286a15cc2ce844d2686041491c50c192da507c1868c2d278a264418d86ef27ca50d2616ced712da507c1898bcf0dde0c0c2e88991061a2ddc58593c5195e1c2410985f310b2253c0d190cf286a15cc2c1859d082e11348cf93650cea51b24c8cc2d1322306c4b6941f06260c0c86083571762135c26c92d0a183507c6168c1b12da0c4c9a14c2d92da507c1868c1b13222d4c29d89ad06262c8438193c516f2174437781a3219e15cc0f08583082e431c8cf867916e926464c88c1b278a25b4a0f83130dc61bbc867858306ae2ec45e8857d25162e8c8608bcc9323306c4b6941f061a0c4c5908703278a2de42e886ed0dc61bbc0d190cf0ae6160c20b928b233e2dd433a8c2d260925b6a0f899124d24c244b683130dde068c86785730902113408f89c892db4f144c88ed712da49a4a0f831b06321bbc0d19435219e15cc2ce844d025200ac2bc8425187d45ae08f916aa613507c1868991278a3b5c5c792690dde50d476e9308a4d3507c189899118364fe42bb9268a7f3507c4c8830d277715dc5ac5309a61226ca968c21325d644f289fc359134d264676493bb283e0c4c18186ef034644fc2b9859d27f2113408292d11dba264491cc213064a1f7c420913d076248e2968c6ef227e16740d18573089a04a476e84170b064fec2e88313061a0c64a37934f269619d4a39835911464b42a39c313061a238ca368b24a8df3b7459653f9a83e4eeca37831328e6068c377857306260d5c2bb8579120a4fe45d054738aee51c61ab835b137d51be76493fb0346507c3778573227e4eec18686e928de14a429e85371c7226a49fc9416a8df507c18693bb1d924fec89f85830dc615dca0b8b5f21824a2c5ad546d86360c6437686e9025200aca35c3f30c494eee7648c1b283e0c4c186831b06321bb418186ef1dae48f40d1857327f616742268105025251ac76e93bb11c24b429ddc4170b06174410985f3064a21643ef86430af2210433a913d0762138c28393bb25ba00ac2128c43269630eaa35c8fd25a315049684ec9a83e1bbc0d18ec92869113627481bd089a4932a34c71f0de2483e2ef920e9fa719a41e28fd2a8cf1784124862aa8cb14b464353e59dba26b41ac93e516414e961d893a4a8c70efc2745461906213fa9ecd3d9183526461ad8990a6130d649848b26a8bf0d644da413b82760d2287ac76b21e951762e7863125d23a3c2f8545b85b60982a2cc5310a6e2bc28bed17d10f950562a090fea73b086c115802aa7171c8412785df07d618aa60dced711a6306ca2b4c2da1824b6c9c54c1b9dae306ca17941516ee507c1898bcf0dde253c0d185730afa30b49fc939ca60f19a498351018a9a4402777c7231ddd50562bb8c1b9dae4f1462d8c1b23ce2eea60dcc7318f617440d1837106e61bbc371826b219e160c2bc94151836430463b53e5a2423afc989872327c9505633c94151e1a1912a2bcc9928ab15dc632545386ae2dd2a28c0770821513e3978e8f22c1513629d852d13f540c63ae9030a897105c84846978d2e3b1ca24d24f017d45c68b88868a88f461464e54438ba212ec36d883b0fb244f426d8324a867024c0df53f983461094a1993c6a5334a649fc8cac9daf3b5ca215445860a1c3c42d5443a78a5106a1a86e722ed50fe2bb8c74a87b15dc5af543b9f560e32772c7150a963b923b1c763261950e61088328a5034a04a1bc5d10c8950d60d190cf27e34fc42b954338236024c0de444f889e06ea587c5d3161d455e2e89156a863) (ReplayFast.packedGroup 6 0x24a61ad88ed86661c8c38a8917115e4fa49dc48af80b2015c00f8017026e04d430ac1e103250cce3918715066623f448b83550a9a22ea199c7230666238c1ac854d11450cce391835706b6153445240318666253c0188935115e23b430a872327cd1856199894f0c2a22bc47686ef00b601641a793e69213064c466c92903211856199894f0d8e253430a8947006224d402e80590a46149c2948583256a21f4742929f128a2542457c333129e00c449a805d00b2252c4848359115e33ac46686ef1dc52336199894f006224d44a5890906b223344574ceb8666253c0188935129624241ac88af0dd223364a489671199251638d805d00b213144a2494b8e46477a4a2c59f0a4d1b1e02d80570d8d185602d80570c2a2534363c2fd04cd1856199894f006224d438f805d00b6016402b91f723ba09942ee91e112562514108894b0a52242431a8703289d00c636388ed0c2a251ca8286c711da016c02b803104ca08b44a2826705b618544a3805d0c5219d4199894f0e020cec17e894d0c6a4ab471b886d09e6498a363c615128e017402d8ceb0d8e242230acd270ee2242402d80570c2a0992693c333129e016c02b8631128a349c4768d8b845a0992693c771121233ae1998357129d24ae02d80590dda1b941a74845860e1b6a30ac21100620ccc4a7870106760d5c476822d128a173c2f8883b10822114442861509e64ba2363c05924590cf66f8874f1bb237bc19e84f510ed00c636385290666253c01888af06b20d6c48488ed0616477c8248efd0e4208444a2945d128d00c6199894f00b6016401888ed06ae33aa018c6c7006224ac0c38ee912120cdc883832b128a1ba43768333129e017402d80590c56251c3188dd89257016402b818b023a0494466c8cd0afe24aa363c333129e016c02c86c7115e0d64675c34912111b1e02c805703260644363892b19d604742bf88cc99d7007c00b892983c204da363c05900ae06441998d27129d00c62768333129e016c02c8ceb0062362c3638dc31252349e09288ed06ae5402363c05b00b200c46c58ceb02ba15640c3892b1b4e016402b805b19ba03247c58783104a01746df8dc704ce1b1c6e084650afa1242363c05900ae016c66e8f8b0ef2202402e8dbf0666253c05d84031b7a0e5c8938dc90d8e25348a98635086a349a018c05b00b233ac0ae805d1b7e015c66e8333129e02ec082803103221564033892b0ef21dec40487af1b8e099c8e684031b7a0e5c8938dc90d8e25348a986352029473602d805900ae3374018805d1b7e3704232857d239933ae02c805b0666253c27688af0a6a370c2b188af00b2015c02d8cdd0666253c059816f02e60d6c6c58da719d623b2199d50300b6016419985b70b06379449a805d1b7e13bc6e18561115e155c02b8cdd003e005c0b781731b16369c098917703624bc2a81d1b5121216dc2c18de5126a0ccc02e805b09f613c409f95031c650ccea84833b066537962a5913486670ccc88c88ae866716dc05d80b900ba016c02c8057236a2424a8588ed04ce099475a8211045a25444a28709066645dc8c282fd0e2a251c4a686af126a173c8978de509ea3c4aa85c3552a1346d44845507a86e084413582ae85f319ac3b582f90d955416484872123bd540e2b088aeaa031dc448450aba1560a049be50ab8cca42aaa7fc3cb232d53f62768929126214ac4a750cb8e0a432a7dbc2bf1f6d422e0e5908a9f0b0cec7c254fb812e41aa949c76d1e1d43ae33690eaa333198c8cc52138cde4a4a0bdc0f102f53c9e0288f26a1f31db487c5077866e484a79cc2bd0f1e1f5444448678c1e3ce48e7406382c2018c75388670022000c83b54f9807a3b82a7bc3f10a9a104aa7ac2f705d602faa72c75f29c953ce89b94f18e0214d439754ef8e321a943a9459b8b3653b63af838ea0e741cc3ab54e98bf64dc48c64ba986220caa2cdcba9243e2ea4488859b29d1451e2aa84e4975316540f48a6303e21c64373875f12221d5c8498ba90ede15b25d4c6dd0dd21b9c3af836f0afe16045db8ba90ada15bc8a3905b09d1424e34a9092a9d710842b65057a0ae15c2a74c75f0ea60e3c1c694e785a23e7aa72c5950b91538e03b814f0a9a06429e0c317062a1c848ee85d5271646349e09494911f223c8ce54e181164a3aa6fd495293d53760a5834ea623053c98886ef2211536e37386e902055366046845a81ab035404e54d78bb20f0c2fd54d5a97e15caa69c6ed0dca0d322a4c54923c14f6637e93d88c3f187c37854d183d206faa67d071017d508e390862aa527176c11085fca26306fc0dd80f32261391e015819f2791333e26383ae991b1c8ca114235999e3232111c2350445304629e8c109c4309bc14e4e1d8b2224ba581cb03161535e638f9292985f52446174d739ae6391c6bc82991c4135ce70e8295053635ca70ecd6f052e38728d3d495234d53367c392570ae1532e2c1892ea8fb0684a3e54c9859a0a328d3c4c5234d531e16682d10cad53161668288a98707fc1474cd599aa05bc0af8ce8a98303e40a954bf873e00aaa5ec53713a552eea518ad4a9731bbc19554b782aa0d3a9eccccf27b1303637691e112ce0cac08a8152962f303458b54b59dd60c2c1a854b3884a115a1a8c351069152c626681a1294252bea088572a94315b42b784330342365a111c2232936)) (q (ReplayFast.packedGroup 6 0x360e3b583909a134a94321493b809652fa224c449127533ae0728f30928f034c7dd4945809e3e221dbc437076d24ce23890289257038402b8fc492130b4c05f428d88d60e6c1ee420d851a0a2410686549203074480948f38cca444a473c5d70cad1cd634786ca831b238c018873511e6239c0c693728aa719842eb855291cf239c47988e300620d5c3b8818d121123e61e2840c91e71cd447380310ee223e239ac8e30e6a01820c6c05900ae0632473c8f111ce238c018805900ae15640c8811f0af622fa478c5770061238e03088f111e61dc447148f380c223c445183591d6a23f2478c7710a0223c41aa8eb5117523c675a891691db19ac75648e99fe24f32468c0c3211122be1e5866f232d13de3bf8f7c81db017402d862880c313dc0768061017616941998031115e24042c288e9120215dc473852911a224ac47688e291d3016c02c88f091a3017402d862b11e64abc6de48af80620d5c3b885010aee156448244f789ee03b6076893f00c222bc2b088ac915f03b4474877106aa241a076c0ed00c222bc01885b70b0a15dc2ab8932915f23f427ac77106aa245a076c061006203b427a85b70aee156449844f581da01840188561128d03b6468803080c302ec2d283330062016402b8061032203b427a88af11a322ec69385b6915f14cc66a44f59daa24fa076c05900ae064407688ad0a7a3352076c05900ae064402e805b0a62335445e8d271cda399471d8de91b2636ec0764061915e01844a08333006213d4298853312e6460445e44f5915e01844a0890101761694199803100b601644a28e6d1c7637a4468833b117a24641a7923b0dde13d24a2c03119d6349c1ad835512e63b9c4a24ceb8176169425f856f0062016c00f811f034e460491d897306ae251230ac1a325b1018600f801700c204d409b805900ae1852468c53302ce37a2464c2c706fd018605d85a51192342473685b7097e15bc018805900c213e446a8ceb216606c46f488bb02c2385a27cc57b00610186736870700ba016c02c85311cca38ec6f484f91b1215ec02d8e3b00ba39946dd84bf0ade016400f80612166069c468931d1181018602c8de9003e005c09781b1036a385c6c1816103860182684c5b7127e13de27b88e8919300c4199801f002e161447488c9035204bc8c084f7127d232625f8585119242cc693835b1daa251a675c529006253f429990b31175219e374941e8e2f11cc0fb88668667342437383330ab21b1c67543338e2e1dc428083329a130ccc01887170ee21c9c47cc57724bd231e2bb857b118d18368f6844c831b078408f8559031914061ab835b114913d602c805709e913de02d805906ae0d2448344f58322064c19fd05b0add0cf6489848d12050cce018871706661b7437380bb0166017402c88e90a62342438c876111e60cfc2c1833d09ee13d42b68741082e390447c92cf11ee10a447284b7091a377a19ec33311d200c419f8d090e2e1c74471871911e614c402d80591b8a21fc43e8dbf067a370c1ac8dc711450cf641686fb0a62140438e88e30e3223cc02c860f0c1a182c19e4dbf8e3a238c27d833b027e228c298805d00b6371c719433f9a121c74471871700620ccc02e805b00b20cfc6e089511b7d370601883330e2e342419f871d11c623a42988dc100b6016425d84f911ce23b46e14dc18062370419988e90df61c5c01885311a121c64479871d11c6371443e882d1d86228c27f833f00b6156419c8e2a9b8b4ad46dec6c711f10cfe38e88e30e3223cc47485310df601646de860b0e5e21f419f833b066e375a19fc71911e6183438e88e30df6371427c833f0db537163a7871911e6183c38e88e300b601648bd4dbd8e3a238c02e805906760cdc6e74d0980620ccc47480bb0b4a24042c28d0900b6017471a80591bc60cec6f74d0980620ccc47489010b0a02ec2d287170a62016c02c80571b7a38ec6848ddb1b8923c64788def8692238a6edcdc702ce228a6e3c5591b8315dc4734dbd8df601646dd88f30e42238c6c484bb09f2239c6f488ed8ab223b26ddc60f24e936264788eed0676518238bc33300621c5c47e88e90b6e1c442c2890092a30ce4714494d92a225ba38bc031129a1c5c466c57712611c5e19986e7006202cc011801f002e00842db87111b121c5c2b081351a4e05b40f9856d12be233422594a10cc20f62466ce4100ba015c207844727991c5e3888717128a016402b801f002e0d5469388cd2445349e45e8585115933ae05d80b300ba015c77d84b7082525462468926929f017402d80591bb636ec3078dce929b0ccc3738057129a1c4438e891706aa22ec2ac92231df607849b3494d806202ec02d80590b4a25342db894f0692245a4a7c05b00b223c4716494da762251e4b98585127d25164838585123123c602d805906720cdc6e2433380621c54391833311e223f448b835511763b749b948f186661c6c38f872311e200c41ab835b114a3b74484c57b118123c6471890111e624242a291350b06258c1d8805b00b20f2c47885cf0c6217bc41d8e851dbe24a619c83371b8d242647188ed86b2228a199c7150062016402b801f002e0ccc47688fd11ce14dc48488a3026a3352484c05900ae007c00b890891db0ccc47689290e46016402b894503264fb24a2c72300b2015c00f8017119a4fb249ac1370321) (q (ReplayFast.packedGroup 6 0xb441c64dd79c6e292c8c28aa906ae29741008aa7049e084416e82db04ba0bec7a28de31c2e390216ec73d07190806390824f0cd60bf433390c704ce00f4751823704020d3a14ecdd7154619ec71b8a4b04221cf41c682db05e628e46ef8aa905ba36f43198a6f15420a74330826f1549377e71b8ddf149538de108822d15423914554932b1c6e2a9a722cdd7042208b45508dbd15461cf401886b3071a0b6c12e82fb1e8a095c70b86291c820fac33c939d154a17744654dc794ba04941ac89809b7b1cf44398aa7213238ea439c73d26511d8e4398763149636f47228dc7154e1dac3654dc7842208b45508e451b8e2aa47298aa3219637142c58239066e2a6452e872306160d2a729c22d154208447228dc7155218d437e8dbd044a28e411580311ca60b7c72d8e650dda17742ef832b154a4e74088944f1fe626040b58df09ccb181401888cb273a0e549c58a5d06b226041f5807725ba39bc3128d3d15321ba47c589490ef22a2c404852d07be11c474348cb8df20c44195811101ea260439088ca9cb7089401886791bc62a9452e85dd20fa195c1ac89811de63a4488a811108624e72729c22d154239146e38aa90c6a36f472d8e451b8e2aa46de8679154a177483e86570cf22a941168aa10c6a086c11582250062378c52e835913023bcc7488ed9222a2a2c088939d297e481c72983b314f539166de822d1542084401882db05fa095c5538e37155238ec55186291c8219e46f18aa514ba177483e865706b20e948a28981273a044488a4e419c762a8c31a86fd1c8a4ab44358869107a3a142f887490b9a0cdc313872114b938ee33d912f230e4ab26dec22d154208446de82db04ba0bf417d8f45154e385c5548e37a30a46d45518a5d1c6b432c19b8dc49c2f2a9c33a92ad0c6a21ac4369219107a22041d891611c6e46745528529082a466425b4dbd9b7a375e9958aa69b7b1d0c6e38aa90d6636f46eb80b500ea1abc133824f14ba0d644c081eb071536f655486350cea00c42448e3507163aac71b883b10a6385c53783771b7a297271bd12f22c22a8c34d8aa49c6b2aa431a86fd0cea37143a48aa311261a6c41e91611549375e018838b017e07cc16b8ef29b27093c1a448cf93020d24465c35914b91d8e43988cb1b262a9c6eb8aa90ec6233a6ebc2fd0ed600c41ab8a5d0da61b2c1c58f570496375a6c9c0311bbe2aa41ab835b14ba26046f18e35154208a410e822f1c6e08e41258257049e3a441c58aa303d602fc6c98a9921d21bb418b94e89b2718cc37e8d93256a221442586130b9a174c552842f0cb538de554835b13020d5c52e80310692052c01585d929d138d61088e351c6e2a8c39086350d6600c4a41834b0dda0c549c580770056099c11382db1c7538de2c59489153138d611c824f21962a8a6f1c6750cf619e45518aa5049e1c842ee86269bbf46d4467ca5d06aa44644c048cb85ba257c55442dd86ca08441ab835b14ba2604890831304d607fc9958aa725e62a8c33d863321d22a642c58aa105ba0a722c5c63327250b76319867b119e232c114822f14720b7416f858b2746364c9578e8703a6119c83d4d938a5200c42968a8b0796237e74084e28b17297446788cb10da21a44408e85256a49ec94f85290b06074c988837f15321ff42c580b0853b084435f886b107a1f148978aa104520a7451c48739bc62aa446f8aa11c6a377c55386351b260b6c17982ed147238dc52e904914960d6c10989811c764484135829d0f8e1f2c41f8873225e1afc55186751c8138ee51c8aa714de38ec43586bf0cea19ec5518e41849e1c843134e3b860e084c41e87db125a0c941d8810509b64eb45454e379bc62aa437e803106b20d5c4c08a4b06520cbc6cd830f06221bbc090812514de0a240158a8b06ee38dc3f78f5925de065c21285729c6f21ac44986bf124619d432b8aa49b27237c5508de31552377c553818504be364c71d8a5c9b27097c6f18e4115520d6c71b4185955218d437e88cf119608e40c2824f1546173c33d90cb0c26212c424889710da4a7c93d93a30d7e074c15e8d93042639068248a4a830b2aa452e835906ae2604525832f071606141344e3b86b238de03b89809c6b378c55486ed0dca0ca4525835714ba0d2c6f188df15521bb41948a4b06ae29742e68aa10dfa233c4658239049e2a8c3188ddf154e432c33d82130c26212c424889710da4a7c93d93a30d7e38b623381d32551377e018876b05fa1b4c365826104d211f416b80e1017d237e6f18aa90e8600c46ef8aa71c5a237c9b885fd0c061bb42ea85d70bb23bf455186a7149618cc7138357064629746cf8049005603c41a64e339096225a6f1cde31542237c8bb4de39c66378c5534e33a30a2a8c2e787050c5e19ec6e382db05e61afc51c886b10da21a441e88491d0a44bc309927b04260cdc525904914b9378e3b382fd1bc61b4a716c67921522a92714c22d2091385e01890a1222a366c913826b008e086c079943700562a942658def886215b21bec1d306fa364a6f4ca7b0afa2a2a6f1cea5081209a26efc2fd0ed6501436986cb0bfa11f48874ddb8992148a6ebc34907163a8c1334dc78ece0e326e2d27b1e9244ba6e0d185236a36fe73f82609b7b3ba4824905b02224e74265856e9b7707841c54d9381a6119c7824d898ba2210442a95070be1) (ReplayFast.packedGroup 6 0x559e0b08146a42f119490b5565809204da6efc4371bbd558e00883dcaac32614547810b149d557e5908add04262f1aa63c4290cb1344632f94c70d261b2a685cd111cfe342aaaec57f0b023052aadc1ef0715556603b954eaaaf0f1caa05249878e49227dfc5511f7d42e61e590b921e155561e593b2aaa715448854f0581a63c12aa8c6e90dda1892aa7c24f04cd55363058d28a54319bc950554b8dda17faaa4c4070c0548ae374922aaa8f35142f68d4eaa8b425439e82b0aa871bb41a553b98e3217749dc43d58cda0f52aa0c66d0bf523d633588f4a3f3044c0a68545032129be1e891f921d529b6aa08a6f0aee29b2aa0c57b0afe2fcaa9fc027099654f60d38572aa774e048d153178cf218d437e872f227236244424a95a62e2a529f7c57b0aee2a3275cc5a90b663ae213ed53904fa4fbaa9cc02b034a4f22835c3bf084a41aaa9bc4210b2615b2a9ac67105d653d424d842108b554ce2bc858114dd08862ed822121d554c62bb8b5caa5f16c40e381dcaa5b284424689e6aa5727dc2bb8a10aa530d5c5e95527890e40e2a92c35b140d548e747912eaa4315dc4d6551f963a15dc590551d8c62287aa38c10d28e1546e241856caa332e1c5bd863316fd545e1f68522a89353d4a24551583d2171aa89c28122413c4e78985eeaa230bb41c6550f86ae2d52a86c12115553e8e7dc806688a7114c7d1550b8a2e39ba8ddc1ef218d165e2cb91baaa1318cc50b550798aa14f44f85505936e084c50c55038a6e14ec5055501952a042c52a54fd8a6e14ec50754f798c618c463554e783c20652177c2ef0496099aa6fc53b13f95286510810b17115186183836d84de0db26c4c2db1b11517607a802aa8771bdc1a794a923520552a15c7612129501625f84e527db04e42b952ad85b64ab29f3c57d13d94ee634c8624a76f09bc50653ad849e4f041a5539384524dce33785fca65303740f9531d87a2138a988d4df00554bbe3b091a123920e3c1c692e98912539a923c429248d4b9e244848120f94b6602792d8966b2b4459a826f17094b66028805519c5336e0e481c119b53e0e7c18f80a55318d45564f61897a1c8c0a7852281ab12ec3838f610b0a14aca30403980720352868c4bd21a14a968b1853f253b0124271527586ee0c241b452638cf2191292fc049025d49263368602a46b03cc07b856ea45b18bc33d87051d7148662548456a3ef1a3483e51df866e4732751c2d51ead112623d838b0b7e3a8c0de838d265611243b08fd6a3bb322c510852f18d947361638240a32f10941d74f538c160b1c7a951898e3e519c48d802aa30311cc924517b81860192889c6a70d5612243aa510f849e0982854c5c301ca171a80dc6ad20361aba837c25b071533a60b1817302ee33a280ac0f5025d404e10582889f8b0a5c15c82e09f073e0c1704da3838a368a7ddc39b08d60f7a7c4c477276d3dc620b856c86d70c241b54f6b86ae26d2782c1f9052a3dc23fccd4d1a7e35046a387f91a913bce1ab89769ddb070c7b581409dc70ae417349518676254276cc9ad135616144dc4ec381f20552737c47f074a0fd2736c30b008e0caa10bc60b042e0f7a732d08f07be396e00680131e11394e1cf941091cf19844734e4588ea1a2a720c5950add161e33e85870e8d38de07881569c2f164c973856c9bd350ec8504de3829e064a6efc4630925375e02582369b8f08b419486e90dda1ccc39e85fc9b7b526c015811106552aa6257876921592a961fd826294f701dca7b491b8bbe0fcc31548cf824a156427348cb82563ba21d6c6eb0ade15cc1d6941090e704ac14f45f78bee266429b89948ec72bf45858539134117de29e853b15e50a76331895e840319ec86d883d030b21ac8c441218ec608040908185155217dc14e8aa68bef0bf48638ea504d2037494e429d95461cf433d838d05b60bcc51c829d14f619b43318aa1154a18bc6eb9234853b1cf4551838d05b619ec14e8aa50cc22a842e7862f0d7e21ac41e85ef07620ecc545855712350a7621a873d15460e3417982db0cf61acc31f8673236a45dc7528a5d0dd21b942ff829d22920ddc537840706de39fc132429d9126225c42b8777232210e4360418582422a8c3b1873d10e62a9c0c28661154a42642e986330cf61c1435f913910d621b4434885710923a148c88611253e105c277858320de2a620c2c12115461d8c1008aa10b9e21cc55386330cf61c9c39e8dbd0bee377c3328663107a28e453d85ef04260ecc5258a8b065e41246e34121a656461455487430ec6080439e81210cc219b42ea829d14ba0d641ab898114960cbc0928de882431d8c1008aa7230a2aa401885f70bba061433a8de314ba0d641ab898114960ca4197830f11961ba4090942b005506163b18201230a17dc3318aa9154e2a8431a86fd0e7a061443688810e5e14a41c7838d230a2aa4467824f1c2e29748a9847906ae472c52586e90651233e13280771d46233a70bc2ed05f600c412d841307de02fa0c2c763040246145548aa715424ab416d818504c117de5548aa7154218d439e8aa50cf217dc3388a391bae377e43590992559375e41e885722c250dc109826f1496366c53745f78e7a4254339429d849e1c846ef42018e7a1d0c71b8a4b053a4614554835714ba093c39082011bae2a8433085f71bbf508c31384870d5a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc14588ed292d060e03e82c31e8501ce060815d2b021dfc3f48f291ab501b602c815d066211840368cc7030601cc3fc8d5108e65624ac28d5c8ff301640a7806d030601cc66380a708c2057419887f91cde40246a98d4f08de3dec05f8d5d0ef20b5c16a8f1f1a8e3a7e7838d488ff301640a7806d030606542568d55198e029c0ae83310ff2357423784751aa63564aa18ea904a6351a3fcc6051d4618846a48d4720021b42256c0a7015a1194231846708d235446a98d591aba39bc97487f91a95060e0368cc7014e02bc0a7815d0662060c6aa846508c611a46a88d531aba0fe47378d4f0c0a18847bd94a51a8d060e0368cc708c2053c02c8cc507fa3544238846b08e635646a98d5d0b723a7c2d28d470e3a1d342b2834505ae1bc405f91b90c9a1864256911280db060c036554384720cc40ae814f2ae6356402f8e9f1aa239bcac587212a86189a74fc05f015a02bc230848b029e05741988d4d2b1a350c0ca85b90b4a1d0c1c287fb0efa3d4474f558d80b2379cac4558b866205740a795731ab2118402c8e6f07fa01cc0ca80bf0b7e1a942d25573814e02bc23a84711aba354473783ff0c0a18841fb8cc71a8e353c7bd94a59e2a09027d7c2bb0582352c7d78d4880db05fc0368d552ae63532036c14f00b2119423184691aa2354c6ae83a51cde1c84310806d294901ce0a7958b00e60652ac5c0a7015a379c071846508c6119c2348d4b1aa2354c6ac8d5d0ff239baab9d57301c20652ab9d5730329562605380af08c211cc6ae80bf05aa35240fd9001047555ce02c833108c20ffc6a8846b08e211cc6a98d591aba02fc16b82d51a8e35247b19572a2533e44894558180b633147c08f7d1a8a00b40fe803500563e446a7556382ba05e47bb8d56a42b0f7c30595809fff015c06e84071a9e10042048d511aaa0e5c2328d5b2afa122405f82b705aa0b5c6a48fff1a8d47ce0e181c11a7e35040c1850b1d853cbe3058d5a925700cc844482188d235720a2c16b1042560c0a24821901e3a9c0a385ed839e35320a2c5ed1a8e05ac4108cc701963e043bc8793028a051c00880ad07b920860b5882108ca034c1ee800d1e5e350c8ec8d5a90433554410847308e235746ac82d71255208681484051a9d17b60b582bb067607dc8f992150f6e1eec75388132ac605121dbc39708ca55f410b85ed1a96034c35d93350c16351c16b95890906354c6ef8821076d562606e8057017d561e0668064ab070af46a65335a66a0f7a10bd1d91aae101c6a7839708ca09746a29547006e085cac0c25b1a8d55f68ec8d57080e353c1cb8d5d128e1ad46a5825d2af5476606e80572b020034009839b1aa6560cabe848323b2182cac2cd4705ae02fa8ecc0dd00ae11941f184ed09e613bc69f8d5902fe3b0c81c92e91a820b5c6a58d4d0396351c06991d8ab0714a423283db1aba251c3038d4b0e5a560c1f184ed09e634fc0bf815902aa3b9c12d80fd09ca18a48ee55838d6a181cac15581ab02357430391270d6a560e408905990664162ac0c0dd08ca55f41ef83dd0c1613cc2778d471a7e356416b8489207155f606e805710223c44abe8f41104620447888465091235642d6957f1a9609746a2825b1a8e41dc6a6557f81a61aec24a557d817e0adc16a82d71a92351c0fd860b047947b66ab84071a9d1ac616a84830ca21ac43b784330eba00a48f6828aaaf7181caa39127266b4cd431b4819873621ec40c8f41224d47be03e91ee9f13183c2398f411ea20f7c00991ce888b11147c4492b88ca24ac6aa55799aaa0ffc6a855779a8607040e395731ab155d66a1904d838a353230bcd550c0a0aec7848cc50f0e119423484671aa235746ac87f91a8635348fa86171a7d3c26000800b20991fe6302848500ba18846a382bb1e123aa405f8d5501ba331c8e087f91aa5470603f84630f0d1fe606e8cc70c42351c3028cc51a9a185c69f87f90682353c8e68f152101185e1f583f10c2e181402e91c10662473478f87791f1601940ae802d02aa03f4a564f859f0a34fa784cd5b0c42351c15d860505aa1a9434e8d4900fa07ec7928f090f76209424283f10b4a169c2df8d550d76118c24b8d53086a4b6a9a6c0a3039e34fc28b8ec302ba05fc7c58cc68ff30e743108d3f269a50442b4863f0ca21fe29a6c6211a8e01746ad92e91a960aec21a84451aaa034c35d8d4d039e55cc6a686211a8e0fe41cf8cc5032e55dc28b95752382504434686511a924d341b38becaaef3e841fd8cc6aaeb185c02e839f07920fc48e08565295947060ad91c101f618727d0cd3f02d23e82ab9c5691a8155c63a185a4a0cf356c4a3cfb70c0e0afc35c80d308ca1f443e687d71e822054412912707c6419c3448947092a0e541cd85850c7e10d46a994111ab140366a582bf0d72034c6ad900d1f4b20443c08fa5224d55be23480cd0d72410c7c5556d89ca42cc09c556b85fe1b4c0708268aad30ca47749167808e04c26d9c53b0a7a314a67fc54d22cd143e28785151df109ce069827299a3334467f81671b6533460bc8cd09e9b03247a647638d5209a22fbc5f70ec546be8d789cc9b5752548844d998e4614824c7c98f1b3228dc0858a309b33041c0848aca931f26544ba810d131d110e12b838a887f05cc0b38daa886f10dc6cc843f1aa910de22184371aa53c8e0668f231bbd) (ReplayFast.packedGroup 6 0x10da7ffccc702ea01a27f2c48705a23f0a0fbceaf1a8e35440fb91cf0f7620940078d4303f2485a7aac2d11ea93f0606481751ef93ede3dd8f1f10261de41ef800700cd3ed612d86289f47356c11f8d449f07073c7ea416582ca355a757c0cd01a23aba7b1c1ff054a0a2a7a9c20b0521032e06780cb1d5f350c0078cc69267356c6ae851d857e1472492c0cb057a3e0c1bf8293052a35241b28e9091133a9c3bf8f8a90a3058c6a1484d88ce2512400c805101d1efe0b38d3e8f3f11cc2348f971aa11a2627d83e28cfb1de43c990648c730ce46a64419998e353415e80c9083235140198f8305260a546a482051d1239fc1458d510c0a19448448d528a3b1adc173444987ee353a20cc1d508850ede3038fa307c50e1631082e3890e0fd2138c0a5056e039c7a7887108fa11dc6a88d5d1aa6181c12d8cc704ae24ac6a2423f88ca00ccac38783104a033411f8d5d0d6a3ed211fc4650066561c3bc8809090612246a98d5907360a3427784fb09da355c69f80332b0e1dfc3d6877910061e7c1388181047e350a138c1551d8603ac6a08d4d0396066c2c08418847f03340b9952e842f354c1cd841c83f31ad46ad417f85ae121c355414784b6419c6a541458c0e356a00acd5307360f7a007cd5b001e051c6a882591a8a0edc6aa8015042d00de19c8d3e802b003c12c8d45109a353c01b81471aa20e5c11f8d5b076e355412d80551a9a015c29481451a7e05fc0a98fe502b203ac07e8d4109da01ec2248d590a3a24cc38f880b1cfe00540fc8d48828b0ce40a2423f909a003c12581471aa2356c12c8d45076e355412d8d4b00ae353c1cb9240842f10246ab4145839e13cc40081450f3a352c40982cf12663aa46ac4147801e051c12d8d4a828f03746ad800f028e085c6ae884d1a9a1adc11f8d5b1aba1adc15e82db1a9e1184242847908fe35646aa86cd1aa6116421b81d300fe249478b423f801e09646a28d4d057a037402b80bf1212092c6a48fe5052a07e46a082e30f7e09c210bc2d72a4d051e6a68d5b1a7e085c6ac8fff090a355c0a38339047d051e007805701ba02fc16b8d5d1e9e352c15b8fff1aae35343f387d10fca1e4c3fb81cf067205ac1c28fb7028e1d0c6aa84ed0b7e169210bcd4d1a7e073c10b8d5d05961d1431c87e506721fdc1c24639801e35346ad825b1a960ce433e8d57047f05ac7944217801e037402b82d71f81003e3448d57001e10046a8400f8d12355c7ff8d59080e353c31c8d471ab6037402b860b072e11c41ef88111e823c444118f251a920b540078d3f20723d5c2418d551aa6085c6a580d30d76377a007cd471ab6182c3448d57080e353c1cb8fff1ab211c41ef88111e22203c753833b047e003c48046898c72351c6ad80dd00ae21346a786891aaa11f44288d51072e22246a482d51a9a3aa481c8d591a7e11c41a08f529113351c6ad88511aa2182c31c86891aaa21346a780571eae0b446a68d4b23da22247928d3f0f76204c91284ed02b23b0c1988f631a8122261a08f070f76204c279922490a3529c344c6391ab6037402b91d91aa2121c3448d49017e18e46a38d5b05a235346a580d30d760cdc4448eaf1e0d18e631c884d880e355c6ad840507f635548ec8d508c73356c6a38d5d0c1218e44288d570e5a18ec4268f1f23be3532428cd5b081210046aa957d1aa118e66a78d5b1a8e182435a86b71aaa352c12e8d452a8e47443dd881310a218e46ab8fff1ab20ffc23a8d51072e485231cc72d0c71529e1ff8d54a3db07ec15d8d5b02ba05fc69f833b04761edc3f48f28876f0edc8ec91eca4833d5c6ae86b72af53e5e1fe8d548cfb073c15e8401198e032c7ea81671a8e3cd43ff87d5070a0dfc17082e70e860d9414986b31d22352403e879708c219f46ae82d70c421aba400c4f302d6051a344c48701ba015c920468585a6352403e82cf1a960b5c6ae8051056e034c23486b90f221e2440087a10d0a1a2432087451aa635642b48d41225636d61b3819c801700240058db49e2f1ae47cb450f81f6529a160c3f91aad037e06f8cc70066038c6a180e71aaa030405a81c302c20b046a3958908c611942878d531aa20954737833109da3df478b9566ab13038c6a180df198e05840e1804f01823e043be81831a99143e662846308ca119c6a98d511ab2143c73742c183860b047ea558582ba05840a98d3e85730ae414a8f82aae718141f155438a2e3562a52c0c11aaa379c07083fd1a86331c6ab81751f15525e3288572a4173f546a350018c7e0a420a1c0110026050c3cc823c9fcf203c4088ea71e22050c007823c9f87015c7e143838e860cc41b283831a9916c66ac900109de355c0c08d431a9a071c3fb806d02960cc40ae804f018202a43fc8d4b01ce35542d88fe703b902a603d80a9000235041bf8fef06ca47560d481a6a0033564036880903d6350c02f819502ba03041ee8007072e3df46a7877f0f5a40042018d54a003071c0ae85b103b915ae02f80e3032a05740738d5501823ee41fc8d510ad63cea7dcc0e71aaa03046a78f7b0ef2200c90547f9838a0af441c456b9f723e2a039cd4d05ae0d141a3806d029601640ae8331198a120c05f80c100e6355c0c08d4311da352410286510ff2475430c856a91db071403e82c301623c743fe81a91fda0dfc6a08365034d1fe616b82050ca2)) (q (ReplayFast.packedGroup 6 0x1824605468381f23504067858f1a9635341668d4906ce066c075864d8f4206722c7c58f1a8e1874663804f01f2350406780cb033601ec7d7824d0f821e3c3ea80cb0a3a356a30ec00f279d163e0cd80f91a8201ec2c78d5908ea24ac06592091a99163e2c784690f3e11cc3e08d551aae354430283f707fe353c6638d5b0d6e420482c87808b1f014c065819b01f2350403d8faf0f1e1f546a6858f198e003c6a192530c371adc6ad458f833603e46a0807b1f5e033c05e80270b1e354430792088b1f145c1fa86050f0d066e07c8d4103963532067c0cf1a9903f64448f8a819f033c3d2819b01f2350407e80fb004a186c2c78d488c37072c0758db48b1f525c341458d8a2e0b8a067c19b03ae03e46a081cb019e351c029807b01fa03ec7d7801f198a1dfc0588461017e16346ac858f08ca118c6a88d530a2e1874737458f81f603f40cd877f01f235040e5807b1f5e033c6a3805303ae02c400f8461017e16346ac87d30f6e00946628d551f8e352c17386b3294a35442358d530b1e18147928d490ca21a0a2c7c6ab0d5e19343a786f08b1b119c23894a51aa1075e00f80c11d5e02fc23e8d54833703e46a081cb019e351c07d8faf01d6007c0128d5d0c36030475780bf1aaa11e423d84771aa235646a9860f0e8a163c2778d570336218440d8e4510f618fc3418d4883373abc6aa847b1ab2029c3d28805033616340d485a703ae492c6a1458fa2a220042c7461b9aba03e46a081cb019e351c029807b1f5e1a2c3e0878f01623d0c78888051e82186c27688191aa2183c1f280130f19206627685170b1e356230dc0f91a8201ec7d781cb019e351c02987c10f1e20d478888191ab2186c495c6091ab5186e3a280cf1a8e03ec07c8faf004a391431f86831a921b44198861a9033033c6a3805301f2350403d8faf03961f047a18f410f1e3c4401390471aa2183c19b8243a042090a3e0c0fb01f211d4239846f1ab235446a98eb31cdd1a2e6ae80cf1a8e014c07c801f0c0a1f04372871f0e321c840ac861b0d16118423a84691ab2355425885a48d1718fc3028d5d1a82072c03d8faf004e006400f80250f1e02c441a87ad0d161d146ac881909024b9c32e866527920a2240cc15d0396007c05f85a50b4e07b40ee8d428c3703e46a080cf1a8e03ec7d780250d06352419b861a8f8318146ae80f91a82072c0678d4701fa03ec7d78025198a1bc42ee86831a9207ec1b387c104ea19046a991ef004e007c230846908663e746aa47c181d61f043d2819c8d070dc4148461b8396014c03d826b06ce1b441ba8b9d0f6e3d443fe8f430d06422a2bac78f0ffe3fb2067c0f901fa007c06780c11d5e02fc6aa847708f615d2067c61b1aa2015407c8d41019e35340e580fb01fa33141a386f1066201ec7d788191aba24ac6aa84650f1e1ffc0e58faf004a3fb41bf8d4906ca193c7c9492b81f2350406783311a9a186c6a888191aba007c7ab847d017e039c1c5481980aa072c03d8faf003e0094239878f0ffe1f543b98d55103202fc6f380e71a86352c7f0908305263fb41b282891a9120666aa81cb1f5e11ec7bc8d588ee711cc0a38cc7028a1dca30dc0f9019e03ec07e8cc5068e1bc40a880270c36107673783f5090a15d2067c0fd01f600946628255019e35440e6c61b0c461bc2067ccc501fa03ec01282550c32357430280f91a823ebc1ed91cf019e331c20e8fb5039a3564240847b1aa63554495900c883b11cc07580251d5e355423b847b1aa635646ad839b07be20644058d490f42205c92a841d06ca40027daccc50c32033c6638d5d08e6181403d8772819f3574239805507b601ec0078fb51a86352c6ad81c1019e1e3c8eac7d50a39473e66280fd01f6009412a86191aba007c05f91cf198e051c0708d54a39f007c05f80c1198a03f407d802504aa18646ae84730c0a03e46a0807b1f5e1dcc00f80bf0382350c6f38f9f2019214648081410292356427684f30b4a355c2dd88509fdf35546f380e11a86331c0b08f8a9f5f3fbc6ae8faf0c3e095c12d8d45198e356c3eb82711aa924ae6a8825504ae18147da8d451256331a7ffc027004a217c310864d062e3ffa831c0331f333e640a04fffa93e0b8a7f7c2cb1a990bfe17f86aa8c3f560c6a546198c32187a7d7cd471f530b1c6a64f358592357423e8fae911305e46ab47f988d211cc6aa88711aa10e0e6a180c102c2070c1988f350ffe0e0c3fc888902811fe60b081c301d6000c89591d51fdd1f5e6ad87d705f63d3a3b7c1cf00a23abc3bc8009000620e416382bd1a8e352c12d8cc704ae35146ad87d71e9e1dbc0718d428faf121c11f8d508edf1dfc3d681cf02c2418c2bd81dc8c9700cc28ac2571a89125e23482cb1e8507564098d4f0b6a3abc0ea8d5100aa119490b83970d661ae41ef8d5d0c0a1dbc6a48d4d00fa07143fc87a91f5107562da81d51ab2119c139d57f1ab507561d2847f00ba16d42948eaf0916356c20a86bb2afe125c23484351aba4b6c8dc81d50c7e1944325903d0aca35146a4827305c61a7403a80be84e700f435d805d198a14548d394f904061bc442f8311046e351c14981fb04e51246757848b1aa610dc231849083ab07543eb95751ffd1f5e6ad821107f6353caa38d4d0d7616d4757848b24a61f443e987d7109e1eb4412863723d6125c3028d3f2a16) (q (ReplayFast.packedGroup 6 0x35040a48d510ad221ec6a94037801635640708d41020203fc0678d3f1f5e03ac0128cc5001a04f401b8d5d0c320d9c12a83310bda3d2a01bc13d006e002c6ac800d029235440678d3f028e331c0318d43028e331c0a48d51003e403412b8fa31f3d04f601b800b1ab200340708d41029235440678d3f1f5e051409e82171aba15a46a9807f0ee5085e0678d3f028a04f409f800b1ab200340708d41020203fc0a48d5100a23ebc0758025198a18641b3848904aa02c475388510e3a0d320a2c0370016356400680e11a82040407f80cf1a7e3ebc0758025198a0514663800f1a86070c0a38d5d0c320d9c12a83311e4d051e0a481471aa105160a48d51019e34fc01b800b1ab200347d780eb004a075c2f6814483af002c6ac80e11a82060e03f8164828b014479387911f7a0cc4409800704aa181443140378016356400680e11a82033c69f80511f5e007c6aa8ea908f6350c05f81c30ad2354c03f88390ef23fba006c01f01823abc05f847b1aa9002e0058d470292354400f8d4d006e00340608eaf019635546a58f55059e35740a28624801b35340a48d5101d6033c69f803712021e744098f2d0016351c0e884fb01c2350407f80511f5e00947a58183001a35241f282d30c0a0d9c12a8d5d069a442438e87451285002e1fd82171a9605246a881d71aba183c1c380cf1a7e074427d8faf01d618940058f4a870f05246a880cf1a7e03ac1668d491a9a0d0427b890083af085c6a580cf1a7e07440a48d5109f63ebc07582d103ae0d9c3458f4a86cf03846a0802500fa01fc6a483671aa5085e0678d3f03a205246a884fb1f5e03ac0658217198e003c6a183dd1aba0e1c0b1880c870f009403e807f1a92354c1c386511f250f7606580cf1a7e07440a48d5109f63ebc307819a870f05246a880cf1a7e03ac1b28d4d068224047ec9082842f032c10b43678ca206941484217819e34fc7d781d11fa9066e8478e5b07c903866a6819b1a960e1c6a380cf1a7e0d04070419b8b1e35741c38d47019e34fc0e48faf05a2075c0cd8fc31faa331a0cdc58f1aba033c69f81c900f605246a880511f5e118424184890f22354c6ac8813073613ec1ee40e18336032c2c78d5d070e351c0678d3f039201ec0a48d5100a23ebc01280e10f1213c42ba88171a920d94148863f0ca2085a070c1491aa2033c69f801f08c2119405f8d5501c2379c66391f51a85066e2c78d5d070e351c0678d3f039203ac16a8d4d1a920d9c0cd819c8b1f0e1c6a380cf1a7e163c6a580cb0c991a2e1a08d4c8b1f1a2c0a48d51070e351c0678d3f039203ac1668d491a9a0d9c1a0858f10f11a2e0a48d51070e351c30780cf1a7e1a2c19d86248d17033c69f83871a8e193619d81491aa211cc0678d3f03923ebc03d80510f22204c3c78f11070e351c30782428c4b05246a880cf1a7e03ac00f80c11d5e02fc6aa847b08ee356443a8d52870f05246a880cf1a7e03ac00f8025070e18940608eaf019635546a582cf1e9e3d547e3825508ee35746ac83311aa6356c30388748c4b065c1c3864d019e34fc31282d31a92353419c84f08c4b033c0cb8387004a1892326c1491aa2033c01284731aba0b5c312c255062e040e26681028aeb033c69f807b03923ebc028907a89e3033c69f807b03923ebc0288574870f35340cb81491aa2033c69f801f09e20b5c0eb838708c2119405f8d551bce3fbc07380e11a861de46a58cc70f263c840b0833108310e1e0678149032e13c416b81d70c0a34fc0e4807b1aa201447d780eb0f1e1e4405887ff10263a9c01b89011ab212241ef839b1aa60e1c3a18850870f422c1c38d4906ca19447b344f1a9b6554431286eb020505260a480371a99124623c8d5487f7033c19d8d3e83ab033c69f80e71a9a3d3c1a08d4682cb15a46a94149819e34fc0288faf01d60524230848508fe11e42438d591aa635546ae81d100fe3abc3c88f4b104a13c46ab83f91a9e356c35a8dde8293033c0b28ea70efe075466383fb1a8e05246a582ff02d20fe48408d4e85ff032c7c54149998a05241678f4f10e21fe417f8d5487f7075466381651d4e1dfc3cd8f111f5e1a0c3268d4b014e05220eac1650f3a209400783ff07f610046a18d551a9e355c2da849103aa352c0a48fe5104119367d7864d00c91a0e83f864d800a08ea0b2cd4d019e34fc7d780eb004e007c0e791bf028213b41fa860502ca331c0b4816107f20ff46a18d4f1aaa356c25680351d5e05241ba8d4b1a8e1aec31089450d9a093c48a43759e123c620b2c00f080205946a14149819e34fc0288faf01d6009c1ba82d1059e0b346ae8d471a9a35240e7807d02923d0c7578d5507fa356c30486d11e220ffc3cd8cc702d2418227bc7990da10dd60678d3f1f5e03ac00f80bf1f8603040718cc71a8605840e181411e4e3a9c00084f685ff118c6ae8d530c423ffc17f4037819e00da0a4cf2d1ea2052480286d083371e9c3ff9050819f033c1ba8d5d05ae351c6a682d51a9240ec06783751aba03e46a08d4d05aa35241b3819b01d6163e32687b286eb033c2c78d4b059a0b3c6a68d491a8e1a0c3d983750c0a0cdc36843758d061ecc067858f1a960b3c6a38d4d059a35241ba8d51066e21e21bac0cf0b1e352c1678d4701f235046a682cd1a920d9c07d83750cea02f401383f51d661d646ac8d5b0e8a) (ReplayFast.packedGroup 6 0x35541ff861d1a9600541768fc2802b354430e8d4b04ba351412d8d471ab6015c0078eaf1aaa00dc6ae860923a21eec40980a708ee0052007c61d1a96096c6a38fa91ab618746a582631f86118412d8d47001e350c0298d5d1fca12246a88d590c16071c73240539ab618746a582631f86118412d8d4700a609746a2800f1a8618248e88f5105723d0c0e38d5908f647cc2428d5503ee355a15ccd5b1a8e182433a807f03ce354c23f862884c718746a5825b1a8e356c0078d43056e0b441668d5d1a9a352430481c523de11a4239957883ab07540d341dd81960772104cd4b0d76032c243847f1aba354c10481fd040a351482a8d48841311fc6a984851ab2121c6ae80cb0016090c1048cc7001e41ba121c1d31a990826027807f057e118478b8945227600b41ce8d96840f07ec6ac84671d5e095c6a2803303f2121c23f8d5d1aa6356c35a80651e461e0c6a78825092a16b416041fb890a07e40fd8d57090a016c0278d4b040e0fd428b8d3f02d20bfc3be8209017e085e09e8d5a84133abc16982d71a9a35246ae81cf00fa125a103c39d1a9e00d41d28d531e461aec6ad41fb890a0fe42838d4f1cde00d46a98d5b03f2352c35d8f2283f3037c7a741d782e641340648331009e002c0eb8d4b059e23b43fc81f91aba3554034846508c6119c6ab8d511aa6356431085071cdd07e607384611e9d075e16d927083ab0d94841419d9fc61f4206fc0e31a8605cc12b8d450066038c6a180e71aaa017c060800b033a39fc3eb8d491efa357406f878303f234fc412888b20ba35620cec0e71aaa038c6a1904d0662095c6a2804f0182002c7c587790efa1fdc6a680a9092e1f5c6ae41838572352209ec13d0efe1fa402f80b502f21d8c1988f28827b030409e4165818201920a4c2bb0196002c3be8f511f161a0c0ae81690662054a0a3c48b0196185a0a2cd3f039e3e820a1c5d70c0104f60bc8f8a81ff3e1466340eb9ef23532052c0590192350c02f80cb1a963abc6aa80a7014a03040678f5510e23f1c0318d5d1aa2356440886071e2203ac1db8005006608f46a282571a8d03ae00584ed09de05540c08d568007032c6a58eaf1aaa017c06788711aa2029c0528d3f0f7e000c27d8d591f8e016c6a3860b06763edc12040038f7e34fc0658d4b1d5e355402f80cf10e2354405380a3014a000c6ac8fc700b6351c30581431fce0f7a001c7bf1a7e032c6a58eaf1aaa017c06788711aa2029c00180630d12016c3058d468007203c4098ea70f06000c8fd40cf998e032c6a58eaf1aaa029c00582d1059e0b346ae8d471a92182479287bb1026033c6a89127229e3edc1cb84ed02ba353c0aa840302d1033e66380cb1a960b3c6a382d11aba18241668d491e4a3c7c3bc87b7100a35347578d55019e03840ae8067006a1122070c00b10320552067cd3f0196352c1678d4705a2357430482cd1a923c9478f87790f6e3a9c6a6816720ca000e001806680a301446a380cb1a963abc6aa80c100b23d546ae860923be1eec40982ed00c703047578d550196352c7aa8d5d10e202fc6a88477224e0e6c6a940518196352c7578d55014a030402d82cf1e9e3d547e3887108ee35746ac8d511aa61d14303839b224e204441a8e450c7e19046a4820505e60a2a026c05d009a357401b8266809b01346a983f71a9e0144438826680a3356c6a38609073201446a482cd04cd014679287b3102e220a026cd47198e0fdc6a7804d1aba014403182ed1a95018e6ad8cc7019642048ea878080a30fdc6a780351ab611e402e848b017e21c40608de71a9601946a186b70f021f549298d4c809b0e9402e8f3507ee353c66384790016331401b804d1a964e7484087790f7a3c7c02880bf1f3a12cc96d91b90c7e19446a481fb1e4a3c1c13a860506620d9417186af098a1c6c96982030639014666383f71a9e017401b8d4b21021de478f877d01960b546a68d4900fa3c947838605068234fc2c68d59229a331c05383f71a9e00d4032877f0fd201740058cc508ea11b46ae8d53006e01341338d5b00ba0ff46ab82d70c421aa47ab83311a8605dc794404d874a017401b83f708f2098c02682d70c4200ac05f82e30412081c25984c525a61aba01bc0e71ea9003666380a7015a02bc01b800d05a23f1a01bc05b241500366a18cc71a9600340b080a7015a118405f80371a8e35340318331070601442d385b91dda07746ab80030f561df47e040518662350c663800d015a118466285a500a213b439184c522563504ab387950f361e843ff87d5033a3fb41b28d491f1e404a031ccc7001a058420c405188c215a46a9846b1aa2188425986ae806f029c05680af1fa9003616b8d4723ea3532005c1491aa203846a0800b08e211ac0b28d58801700dc6a3800b1ab205246a880511d5e032c0068d551a9602f40ea82d1059a35746a4860f0da2421c0314051819e34fc2f68d4d029235440678d3f006e351c1a080eb01fe35741b38f2f019e34fc7d780511e863d447a080371a8e05241218d5081ff00dc6a381491aa2033c69f80511f5e183c0eb8f431e823d4412140eb801635640708d41030600dc6a380cf1a7e01447d78f431ea203ac6ae82d51d3d03ae0a48d511f5e183c12040378016356401b82d31a920b5c6ae807d1f5e0b3c6a580cb019e34fc0288d4d039e1e4440e806381c2)))) (q (q (ReplayFast.packedGroup 6 0x56c0aa833102ba01b40028d5100a6352c0328d47068e0d146a682bd2b021de43bf87810fee16c43f487d506c20b8417380671a8a07f48948d4f20d218cc6ad406785260af40ae8331000602dc05a800f198e0a544928d49209a08141448d4306ca07b4ab8838080cb00146a88f2f00a6352c15d800f198e00146a8800b02b605540368003018218f2029cd4d000a3544005815b02aa01b419880531a8e3cbc00180c1001e331c16380e31a8607141ba40538006038c6a181c5001e331c0738d550016056c0aa815d0662030402780df0c0a15ac6a9901700e61de43be8d5d0fee02a424b40058016056c0aa815d0662000c060800f198e013c00280eb07f2350c6a780531aaa03a47bd8fb90ef21df46a987f71e3e39bcabb86051a9a47340548d47092e01cc6ae405387fa001600581550006003c00280159bce0652002c00b02aa000c0078015000a352a00ac00f0916002c0aa800305b607ac074400581c60652001c00f198e002c00180a51aa201946aa80cb000a12142438d591aba071c0e88d431a7e005402980eb1aae16b4ab74015819602946a88005090a35640e88d3f001e331c005815d02f205542868d56800b032c00285ed1a7d001602980651aaa033c0528d5100ba000c00a8d470576003c663800b02b60554198815d028a1de478f8f07047609046a480050c0a39bc80480bf1aa6353c16a80671ab905160078cc705fe000a029cd4d019602946a881cf03a6014a065c1471a92033c0528d5100ba000c00a8d470576003c66380cb009e05147a1807f1aa611fc05f82d51aba06043028f08830300546a3892b03cd051e0678003002a351c15d800f198e032c027807d1e8605160078cc7000600546a380651aaa1df407f8d4f014a35441fc814881ff00d4ac34065819e02946a8805d000600546a382bb001e331c065804f08f2051405f82d51a9201f40328f430efa03fa032c145014a354402e8479017e353416a8d49002a351c0e981cb038a01946ac8d411a863c1c78a934c828b35740528d51000600546a3800f198e032c1fe81491ab61f4428e40cf800600546a382bb001e331c06580cf028e05146a64147814a35440a38d5908ce3e5a0a3c0a51aa2141c7cb800f198e02b40528d51000600546a384631aa6051c73740cf814a354402e800f198e000c00a8d470016033c0a981550662145c6ac846708ea11b46aa8d5d1aa63cc416a8d491e0e3c7c3bc80ffa1021122067c0a51aa201740078cc7000600546a380cb00160574036815b0a2e3564233847508da35546ae8d531e623e2c16a87791a9a41146a440a5801603fc05680cf014a13b40aa806d02b503fe00a8d471e5e000c15d800f198e032c31e40eb83020552052c0cf00b203ac23580a51aa503ae00180151a8e0aec06580e19e5e066a052c0a51aaa3cc400180151a8e0aec0078cc7019646046ae8d5b05aa182c6a48f250f763c7c409877907c2001c83f40cf800600546a3800f01fd029600180151a8e0aec0078cc701961194797863c80cb005419b8d46802b029416b8d5d000601946aa86b908d20b4c6a4807d1a9a0adc02d80cb001e331c00580e11a8a07f48338d51002a35640fd860507e2094c0ad8d3f039e1a1200ac00f198e013c00581d3109a20e4016881f00290196052800305ae357430d82b705ae35741698d491a9a019406580cf01d61f3477140eb80fa032c0078cc7009e1ef4401881510721a1c0e981cb06f635646a082750ad2004c4418d52819f0b5c6ae82d31a92003c66380cb08e635441fb80ce80cb003c66380cb0c7e19046a984451a9e00d403287810faa186c77140e180660a547d840cf9a9e42043c087d51dc5029605280cf1aa102960528d5500b63f22067c0a51aaa016c6ad80030196003c66380bf08fa35748ea8fa4814b016c00180cb05b6003c663804f1ab61aec05f8461041235444a38d5d0912120c6ac8d53048601fc79c8d4c8007352c0018d5a80cf122c21b8f230732561c33b87791006106a031d5851a8501462d690432b0d000e0078cc7000618140288d4700b607e412b8d4500c635443038d5d006e08fa031c00f198e081c2484051800618243058d5d1aa20b44990400380a2003c663805b1a8e01640018d3f1a9a0b1c7c1405183ee35740078cc700a2019c6a386290592018c7d580bf1a92033c7928d4d0f6e3c7c40287791f1605740708d3f02d2073c1a0879f06e9019e02881f71aba003c663800b1e9e0fbc6a880a51aaa11dc23d82711aa635641cd912710261e0c07582571a8a00cc1318067000605740a940eb8736449c40787fd0662090c07540a59d5e098c28a4051801e331c0528d4703f20b3c12b8d4500a2098c6a88871040e3552028c00f198e000c0288d4c84c7003c66380332112354c23b823f847e3552052c1f71aba003c66382c900c63eac05f8d49019e3c946a687b71e3e20143bc80a51aa211cc31e40a5801e331c7c5806502ba00d40708d4f07f205a2031c2c9001e331c05e846100c618f46a88871090a11fc6aa8d591aa6090c8e04063801e331c005800300c60294408815d1e22407c0a941f7801e331c01b82d11aaa02fc2418d53090e354479d88130f063d0403f84891ab2118475781f71a8e0194007864b198d07de8a68d4c80a7550c69f401580560e741d28d4f1bbe354a007c00f1d5e) (q (ReplayFast.packedGroup 6 0x20f42fa83b122c22dcc373811f16a60ecc5a190ef036a4662033c0310e3e1bec374832b0652259c082812b042227b4a268efd201e2824033882910562104443872f0c6a283c3b590f513be439490d865f1419019e38f89fb0976513437286e709ba15f41d889df084a0fac1d74065a5ce1692031c6650502196a029c429207d014604c80b501b63aec145404d952a15fc2bd8c5a8067198c338844c805b1cf422b845d01b6026200ac09307a61172009c6712915003e37686e506950036337822923c5002e66a816b02f205c2004c057080e5232003c0071c920a64711400785360a5c70f40058d4e1abc241865a8007198c83e4001800a34fc31c80010c3e353400180e71aaa00246a380051a7e003c66380071a86058400080af01560304165864b1aba3df43bc876f1cd500267d48000800f000400180e30c3d00060028d3f000603040078cc7000202b4003800b1bcd001e000800f0026000c0748d43000e354402680051a7e003c66381610026352c0068001000e354400180c1002a35140fe885f1ab635740ce8008802b001469f800f198e05840098d4b000603047c081830f021f540098d4b001a00040038d510006030474489328027000405680051a7e000c060800f198e039c6aa800b8016482a006c001015a001469f80030182003c6638331001a351c00980e31a8605843dc401380020cc40068d470026119c6ac848b000e354405680051a7e000c06080b3001e331c07484ad0f72141c0b44013800a34fc001800f198e35546f380e71a8621946a5400d8006002c6aa8de701ce49c46a1400b800e35440078cc708ce11a46ac8d5d0c4207ea004c00301821472003c0051a7e000c007846508e611c46aa8de71aba00346ac4001800a34fc00180c1001e331c6a681cf0002352c0718d4302c2001c3168d46800f001469f800f198e000c0008d4b01c6350c0b08d4d0182095c6a28033111a3df4004867c8003000c060800f198e013c0028d3f1a9a073c0008f431ea220e43bc80071a8e0d043414007800e001469f8d4d039e003c663804f0006030400088390ef2004c6a78015005a00cc6a281fd000602d4059800f198e002c12a8605005652fc1ce8d531122354200ac0051a7e35340e7800f198e013c00180c100023cda009c00f198e00d400a4001800e35340028d3f000602cc0078cc7001601f403f8001001235246a980131a8a07fc49d8d4f002a1de43c9816720c9005600180c1001e331c00580ff1efa379c03140139a9a003c66380051a7e059c0078cc70012001469f81cf0006030419c9062800f35340038d47002600546a7800b00fa3524102807f1aa6000c059893b1a8a01ec6a0800900020cc40028d3f039e03040078cc720c605a402887790f260fe46a889010ad23562028c00f198e05940014015802600240008331000a34fc0e780030182003c66380151a96038c6a181611f310056009807b1a82002419880051a7e073c001800f198e002c00a8de71a8605840a08f6d0f3606a43ff81d4802b0cc40028d3f001e331c00a879302ce050200ac00f198e1de407f4013800a34fc0e7800f198e0cc400987971a95004e001800f198e093c06f4007800a08e41a440058006003c663800701c6350c0b980511a8e004c78f801506623c1c6a480050e46000c00380e31a86039c6aa80b5001e331c66282f700a6531480981f50a0a08ec6ab80ab00d1014e0288d47002a0cc400987f70006001c0718d4306ca35340e288c880a3001400a833100261fdc001800701c6350c073800f198e331406f8345209a3534028836506fe0b2c6ae86210c3214142094051801e331c001800701c6350c00a8d4d03ae352406f825105ee531200ac01500a2351a00ac00b02a6000c00380e3000a003c00a80131012000c00380e71aaa001427684651e5e0f8a028c00b02a6001c0078cc704ae35140198003001e331c00380df0c0a039c6aa80e3000a13b48428015832a14346a840138ef2000c00380e31a8603040078cc702e63e2a003c005000e354428b8d590a1a355c0078cc71a9600546a381490f56208c0098d5508ce16b41394013800a001c6a885171ab214346ab8d4b001e331c00180e51a8605d40e385af03b9001e6a580151a8e0aec00284ed000e1de44048f1f1e5e08f400983e0800f003c66380030182002c0038f7f02a5001e0078cc71a9600546a3800509da000c0608331000e356428580fc800f0aec0078cc7000611c402881c71a86379cac38683000e413c3dd40518006030407040159a96001427680030182003c663804f001600540a98723068a353415e80511aa2014c3bc95812ac605cc6ac8d4308e2090c6f3878b0002561a029c0511aa2003c6638d4b001600546a682bd000a13b400180c1009e20246ad8053027a355c7bb8d5908e2090c91740538016093c0a94051801e331c005801502a60d140028003198a14342898d57039a085a00acd4b000a000c06080b50166003c663800b198a053c0298d510a1a144c28d85171aae3be46ac825510be0fcc6ae802b1ab611d401686b700a20052029c15d000603040078cc7204a2024002814f09da014c6ac800f000602d403286050ec50196238880907c5014e00284ed000602d4007800b198a144428c905d1df2379c12a84652ae5001600180c10166003c663800b198a) (ReplayFast.packedGroup 6 0x7fc7c945178b42412a28ac2dd2205144e20a90090825141e0cb857281c312e494280e088e311c420c8b730a0e11ce294853108e5141e20c8b730a0e2e3c288c5110af22d22288c41916e646949dd450789de2e3420c847116e62e442828b490a0e21f4742941d170a10645b985770af62d6452884bf21360f1427b84e91366045c1ac8f771b262c9a286c2f3071511fe23f8b8c8a0f4ad4397847f1709141620c857916e513fe3b590a489ef12fc8b544f182460f3427344ef8ed610645b985790aee2d245ac86692149125638a8ed488e32d9c233c41916e615e42bb8b4920562d6220cc4190eca2e3a20cc46709e216ec0f48495083213bc0bd829f08e22d62277c59108cd125687c89b309e207a41ac8b2711ee14d429d8b6716b2458c25e93b307764a947588daa82ef05ac0bb8db6883343e44d98359164e106424a8d930195125687c89b306b22c9c24a8b9108ce160c20c84ef171913c63b6838e89df3a1c33d8349049e2e1226ec3bb09c512b68be872e892b1654233449189121ab2243c6712149119e3b6846688f30fc4962446d84524922233c487092a14fc2368419171a119c5c8852909222e3ca078b8508f226cc9088ec31b264b3224acb5908e211b420c8b8d08ce2e4424a84870a5212445c7919d110a1ddc36182db1e7912562338b9108322e342488b8f08da121c294940f170a18d42a88b7d16b24ac42be8b4889231574243d51514a215fc2e1844516b111fe31a92b116f911164b18445113911e60f7911c88eb078c2e4446d88da42bc5ac44739d4a2e3a236c46d08e315fc528446d89163c3a234c6f523c9119e23384690aba2e3a234c46923422c9a234c46706b2157c4d944678b8e07bc8d089b3164e499c1ac8b8e868b0d14271441988ce12bc20c876911ee3fdc3648f750b92038c05f84830ada1b8482044678cd22d242be857916b22dcc20c924488934f6c23e92dc883312bc20c876922d910de0f885ca8833431c2dd859303de07a4528857f16b2258c14f841901e6497a20cc4bf053e15cc0b088a687ff19bc17992e487fb1bbc1898315034e53521fdc5f122ca0cb21fcc35717b10fd61fa8cbb0cfe32fa1fac6790cf632e21f9ccbd198619dc66043e58cda10941e0845c80f301e402780c31cf90f8e83287a3205d0f862e9867f0c250f7e05f85a1277a15b21eec0bf0b421a7c95e43b7a99e10bc05f43878bae0e0e1e3940c870310a49f684cd02620124020919886f7314429d8a0686eb173c94f8e3323e10d9e32d865505aa1aba1a3d1710d79033e33d80ce868b170c74b85c68683148c0789442866b08e4a2d432d860e0c9217fd36506510bde01c818a85cf15ec51b42e3862643a2167c1e1023a4402131c26322b90b2608e8194828719840a142c78ec20e32160c30910ed0af62c1929e8577167c86942b98b3e131486a42b7842620f43ed86d90be10a9e02986eb21dd0a86298944e85373b1c6c142978ad2116a14ac1610bce3b1400d812e84eb12fc21493ed09d101462eb80530cda050c8cc81ff00860a9c02842738d461d42138cd99232a05448a042638ec20e3c1c692e90ea5094e02e94aa8487006c0128130848355841208109021a26c2120c9f1020e2d5a11fc679286d08f638c8754847709bc9ef421781ee4b0a104d06f0691081e1259488840b19148ac836883fb19ac85241fb81ae010404d41f98df2526c37841f78a9a3f3a0fac71b0eba1d4a0f6c6631cc1079e36e8fde83bb00a4144828f05aa481a0ebc48d0d7907562a6945083a31a3c3a941cda3a603e41a641c7a9d24dc4858918d27f906ae3499026833b552c77e419b8bfe1bb4196419187a613a20c1c5d528350606736904882eb0fc40b8c24f0c5105a62ef946a807b011c01e819082cb0c2c7af904882c3009c00e812e82932c54585848d15dd04f68ff813d0a7614f4622414780b60b5c97a4145aa06541a0a0c481017d001e0038d7b1ae20a546ba413da3fe32148ff8539189d03fe67686b519dd03f607e8d8f02de339a07ec15f02ce334a075c0eb142227dc2958a0481d703aca2689ec81d714dc93040e993b6277c29b89e681cf3aac2d240e18dce1bbc1a640df945a0d6c5ca40cf8c5e173c35e91870bdd032e5c286331719030628384850b4902be6748cd0815b12fc37e829f09d214a4055c3b12a7502a6183821328c209bc15081ab064902961e284ea80e71b9c85a40698cc20a1c8c6903c80cf09bc93a40658e421ba40338069065604ac5d88efd178e019431a8bcd21ea01ca032c0670e421ba4034832912ce270c77e8bc70e3e2efc29a832b02562ec410886fb289e15f45e58065174501a639080670dce2c849cc916b0e42019c5d8806900e715f45d140698e3e1c840338bbf176212ec3738b21273201a40f090c7179a1bec9588bc70c6a1cbc43f807317960196331806480e720f42e89161064221da032c71f0e321b9c03290d480d314a429690b31761019e38f86e706ae0d640338b61135a01a4294852d21662d4a034c35706b2019c4d6871f0e4201a45b780a503c21c7c3908072814b047c5a992b100fb15f45a1406986ae0d644d681e1218e2dd45b086fb0dce18d4397887f10fa209c416806900e6041408f8b53097613742f58877066a0c2427f9431166501a6034807380ee01b69fd818a80d318d437d872f10fe))) (q (ReplayFast.packedGroup 6 0x22e402d80570c6a099411688b0876b020c030801f002e04c41ac88c1076a016402b80af0af6154401843b581060d64483853527c60bcc46d88c100c2007c00b81310166026402e805703e60ed40b385511a4a333427d80851a6e240c2df88f8876b017402c80570aa2358c0428903072f0f14984408380c24f8c17988bb11c2235449f8917027e018400f80170262133c05993e305e6026402c8057076a05cc0bc845111c602bc6af84e1010a17ac444877b0f5e020c1cb48e380c202cc02d805903e615446ea83371b851146059805d00b237842288dac911302cc02c843f1bba11462a881f2876b016c02c805719ba0cdc4444397872e0ed20c6c05d00ae104c208845128f101860c68060919308b417e8933125624cc480418d91c6232448d818c926718c431a896092570bf41168956924b1bf4a14491586b253c448348c78cc6439a34bd3810be90636463803080c3246c0c68061122a1a5a453c559114d22fe4608357117d233e3b68f3c90bf44540c38d908d2f01642a688cf03c21a5a0efc85f0e5d076e4aa844c8147077c05181da9237157c48d48c980b2015c0f088c89237016402b81ef032524562a08d3a921300c42db85831bca349a03dc07f00f63692480c63312a523de31a862f12c923b604b867105690186199805d00b201842a68e392465238e2ac812527d1233e02c80570a9a064a464c11d0315229e2a0855111c5224609594b909d122362b0854b0aba238a445c05d00b601644a88dce9113016c02c80571a0a0cec66f4887910621ea21fc05900ae10fc670816319ed220e02d8059125121ee02d80590f6f1edc71748798cee1af243ac1ed0dd64352438c5cf0c5e17ba432c1e528fd2186397887f107a513c86d895c90bf1c043818906909b156440ac12527d22524377884d1029214632a865b05aa404a17bd12505ed20562788dbd07762052426c30f129120d618483071641127624e8f949057105c9a5410182024ffa414c3cb0aae4f5c76648278dce155c85a41f5a12607d2410d459160214b4579481f804e007c774900f20911aee35a86bb1cb11f2e3e58e20903b0214000461d8e02187240dc55109d5206674084e8827b323498840eb827a03aa273c12309cd0a8638082a0902b3a0446748138de2203e266880e83ef07dc26392b8901f132c015480d81ee4872402c5d710031a2c1b347ff8af21604a8647fd8cca49ba295ce831956323c2958c768ff30d6c5bf47d786b62e1a3e9c7d31a2e1ae469947d38d6a1adc68a41cb99b633c40e18cd8839319942f2827f0cad07060e081c90386073c6f941c18fa607040e58da88fa7368c6d047cd85023f2a3e0c225065d1efe37592b325b615b23ded29919491eee29694748ca31944541857b18551ee695a909727bd1ede19d8dd88f67015c01d945c8a43131429047a58f4a4bb23d3c57d15051e962bf857d15091e8e4be858113b51e7e2bf898a8a5f1e7c29789cd0a5a2702297c52f0a762f0a3cfc9bf175e14d45dd479d93462b5a3cdce750d6e39523cccc7b0a7232ba3cbcae515aa0d544d047958ea64ba43aa43f387ea0fca305c60b1f5a0a323aec76909521b4c22d80d900891cd63ae8734808b116c0228456888b111444e855908661e460b0924c800710a4001478f898604ba3c6d31d0dd643aa3c5c3c504e91e2612382648f0f156405247738cea07b23b7c5e5041d1d662ac909a8ea3123436147458d1a4c1a38ac14f19fd1b6634c907c8da3525401585e523511a5e00b801f00ae24d2345c69d20f91a2610c822700551a1e25e84e28d0b1a14a808109020e2d72342c9f7131604344db468386b6284a33ecbeb0af629aa335cc050af629d2328c5790b022a9a326d325152d192e2bb8a4a8c8b1bb418b92e08c7b14ec6084051878e014231cc4c50b3e488438d906d0a4118b620183f723c1056e9648b7e81f703ec0ad46258dda1ba4377820b1ece3e4c313461f86ee3b7a30ec7030dfa2f12091c113024600aa1f0c70507c110667fa841886eb18bc1ba41f78e3e07da0e6c31703990676116819c8c371c1c9984619884a54fa30bc0c71f89183e0e18f4c8b1b00942c6444f8bd2113a305c46b1c6113c62ac84f08c031dac0fe446588ca40a20e8c75d03a105a638f816882ff18840bf45ed8cd248622f5c02f22f515162a28f608b931c7c48d45c780b624222dcc74327b108d6393823483f706dc0fd45b18cc240f22d7c65f23ed114e25e92a481b7036c22945ad8ed61a5a2c7c3172951163600c94b08aeb14a48fe451180323fca11ac6fd0469141618a938c89df011c770447f825e04cc024896288e704a408b920e88e319b425193a685ff1d9c17f4467823e156488544199d161132065c41916e6119c5b3847308ce2d9c23f8b910e0e10645b9858508e213bc2888b8f0a0a2d24065888f0aea2c9c1bb8b370aee15ec5ac923d14a115d62778b8d08fe2e442888b8f08322dcc2338b670b0a14145a480cb1d0e19ec5c2870708e210645b988f70aee15ec5ac8a510dee12fc44e947d2596109490794ac8a2310642888b7288ff11fc75a8b8e88ff10645b9847f097e4eea2b3c6ef0dce45742b383708ad74ab41c5447f88fe10645b988f70aee2d642ac89b306b24bbc593447f88322dcc2bc857716923bec5ac40cb88fe032a28ec2fb249d146e37a916e8a33) (q (ReplayFast.packedGroup 6 0x5c1114733802e5232363c0172935126e00b849a8d63005ca4a45ad802e16b230ac0171f3917ae00b939c8b6f005c9e343d5802e0f522bac0172319143e00b8faa89f7005c7cf44f9802e3aa227ac017201d13ce00b8fc68963005c76340bf802e02fa228c017096100ae00b802a8897005c74044478b2a435221fc21307f50efe3388eac876b005c88f8e4319d653ea1d9c5cd03d90e5e38c915c866719c44af42ff9f261d4a159c6630db1080610091608503455c3ef41658e3a0592131c671012e0aca11ec7771b121afa100c7cb1085074632f868f0caa1b940e8418d802e4bba0b6c01704c5018e140937d00c503f630a93f881db12247eb40bb802e203c6f7802a8173005c7f440b38222020e00b92fe80c3197c39a405da2ba1b743738761047a1d5c91f856d1fd649ac33486b080b71a648d640598cca1d0202bc66d08bd00d61df84e28047005c093949c804303c40aa401f8a1e055200bc017003e0084011855d05fd008e01180168043005c3b38021066622347664021802e007c3b383290dd21cca00fc01f002e1d9c45a82110042223401a8eb5128100d600b8767116a461449c86c71b8e24f449b80318c5e080200fc017003e008e4468ea4803f007c01880170b6e1614030803500463ad44844035802e41e475a89188047005c01885b70b0a13b409f8eb5002e16dc8c280bb017225a43638dc712e21abc4ad862f1106253a00fc0170aba007a010cea5002d007e39c801780ba016402b8023002e0184059803502da0f640c6801f0a5202bc20988ab094615d200fc3b501da06342f58211006a005c059802302da0f64030801f01fa04d404193e305e602e402d805900420d241c790d90e7a1d841d9942f05120e5c49288c9298e21821dac3b5031a4f8c00b80610166007c07e813505fa02ec05c805d00b6016402b8349071e13cc3b080af0a4a406c38f8562876b436404143b380b2005c03080b3003e03f409a818d00ae05b445880af12b2158c4a58359121506369f18083006a005c059802302da0f6403080fd23d207a40d89041031a112c7c3856282db005c03080b3003e03f409a805b00ae362a07ec0fd02da13d407e8ee902da13ca07ec3b3006a02cc041806127c6017402d80590046005c1c481e9069203f4883832f065644541ec8211245643940c684f30cc639dc294856324620e5c1ac88c917ba242ca278910872f245c48e839706ee25ca07ec08303d200c402c93e300b60d2401a82fd0176015c1da83c722a603f427a43b5a7c60bcc02d8057002e008427c43b3a7c60bcc02d8057002e008437c86f509f100d602c805b076600d43d78349010607a4059806100ba015c208856309da0ed41ac8836876b020c0f48031016623321d9c4fb27c60bf403082db00ba015c45d88b908a20ed4381840f0822122c29486c3226e1cba01ac87b09f60674059805d00b2015c3b88359066e2564498840f006a0ecc670403580ae01749f18771081e13ec0ce835912b20bf44b786f90106018402c816f087e0e240f48dd9111637346c68741279a18bc01a9053088e35844688dd0887f02cc27d819d1262256421f83b38766249c25188f08ee31dc4440488799da05cc6db48818166020c482857721b200c243dc33b10f60ed603083b490f70cec27d819d27c60bf416d805d00ae103c208848b0ee2245c4858913106e18d4a7986c2906f02cc48289070a8e23c23d7c05b00b21ebc0b981671b4d1ebe02d805900ae33740b18cf48bd7016c02b826489f7005c03080b3003e04d404193e305e60bf402d80570042099411b84f502da0e240f488e889eb018427a88ba8167020c0598891114e258a059c3c507964f8c179805b00ae005c01080b309f308dc132433d8eda3b2a059d3e305e6005c059809d01060bf405d805900ae04ac77494d10062454c27980fd81fa0cf41ac894c89e7018445d8451110e22921dac7711149020e03083b5113e13e404185470b2244d21dac08300c202cc02e805900ae007c00b83b50262150489a80af03e616fc20943b58166016402b800b02da151c0f94083a7c60bcc04184f309f60ed41ad88d6876b005c00f8061010604bc27d805900ae002c45384f300b2016c9f18017003e0184041812f09f60d2402b80b305e602648d980010f5e17ac1da82648f5f021445f45eb91ca0d5c48145018c521c9227dc4f300c2020c27ac7710a02228a279c08311fa018427a88ba876b4f8c1798017004208dc41b816d0dea4102041d3e305fa018402e805b00b2020c7749107065648ac1da88bb12de24fc48b8959027e23dc4418dd8876b4f8c041832f00b60174195922b0422441c77482fd00c223241da8883114a244c485890d2a4624521dac05710f634746ca816f1149020e02d80590692020a1cbd3e305fa25bc4ac89731b8a25920efc16702c63402041c061003e005c09880b327c60bcc04c8083076a227c4528451072e077c27d8061115a017402d84f283bf01849f182fd1172229445682db00ba016c35f886d1102077c279c4f312a10e5e2288061115a4f8c17988a100ba015c2f585290a6200c43d78085072e22a23d7c0591ac917ae228806127c60bf445c82db03be22143bb86bf09f719d4228806127c60bf445c82db0af600c42c088a9118e22dc89c8677117a22cc38c85952579114603093e305fa) (ReplayFast.packedGroup 6 0x30431a8925063e06a439080df0afe0eb44fa4925849e1c8406f80c10c6a249486c8a5312574e2c48549258e52030431a80df21b2232e1ad89888e53037c0c6892a81bf030431a863101be327c2bd80c10c6218d406f8c9f156e24945c388cb0e51249606086310c6a037c492893f86b6287a492c0c10c6218d406f8c9f124a15ec55b493da34212248e449319cde103a492c6310c6a13dc394c57718d5037e06086350e521c84127938b124a15ec06f4925921620c227ec35b13e9037e39080c10c6a093c9c5872901be242c27e898906b6294a27ec721049e4e2c4858635103e20c427e834b0dde1ac41e690bc90632dd41ad8a0e89fb18d44928b5b16d212ec2c2800f0dfa1c84a11862707b619d427e88311cc5249631a835b0b9315dc4fa40df8e52030431a80df031a2b0a06fc0c10c6a17240c680de903f207c6418535141d207e29e853114051ca6127818d001e1ca2060c727124a0304498881f156224f48158581186124f6558857f18c503064928633128624c40608a15127a4ecca0a83bb127e252608c8904927b18cc49e40c1924a03044a3c54700ee07bc6f149438c66030449890d9155924ee2c89318924b24944a18a17103e2ac4060857f18c60d6c49d8b7e928b0eec87849439262171406043a7874e10424a0c119005524fe1ad8b7a924b18cc498881f155a030431985c5124a2dec49d893d8afe317a49dcee90aa204644b183bb1209249631989248b8b07bc2af893b08a243249a085c5208e0f9c804493b85da556a498c18d126124e617d838a9263207c06089310e42093c9c5890b075a24ce49989390afe2d5249cc57f126f0d6c4f749358a6a14b44f74933949a0d6c4c14931818224ae390824f120e07bc9c587290abe01dc37586df04ca13bc0ca49158776048a1d6c6f70aa2426c14f847f01e603d42ee83ac920f0c5ca6e481fa1b203023fcc7f9142d1a962c9856d2a6e4a4c215842f25bd030635280c1192e18cc64985c916de241c4b646a5922a1a940608ee902562462081c1a1020517263908eeb06163ba440f9049049e13d41a785c902a9249e24488a08d4b24545bf86a5122a030427b89198aee318a352c35b142d1a8e35286a3017d245606089150c663ba482484f502564e2c2bb8c5e922b2454319891916f624961ad8a14923b093c007890c9233245448c80c0923727f41ad8b6292334e2c48d85790aee2d1448c8b5492374e2c1ad85790aee27844f78919878a12fc37b850509d2245e96581170055245606086330e4e241c2bc857718624f7462f49138dee4d648014907849e1c840c681e100ee553c13282f30e521bac36f85e12006494408d81be8e5301dcaa782ed049e241c3944911822e005a34ec5790aee304a239c90d08e65052060c69d049e1c840608911271606344858a4d06b6260c03b954f05da003c39449118d3a093c390938b121615ec5b7835b14124d8c2bf875918a5242e1858ee925222412394c7210c4e1ca4a11469d8d3a18cc6498633121315ec556469d8d3a2ac2394c3ef0d591a762bd8c968183242c319869d0e521cb40c68909155a2ad439085dd049e24343139423153619d41ed85850c36225441784fd0af212e425d8a7d21aa2a34060909a921b093ca00490b956224262bd869c920f1c84127954f0c4e0bb434d890904cd1a7664b86331926093c9c587210bba189c34d869d120e2dbc1ad8a0900ee553c484c2fb017d241e37c858f120b17ac8244903a7de15fc5504901898e22aa47ec76d10c223e60f88ef491ef0c34194822b06e24454478c0f3026123a678286bc8d1b1a3488148158aaa20521a2c4bd0689239629f8686868b458c29f83448a43164429048e3882e417a470c09703751fb6137928086d70ddc74287ed1dbe160c1b581972421237e137823e91b70bccaad48d78cf24d0a11ec6790479235634d869d017d1e463c8941091a3082c14748cd86023b4a283c4170a0d07f612582d883b707f437b81da8d2f0ec434b48c984d6014a463c2fb11830bb405f48bfa2261d4a40cc05d103122f638c816c91771d7c25f829f1c82165496348b9853e165491a847e89bf137c08c88ad0de122de00f83488b47168c05f47958ec21e52139c71b0b4609ca45acd3902ce37aa42fc42922bd0ace21482b28acf09847e18264807b217c01e83df8e3605b2152c56724d615b201ec30d031a42849138329224a0b1c6c89115054a00f40ff82cd03d60444015828b08620f7a40cc2c71f4e364202ec59500b9036606c809e802f005c40c48b3802e490a24ec0170939204e00b8812901f005c407413d802e04f2273c01709cd07de00b81f68da3005c36844ef802e13ba3cac0170f291a2600b86888247005c09148b1802e36aa322c0170c890f7e00b83de88e7005c23943fd802e0ff21dbc017076d0f7600b83dc80d3005c0344141802e050210bc017042d22b600b920e9157005ca344271802e09c20fcc01703f10a6e00b829a8357005c0d541f5802e07d2454c0171e61229e00b9128914b005c49d4037802e00da451c0172a69228600b944884fb005c13e489f802e52b2446c0172a71222e00b90b09113005c46f4883802e4622440c0171d4521ee00b94f490c3005c6f44837802e36f23e5c0172125071e00b81c68f5f005c7234771802e533a39cc017297d1cd600b91a68447)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32ec5d0858114b532ee2bf857d14b1240e9f7890318a532462a8909a991f084c0428d6e991b16049b74bc18e021c0c5e043458b220d12635c35b138d31761ab8bb4929f0d644d841a5834a253c14f4c398b2a487a60acbab0b022992609c5d5073930465f88c0b86ae517a5f8cb29172b0d6c4e542f79dba047c0f081bf05ee06e23c8c0cb15a62ce40338b94834b06943c84bc592820caa3c8c4bf242215cc2c98790973b1bf43a4410d821a00023d3c57f0f4d2aae2bf857715552e462bf932e971f0f04aa04b7381ea04c2507c08f08b503060c680c092d3010c02381be81bf037c9938a4687ab19b41ea439d87a25502060c0c1073a25a41e5819b16d2283c3198b6716e215e42bd8b471542293a5b3c3cb16cd283e060839d0796066c995896916e6294c5508a0f169615442bc8b7496e72dcc2c08b4a96e719b485c8b278af62dd20cdc22d033525a61ad8968941f176c59384e292d325a45078633073a03041e58b6913662dcc4c28aa113c615e450595530aa243c408b85db09822a2a5b9c63316e62e162c089e296e718cc33690b90af6282a507c35b141d2d9e2a890f10bb62c9e2608a8589862a2a507c0c1073a4cac5b9896913662a144c48aa113ca15e486c8a0e954319b48888117038d2a164d9858113ca2e3c511c57b141d26ce1e580770ab23ff42608eb692d30e74aaa80c0873b0e7406089690c6626cc7148b6916ad26ce0608e2912d218cc1ce8b730aee2dc42bf90d9149d25a61ce932b01822d9c0608e2901824cac1ce86f512d219b474c8b3692d315f45a5439d86b60e722e2c66f254d0e761ce89b30c662dcc4f88aa1018225a41e38c150af2171462a49698c6627c431980770182171462a89690cda2e121cec9b314460e7406085b10cc24dc431981c70c8a0f1c2be857f13c62e3453f439d818219842eb85b10dea1c8412791db073a163c5424a23936618cc5508b73164e288c2bb85c519452c9e4d9863316e62a840608b2717220f1c2be85c513c52e4631980c10b8a287433c857d0afe278c4c2866d08e255040e384170b9a51f42c1934e96fb14b463f4b2793662dcc31980c1164e2df41e38ad6964f18cc5934b7d954226cc5b9863315ae01dc31980c10cda071c5be8577093215fc2d2947d15452e360a58103821e040a4d9c35b01822e342d88661265626cc4fa81c7078e01dc0a58c19140e157c0c981e31507160454949b397222e3406085b10cc24cac0e383c70afa15fc4f28a8300ee157c0f189b2972303045c685b126560f1c5034b8d86b64cac5b98aa1171a2e442e289f497234cac0608b8f0afa17144f24b8fa49211c41e384a31cde55042078259001d2e365b9932b154232440608b8d13ea281c6388c79252e01dc62c8c4d18d6174c2c2866d078e071c2bd919f1526105c5be81a129992e369958b8d0aee283a5c6d32b15422dcc5038077018219b41e38b85a6e219140e3954102961b941a7824b0c2a2df62078e6f08ad2dce0608b698e424eb2550c0c115420e842a3815112752d9e7148b5a96b30bcc4674b158cde3a620a8c7230cda071c0a885209277417c96d893a954303049958a95154208b458a8b370c662d265b8857716ad2cde5ad857716e92c560608943152a2c54319835b164f27c42bb8a0a962b4cac4a1835b0b9317245074aa181822a549248aa10c662b5e4b48c270afa3152550d32b01824924503ca0718b215e460c4a078aee5062452d4fd18b214f44fa43a18e461bd42eb8661245216c4503939326e22a2c45288a707420c4c4284a958baa2432545c22f043a00aa542d1e326e208bc01546038896180a53ac5831ee129ae0f781948bb717fc37584e2833717fc0cd85d90bb62502528c0b5017a12da525d1531d9e12da301c123228d0f5e00c83d70c061ca6a6b86f50bf61bac3728728940f1bd42eb948e93ff1534a8b49fb97e214c45f949b3821e52624d5cc5d0a6231424d1d2d71515180e30185fd07ae222a1eac60307820f524c8d3f50b4925cea6b83d1222217ec2ed8122926b24d4a6f8c4692e325c4624853513e125c629d852d13fd25be2be8a7e92d315dc2bc8c1492cb3b14a4749158ab20a7c48a896292c3282429b89ee92bb0eec399495b9d860d224accb8b06b6288a4abc5592681254e908848109cd25462be8c52929f1f5c097494d8aaa07bc2e544e7897e4fb21fbc5590c4e18a437585e10bbe0fdc2734949969e15e45bc44b38dee112c44f403b879a105401d84ea8943128425980be928f2644629494586160554078832a8ebb19a43ae4941825a2502489c08d017d1f5e94e84e48e5313bc27440c1a6560302343c687135214d45a846878a5a14ec4d5437b86f614b429a89f88c9712fc48940df8afe192a060c0c10c6218d406f8729128a151c4a38a1f129a31ac8b18687077625243eb494d8c6a18c486c857f156d2516393872901be030431a8631193e2514635902b0af230e24a2c0c10c6218d43948577193d250e0a7854d127f01dc1038ef11bc602fc1f692c109f24d02492c24704cd242e1dd802a8e53247406fc0c10c6a18c406f87290b8a242c5c3904903023ba410d90d9156e15fc635844b128a2522485c6310c6a24fa21bc451086e02fa394c9430e52030431a8721049e4e2c48589250352037c1d68721049e4e2c485894b8afe2d6a4a1c35b0e52) (ReplayFast.packedGroup 6 0x754528871f07e2519c46581f7115a481423e86ad0ec2292a465c22b2295036e179822522fd028605089570182036c465863327a9232e050932b01824f4a06dc0a12656255c042951916ce036c93483cf1195255e042895701424ac45b38a909197157c03b88ca92af028404280db018225cc31a8b2312ae4d224b9c0a12656021406d80c11652255ca2f494b9296294a253c4a70c664aa24abc55f05e902864b989570c6a18cc050808501822d9ca94497392ae18d405080850aa2036c01d80c112e64e1c2a886f72aa61754039901492af0d5c060895712e70284042855101b60bd2050c0c1014225cc3198c5d0afe29824b9d32b01824adc99580c10afe49924abd32b172912362be897a8143123400692b10f760284060895726ee04cc1ad947106ae3314000495780ee02142af848d0f76232e0f78a6b032604da3ddc22f03051236060848d0c6a4304042932b07ee29f2246c08526560fe424688ca89fb13142c8930a891b15fc27e43f98f4e0fde3b681ef1dad05fe3dd8c4d0a76280a042c08501b60f5c0bf897326b905fe1fb863501823502042c3d707ee18cc06d80c102fe02141e583f9197d05fe551808581820f5c1fb863501b602141e283f92181021639680c107ae0fdc31a80db24da0d6c0bf82f305f6027c1ab8bc715be2e944e28085091a15646bf417f8c6a4cac0608357178e2e944e2848d0ab2255c03b879b02fe099a67fc67108be025413e4bd9878e43225dfcd050a6e14f44df4b8b97162efc5d84b8b8a6e14c45d74973879640ac958866d1d7a117c737840f08da1ec21fbd32b01820fda222cc970c62327a1fcc5592191056e1fc815a81b7036c2228d45088a4cac06083f70c6618d46a0897326ba4ac455bcb710af6293a4b9c0c1154632341ad8ab70cda25cc1ab89c6956f55544d989e295470304958872986ae2972253cab70c622ac21fcc0c107f218c4964444581820f5c2518b3e87af4cac53b8aa315264ac46a3427381822f543188bd881b7036c99580c104e6111433684a3094e4ac492483c72a822f742e68aa3222225cc39483d70132117491a84170b060fdc3198cff01962e2c94a919e99ff030465fc35718d52a8e5498633151f2a3c2bb857f15452a3e62a857b151d11161398445197d25be67f955d12dd2a465488a470afa2912548c57f26712a0e541933715212a0e2bf8581182d1e9e3d38a82888b0f2c25f844521e2555492b4b6185b60b724b6c5370a5a2d82139c0c104e618d44b684a31a833504526857b16dd35061ab8b87978e15ec52f496d84e618d49ad80c106ae11e65d2858114bd09ce139932b0182128c1fbc3f71a82514a1fbcd41179909ce13980db265619cc37b8e990ca109ce995827309462a4a139c3f706ae09cc5a543f781823052139c58114a5044e839839081b7036c089415b970e2dfa089c113018243e40a6811301824cac87c8c10829b18d486041138226036e2e280db2541044e23c80c1022609cc3198635029a2dec38f83f128ce0fda0a6c479022609cc31a8633265603040a695290ec240ac0ad414da0564cac52880c10d5a54a42a0814c84e74cac23c8113205619420adc273149505360a68cdc822703040ad86350226350c5b741138182352423c86f7077e056c31a86332656350c649811312d9056e23c86f7265603040ad8d490ce23ab46a58b871652044ca2f4d4b8c621bdc3388ead01824cac1fc835702262fc26a4d32b08f22944179844509f2401c92b41d58e3e075223cc4791a8f18d44814479a6562a4a0a6c3f10e3e05a496e84790c52478423d8f2b029a1a248bf4d45894616542224d438af649b45264d418af62a9e532835714a507561f881d528ce0ee41e4802b029a07da549caa7152615ec62c4aa78aee15fc5534193832a03c40c943f7922a3372089c4990ab21e1c77d811309821a241fb4d1d930616044f043f78dce048c12491d724b20fda546c44b1a39111644e8477088929f653e8a8d0c6a2a0e5418c1894fb1e9c31a8a7c9a7f03045dc863517651ab623e86ac9a770f2ca014d37878a117a699c3cd008e13aa693c44b1a3a04bc01583bb002d34762ac84e50ab213740914c4b8a6e14c46254bbf8a5a2efa4d5c9ab0a6e51923b1c76304cd345e18c82549a2b29f45464b7d96fa31524a3d2f9128d2f0637f8bc09a0b270c29d8bb0984b1534a3649518d3a25446124a8da67a2a3267fd55d151d33de52e835726b933d61ad89e299e30d5c4a744a58cd2129481583c51fa633ae22f8e6f272d25866d989608d5301dc28ac2fd04d2099c35482d70a2933a676e8cdc99c304ac448832b19bf0f341dd86c699bb1c7c1f88541097a0d04a0a4cdb86ae01f266cc667257d01f6a0b807d16a52e865d08ba30afa2ec266ac1270456086c54b4cd3979615dc5db4ba18af215dc5d042c980ee0b22668c2170681307637783112885049e194832f024e1b1a54bc6c700460caa52eca5d0af616045d14a87983a2a5c2be8a86983b15fc2c08c1c999b26fc2bf897897232e445d8857b14b529f62bf857d14f9331e05a81f2998b46c44de4cc397fa14d44eb490b80ee1c7c25e83f123f213c40ea94671215297652c857914b932fe0608cbb197e4cec0608cc186ae32ea366c4a10d992cfe65d8cbf167e0d5c5234b3f8b020d5c59f4cbf8afe15f41ab8a449977)) (q (ReplayFast.packedGroup 6 0x1be4181830d11ee02cc45786731d3229da181c12d117a0c0c46586f10bbe0fac18e88cb0de225cc2af89878c3229da4b9c8cb0de201dc208897308930ee453b431d8e3e112453d4303825a22f40328727063a2e44253861d0a5e1cbc43e8987106e54eca2785d104220ca41978303205a1b6c03784d304d22ef416d9138930f2ecc2bf8a5e863b04b445e8065141a1db42538a6b06b224ac18e89870e061cbc442877710fe215ca2785d1250619e489c926306ee23a24c3c9f30afe261a535c06506f651cc49a946f06b2061441e87ef2346019c26b89d2830b19e40c244a78a8e129a506c70300ca1c9c5258a6d120629dc397887f107a29ac551835912560ddc500d283111e28342c28a0095470fc438f8ade94d7173437694390be1292e29484a701d524ae4fc857f131920de531857f176d1e6e56d857f14651bc63638836825b338426f812d098629ac0f190f089bf1c84127892a825b21340328549025a366c88a88190422086c30e8941077622bc4b185290ffe4d8ca278a81185104b6261884d09be1ffc37883c509d204b408c88ad0f361ba436383eb075e107c9ed479b8c32020a378ca5d06b225ec2bd89de89bf1d8426f85e18ce6439226fc3c5098613a409684e30e32137c30c86c689871bbc26184c10105137e37c8329065608ac26f420f95024e3a0f1c3cd07761b1c35d85e1043609240f1820e8d770f341dd894108964272154c22905e609a20fbc6bb0f35040637880f50201078e74994c9154a18a20eac55f12e50676862844c81f70934050c49127210216338896a80cb02140fb80a1033a18cc03280c101f62ed42bb8bc881f70304050806515460212050c1e3033a18cc03280c103aa292c0ea80a101f602145b382a881f7067431980650182075407d8a4a97b30d6c4de40fb810a030407d806515474ac45d04a7193860d6c59041d58556021207dc065033a18cc06080fb03aa292e6358b2483ab021407d83cb281602843dd821d002e045c54583eb0baa112c1d78aa1085653fc39e932b1496103c0cdc25d071903ee0cd808580ca0674319863501822f4c07d808514e243640ea408580ca0674060863526562f1c0428a7181f6078e4268a7081f706740608635218203040ce863500ca4cac0f180fb1a7e15fc86c8a5e81f74cac07d81e2894f0fc438f9467094d078e060819d0c6a01949958bc7010a18d40608bc70af22e941e288910c6a03045c340858aee34fa032c08500ca078c538c4f70141078e042884d00cb01940ce86350182078c8604957983648e20f1c08519c2078c0ce863500ca0d644ab49838cf2186a4b4cc7d0af62a6a4abca090af6260a40ac57b155d0f5e538857b17fd078e04280c10aa20f5c40a80a1023e3b740f193ea91a72a6c2c08c2087af4cac0428065033a18d406090c101f733845514085810a01940ce863501f60b26164950e80db078403642c98aee234a07dcbf1010b0b24042895707ae4cac06080fa92af0b240428065033a18d41eb895718a61a744578cd492af18d42bb8c2c915f177c1f583b90996465a253cc1d06520cac1158cd085930214253855f05920752253d0d9094d13f62a384fc894f01940ce863506b20c764f7857f13050216032819d0c6618d462f80850aee324a042c19d00ca4cac2bf8085094d0b260f182c8810b4cac319863506b228541fb896880cb07dc5ec8c25115e255c042844d08ce0f2ca0592b10baa1bd40608357097e445c08b821d063a1bc40328579227d30965ec92b103ee336c4abc95717b3067431981f7055602145ec846719e12f660ce863303ee0aac1ab8b4883ef0aac5f8419da65606745ec81f7184a021427b80c1088b11145e64c25a65603040fb8bd9179a30946708444997f2f344b3c57b14c911162bb8bb883ef30940ce84f726562f6465f8cc5184a2f640ce932b0182111407dc9670622047403b81e103ee03ec0c5444599c211142bb94f6998b067461282ab08ce2f649958cbf86ae2cda62ec57716b530965ec819d014221341eb4c0b8a9a01dc8649341184a094c41bc837004a020a5f8d0d901412f6687c819c972b157c2518bd894c331c463c8afb00ce2fe2501c55f03de127e03b9222833b4cac060849f033a2fc224fd32b181606760ce8ce12656127c5308a0295bf46f49ed4a6194c2030499585c906b215dc5e64a61a1b206724b4c8cf05e619cc873449f85564cac060849f1ed6272a24fd32b01820d641ad8b28855708b419486ed061e0c442ba942485534ac40f488cf0552478c0c182ab037e06ec0798134855344c44b482438552448a0cec0a1093e06740cdc3cb0335067624f80a1220e3bf40ce8243062215d2511c1571c6e130c2724549897a1504530449fa656030424f80a10a924cac5118aa38eda29ac53ec55112c6426c25f8e17280a0eec2194a6b8aa21db437c8741218a366c339821b0456112c77d427384e60d64a8e8a1694c31c7c1f88341183a0caa511d32b0182288c2bd8bcc94470d64511496b8df2089417990c512d618941574a23a656288a2a4d32b0a92280ea168d3e8a930304995857f093f26241ac8a6483ab02844ab80c107ae157c03b932b12e601dc2af93050e3e0fc453d81d51fa2127c2cc93db115a152495980490b7e4172059c0b3222925ce0f7922292af17543dd94251dfa0ef436341f794f6) (q (ReplayFast.packedGroup 6 0x96c03786ef07d222bc20383af0856159a60bccd119c20ca409386f9065e1ba4376830f20921ecc6108d9b05da0bcc144806f00ea45dc37780050e7a198c60b85631a7e0e3c6a2d05b0ae5350e5dd8d418aee2f3a69fce6f073e10b425b840a982f1bb437783e9115e305c20383ae99a30ca4374816d024e01bc194832f205a337c37784e306521ba48bb812700de0cbc8168cdf0df21bb418787b31b361bbc20083af08623344032861926cd334619481270df20cbc37486ed061e1ecc6cd917705b601bc8168cdf0a521bbc20083af086218646864bd3942a0d645e94c2187d63082093c12705fa09a2093c12704d11a6ea43887f10fa215c7428c2f119a2edc56b43f9873e22a42064127a0920bb4194831107f23384093869b19a134e6655857718ed1a6e17d82ed0dd245dc37783eb2aa218842b1841108260ee423e91528c4305b446a80a087f30ca4374917706521ba40b6826520920bb46688d9b06520c3c17982890dda1a6c69c856307f2104420a83ef0c42454c89680838106013269cd04905da3344194830f06221bb4377894119be0fac2079551075e1ab423e842722a51a6e82482ed19a2366c19483110dda1ba4377832f03c60fc41fc92dd081e028434d838122a53436107865126ce44e49b042ad855a0ad43328f528463198c002421f824e087c1188a969a0f007437686e90dde333c2938569084a4ffa5e3ce9118e20b5c32e49199232325a582cbc717fe32545828e4b193534161c582dd10de117a678c443069533461948265061e0952662ceab071532a66148254916b177445a46d38cbe1b4a45acd79120200aa0b9cd3902e622d40bd8e1898fb0474a7341799c32058c6f5416b916a05e40b58cec98e3450c16e865a98d70e343b1876d1851314e4ad91d2987310ac05f486185160a3c05a80bd10c130b67a28f5a9853331c1c54c25916a1faa5e2c6c71789308612d922a983b109c37846098c12341c3038d0c98370b7446a824d20fa305e21680be800b001432b4c1585aa0a22292cc150a4a00142f18d96982b02e432b404980922dca5f8c1f10f9517062e08f9a8c131824aa64887910e0cec19b8dd4910f43dc71541df83be221a478cabf0afe31ca0c0cee9030223c48e949458df20c3440947eb9bd638f419d89448bbf177c31492ab075d0d8e6c28e4d0c2e395a000c3630fd635dc81a8fb300011f4e3e98d3c91f31db447c43478cf20d1a35cc66d214907de0fb8e7b1cae1ae47394bed84de2bf23bac6770ee92fa607284b697cb0ca419580471d4113261f8871f183a148c194832b0992459a355c2d10d552f36652857718e10fe61fc832e97974cfc51b493ba13624ea5dec027034d2ee652b857f16bd2a6e41e8857234650849a14807988e15fc54d446f897e2a941cf857287334244a1b839908de201a5dbd2f714ea4d1257ac425034200aa56ec2d70ea52b6e56d857715b92336466857d0aee30a2537c10515e908ce53783d1044208cc00b4bb38afa2bb25d4cacb0aee2b3a54cc57917d129e654c857914f125b64b68b510a622d4a5c7cb310aee2cca57ac3b1222d2b0e737840c8db74e9436d4abd86ee4a0a552c4bf295e4842539c97d0a5a25fa530c57b0afe27b251dc9a90a6e26b21e0c66d078252ca448c8910786088a445c129022e222a4d1c6e7243d25c67218739002525ae00682290cde36fc15749538af62f2a4a6c1170d1123f633c913925064ed471686bc919b305c2bc8c56915f1ba460e83e90d8d12362bf848c81670c34059481f8cd2233240cc03d103118963748c388bfb1db44a645d98ece42522c6c0270b190ff62ec8b8e86170c5c1fe403f861655a2004c03f00110f8e07783e28a9312fcab644df92e24772111c223024d129e4d185370a622a221fcc0492059055e71b8ba902ad021633685fc8107020c1128d9b01090c76338808f251d0b3e1d786e70c5507ee27384330272254a042c083044a1be44b587c106520bcc042873d0c4a460c0fd839283f30ba413041e38e3e0fc425e85412885020e155932b010505fe35d90f0825b0ee41e481f8810704b4041817f1dd621341fc8a9282ff020c87c8083109a04b4549811d02fe064603b806c82ff020c426812d059e2a4a041c4df025a019445e8be501060c740bf872f10fe1fbc0c888f721b2078a0c8c1910aee15fc56f90d911f90c76041812d117a129c549831d19a9078e2268a92832329845dc4083825a1be42618083222a366c09581190bd6064440f8e98832322bc32840838a92130c09688bd17ca01940f1872f10fe21f43f78a3b14e6046409588fd0b020644552808318292a961ac836b145906465f680838c3206440414a7389860cac197831121ce2a942f54a3b95be15ec67088fd94e62af45328a3b00ce2b0a40fc8fd2a6e19ca0f1c529103e078c2714adf961232945e68cad00ce300a552d4630ce522ae26288aa9547426489c4a6ba87e32a2525cc670aee326a40ac815192928ce5d98577178d283657a8b04928325042f5832e92e728cc2bd8adc83230c3c4a081910d8d04b626f812c928b39347fc8e3c86070c2c390824f128a0d3a096c12d0606436466a88bd063a25cc500c077023a01b24b9c02700ca1c9c525856302ae37ac4578ba1185e0d6419c8a00863b0fac2ef80270e3e0c7496e84c727b612249c84303825a) (ReplayFast.packedGroup 6 0xfc09580f5236a158c075816882e70ee430a840b1cde0f9c489845882d304541988225063e39740b48e91296905a672681690fa21fec7f68dfb036a416c761836304ae0cea0b4cf510fce3c1c1ae8e3d04b205ca08cc1690dca00141a8825705b903d60418723007e04540038327069609641c0800701061c8c1938cf120b60d34285892e807f020c08c8181007e03cc07b80f50acd039e073856e8233020c0bd84c3074e020c08c80070456089410d854118a6095c14543a782321374482438184361be448288a7074d0d3e213903e82f7046404180f5000e05541a48257099105a6678817b069903d6003822d01061c8c19380f517ca0d3c127803f0df225941c08a7681074cac04140af8a76284a041c0070456086c0418169015e203ca1a40af82d2001c10d80af0456203c31085668753178c32e42d58bc60b521cac83d225d05a600382250436020c011822b042e05a4226843127f105a6003822b044a086c10b808300460fa4095811502d202bc116821102a60ea422e8ea5181a510c28f86fb0b0616743cc8d390d4e0fcc1478395096e10ac3a38893107a44bc64c8a190a7231921cac3e909da39a47278b170e8e224c42b8395199e39c41dc860b0af24cb21cac417084a4cb41ca8579268630d222ec22b0436085c0958023064e1be42a586231f0e15b40da905b0a120e4c7c8873d08ba504a311c42528250e561ca8c3e8753020c08a8153000e08ac10d821700460fa40958169015e08b41088623181a147c2c18657114a05145df83a910760d64742929f13f214dc50946578b3a1e6432b842500ca1a6a3ccc43106ce3e1c39e8717a0b60e4a311c21b00460c9c37c86230caf18847c34623a38a14244978621a0b60e2a2f3c06515be24642bc944f1879177e2bb8ca085ab195432d82d518e113d6203826682d31be4003822b04360c9c041811509ea0fac0b480af0996159c0d8838a8acf4fc42b74169842e220c38f88b501f605a2280c02d0c2a30b422c4083800e08ac2808131010602bc66285a52469144613386230821140608c8007043608ac04180af044a1324145c38b2142039c66380bb051513261c5905b01ce484225bca2118da14e4650442b8f3228ba20ec42f20e1020e07a88f701050cfe19f8c3a88033264126c57b156503d6003821b0499020e003822b0436085c0578327045a084437c838d0ece09340988be5004e03cc04184c90ae648d420b858314ee0e042f380f50df61004032804c8803100402688a5177e05141d4883b06b23a14429929f232228a2200c04d07f3240ca27939487db229451543a992c244bc0a24083815e0e34003821b049a08940418c6b075229da041c0af071a1d9c003821b049a08ac37c8327116a020a1d4c73d0f6210241d1c40708bd093608c894107764eca057c007064e086c37c825d05da0bec12b824d022a13d405780bf07120f9c1d18ea50822104c45380370a010e8e67094410ac502be003824d09ea338412b82fb05da097411682250df20c7c8a283a902ae0fb475280eb184a096c0578887139a272c31a89c484b7410405f83e704b6104420983f90ce60e8c01b865c87db0ea4003824d09ea338417d82ed0ac645dc3739179017e416c21585728753001c12684f505f60bb41c4cc390ee10b3e1c481ba84b70ee430a840e849b001c167825b049a17ac07980f705f60bb420e83ef017d0b3e12d82fb05da0fb405f4273986209cc1d482cf0b022aca1d4c62f0c6a0cfe2c08ab884e709cc2c08ac0859f18cc5e9425b800e0934116821b04562f14176825d04b61044209861507b1096e003824d043608ac5e2825b0ac61d9c16780e7071d096e12d8509059f001c12692350bd5096e00382ed04ae0894116824d0bd6144407b825b043608ac5e282fb0df2149c7ed88f722360bec176914502822dcc76286590e7a0e3a12dc71f0c52149c244901a849b001c12e832704561be4013813109860eec1268ea508220fa412d424d800e08ac01381310776130c12b82fb05da097419386f90aae150412d840f024e1c9412691c31ec602e41d7424d800e08ac01381310a82155c26186f9064e096c850824c84b70fac1d49484849b009c09883bb04ae0bec176825d081e049c39291c309cd049e01388ad0c52177c167847d084e12da003d32b06521ba40b6825b0df20cbc19486e90dda0c3c82481270f6601d46cd800704c20b741578f67183639fa003c25b0df20cbc19486e90dda0c3c82481270f6601d43778d9b000e09841268255017a0e2c2d2833e849b1bbc12683eb2aa202fc0a384890ad9001e19486e922ee41242008ce104b61be419786ed061e049c3d9806f00ea0c443778d9b07d222bc2948409080e0984748856704aa0b5c1c582dd1a0a3e3432b800702930194a094007800e1a6c1f981491cf1159e37486ef049a1884aa8440186521ba412d86f9065e1bb41879049024e1ecc03786ef198a40b466f84e308020ebc1308ca908624f6a12dc3290dd205b412d43958afa31ca19dcdeb0fd6058c70c425b99a2338419481270df20cbc37486ed061e41243d98c211b360bb4179828904b60e548bb86ef063e305c353856702ae158c075871700ca0fcc71f8ded0676350a38bce3d1cf637ac71287eb0e2e058c7338e191cde35122b3c329024e1be419786e90dda0c3c82487b305da)))) (q (q (ReplayFast.packedGroup 6 0x1ba419580b3017a00f2059c761022902860008761055600b411285e0805b000419486e902d9001e0008eb5000e086c116822b005a1ba438c871b065602840158bc5152e03cc2b1812d016631ac17682fb264602fa059cfd11ff9028601680010e361d8400382250016086c43090a1045a3ad437c80a119c2158c99580b28143000401687190ec2001c112800b04362184850822d0df204b428a87610e821864339403d883e0472005c0010ec21be406d800b0142232c01e86f10bc605b4374832906560e340939145069d049e3b08ef702da1c64981838d05da451405f8d3f0d3e0ea2050c00b00023ad437c8007044a08b40508ce119aa158c093816c8143001c115822d001600043b08eb50df200b43748719065602842b18131004e04b47fe8ff507b104b63b0819a824f219c3b080db016714741c7838d05da09748a2825a8143001c000822b005a1ba4195881904362f1421884e6805b05b4000400b87be000600590f90001002e000884d0142002c0ce90c5119602cc6cd9115005a29da08cd3c31d7e099a016c425077204740169510814300040508eeb109a232c4c386f08143000446586f100ee028463e86190259044633d8c9c8143000446586f1109a153450089868017000446580770df2002c18680b31b36445401480270bc60444890813d050a0284218811903d602fc1f3812682334484142838f12721cf405f8655091202ea050c18702fa02841c5411182223a9400580010166178c0138029119601dc08c89450e4a0fac093c41324ae02ea08ec3b90a01046600580010166178ca13884d07d210c42248cce8223002c88a8001030e0e2c0008561001615346cd80b311960bec12b85e300520444392894482230fac46a862880171be400580db8ed62552005c00100163ba408890490436232c015811901b6002c82490c3000201dc08e81271d22099a093c0010016178c4268eeb02ad04762f1938b00ee0bb417d9145046234fc05f83a907ce11f420941198002002c77481112092086c465802b0002002c77481870716178c005938b000221348248eeb05da45141188a7681b70004886800b800201dc995800b03c20474880806c80170004426800b0cc629da005c0db00160004426832f0f82232c37882d5183a29da06dc00b0002213419788cb02321bc2005c00111961bc442680db00160e3408cc5e3228a055a005c0db02320c9c112800111961bc403b86f90e7a1d9c09382d5073e4bec216872500161442093c5e305da0bec12b91450292196c1f5839f0756049c2074119864e000446586f1004e1be448083e90a9a046433182dd11961bc48a28c0b22a611dc23e83a88233089400088cb0de2178c014807702920b5460e839f023210320a4c02700520bb48a2852481b7000406d814882af0d3c53b41498002232c378807704d2178c01494c5069e0004096c84d14ed0466528800585120012005c187118e0e2a000d32b00021be400591070f820cbc195911504561b1c86c81190c3249e208cc00b00020cbc11591150656436436383110dde10c4a9e411591820e3207dc38d0143095c1a4400b80024364000800b0eda066c05040f59316039e2c089e6814300043b6838d00020bb405080e705da1db41c785bf28ee13ea073c76d08a2170a050c00b0456000410d804902621db41c785bb2469012635d84c321e1002e00086f906521bbc37486ed061e05fc86c8b7300de09a437c83290dda0004377830f02fe1ba486c8b7300de012400582ed08a21052041c98b007f15fc4fb400b8002366c19486ef0eda0e3c82d85bb0add0006995803f1dd200040ab832b0dd245dc003822504561b1c3779115045a086c18f80a119c2158c041800b074a0f9c2d2856c8017158c00582dd01ce0a3c35380f5017a0b6412c851308220ee452840f581d6158c12a8173110e2e82073c43105a9002e12b91450015020e37686e907d6020caa8922b27b611f412c8412814300fc774800102ae0cac37491770622001c112822b0d8e1bbc88a822d04360c7c08a8289014203d412a80e704ba002c12983e7082a18648a940e78716069c073400b84ba104400583bb01d6221c8d78c2481eb1bb437483eb010648ac9ed82571989028601f800106561ba48bb86ef0ac6337c2744001800e086c112822d045600fc774832b222a1b1c18888af01421ba48bb85410a520fa437686ef04220c7c07a80fb051e1a9c08c80b505da054c16c8d0704b20ec409684031576052435381691a720fcc3e98d9f02de00020b4c6a717ba521c43f883d0fde17d42f3869d1609046607a825502320bec1c4411987d20e2c27a81e51872333a07dc6ed01f602f4176815305ba341c39c836681f70a2400282dd05f60eda07ac3e90c56020c07d92dc81431ba437686ef023245dc1f4811501ea028496e861904e5046637486ed0dde45dc2a0852907d2084408a80f501424b740268bdd07f103d608a83e9010603d208ac2ed185103d614480050e7a0b741c782fb1d563f6c81c8526810718ac8e5825704b23a445e3838b069e0e7c5f4840e807f4cac041803f23ce00fc0958083236a001c07a856301d605a40608303022a46d41988327044a086c18f817b0512046435383f306be393c72f87e50fee3c7c7f68f071bfa38fc82d844282f7092ca5a4119851204620b4c0070106) (q (ReplayFast.packedGroup 6 0x42cf852506ae14fa2cfc0010a4a15d64d3858112ed15865e5857d2665152e2cc8514834b069453e453f937a16044bc452f970a2612292c35906b629042c08b1a8a2b1c9c34383570a5d13060008b3e80e301c417d826888e72fc4863445d8a7e24ea180c661060110b63b5881e806b130401a4411904e20a2206c6950b590e7e2398ce8860302f440242f1862a1912004c3bb0011069625f81a483a34bc495e40618ec20744030868f0cbe0bc418088a90d910e4e1378b3286a70ec400b43238dee51ea031c0632156120c43d41db8ed6076a128ca310b022b220c1c4bf113d05162c9842f113903665a08581149100e6082918a803f00e406c81450baa502c0c191e326e6007a080c1e10725007e39e83bd0e42175437a91550d6204042ba88ab003e09441a9414581b205141e581790bfd0a6625f911720b6159a0bcc6eb111613a20a2c0d9245200e40a285c507fe484c2648514828b00e406c9229265610b4176839f2452036486c844d000205e421694c905f60b6c995840d0e4e1a9c2cf8145114a17dc2088e511c4e0a646c3809d008201f41918d9e885b0b742c681c6873f1d84292417981b248a420690d9240207840bc807722fe0b6c2cf85290326455439e81c682f3501c06cc17908ba05e41e5940b1a76036491480390a9610b40bc8d3b01b248a42068727061a0e7c16d8d0c8a9705e42ac830c885b24f48e4871d0ec222fc3558c288823012433d8677082105e606c8a76826f04dc0ca40d981b214a4186803902f243e42ea87210dea2a5400f8d9282f31db49148039095a1f3c2a58001245212b435390f9026610345488a8702f2367c1918e2681b310b406c852785e61f3a06cc0d90eda00e41a88527234216ec1c745278f9e48a420682db0ac10d4617e87ce81b31f3c06c92290072000420690f906a253242934351862644849e18ebf004a0d421cfc26905ba55220fdd405053e258c1cf81fa8a1312fc28445bf897e15cc0a092108b3f281c4669139185d158654187a722722a1a2a5c71d23920b4445f454986264c4c29c86e5235114e618991211d7e0a22293c1331c9a38946c28d9d0532263a292c71d117d147e2b98e530add14567b3800f26e514462cf91a0850b1b943768285117d14262a485668a0346748d5895889f707846f144f596be2d6c5a8941d16a5130e89082871119119e1c5834903de069c70e8154807300e4228c2f312d500e6228800109ea119c26184fb06b614042bc84bf007226f2280c2f7138513ee58d85791641130e27a8ba108cf114491484f5000210341ab84fb08ce11341ab80cb06b21c0c397887f0fde14043b0850906ae0d644d684c30a3a07840cb919a8a031c0c397887f0fde0d5c0658359089a1404284c579097e00e44d3450186ae2b3c2158067166513ee0008cdb09eb436422844dd8ec2429201cc11f1dba42cc01c806c89930f3c1de87ae89872b3c1b68b32896f2be42bb8b0688cf555423393d0895b199c37a90de88f7064cab2445f8eda1b3c2e581f10355114622f84511981117e228800115211176294830c88a310b40008cf6889316ac35e444786ae2cca221c357175510b61e585510bb510ae9cd8b78883f1c9c9068b2c882719ec53f40a1885207b41b380a108fa0112057c537015d104629d8a28881b48a4032440baa6619f2201cb090aee2bea1fcc70109590fae30a845e87bf1854209432f865e2c0a1ecc47d08f61d5a1d7c56924d50eae21180be854f109415343a98d421a7c05f436d86120db2121c5790aee2baa021c04304850e9e29e94bc874b1d84a7743818a76275a1b1c71b0b3e1d521a7c34f19850d7621490ef0ae21bac3a681ec869f14f429889d4869b0d345e1870b17b50d36386870f19150cee6408c56865f0cbc29e8531132d0cbe4cc853516010cae2d8806486532afc2bd8ca6864f2abc3ba8ab0862328f42bd8b0a861f203c21285730ada06d492b845a861b0f2c2ed4005848e092c00243038cb61954350914285b32b7412a42d58dce4272155c3cd222d0a9e1dc94fa851f173485f428b824a3ba2144c95b06e100f6407803c816b02e405a802a850b1c747b242738e021bfc644425d8b9a00b212dc8791dfe4b3a12cc5cf0c25094e46a862684632aac326422d8d7a122c54d422b9586115a112c9fb0a5a14dc5fe421b8a8218e20eec551117507562ca89a3088d06762bb8bfe8337300c2bb8bf8831315f45f94187933215ec4ba4181885253641db417f84d6065c153417d931615ec508417ba37a10a41b3417992de19ec3d341778b0619d443a417393d215f44fc416f8bba44b4748862682d3198c046842908b505965138a2b0cf228ba0b1d3012ad6027a0abc5dd0d16450c32d414982ee05e2098c1311c3504f60d184cb086215ca098c1631be104b66178ad70cfe2332088c0490aee1ef494c811114d5049e6398bed17f501260249297253504762f180b583ba0d3a059c6ad081d028605a80b70d5d00e601c8189037d012663c928d18e900f621883ae805b198c81f8c150ca9002e3178a2a800f15dc4be400180021d840b28001000e436400580770b320752005c001000e002c016822b0bd61b1c19580f701e63902005c001000e00a4013801d009204c4312832a800f00043b0800722aa001c000932b11961bc43b08ef7001600b411280a102da) (ReplayFast.packedGroup 6 0x6bc5c886190caf14a484d46198b36467443f861912e506be01c84290bd62e420bbc0010b3600e43b681af06ae05dc2b2865680c3467443f887d10ae235c03046578cb614a432686568cb7032c3a1919d10fe19443f78abd0f2105de00081af06ae00e421485eb05ca19441bb81770caf0fdc3434651948615fc59841af8002166c01c81af0ca2467443f888510fa1ddc74286390c322b8457188dd11b223f230cc857107a186459480cb11be2c6231cd19d10fe1bf441b879b289e18e41098b1c8ca314a4326909b0c8919362c892ba835f00e421485eb00720b940008645035e1e6a322c3f70a2906be000919d10fe1f1431c8b1d14b60d6c10982b7199a06bc8ba955a8c7320f42bf8a410c5724b426d82b68c4b49cc55b462392a6298a2ffc9c9019506ae3b581aa82ef3c040bb888e8bd7501412e852925c5178e84d85510491172e20585c58ed206aa252c76b0e8a12922cdd0f50071159625183c5215a1544878881b0b96159443784588a0f141c848439387262b3a29fca4304de28c2258c4bf222e04e472044438a6240ac5b642758ce23a6437190a2835719c42148ff50dbe07b434981ab093a283a12ec4bf085209d4a9e83b1004a09742f7442d8b362f82205c4290eb90dae179917e808b12a4334842d0d9e011421084b0849310a4331902b078a264444e406186d62ce201cc0010b8a0d5c52e80390c6a171420584430c6201941ab8249174d00e62f185c508160d5c5d5835700c2236c56c803910d62cfc2fe848b0a7e1b0a01cc2b700722cfa2f3d3cf1c75178e2e2840b237601822e2d35d08162c6c1ac90f9134d127e1248b250d52253a23dc1ef1406242c23d440b8b02102a209c1ef0aaa127a205c40b06ae0d6c4bc90f914b9102e520835912ee43e49ae43af848e3bba147c8e5051e46a2142c5dd113d036600090c080b7036400f805b26c5027e1ad89e080e30d5c4dd405b80e206342f1828500e2016c04f85310a6e102c29480d9075e15ec31c8a78875f1d84163816d1dee0bb4374871b017e0dc41d783570b4222745d7409f81b201c404f818d01b24dd406c84128a2315e40304395a7324f82030c35717b1016e02d942b00e1016e03887610002007c1ca8065018218d4030815b00b64ee424288c722fe30420adc63502b50e5603880d9072a178c53b85790af6188443f83570e5e2974380851114f10e5614280d90bc60e542cf8728872b178c06c840b072a30ac61392b510fe188453b43958816178c06c8c8d0ca216048d58a3910fe084c1ca44138b024c52205c52f050b178c06c82850bce16041ad8980850b15e42f54163935e14f45b7407181b2007c9b180710e5a058c06c9360834b1a0c5bc4163834a0bcc8bf816300e2102c298853d0bc60694179828506ae443c66e89c082c701c420586fd01b217fc0b1841288170694179917f0816178c06c81a505e6443c9cc440b8bc603640d282f30dfa17fc0388529050a102c03b825f04721ffc6158c270b9e19ec3098847107a21c41d889628a8b0bcc16e907488171ffc2f341a58bc617fc06c807106ae102c0b185450b8a06941278a5c8b8b1bf4209c6511d7215ec209454581b217aa205c5e30bfe01c4294828506ae03640b18c2b15da179c5d182130816307c2c5859f184d102e10390d10a8a053c2428ef1017d083e2ee940882c703643ff409f80024d72038c20f0c6218d4060806500e2027c22180650a5e197c3468cf4813f00045a58249168d01c610786310c6a03040328285003e17140b18357068a14bc0388a6515c6027c2ac8c8e868b03040328001029a0d14124c65f0d19058e03280c1050a000400f8163029a54640d282491229058e2e280010ed60bf432f868d0da60984134816315a239fc2048d72841f03649b085e3050a03648ce887f110a21f43f787771d0a17fc3ff86510c420a4c179820f0af6231446184bf11fa2a0490186650ffa102c157826b04f6427c0cb856f0ae60e2c06b8140841f0bcc14980d90ca2467443e8e85110a1ddc48f892111fa083c33285e7055e09fc48a4621907a18842bd86191469188641e8aed0c330adc537892c8bff178c06c87ff05fa03648bf85eb8bce15ec1ad897a8bcf0d6c4ef45e3800203649ae45c585e6199483a447b8a9a11ea2cfc24f034914be17e917e875b15e45a243458e4e0d5c1ad91ae850b29dc06cd0f901b1069603b826481b31db484a8345236e03620bac285017d036606c835b02ea26342c089e882eb03641ad801f1a3a03641ad859f02ea0d441a290490306084c0d2852f0e420eb20d2c1a50b0227742c589e4834b26242c5897e830725d42c0899281b30d1482480d9169e160452b40d9868a41242ba801f068a4124060817526b6167c37b876d01b212fc29a8551213a06943eb85c502c217740c1459f868a41242b0ca9106b612320bac01f068a41242cf8d15068a41242cf83510a8e2a440ba8a870eda1e9c2b0896f0bc3084c0184175a21e0fc4486817505da177424892b28bb71734486448d891a1e8a2e2d19d098221fc4b185cf107a42fa142c71d0b8a4724350824b050a22da2e2c24f0b77364ca4181548b3f1544472845321fe0eec09780f11161149617e910e89832d1c2c08a4e829b0534608447b80ee440423d9168868b1db4260852503de155403b8345244514fe16d955a8a4b))) (q (ReplayFast.packedGroup 6 0x11121cac0970cc60bcc937918f04f60a5c1e294fb076a109c4a64297812e198c93784432261006e01c801b16b20e5414b801b072a0bcc01c8097231e23b40ff8211044e50ac20f842b087e14a4252c0350e6510fe37e872f289e21fc2ff883d0bea0ec48cc442b872a00e400d942b083e1bf417988ed042210ac286944f088617fa1cac01b00720d3e0f0850c8037006c86c8038852f0d3c1ca401b852e0e5400d834f8a2215e44d3835916350cbe2be89a6852f00e486c803900360bdc00d807d04eb0d5c5d0401b8072006c9c190d904ea0a5c2f1801a852f09d414b841f1822006c01c8727089a17fc2e8822d0a5240ac052834f065e4f44082843e872f19e41cb429780364f7401c4275803600e43b08d91071a05b446386e7078a129205ac29709b9006e01c90d921ea00e405a81e103ca12a4287827501da006a232d19d110a1ddc425887f107a1bf42e790db1e064e8c957867b0c26184483b8f3f08c9143e33184b18ec212d40b644a9807202d40f08c11085617fc254841f045b4674551867910fe221439e8777045912a605a8761071a06e63ca88c70dce11ea05ad0c70962364425483b1016a107c608842b233a21fc41e85ef033f17340c8d19d110a1ddc0f686750ad502d601c84b11b220e0405a8191017203b20c8c19f021e06e205ac03909620e0403b8191021e02e405a80531d2207fc13244b19b2212a41d8838b09a61874258953b01960d5c66944578cc6108c23e8456872f0e5c8ce4191a2020642269d1bd118d12c65c5835712d912a601c82ff071e1cf41c582ed072505ee331817a894b0f642108459036e13a217fc07505fd115622a938888f71684a754297823e4d1c22a9116837719c43b0809703760a5c1c844738ec23b248ae89270ea501868c7806111d90a5e25a87550ea60b44279829688870794179918f04f602fc21184990025018e03187cc885b00dc955801288572efc1ab82c0874f19a43b58ec0872f21fc41e91a3076222143bb885726861af435f841709160b6c8088456872702fc30a93f28703046ca19436b8852198c04690a685ff023417d927e858328ec29d853d16a503b621481ed248e068c07642758dd6198c21490d521de06cca60919908b618b492b401b8cc610a40f68053005a2354459888100360d9c85d8571238e464a11ec663085207b446a836683ab0754089c59503d21db494983970225086e04b88a3119d03a6393863d01d1083e1d3838117e5056e1d490aa824719d407589f1041e27ca071d4c102a60c6c1b8406183fe0bfa01cc0010072018431a80e302b64cac608836b0ab21e1c10c80350245056e071803900c2019431a84a50eb23042071c15b06ae038c06f415b9722038e03086350bd2166c608847b02b502aea9191aa80c30004030803901560d5c071821b047a10b40b6423d883e43e413a421b843605b411e871b12d909d6221842a8437107c5af853707ee10aa071c0ab06ae018401c80e30952107c52b90f90af610aa071c0ab06ae1c0c01c80e30dee086c1df82750e5e21fc41e8857097e0974065953b0762445c9f68417212214fc2bd839284eb038c64880388437038c055835700c200e420f8a570af612c421541af8dee40c2071c0ab06ae037c0718039035e079e0f3816c835f038c0558357035e032c10d85d10e061cbca9d887f1296194442b859505820e5c2698acb04762d5a10dc0ab06ae00e4071827501bd06be055835701be038c0ea803881c702ac1ab8061177102ae0d7803904364e0c05582c702da364407186e906de11cc28744a9858e05b46c880e30dd21b741b7850f206211ce2d082a4885b14a49f241af843600e43ac81ae815702ac0308bd10af629a210dc0ab172106be055803914e2086c29e81af177d086e030841f015600e45c886f7077e00e45c88a7100c2107c3c58f5d0436513c2bd89730426290210dc21b085902ae030803901560fdc02e841e885b1c0458f835b138109d633484a908e64c3a11ec3f70a96107a055c061007208f421682750962107c45c8529015512c62aa85fd25aa5012055c061083e16548ae86fb015612c213ac275199a0d6c520857f163909d61fb8038847b00e40ea82e51406107a0d7c531205627020c2cb9106ae1972030c039030a195c0c2800100721d0c03085e3047a0d5c0659383097e04541b281af164e294a11ec03900c2061425f81150e86178c9c183650cae17a400086fd0c4608f4a2781af12ce557a08ac76d11f254dc08a41afa33a22143bb887f10ae1bf4a278679227223a411f4185800206bc13a8039265600043b6861906ae032c31c8645030a0e3c33c885703de4d0c47185148c8b0fdc60846399546252a30cc03904ea4cac00086190a5219343224619800200e431c88370ce2236c98b8c1084eb00e43a18061265600040bb81af8c322e420bbc6631d3209d447c86df014223540f640618b3600e40008177035e0d5c1ac865b00c200e40bb81af06ae0d6432d8743049200e40bb81af06ae0d6432d865d8002037a32dc0010eda236c24385eb935215fc4bb41af82ee166c01c8527035e2e4432b823d807219c48ce88850c4608f465f41af807205dc293874304922e420bbc0010b3600e40bb81af06ae17ac030c0cb0c3212fc05693ed082e195c03045eb807210a42f5861986ae037a0d7c0010072) (q (ReplayFast.packedGroup 6 0x1c841278252829f01dc253852914ee15ec2bf90f5188a3a0c2c58a8f2a9e0bb446383ef07bd0486090818d1355048629480ab829e24fa054c043006e02ac060919d10fe20f437e800901520b8c09d80df02ae084c0c781210afe2bca0c7c57705cd055e53b944f0be24e542e68429005902a6060800901524bcc9958a8f233a21fc41e90db0b9e1bf406f8a9302ae0c84109846510ee12ec57940a9a33a21fc3f787db0f8a20f406f8a7714da055c090857f15e6084c15b80a90be206b49ca85cd1192427a0abca77233a21f4742887f107a1bf42bb857b151228dc30d82130cea513c2f883b3272904d60f589388157010c01b818d0461010e0048037008617a42948135031a1d6448a805b03fe44842844043808600dc055875926b902ae00480c1233a21fc3a187ff0eb21882021c009006e17a409a818d008601ae5bc857b14ad010e0218a3f0af62c32021c4bf0182085c43f872f0e022a7c2bd8c86806f43640ab84f703c200240218529006e053c09d820709f6063c778806b021e0e2401540378a520784410896d00ee065408290c71d06084c2f382130a5203048f38225065a0fec3ef85cd0ba221040a6892d0762135c0558c550e42093caa78627006e1052055c6fd0af214c475c8773181d010e22081570182467443e86fd03c2431c27b800923ce010c04080ab159e2c245798b0115d20e5c25d84b7033e2112055c0c10102467443e8e850aee2bc457d861b072e507433a84b700062bda040c24317662bca021d1e702ae03048ce887f03c2431c90084f70012010c1c0808101562dd41cb80cb023a06443588b8d017102ae060919d10fa3a142bb84f516a22d6c5ab861b072e1c8433a816f0195010e03b80c100fa281c10982b70156041456b81bf0b3e010caa740818182467443f87c503c2084c15b8105037e0204151828b85b636ea0abc4f703c248040ab87151355055e00484f72402055413882130882055a138cb0d0aee2bfa0abd20123ce30bc0f090c701820bfc0ab8cad190e02ac3808ca3289e1c8453588d502dd055e060857718a231e415080ab18ea31bc331842902ae167a03ac45322c604bc012823700e9098639085dd087e00b210bc83d056e4dac49641b7a89e09bc10a839882e7053c39194e30a9a043c08d802b042e0fa42914155a87a2de209dc315075d04d68158edd05161c8c325805a81db198c214815681cb198c2148ebb09320d9c375925721a9031e41e8f031691026e076844e812b03042c2813b07f10246397887f107a54ec49680ca811f4a5406540098002149c00440898dee3a6203ad02b00b50026004831d123a1112004c2f300ea063404488ed063a4cac060826104d205cc16e82b50122112c00484e9036e0e2a044c2f300ea016c33882b5012a023c157831d04c209a40fc80070896349c21383c5081213a47ee80f323a60eac148407585e601d40d4831d26560a4c06087270bd250ac10c8227013610d404b80e5052e1a9c04490950e76259409a89710d1206f4063840905c21852063c4c704e20ee42b494fa811303ac2b18e571cf6361415f80c7011103961138219094a025c33880d7878a390c1f5840905c1026e03a80c128564cac18e8173044e086404d85410855026e060932b063a01d4a15817301ae089c10c844b0716009c0aa83490496026a06bc22704321a24399811706a5026e04d83bb09d1026e0f281b10b7d01d61798075063a001a03ac075063a0e2c3388cc71d5602fc04780e51a6d01d616e831d26560304a158173063a035c1c5822701361c8c37b8227043217a4158807506264dfca8981cd052a229c00b4075998e0a44391844b0dee15041388e9b09f201d420a94050616194c40940d7863a0e2c113850d0137035c04d450d8a260864a15932b0a1a0ac2289ceab198e50ac06091d3265202fc07282270432349c28980f306a714a41a98e8f0a01143666382911d56331c37b8211018202fc2e080750a2614a4280887f107a17c42fa85cd076224c41b3431d91b60bccaac831c88870c3c344431d85e601dc8bf82e10432245418e8723029e1534a7184411de22034286431d85e645fc10c8915042201dc2218dbb26562a4ca15823505e6099c11c80c1063a50ac4d590cb151d110e179917f043224546dd844284c3091c10c826085d31c84127890727161a242cf42e184960ba413341f9849607e2044c2e11e6602221a9c2110432089c1a985f48a2321ec1c6450d93fe02fa254c72f250e1c04a92449f861e00aa222c24f0e4216ea0b9c001088a140443f887d1d0a01f441e8172888b000407482c106b615e49f3444180ee153427d417386b605cc2e4835b15ae3c0c222940f0882277a003c0df06b62984003898087272d6c5ab846516bd0c76397887f107a19c45478f0321b60ec4108831d04be092c1c94445a83a1192221c52714ed10fe0128315048e52da215c95d1111109e77d878f014904f611b81ff20150236331845b0caa40fc04688b2823b04f408e441f8432089c4888688876b0d14076d0f30dd603b21aec6f70cc612fc42f8429259643bc86a81a1017207b43a78850868b198c1a28e9521e50d160d1835c8677000400d414d98960cea05dd47d017502be05793f6803700e42f4801b0c6201940a69407068a127a0a6c039003618d42f4814d21b213dc59b863506ae) (ReplayFast.packedGroup 6 0x43e405740e985fa000403b852f124a08da057c759015e13dc004936681cb17740ab40af8ab63b9a03ac5d1042612fc9f6866b082e0c1c13785f32511011686a81ed00a64bf44594043897e159a01bc1ed21aa1a4434992fd017d00b665785791885002600080450a52010c0168037015a1a1c1ad8043008a00dc016800900e902b686c876d0e46164470e84c50a4242a470b906d2072092c91d4075831a14a486c848d125602bc2f582130c9a12343938a730afe43d44f589f50b16111426f404580ea010c0168037001203048db8045098a02b41ad8115152102b6246892b015e17ac17280ac808b00b48db8075008600dc00480e506b62a44022932b02ee14e2022c0ed018246dc943887f10ae2a445dc865101d2011406540ed946215fc5654045952209bc46f9437129619d402240e9a36e102c331842904c20284a6986eb1d8643ba072d1b70182123449580af0bd602b4072840b02ed0396060919d10fe20f40568213056e10a413090db048102be4ba857f132902b68ce887f0dfa084c15b944f113101d686c802c808700dc0168009008643642f4876d0aca01d4294805b1a6608dc012843f025e0b52048d0d9097e0a7c3eb8190808700dc01686f7015e010c1ad876d001217a486c8075015a024412885e314f902b637b876d06263a642a4828905ba3fd412b805a812300dc01686f7015e0024021835b21b217a403a809101821bdc05785e900ea4a1c43f8857107a12fc056821126b208dc8b090db0a0a032c2f184c0815b1bdc05780c100b6178c06580ad09ce105c9399091268609bc59a86790a4a2ce2048c0c100860d6c943887f10ae00dc0048b6d0f3a295c3808581169e06dc2f18b3d019602442e8826f0762192488b841709cd010e01686f70eda00dc00480c10086467443f883d01ca0c4c74c91d30a920a3c86c8ec30cc603ec02d40e5808600dc01680090182467443f883d0eda039486c818304ba29f2072c0c121b2467443f8857107a12fc10b89a512ee16044d3825d01961744056826f277e139a021c037005a1bdc02180af8eda16648e4893d11f21f2c0ba4043805a00dc00480c10bd21e744dc90d900ea12a443f84bf042d00b6000818d008600dc0048727005a1cac16085f7015e0d6c0038213018203944f684d709b224b442187e1065a479c10740e58e4e15dc2d985a90af203a487a83ed1d7219e49d58122805b010c01b802d000d031e2ee890d04c100b68f3802d008600dc00480c102aa01f48ce887f107a03b406384ed09a6065407285db0be1065603e8b4908ca43d45ba40e58422443a063c6fd018217a40638721032a10fc1088dd724a2513c0cf40c7a33a21fc06383b121ea2dd4072822d01950656060852516ea08b4065842904c103b600480c1005a010c0aa86fd23ce00dc8ce887d1d0a01f42bb819509da134c0d6910f0422513c07680ca835b4cac1c9419fa332032a0cac577265613d42228b48805b010c01b91e706b60024016806b932a15dc4cc402d86b60304109802d13da284c8ce887f107a18aa016c009018215dc2bc89f913b61bf48ce944f10fe27cc41e84290be2436c2e689f1005a1c8412783150695010e0c684bf008614a43eb829f006e00242f4806b032311fc01282372136016a0c3c24f263501ae02180370012195c0ca91e7008614a414f810512c60ec401b80090182064403593d1035a11bc06581b12346431c41d8853012a14f459988df16e902564d68579134d01ae1ad8213125a210c3f0832d13ae15e44e84043806e00240608095033e06dc035919d10fe20f412e81df030e0d6c02141df8182467443f88570dfa12fc10b80cb015a513c9f68211082e189484893430a4a09bc33c8b3880d700240cf8037012a03043ce902b00d506de2f1854880d712a443f84bf042e01aa0cfc0952056025401b80090182067c8ce887d1d0a06dc0ef835b159a2b3c30d867526562b4ca0e822d15a2000c06541dfa33a21f47428999132e186c33a932b133e5074116899b000626720dbc0c1233a21fc42b86fd23ce10d425f84cf042e43d412480910196513c1168215167209bc1cc419fa3ce00dc00480c1095221fc3ce8857086a12fc26780c1042e2cf45b68701049202440db80ca812b00dc00480c10bd2025402d82110c964d6437d8237004a04bc34b9116812b03040c8919d10fa3a1443f88570dfa00248f384bf006e17a40ca8217012a077c391864b033e06b404880cb176e237c1379091087a2d1c2928b4a835b045c094872323ce12fc37b841d0da202e446384311f0e21440d89010833f17a4391864b018243fc056911701961074463838b03ca02fc203824b04bd06560ca835b159e15e45644195933215e44c94095818206448ce887f107a12fc00485e9042e0654108864b26b217c486d8721046e1b5c5b88b65048e02520cac0c1233a21fc25f8567006e3b0c10b81a1032a06c40cf81ac83bf2ccc2bc8b2e835b03048ce887d1d0a21fc42b80cb176e364c10481df1361067e09484bf0ace068405c8349048e10ac05d802b09c200f62d283e70079065614f9117079a0eec20387890055064601b812192920d6c509857913d100de00090f9006d02ae1fb8a868153200424d4043946215ec5674037806e002402180a90a5202ac090414f8b3a02fa090c121104225b4109814e82af))))) (q (q (q (ReplayFast.packedGroup 6 0x32143838cab16ee2c2c0028ca70a723014183812719424ac40d69412824f19e42e980e58476456c42c8855032e216c44b84b921c64a7a007d32b001d02ee2bc8c34801f063400791b5017600245c08a9517120e845cb894317261c14065867715aa23ec47f833101ca0d7ca518b3b0fca4f7c42a8857112e21ac9a291490b0e16241bc883905be04ea007c0bb236a003c54a818d0176250c8da80bb001e049c2bb955518ed049e1d080e50aee55546398bfb18f62bf40938c6c8277123c36041278ba61c1433d83070476456c42a8197112e532c3a3400f831a0024007813b02e6093205dc18d017504660bc839c817706548da80bb17262e5c5b581270232031ca9841278c36507433a93a91711046656a889310ae15e45a683c72a8216c42e685390196528c93140bb832a46d405d81190e42167c9c5824f120e2a2a08cc0c700ee045c09391211d7e046410e8264824f0fcc2bb813118ee2bf46278c6d17f631cc30d8f0d0475045e06385b1078e504a063c55913660c349c587bb0baa087425940bb817603ac2b180050a72031c1f986a70aee504c09392492986393a063c6f50e421eec9e085d5087e204a002c6f50b6248a42eb8661079e0ef410e81c709860014390824f0b1d0016002880f022e0d2205dc3cb0b6214e40d683f30af615e40c19117036e031c61180bb153906de0df80bb1571031e2bc81b70176031c5778bef0ba6010c183819722b506de2bd8ac50652139c2c2882a835b1c849e0824f0baa50ea0cad1b50012003c2bc8577186a1d64632400f801215ec2bc8ab3186a15dc0078c64832319fc065415f82be2e0a0c7c66d0bae028402291e70dce1bbc002834a83032d2c1ad89e482f719d40bbc1570221059e060919d226e059a0baca0b06b62dc20b3c0c10cf60a2c35f41618e021bfc63f4035806a1e34542931c813f027c61a415f94360d6c65b41578bae07b20a4c3fd0bae48a402284cd151505166398577194d04f632f86f7095e15447df904108bd048e0c78af30afe28e2076c6630301039698987230a71026e8c7809711da53ec0ff81bd044e2bd203ac12718f631dc11f8c72807b4bac89740178e42000421f83c50246349c0768016805b4e2c390843f049e0004091844b005608dc076826509ca101c274400fa056060c05d4009807a00b48da80090136003c03a80ad8a8e02b203ac09b0012003c86c81450eda17a403a876d212a23e400080e5017e231c1258467004a00649e240e58b26108482b400fa36a504c02691e7031a0394179918f11da3d9c10c8227101e42541a4800f0e76045c153873481cb01340c691e72826039439184c5237a134c48e818d26560e341c586a70e76079446881fd017d04c6657857718f5039602691e728260004222813121ea0392098c57716ee329c6028caf1616321418385b924ed045e7618566805b00f4016809b21b21db422e8a7d00eb425429c402d831a46d401e802d0136000400490f520560f140c190ed02ae0fcc05d936902c201d41798117224233fc13c8614822f19c419485d1097e19ac9f68307082e190c42c85f304220abc7b3834880eb0ca42a48075062102ee1e2902b0176045a016c6f7001200b49b384bf018e04a409884ed0a824ecca0a842b07620eec23781b10a0a1cd486381bf0f7e06b42c1862f019e243c1ba84390c1504c604d81572656002425f93670ace00b406381bf0cfe026c0c191e7035a1a9c31781912a5a04c414f81b1029104c631784bf0ace19fc6f8813102be059c14c905b080e335a063cca70af230fa01ec18d013600242f4803d018e46d43b681450cc605d421490f5094605dc75d905708b60f242c988c70a2200043d8813d04d105d6331876d119e3b0417688c70936108c0469292828b43643d240c7a36a0004a09804d23ce10a414b90f50126031c07886e7098a10fc40740f182f6065402240938792024c8cc403d807a026c86c876d000212fc0a28551213a11fc078931f086d00f6004809b236a00f40db86f70e4612f40ef854102e9077e18a82470406082c3b741bf994215e461d403d807a06de12493668177091c1a4403d825212fc2b381a1017206dc123802b01760eec01e41b783060d22094c129055506b665585791881067e0cf952b13ee4a2c3cf419f8cbe13fa0bdc17b032b43bc0d080b88323173c9168a751a11061e5168a25176e287a0c1cec30085045e88b84bf2596045c0158425061e22742b9845524ae11620bac7d7085505c601a873307a604a427541578dee4e2c390843f0246112c01586b1050a03b40c384e91d860f142374123849e1c8400c806f079a52dc13286ef26ad0456a988b7681db0c5c0788186813743e404d40af972618bc5c4409b815e46d404d92010012013204dd32b015e250c2f480b3236a0024000809b2826013409183171719026e00480e50012504c026857701362ddc6558b0b1942301407682130b9e18bc26d83fa81cb31ec6368c77189e2d7462d8afd0b9e18bca0e82131e9217c2059c07700021c84174954f0b3e045417e82fb05da231c07283ef28ce05c46eb80b2826b07841c041238ce20bcc02681e10702025c47681bf0432110a08ad1c9026a1a8a07dcf4910e103b6004804d0aee2ddc65085cf10e220ec74280ed190a12ec385884523ce3012076cca10576434c15e8cae815f) (ReplayFast.packedGroup 6 0x18fc25f80d3173e518413781970c8e105c2b940d3897e03040d1851f21e1010e2c185911f9a1d1a019c03310de43b2019d0ed0066137406081b12056010a019c0c10e7a19b401986630ce219a45eb8b9f17be2b945f1826f0ba2000459582130176031c0de810507f60cb435b8280818f084c18385d1032e12fca3085f30fe102ee25f80ba8183128c2a8833c81771bdc18386b91fea2f5c5ef82130ba238842f987c68167268413789d881430fc438f8340813f0bcc11488ec812354144d04073804a006411b400580020012016c3cb004305e42fd40099db60cb2002c02d000a0084004801784520122004c01712860084004872700e6027c004872700e6005c8158577016500860028017012219bc11487230742071c90981f9004102460048091236a026e05d8c988123001400b85d9001232648159454802f4cac00b4049a492007a00bc0050092005c03b82a88093005c00288db009200244a88017000a01dc17982690432089c5464049802e001446d8005002e024400b80090091024604b8671031a078409a926f223e0864087849e802f005c016c5270009005e0028017045219bc47981c724264e4c0fc86e500430ffc0e68290802f005c0028009236a0634048802100e61114004802d0af230c2039cb6f14120d6c64c402d817600b408b402185e606341ca918f11da07fc222838b0d4e07940398171004203ac0fb40918ff232d2010d18f093218542e382e106921014010809a80e7025c33880d70ac5005e002801700e608a42a2407380124d8a00bc0050012005c2368902802f0014338818d001211b48da83c502be005c6c0840101821fe44ab891b0a0221f4742824900e624246494073a83a048464a400f8aaa180c22583c309c5001600290f9000a4364039800f0ac20014039800f16ce00240488d14801f001486c80c70142001486c800f018f0024039893300e60014048c551012102ce49b8b54815b165c05f40a18a8e0542039c005015a00143b68073261a2d9c86b87a5001f4ac4007408f8cda175c0504073800a00248da807321b22aca039c57f0b0231946488c34801f128c238866d078e33aa003c66d0bae050c2148302800b4cac047807307421c8c0028b690dea003c06091b52626250c0c681752aaa1a9c08881a5000e13144688e5101660b042fb820f06b64eda059c6ff0e5e3a1c43f887d0b06215c742947d176e071c33688cc80e7003c002808f16d2058406091b50662063403980c701661a9c08880e10e5e26ac2958821029a034c435886d10d2215c4248e85173a1d1c0e98b7d07c24f7c09387b51e0d03860638b69031a02cc08886a702c2221443e877701a6320c64f8c5916ea329454984bb0ba61134422819a81a701dc0608d3d018e02cc0ae86bf0d7a0b6c069848b22fe099c7c5822f043a3afc3c08e510faa185c40785671afa471c1c540b38cc216c40e382f1078e052c0818a7680e706340b080c1034a05d441880b30a5203ac039830d079610fc1178888816719ec397888510fa1ddc742929f0d7e160c16d82dd038e51f491a80070796445a047c00f000a00245b7835b1412250c0078009000a2dbc1ad8a09192e063400480b31926326c024816709ee251a024c04926c5003e0c6800e80931d64481400fa656003c00280c101c21c8c5b483a112864c4caaa80490af615dc0aa835b01d1012637e8049011e0b043978e87110a1ddc2248c5c80931bf41ad857713a601244ca89f513e627c41378eb90f71038600780e1027615ec4a4815501ca046452b413b800a003c5b4823501c203041ad857b0aee03a40638c79292231bc0a4866d078e29ac4d581218e5e22143bb825a81d304844c68aa113f10386002800f16d20304070857b0aee15e407285b1011e4e7c5248b5115422d02072c3c7079601f2070c00506b6003c2bd85770af2038407280c718922a2462686fd018219ec75c816681cb27ac4ee8aa112fd03862bc8577000a1bf400780c10a6216143978e8710fe21f442b8e85105a038407280e9018e30640c7811081d306040a4818681cb14c406085851d0e19d42bc93cb0cf60394063817715ad039650e814913c5003e00791b5001243d407283ad128643d4004802c81cb002400790f505fa46d404f80e900ee14bc00e804b05de099c25086cd070a103a04fc02d0759003e00291b50012003c4a1815f123a0024060809f16fe058c5bd867b281e16ac743409f86b615dc4f7902b005b15e404f400f800a0304004800f016600b42bb80e518ce13dc2bd8ab481cb15ec07285310b0a3a1c02484f7064d045e5bf8b8316c6496c5bd402d801200b461b8759149500b600482730af615dc2bc80e5005a317c27b8aac81cb25a427b8c46805b030400485310b0a1cbc743887d0cf620b40708ab118c630cc27880f0801f001406091b50012057c4ab86fd0e5e21f4742800f16fe2d8ca0e85850c362dec2bc86750e424bcc5a2816f276a032a007c00906b6285c4fe941d0aee285401689ee800b063499591b5001e32bc5858b770012326465580050e462a541d08ca107ea329c0729313180903962e98705060e0392002c00f236a2c2c6558caf00123264198800502ba031c1b08c5b0fce1eac08b8ca70cf20134a09857f03c2479c958924901463014a6186a704de3802093c23b27be09b41bf4005995e)) (q (ReplayFast.packedGroup 6 0x21e058800517b60c24043809c818315fc55c40878fc21fd4192808724e902c60588c6d013a15fc2bb857d1572328410d8c3a814f029c05140b1813a32c405880c10ec2121c1b281dd037d030665c85d1000a2f6c1848cbd07e61c241bb874911261fbc42b8877268612e420b8573032e3d62058c6010139029e0028bdb06aa1aa4510409d813a2ae405380af8af63282053c0a7000a2f6c0008b8906aa0fdc51040a7813a0cfa008c2ed0022126c23a409da1b202740df40a380022e2204ecca10aee31b49c180a3013a04ac87640a3897e4b2c1ae80f0813b32842bb8c6d27062c4c0028bdb19721134604809d1962044c65e83f30e12030204ecb1304de2e2418284bf0ba24e142f987f110b2141c1b6408784d608441798ffa80ff15ec74c8ca080f715ec55c4079800a0d545dd406d8dba1d5202fc005218101565ba862f16dd013e0578b80805f48c42cc82d703e61c6c91881e503ea0ea445f401b92521eda008c01105da13ca008c13503c20bec17682fd0022006c002807700be33f467d8cf908c60e6c0178d031a021ad48938607266a204419d88330c7500be017920111aa1242017d2012235006e027800500ee01b400d807b0f563d0414684ed1f761eb403c80d108d60e6c02a805f00fe004401780870162070c04e8cee810f00143028f4100ee021c7c49127058a342a043c0050c0a34f43048e7f1a260b0c68f407b80f2034400d806d08d60e6c03b8005002207840ae81a91e16070c03d854d005e062c0e58cef036a332421d80871e8202768938cec810f208c07f849280f701dc09a81e105f60bb43b8922280f3006c036846b00aa017c00888c7091201e42a6934080f301dc002807f026a078417982ed005e062c6738d3503c205740d4838f1a361cf416580fd1e3a08340628d0f19960f8c0da8cf280db01dc02f80111a46034403b8005003600440ae81a9118e121403681d90146070c2da8ce31a4a142c017406d890a034403b800500da00bc285934080db1ea424284891a524b6467181c3211a0b2c68c401b802204d400d80771a42017e24288c68037017c008813502ba06a417d82ed05fa001403b854d14f6168c6958d2d223616d469880a300361eaa02fc00500ee00bc008813502ba06a400280771a56339406881c303b21eac00d804f1a61006e4278001003634ba008c1350022017c17d82ed000a1dc4017404f8912231a017d02300d9004602f813503c206a417982fb0316046c00880a70192030c06681271c1e35ac0da809d118e37dc21a84850912383470a839b005e202c3d088170332106c1b2863f0c8253246ff401b8c0e1ad431d801b0c6d00be8938e12802305747c5877f0f5a1dec3c287791012017c0f0818b026a06a417d82ed017e12142448011038206d4017860f038a35846e891331ba500be017804f039e36bc6d891331abd013e7028e030736449c704401185da0bec0f080bf09121214230815d1f161dfc3d6877b0f0a1de4401880900be062c02781350352076400881b5005e01e47028e031c0e359c846839b1f7610ec340841a805f38446b6802f010e385203cc04f059601e48468d68802305747c5877f0f5a06a40ec82ed05f607841c780bf0912121423087670e7a1e0c412877d00be062c08d810f009e04d417982fd059e027421a80ef002201ec6d884971b7103be7038e0b1c121ad424940119f161dfc3d681d90fd21de43c98809000200148328339038e00440778361022e37dc6fc8df50c66218a09ac481118d049e06480cd1b61045e5f1801b17a9044e37a87611ee503ee00685d5073a0bda074c5d104260c9496886db0fb10306033837724b902162ea8085003d02ee517837713b102a67798978811b001419d4051800a00e2021c44d298500ce1378e2121fa50da010c02117ce001c0198113179d00ce0108be700022cac003844f173e2b943b08577177600cc05d82db072100860218bbb00422f8c334876b1d2a15dc5e786a503d20a6a010c0070041010e003938317c60086572844f00422e7a003c00717c61dac3318043214a2eea021cd410852001c5f185af17b6198c17287690b8a17b42e58bc3069a439457283b10182010c5958bbb173e12ec1c38bd701c2173c422883a800f049c533800703aa1acc0938a67000e10a43318e9924fa1b7c2c980a90119001e0038bcf0aee0f145dd4007800e049c5338bd70852198ca7d8ae501d243ec1da8b9f00022cac18380510db20ae41ae8bdb069a2f0c5dd862f09763d1a028d0fb179e09240a140078852045c0288a67078e0d1421494fb000d01460d4805081a703ec94f40438cc610a487992470dc21bac2de808c80432f7c0108bad026a2f5c46f80e910b215e441f80d3179d00860218bcf0042050e2bb8bba8043010c5e78bdf004240ac5eb8bc311be3c344c1404380862eec060812714cd010e5ef8679052615f42bf8bad14ce0004595804324f904ee80e8301228504d62bc8bcf0afa2d9c5dd41278afe15ec5dd8c91179d045e1e385d707064ac4336836708ae4372010c3c70cda00845338b670af62f3a081c09707ca12fc1198221122d03a6109800116550386109903681a7486c89e8bbb076248da021c63f15ca16545f380431126215c3f780d3177615f45d680e9173e113c07040e990ae09bca1b80e197ae035e3b68ff081a7) (q (ReplayFast.packedGroup 6 0x2dc0008b8e8047000403e4007809a002414980230dea001c022876712be3dcc330844d015d01160048293009a504c05b80c8800f008c66c80450096504c0988d3900a60514066800680a7002413780450046012c098830700c200ca025c30719b21bd4004876712be3dcc3308a07185e2334137803306ee02c2022c02302263ad4a094023809a0024149802312a2515c05b80ef060e3ad402680090526254405b80ef053a00c413793551232292c0198377000a28ca019c67906d208143fa86d51136248a018cc950aee3182011c04d00120a4c011895f282602dc019804500961d84018874080970324004814504de04c4025885d0fea49d4029404b8262051406480090526237c05e807480630134011895f00120a4ca0980b7019201140a280330e7600dc018804b026201861bb8053800a350a025c6dd02d9011602680090526008c4af9413023a03041b58093017200ac0298283076e012c37086dd07ba0112025c04d12be504c0048293018202dc04980b903da19d406487410ec204c404e8007800a001a019c0230012084c0194037842642641004033809a257ca09876b1d2a12d41d3804b006600dc688849d01d900ce4af876b220601340048293282602dc06481450cea4264019404b8ed6145c2d687528047013439e873f0046012c8da806117420c140358a0712aa1834057807b06ee30bc2068ed080f723342e8800904de08148bb87130e2204b2035c62f00d501860048293009a02dc331866900fe0184334866316c201ea030cbcd0c5e018203fc19b0c5e46145fb8577180101ee0048213006619d476891770e260442025c73d0012084c0268293282602dc3318669019205145b08e210f8e1f0c3ee883f10a60cb489e84db05ba0e3c0dc80748063174413783070426406410287f10fe61f7441f87c9065a44f471084db0d6e31da011c00904260a4c0268023282602dc33180c900960512011c73d00460a7432f8031140d01ae8c28ad680630a740048213230a2b5c0188eb5185d008e0048213052601342268023119a012c0574023809a0024149844d0426008c00280610ba2458442187e100d601ec1aa9185176901ee39e918517ee27c410082db020101ae2bb9481064a136c08584d51e2646145058bc90a9e1c3c63f406180c215dca234061a30a31a2011c009042619a40268293089a1cf40118bcd00623ad453540238012084c011819b00972d841004023809a1cf4004821321b620f443588430fc220ec42985cf0cee08ec35f82db020200140098305219a0d5419284d513a5004e5cc857717350026002808100fe19c4026800908520ed400980230356018423e804b0e761b7c40088a0809710a400983b50046018423e809723320304035805304fe01ec02583b9018901ee33881ab29c208f2035c6ed0dca179432788a704c5018604b9199018210a433881ed0392196437586ed0dbe1b9413d807b114e0ab2011c1bb077e079436f83a903d90026040807f009a00241df87610dc21b8c36e847b08e621ec0304009809a020403f809f00d60024525833b0261002603f806b01a20cec6a18709028a174401180c906ee028400481971eb21fd444d8749124619d417c8d38817b15dc65540a180d6350c1bb83090e1202840cb8f590fe21fd442d889b09a23b7c2d48c5a814314a4026808100fe025c03588e1037a078407584c51f0e028420b93530029008e03f806b010201340d188e110ca00240f080eb237a21ec9a880be801301ac6a1804d010201fc04b88e110ca06f40f081051e36037c07880bd05d63f5c8c7827711da109413582790422008c0648115001249d2078c14109f2004a068c04d010201fc04f80d1146503be0ce8bf481bf01340f2808100fe19c4035856f0ae224bc37084210ac6410405f888705a6463a068c06b009a020403f809f28ae030e00082c880ff01ac040804d018602dc03f800515b60cec3818a0d02263364138840306ee033403284b7068e122c1ab83c104462ea2066c1570cea0272035c0cd00022ea43b3930d22322b6c1aa806a819b0ccc040c0810bb2504c0028ba10002336a064cbfb0aee3012062c80f292600aa061cafd0aee2c2a060c1a1099a43ba05bc3b5089902c60028ba0815f02bc0c48bea815f15dc54c40a7848a0b62043c08705a210b2043c8ed0a32463a03fcae70aee2ba2026ca77000a021c4818039009a01fc11883330246257c3348a930ece00048c280df0bc22a3a051c70906ee1fb204ec70906ee1d2444987ef24ea05fc7ac408794ee19b4043895f0099021e002818480ff29dc03f8113120501fe00280391d6a013203dc01309e615b200ac0a7002a2ae40578001171200145ed835521f2288200ac0151812027403d827905d60dcc03f81b32a8901fe04e807b05d60e2a03dd0d900f60054604809d0ec2228405b815b10ce22fa03dc01518120274a0f81a30dde21942b3814f219d005604e80150cde1bd403d807f157101ee03d8c6d013a005433786f51d32040c0df407b813a005433786f51d32177a00ac09d0162021c6368323194201ec04e808718da18040588665214a1d8425f8323037e10a400a80f0810f028c04e80b10cca021c2588cbc810f030418f80b1000a2f6c384837701861fd40438f59020a52840cb8f688187226c3a4874b0afa19d42c188751875) (ReplayFast.packedGroup 6 0x2e0406580051656006c5cb837705e61c245c98679250209ac8c7858d02a600ba042c08116ed012e13783090e1a174c33b823b26be081200dc01b05fa0b1a00dc15d0036011645e8014805f0004027835906aa006c00a802f117a2e5a017c001009e0d641aa8b81003600540378039000a1d0c384808516d600bc09f85330b0a2cec30f830906ee225406a87e3105e01141a185030af215ec11c83db0076012c2f18629019619d404380a30f2d00be1ac802f0e8615dc02284bf2869021601c804f06b2001400d801500060fc438f81e30a82376a03ec06f0002013c1ac8080806315e4037401b809e0d541ac80010c0a01a45cb876100fa00c484a801a810315e401d407f8af2000c243803a8037006c6c8402f86b20d549b4401b8c0a0004027835900fe00143cb835500de020400d802f16d6056409f8dcb0af2528c287803a805f1d84002871b005e1e5405380dd0ec5006e000804f000a006c0ac81530e36009400c87952789020603f804f000a39fc00d815902a648c40128c1480ff013c002816d0dd21c6c0ac836f1cfe006a03ec001009e0d541ac8069172e01bc0278359000215e4089803a80f71bd43b0844d0cc21d0203cc00508a101a6302804f06aa0d640008b930cf601a493d8895112e21243bb807d00f601e45c0407b8cf61c3471a825904220cd435f40798002013c1ac83551726225c3bb806f03ae00ec449885700720014aab846d00f217343cb80cb24c601eca51407d809e0d541ac80011726181433d806924f6224c42b8005006201e406593df04d60ffc3cb94a30002013c1ac860506aa00c45c9867b00d249ec449885700f2032c9ef826b07fe01bc01c807b889a15ec0254079809e0d5401c807581ca16c2034c743009e0d640008355000a0ce419b8377167601d4018807929820dcc1b886ed06360c649c981c700d24f0c16e4079809e0d6400080791b921a9c2eb92290b62555c10e84c9007616040254079800a39fc1b7831b0632071c12a82ed05b901d60278339000a038c4948df11cfe0b5c68b836e80df013c01c806f00c20d541ac800116ed01860028a11273200044d6404f80720014027802100c201bc5e74061800a0d6c030406f807201ae75280678aae000a030c0011641017e0008053800a0cec8604021809e00e42bc857b0006014c010857b0af2017c4488aa1082200ea02fc00514b2012c951839c804300e4001804f0af215ec02993b1000615ec2bc800500962eb45eb80210ce2025c835926f078a107a029c04f000a1c9c1ad804b06760364002889115422c6a027c005009e273419d89c50072270c01f83cb0af215ec4de811912f1013e01f8557000a3ad44e7803f009e270401c89c31d3a3b5439b89cb0dce271c271941d0762224c41e887108222712027c543092900fe00180398072003486c803f0eca262a01fc765001a00e42c089e7192200e4006803e8073000486c80050072003402f804f06ae014c02d89bd04524c048d88b6712f204cc08689be80a7001486c803901ae017a027d0d9000a00e402f86f5009e19b474c404f801a43642ba404d86aa2f5a022c07916b900ee00293791699003600688f90eda0e3417680ac801b0004022800d0eca0d5486c804b009e43640268551094600ec213404d8eca0034022835521b24dec0254045801a43643b2804b008a00142c08c9117590116002800d0eca4364030804a801b013486c87650096001401c835b06b2014c0008b2302660114006808525622b1c58d93011039014e000835906b64364002803916ce2c8a026d0d9000a0134000805300720d6c591806716ce2c72033d0d90eca15fc0254053809a43643b2804b000a014c030c57f1775014e86c876500960004002804d002a15445b3835114462f5c08b862f02d601bc2138581175901363b2835906aa43640258001009a013e2bf8b5c809b00041ac83550eca436402580050aa22d9c1a88a23006205ac037842726f5012e025835506b2000452a404b800a299c1ad80011481011608481071639010e37a8b148083010407981b5025d00a687a89b4803b00a400e823680635464027402380022d4c011800517620d5488c89ec8047316c0028bb106ae00045a9401384c623b433894fb1c86538416688a88017002ca848a18801718c40054009826604bc07b84e2800f10a43318377013a19d443a86590b0609ac76f8f6f24e9000e0028003000201f413a80068007001400492b1001200c40018675000e0cec00980228063001c19d80130062010c011ca330046292a021d2b1001100c600380430ed60cec00980092562292c48c86790061010e003833b002600247f88a331496008c33a8003006219e49838918802722f4004c04d00120a4c05b804519b2044c0098429018204ec1ea4013808a4924002804d00120a4c05b80450096004c669826f000e01940898cd90d4e05ec0218e508097001c000811319b20d5c0268009052602dc59b8155171e0ddc0668309019600ce1378032808b001c002833b018628ca011c04d00120a4c05b80ef06ee001c5ce809d112600c43f78066800f008c00380010229008e0038023236a01149aa829d000e00040658b372a3e0c240258045001209bc1b487f310aa001c9ef91851691012e3b38045000e0ddc1c7838d02aa1c443ca4045800e013400482930046)))) (q (q (ReplayFast.packedGroup 6 0x15e42be8a11011227da021c0051399010600980a480770004006c03b06aa0d6400680411d4a169c033404180760d541ac800d0eca008a01dc15d009d00c63b0851c804f009c86c8529006214d401d829f12c6426c1e5808d00824d6c0928d1c80830d5c00284788077009c00c803b01560dea01dc0310a6a009c028803b091a0014501403b8a5a00ec29a80270a52128c02082f513e24ac449a4041804e128c294867f0ba60fdc88289350b0611c420b934e8077009c2948a830d8a51ba018c529006200ec0288806807714a4018802700760104251866d2562015c11580430f6101060008a9106ae001465d403b804e14a401883c7077a00ec0208a8b00b501061e384cd0a3e03e48b980388077016c2fc803b01e603dc28f403b80b6439c90e403192c6426c1e5805111a5009e01385290006258c84d83cb011a4d8a013c0030a5200c414f8873023e009c01140318a5214f42bc8531213613dc4ee400b8016287c50a8635002900b60028bd6805700ac0168013000500ae752802a805b1d94015400987a244443c68047001100ae4ec8001005200140384009801213aa00fc78d003d009e0029398804b12ac0b44023804a2ddc011804116e90096010802311ea2dd2011c0050042008c5b78025002e2dda012c02100462dbc17983ff04523702011cb2106762ddc01180251d6a2de2012c767005a008414988eb11de1cc4013802516e1008e011802b168500b62f486b300aa46145b8402b86660082011c57d00450086010806b16ed0086010802b26ba02340898b6e804300ac5678005011a2c845b783590ec2044c03d89ad0a3a007c0108101007645141d488e6805700ac002808d16422dbc1ac80e5135a4ebc001402b811a2dbc020803126ba023c015802c80831dac046851b16dd00c6018800500822de40258b75159e2c8403a80cb00ba008441a806986ee00ca02ec0750056010602080598d321c648194041800a01040018c1326b90106567844d0081012e072936c8083008401dc33b16de2c8403280cb06b226b4a038b7500962dc407d8002805b00b4018c08d16dd00b60108acf000612fc9ae8b7900ca032c13780e522224c742738529082e467443f885721c24bdc5ba936d16e100ae00180cb01ca0cac5bc86fd089a4d743368963265614a45ba812118262dc2013c3b10aae258a010c0011666009c60291190041009e0028b9b0002111a012c871107a21ac41d8e850cf649ec067929f06fa1afa010c9d7000a0d545cd40198b2a1d7c02e8021005653b40f481f120ae02fc90f8757028e1a8416880010dce39040d380250032009c04c8433005a170c01883c700ad00c611b82dd0746097a016c02b0b2a53b40f4805d20ae1d7c3ab81f1017e1a8490f86e71c82069c01384a3086500ae3af802b07b25392015c1ef007100862ca805d0ebe11a40158021005a079c2b6803108ee10bc3ad94e5000207bc53e80530f4900c62ca875f0042079c018806d00b100862ca8021252500c62ca805d005600b42b68bbd086500b626681a6805716543af8e410ae2074437084cb1d1a120c02c843280431d7c46783d910f5004e2a885590aae00840be80130c0215640108557002600b450c80010aa21bdc0ed80db0062289a009c5510ab2155c0108a1100c200ec01085590aae0f1400981191431004e2ac85570a82154401d83c50002004c0108a0514221bdc0208a2700560efc22680318052276418385d1097e17a44d080b30122031c2f9857310b2512a015ca270ba228ac51781650e0e260c8cf8893082e215c8af94fb016608fa009c03b004215642ab8a2b0a8228142a88a110dee160c2c28a2f000212fc094923d242251f444e802913b2065c20b8069144e15e44f383c521da1094082802b0026464400a87192562082c2778a1904c6031c4d04013800200a44ec885910ba1f743fa8031213e084400980b280d312fc86a80618af2279a01dc0210ab2155c2a8817c80630c940028305139900be0008357005100b6333802c804315442ab855900c21564000802906ae0082014c03b005e26ba00dc031007626bc00d8028805f00c4089802e807700bc01d8eb5136d00c601c8094805f00bc03489b500f226dc01d89af003600c203cd3b1005f26a41978069136a10d403e89b7007600bc4d7406980d201e403ec765000501e603489b7007626bc037c4ad000501a64dc807900d226dc01d89af095a4e841e58ed927a216c44d8832b00dd01a6208855700d226ba03ccee5136e00ec4d780792aaa26a203ccee5136e00ec4d784ad2a4101be0c88e8680d300ec75289b68083466425f9117008243ba01dc5e900a500c65b38094805f269c00dc01b256226c437f802f0e5e22143bb83c70cda16c412d80ca805f00bc8158039058100be9e88b670d0d006e319863513624ac44d7400d82ba000400d8b97001a2e04037808102ba4ac487a8069002900360ae800d00020214000803b006200bc05b9368807705740064031800a006c03c800116762cac0188007172d00c6000803b02ba00c203cc00500022cac00d8b9716760ddc184802f02ba032ca5d85d1040a19d433c8b930ed60bf403786cb0cd20202017c15d001a00049b4800102ba01e403e8b3b00fe00bc00280e280ff00045bb876b00fd01f6043800102ba0e540ae807c810f4cac000815d00f2) (q (ReplayFast.packedGroup 5 0x2d6401c86732376002a01fc001170100260048740807b00247fa403980123a62005c053001500ce019909a806300c444640379d4a155c2ae80028013002439d838e8013002437b81ef0005002637c800d0dea1bcc029800880630a1c1b7402980760022013c00d015100760c981368027009c0098019005200f400e803f0752472419d9362803b009c01c8001002600a402d942b00e6069c00e8aa5006d00a601e80190eb2000a013c0270b42012a013c027005200c43b083a90ead00a63b087550ec24254013801300721b9c86a805b0ade000402240278072009c0b686e7008600643b080410ada000c014887b0e2e4932021c76100da0efa013c01300321d8402180270ce642940014027804e10340234043804e010c23d804b8ec2231c080803c808700640214027a3420cec0098019004e4d8a020c019008615ba013c03923420cec009806500321d84021856f032e15b420b80470cea01041d283631782009c397887f170e20541eb87ef10ae0db45878642808f1d843ab40418072415c2108041017d011603981a6808712fc0014041807a00fe3b08ef6807b004c02f403980724cac15240398b42231c16340378032000a009c0190026000a00fc00d0055004e00080370026007a01bc6f50ec200cc4b185f90e8100ce0008013801a004a017c4f7000500ae027802f001100a62d0951b0ead00961dd827c80170034004c0391422018401f9383004a289c0048a190ba228ac0058a2f007e00e45088001005240ac0098efb140a12e44c18005112a51144e64009804a002c5158039145e289c00080290012027c4d0844d00560c1c01980bb0085002601f800100260022005c113007a0004014803f0dee0efc4d08761007200945138a19008a10640158307006e002c1cf818d0082004c50289cd020a1c3c0744045807205f201ec1af007d009601e8a190cc2009402389e6804b00f450c80d7008a00940be4045807a044c50c403d808a262c073804b145e0acc00289cd002a067c2f4800100520c140228a2b00a2024401e81050d0a010407a4051809628bc33284dd010601160008029008a00ac183804b145e17a40cf8a2b00a2024428789e700aa005401e857d020a27dc009829e80ab012c02c8a2e80a3012c51787610cca42944fb80010afa0a5c4f340458002067c515804b145e17a40288091008a21b416388bd0a1e436416d800b13ce1d445084045907e44bc022405180c642ac04583a8809701444c5804b13ce1d0c2bf85e313ed014602589e70e8600962f18663033e000c3b68e951d8210a43528801004a02fa025c04b0b02262a025c0470e7a435c2bc8a10808f) (ReplayFast.packedGroup 4 0x2455f8581065230fc2aa8034801b00a4004c001001a003c1ab801b0012004c46d8022801300240d48011001e0d5c046935b001e0d5c00880090352016c006801b000a004c010855f03de01dc1178a032aaa0072009c57b001100460078357001a006c1fb8010801f00140078009035202345c38005011a003c02f800907ee16045d2400f8e4e007c03b8049045e087400481a9001d002600280090026009c0468a5f009208741178077001f005c0f7855f001e007200bca8d0005004e3938013003d0026004800d06ae006c009d0d9005d00260068357003602345268009148a2e54008c033000500261ab808d149a0124117821d001a006c008806500122a340468a4d009208bc006801b00ee005c52380130a5214dc00e81ef0041004e0468a4d000a005c0098a5700de2a9c55185790eda0082008c357011a293421a85531521002600080ca800f00fc003831f21f2002a003c4010002004404d8c990016001c65b80b528a9001e01680110072026c05b8c0717020c1c58880090ed632d40348007196500260088039013602dc6038b81060e2c44004803d0cd232cc0348cb480231db4020803d0021010686c809a807300e4020834f00150106153821e80732d6404d401180021db401c80410022556a020cb811432001402640398002))) (q (ReplayFast.packedGroup 3 0x154487887d707620eec2db8f0301a620ec2c18853113a105c8c88031001500760138019000e00a425f8013002a002484e90f10762034c2c181392421005e0048017005212fc2a890f10fae009200cc01d0b02007a00bc0290012009c2a8832303f5004e00480190026160400b40298052009e00683f70013000c0198026800f0024003401580120052014c0090f49009e004936680470024577402180122d3200fc009188100760048ac08037002451e40178012310a009c009158900460048a54801f0024533400b801e0004005801121f20024194400f801e004686c8009194e000c2bc8033187d003e00488f1001a) (q (ReplayFast.packedGroup 2 0xaa000c00109fa0022000c029097e002485b8019000e00240138029097e004c00b8015246e2aa484e83b10b06041400785810046000401080e110763a149a2813d0015003e0038017002a006c00780010021003e10980e110861f841928005060a003a00cc015000e009c00980290012006400e84bf0c5e) (ReplayFast.packedGroup 0 0xdc006800309ee0002001c00121b2000a000c00100520024002803b0826)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36031 : (runProg 6 (evenMask 217) (s36031,get4 s36031 0) p36031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h94 h95 h96 h100 h109 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36031 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z845 65),Z4872,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1853 100),Z5567,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2611,Z7433,Z2611,Z2611⟩⟩,⟨⟨Z247,Z3860,Z247,Z247⟩,⟨Z1058,Z5008,Z1058,Z1058⟩,⟨(R u71 Z2018 71),Z5798,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2838⟩,⟨⟨(R u65 Z431 65),Z4310,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1228 96),Z5278,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2213,(R Z6791 u116 116),Z2213,Z2213⟩,(R u57 Z3021 57)⟩,⟨⟨Z579,Z4744,Z579,Z579⟩,⟨(R Z1575 u32 32),Z5406,(R Z1575 u32 32),(R Z1575 u32 32)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7030,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z897,Z4896,Z897,Z897⟩,⟨(R u109 Z1899 109),Z5719,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2658,Z7518,Z2658,Z2658⟩⟩,⟨⟨(R Z298 u69 69),Z3982,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5036,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u100 Z2062 100),Z5845,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2866⟩,⟨⟨Z480,Z4527,Z480,Z480⟩,⟨(R u28 Z1290 28),Z5320,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2238,Z6863,Z2238,Z2238⟩,(R u121 Z3059 121)⟩,⟨⟨(R u109 Z632 109),Z4782,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1694 65),Z5454,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u109 Z2441 109),Z7173,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3780,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),Z4937,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u46 Z1935 46),Z5750,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2735,(R Z7630 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z334,Z4062,Z334,Z334⟩,⟨(R u7 Z1141 7),Z5054,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z5871,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z514,Z4618,Z514,Z514⟩,⟨Z1358,Z5364,Z1358,Z1358⟩,⟨(R u100 Z2270 100),Z6885,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u7 Z707 7),Z4804,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,Z5476,Z1744,Z1744⟩,⟨Z2500,Z7222,Z2500,Z2500⟩,Z3522⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3822,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z4961,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1977,Z5775,Z1977,Z1977⟩,⟨(R u126 Z2803 126),(R Z7815 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4246,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5218,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2177,Z6756,Z2177,Z2177⟩,(R u121 Z2952 121)⟩,⟨⟨Z551,Z4698,Z551,Z551⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z5383,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨(R u100 Z2288 100),(R Z6908 u95 95),(R u100 Z2288 100),(R u100 Z2288 100)⟩,(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨(R u96 Z796 96),Z4853,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R Z1789 u36 36),Z5505,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2548 121),Z7274,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),Z4883,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1862 100),Z5579,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2620,(R (R Z7459 u95 95) u116 116),Z2620,Z2620⟩⟩,⟨⟨Z271,Z3866,Z271,Z271⟩,⟨(R Z1070 u69 69),Z5012,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2023 71),Z5802,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2850⟩,⟨⟨Z453,Z4342,Z453,Z453⟩,⟨(R u57 Z1248 57),Z5295,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2221,Z6815,Z2221,Z2221⟩,(R u57 Z3031 57)⟩,⟨⟨Z590,Z4748,Z590,Z590⟩,⟨(R u96 Z1652 96),Z5410,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2411,Z7038,Z2411,Z2411⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),Z4900,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u109 Z1905 109),Z5734,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2662 u116 116),(R Z7598 u95 95),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4006,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1114,Z5040,Z1114,Z1114⟩,⟨Z2070,Z5849,Z2070,Z2070⟩,Z2873⟩,⟨⟨Z484,Z4554,Z484,Z484⟩,⟨(R (R Z1336 u92 92) u94 94),Z5324,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2242,Z6868,Z2242,Z2242⟩,(R u28 Z3080 28)⟩,⟨⟨Z652,Z4789,Z652,Z652⟩,⟨(R u65 Z1701 65),Z5460,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u46 Z2455 46),(R Z7193 u95 95),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z947 84),Z4943,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1954,Z5756,Z1954,Z1954⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7641 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4086,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5197,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2125 121),Z6714,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2925 u116 116)⟩,⟨⟨Z519,Z4655,Z519,Z519⟩,⟨(R (R Z1388 u92 92) u95 95),Z5369,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2275,Z6889,Z2275,Z2275⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z716 7),Z4809,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1751 100),Z5489,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2504 u110 110),Z7226,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3531⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3826,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z4965,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u7 Z1987 7),Z5779,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2812 126),Z7829,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z386,Z4278,Z386,Z386⟩,⟨(R u84 Z1209 84),Z5228,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2187 u110 110),Z6760,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u121 Z2957 121)⟩,⟨⟨Z555,Z4706,Z555,Z555⟩,⟨(R (R Z1469 u30 30) u61 61),Z5387,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u109 Z2336 109),Z6940,(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u96 Z800 96),Z4858,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1793 100),Z5532,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2560,Z7287,Z2560,Z2560⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z864,Z4887,Z864,Z864⟩,⟨(R (R u100 Z1868 100) u116 116),Z5710,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2634,Z7478,Z2634,Z2634⟩⟩,⟨⟨Z290,Z3881,Z290,Z290⟩,⟨(R Z1075 u69 69),Z5017,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z2052 u36 36),Z5815,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2854⟩,⟨⟨Z469,Z4354,Z469,Z469⟩,⟨(R u121 Z1271 121),Z5301,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2228,(R Z6827 u116 116),Z2228,Z2228⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z596 u92 92),Z4769,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u96 (R (R Z1656 u94 94) u95 95) 96),Z5414,(R u96 (R (R Z1656 u94 94) u95 95) 96),(R u96 (R (R Z1656 u94 94) u95 95) 96)⟩,⟨(R u109 Z2428 109),Z7049,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,Z4921,Z907,Z907⟩,⟨(R u109 Z1914 109),Z5738,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2668,Z7609,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z317 7),Z4026,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),Z5044,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2074 100),Z5855,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z2877⟩,⟨⟨Z488,Z4582,Z488,Z488⟩,⟨Z1341,Z5330,Z1341,Z1341⟩,⟨Z2248,Z6873,Z2248,Z2248⟩,(R Z3118 u116 116)⟩,⟨⟨Z679,Z4794,Z679,Z679⟩,⟨Z1712,Z5466,Z1712,Z1712⟩,⟨Z2463,Z7197,Z2463,Z2463⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3799,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z4948,Z958,Z958⟩,⟨Z1962,Z5760,Z1962,Z1962⟩,⟨Z2761,(R Z7687 u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),Z4102,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),Z5203,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2137 46),Z6733,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R Z2929 u116 116)⟩,⟨⟨Z535,Z4670,Z535,Z535⟩,⟨(R (R Z1392 u92 92) u95 95),Z5373,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u100 Z2279 100),Z6894,(R u100 Z2279 100),(R u100 Z2279 100)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z723 7),Z4815,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1755,Z5493,Z1755,Z1755⟩,⟨(R u57 Z2512 57),(R Z7259 u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3547⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3830,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1044,Z4973,Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z5783,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2818 126),Z7839,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4290,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1217 96),Z5268,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2196,Z6764,Z2196,Z2196⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u28 Z562 28),Z4726,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5398,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z6957 u116 116),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3319⟩,⟨⟨(R u96 Z804 96),Z4863,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1799 100),Z5542,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7292 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),Z4892,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1893 u45 45),Z5714,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2652,(R Z7484 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R Z294 u69 69),Z3885,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1082,Z5022,Z1082,Z1082⟩,⟨(R u100 Z2057 100),Z5841,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z2862⟩,⟨⟨Z476,Z4366,Z476,Z476⟩,⟨(R u121 Z1279 121),Z5313,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2234,(R Z6849 u95 95),Z2234,Z2234⟩,(R u121 Z3055 121)⟩,⟨⟨Z620,Z4777,Z620,Z620⟩,⟨(R u1 Z1666 1),Z5421,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2433,Z7158,Z2433,Z2433⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z917,Z4930,Z917,Z917⟩,⟨(R u46 Z1926 46),Z5744,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7624,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z328 71),Z4038,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z5049,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,Z2888⟩,⟨⟨Z492,Z4602,Z492,Z492⟩,⟨(R u28 Z1347 28),Z5337,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2255,(R Z6879 u116 116),Z2255,Z2255⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4798,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u100 Z1739 100),Z5470,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2485,Z7201,Z2485,Z2485⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),Z4955,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1972 u110 110),Z5771,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2769 u125 125),Z7729,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4193,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1177 u95 95),Z5211,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u46 Z2149 46),Z6748,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z544 u79 79),Z4686,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u28 Z1404 28),Z5378,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2283 100),Z6898,(R u100 Z2283 100),(R u100 Z2283 100)⟩,(R (R Z3263 u95 95) u125 125)⟩,⟨⟨(R Z779 u32 32),Z4824,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1763,Z5500,Z1763,Z1763⟩,⟨(R u121 Z2541 121),(R (R Z7263 u95 95) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1051,Z5003,Z1051,Z1051⟩,⟨(R u71 Z2010 71),Z5787,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2827,(R Z7848 u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z424 65),Z4302,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1223 96),Z5273,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2204,Z6786,Z2204,Z2204⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u28 Z566 28),Z4736,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1568,Z5402,Z1568,Z1568⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6988,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3351⟩,⟨⟨(R u1 Z817 1),Z4867,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1846 100),Z5548,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2605,(R Z7305 u116 116),Z2605,Z2605⟩,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),Z4873,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1855 100),Z5569,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2612 u116 116),(R Z7454 u95 95),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z264,Z3861,Z264,Z264⟩,⟨Z1062,Z5009,Z1062,Z1062⟩,⟨(R u71 Z2019 71),Z5799,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2839⟩,⟨⟨Z436,Z4326,Z436,Z436⟩,⟨Z1235,Z5283,Z1235,Z1235⟩,⟨Z2214,Z6792,Z2214,Z2214⟩,(R u57 Z3022 57)⟩,⟨⟨Z581,Z4745,Z581,Z581⟩,⟨(R Z1576 u32 32),Z5407,(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2401,Z7031,Z2401,Z2401⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z899,Z4897,Z899,Z899⟩,⟨Z1900,Z5723,Z1900,Z1900⟩,⟨Z2659,(R Z7520 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z304 7),Z3986,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5037,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u100 Z2067 100),Z5846,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2868⟩,⟨⟨Z481,Z4535,Z481,Z481⟩,⟨(R u28 Z1302 28),Z5321,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2239,Z6864,Z2239,Z2239⟩,(R u121 Z3060 121)⟩,⟨⟨(R u109 Z635 109),Z4783,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1695 65),Z5457,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2444,(R Z7179 u95 95),Z2444,Z2444⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3783,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,Z4938,Z943,Z943⟩,⟨Z1937,Z5752,Z1937,Z1937⟩,⟨(R (R Z2740 u54 54) u61 61),Z7631,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4077,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5055,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z5872,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z515,Z4619,Z515,Z515⟩,⟨Z1367,Z5366,Z1367,Z1367⟩,⟨Z2271,Z6886,Z2271,Z2271⟩,Z3211⟩,⟨⟨(R u7 Z710 7),Z4806,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,Z5479,Z1746,Z1746⟩,⟨(R Z2501 u110 110),Z7223,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3527⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3823,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4962,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),Z5776,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2806 126),Z7824,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4254,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5219,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R Z2183 u110 110),Z6757,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u28 Z552 28),Z4699,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),Z5384,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨Z2291,Z6913,Z2291,Z2291⟩,(R u126 Z3301 126)⟩,⟨⟨Z797,Z4854,Z797,Z797⟩,⟨(R Z1790 u36 36),Z5506,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2550 121),Z7275,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),Z4884,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5580,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2623,(R Z7460 u95 95),Z2623,Z2623⟩⟩,⟨⟨Z287,Z3868,Z287,Z287⟩,⟨(R Z1072 u69 69),Z5014,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z2030,Z5809,Z2030,Z2030⟩,Z2851⟩,⟨⟨Z456,Z4346,Z456,Z456⟩,⟨(R u121 Z1265 121),Z5296,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2222,(R Z6816 u116 116),Z2222,Z2222⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z593 u92 92),Z4749,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u96 (R (R (R Z1653 u92 92) u94 94) u95 95) 96),Z5411,(R u96 (R (R (R Z1653 u92 92) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u92 92) u94 94) u95 95) 96)⟩,⟨Z2418,Z7040,Z2418,Z2418⟩,Z3385⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3713,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z904 84),Z4901,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u109 Z1908 109),Z5735,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R Z2663 u116 116),(R Z7601 u95 95),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4010,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1118,Z5041,Z1118,Z1118⟩,⟨Z2071,Z5850,Z2071,Z2071⟩,Z2874⟩,⟨⟨Z485,Z4562,Z485,Z485⟩,⟨(R (R Z1337 u92 92) u94 94),Z5325,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2243,Z6869,Z2243,Z2243⟩,(R u28 Z3081 28)⟩,⟨⟨Z657,Z4790,Z657,Z657⟩,⟨(R u65 Z1703 65),Z5461,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u46 Z2456 46),Z7194,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),Z4945,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1956,Z5757,Z1956,Z1956⟩,⟨Z2748,(R Z7659 u95 95),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z340 7),Z4093,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z5198,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6726,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R Z2926 u116 116)⟩,⟨⟨Z522,Z4658,Z522,Z522⟩,⟨(R (R Z1389 u92 92) u95 95),Z5370,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u100 Z2276 100),Z6890,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z719 7),Z4810,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1752 100),Z5490,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2506 u110 110),(R Z7236 u116 116),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3534⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3827,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1023,Z4968,Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5780,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2813 126),(R Z7830 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z387,Z4285,Z387,Z387⟩,⟨(R u96 Z1210 96),Z5258,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2188 u110 110),Z6761,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u28 Z556 28),Z4707,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5388,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u109 Z2339 109),Z6941,(R u109 Z2339 109),(R u109 Z2339 109)⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨(R u96 Z801 96),Z4859,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1794 100),Z5535,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2570,(R Z7288 u116 116),Z2570,Z2570⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,Z4888,Z882,Z882⟩,⟨(R (R u100 Z1869 100) u116 116),Z5711,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2635,(R Z7481 u116 116),Z2635,Z2635⟩⟩,⟨⟨Z291,Z3882,Z291,Z291⟩,⟨Z1076,Z5018,Z1076,Z1076⟩,⟨(R Z2053 u36 36),Z5838,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2855⟩,⟨⟨Z470,Z4358,Z470,Z470⟩,⟨(R u121 Z1274 121),Z5305,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2230,Z6828,Z2230,Z2230⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z597 u92 92),Z4773,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5415,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u109 Z2429 109),Z7050,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z909,Z4922,Z909,Z909⟩,⟨(R Z1920 u69 69),Z5740,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2671,Z7614,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z319 71),Z4030,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),Z5045,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u100 Z2075 100),Z5858,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z2878⟩,⟨⟨Z489,Z4586,Z489,Z489⟩,⟨(R u28 Z1343 28),Z5333,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2249,(R Z6876 u116 116),Z2249,Z2249⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z680,Z4795,Z680,Z680⟩,⟨Z1729,Z5467,Z1729,Z1729⟩,⟨(R u46 Z2465 46),Z7198,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3800,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,Z4949,Z961,Z961⟩,⟨Z1963,Z5768,Z1963,Z1963⟩,⟨Z2764,(R Z7710 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),Z4103,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),Z5205,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2141 46),Z6743,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R Z2930 u116 116)⟩,⟨⟨(R Z540 u79 79),Z4674,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1393 u95 95),Z5375,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2280,Z6895,Z2280,Z2280⟩,(R (R Z3259 u95 95) u125 125)⟩,⟨⟨(R u7 Z725 7),Z4816,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1756,Z5494,Z1756,Z1756⟩,⟨(R u57 Z2518 57),(R Z7260 u95 95),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3548⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3832,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1046,Z4976,Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z5784,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2821,(R Z7844 u116 116),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z418 65),Z4294,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5270,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2198,Z6774,Z2198,Z2198⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u28 Z563 28),Z4730,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5399,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6978,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3322⟩,⟨⟨(R Z806 u79 79),Z4864,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1805,Z5544,Z1805,Z1805⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7298 u95 95),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),Z4893,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1894,Z5715,Z1894,Z1894⟩,⟨Z2655,(R Z7488 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R Z295 u69 69),Z3886,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1088,Z5023,Z1088,Z1088⟩,⟨Z2058,Z5842,Z2058,Z2058⟩,Z2863⟩,⟨⟨Z477,Z4403,Z477,Z477⟩,⟨(R u121 Z1280 121),Z5316,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R Z6851 u95 95),Z2235,Z2235⟩,(R u121 Z3056 121)⟩,⟨⟨(R Z621 u45 45),Z4779,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u1 Z1672 1),Z5424,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2435,Z7167,Z2435,Z2435⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),Z4934,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1928,Z5745,Z1928,Z1928⟩,⟨(R (R Z2691 u20 20) u36 36),Z7627,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z329 71),Z4042,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z5050,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2086 57),Z5866,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2897⟩,⟨⟨Z493,Z4603,Z493,Z493⟩,⟨(R u28 Z1349 28),Z5338,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2258,(R Z6881 u116 116),Z2258,Z2258⟩,(R u126 Z3200 126)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4799,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u100 Z1740 100),Z5471,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2487,(R Z7218 u95 95),Z2487,Z2487⟩,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),Z4956,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1974 u110 110),Z5772,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2770 u125 125),(R Z7732 u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4194,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,Z5212,Z1182,Z1182⟩,⟨(R u46 Z2154 46),Z6749,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R Z545 u79 79),Z4690,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u28 Z1410 28),Z5379,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2284,(R Z6899 u116 116),Z2284,Z2284⟩,(R u126 Z3291 126)⟩,⟨⟨(R Z781 u32 32),Z4849,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1765,Z5501,Z1765,Z1765⟩,⟨(R u121 Z2542 121),(R Z7264 u95 95),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1053,Z5005,Z1053,Z1053⟩,⟨(R u71 Z2012 71),Z5788,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2830,(R Z7851 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z427 65),Z4305,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z5274,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2207,Z6787,Z2207,Z2207⟩,Z3018⟩,⟨⟨Z573,Z4740,Z573,Z573⟩,⟨Z1569,Z5403,Z1569,Z1569⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6990 u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3352⟩,⟨⟨(R u1 Z823 1),Z4869,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1848 100),Z5549,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2607 u116 116),(R Z7393 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),Z4874,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1857 100),Z5570,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2613,(R Z7455 u95 95),Z2613,Z2613⟩⟩,⟨⟨Z267,Z3862,Z267,Z267⟩,⟨Z1064,Z5010,Z1064,Z1064⟩,⟨(R u71 Z2021 71),Z5800,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2848⟩,⟨⟨Z440,Z4330,Z440,Z440⟩,⟨(R u57 Z1239 57),Z5292,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2219,(R Z6809 u95 95),Z2219,Z2219⟩,(R u57 Z3029 57)⟩,⟨⟨Z583,Z4746,Z583,Z583⟩,⟨(R Z1578 u32 32),Z5408,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2407,(R Z7032 u116 116),Z2407,Z2407⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),Z4898,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u109 Z1902 109),Z5732,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2660 u116 116),(R Z7562 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z3990,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,Z5038,Z1103,Z1103⟩,⟨(R u100 Z2068 100),Z5847,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z2869⟩,⟨⟨Z482,Z4541,Z482,Z482⟩,⟨(R (R Z1313 u30 30) u58 58),Z5322,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2240,Z6865,Z2240,Z2240⟩,Z3069⟩,⟨⟨(R u109 Z644 109),Z4785,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1698 65),Z5458,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2452 u79 79),Z7182,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z944 84),Z4941,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1951,Z5754,Z1951,Z1951⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7632 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4079,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z5056,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6030,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,Z2907⟩,⟨⟨Z517,Z4650,Z517,Z517⟩,⟨Z1381,Z5367,Z1381,Z1381⟩,⟨Z2272,Z6887,Z2272,Z2272⟩,Z3231⟩,⟨⟨(R u7 Z713 7),Z4807,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1749 100),Z5480,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2502 u110 110),Z7224,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3528⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3824,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4963,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u7 Z1984 7),Z5777,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2807 126),Z7827,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4270,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1205 u20 20),Z5220,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2185 u110 110),Z6758,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u121 Z2955 121)⟩,⟨⟨Z553,Z4702,Z553,Z553⟩,⟨Z1447,Z5385,Z1447,Z1447⟩,⟨(R u109 Z2332 109),(R Z6915 u116 116),(R u109 Z2332 109),(R u109 Z2332 109)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u96 Z798 96),Z4856,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1791,Z5507,Z1791,Z1791⟩,⟨(R u121 Z2551 121),(R Z7276 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),Z4885,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1866 100),Z5586,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2629,Z7469,Z2629,Z2629⟩⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,⟨(R Z1073 u69 69),Z5015,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2044,Z5810,Z2044,Z2044⟩,Z2852⟩,⟨⟨Z459,Z4350,Z459,Z459⟩,⟨(R u121 Z1268 121),Z5297,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2224,Z6817,Z2224,Z2224⟩,(R u57 Z3033 57)⟩,⟨⟨Z594,Z4750,Z594,Z594⟩,⟨(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96),Z5412,(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96)⟩,⟨(R Z2425 u45 45),(R Z7044 u95 95),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3386⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨(R u84 Z905 84),Z4902,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1909,Z5736,Z1909,Z1909⟩,⟨(R Z2664 u116 116),(R Z7602 u95 95),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4014,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1123 u94 94),Z5042,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2072,Z5851,Z2072,Z2072⟩,Z2875⟩,⟨⟨Z486,Z4570,Z486,Z486⟩,⟨(R Z1339 u94 94),Z5326,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2245,Z6870,Z2245,Z2245⟩,(R u28 Z3091 28)⟩,⟨⟨(R u46 Z659 46),Z4792,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u65 Z1704 65),Z5462,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2459,Z7195,Z2459,Z2459⟩,Z3472⟩⟩,⟨⟨⟨Z87,Z3793,Z87,Z87⟩,⟨(R u84 Z950 84),Z4946,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1957,Z5758,Z1957,Z1957⟩,⟨Z2757,(R Z7683 u116 116),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z341 7),Z4094,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5199,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6727,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R Z2927 u116 116)⟩,⟨⟨Z523,Z4662,Z523,Z523⟩,⟨(R (R Z1390 u92 92) u95 95),Z5371,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u100 Z2277 100),(R Z6892 u95 95),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3245⟩,⟨⟨(R u7 Z720 7),Z4811,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1753 100),Z5491,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2507,(R Z7257 u95 95),Z2507,Z2507⟩,Z3545⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3828,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1027,Z4969,Z1027,Z1027⟩,⟨(R u7 Z1992 7),Z5781,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2815 126),Z7831,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4286,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z5261,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2189,(R Z6762 u116 116),Z2189,Z2189⟩,(R u121 Z2962 121)⟩,⟨⟨(R u28 Z558 28),Z4714,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5389,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6945,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z802,Z4861,Z802,Z802⟩,⟨(R u100 Z1796 100),Z5539,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2576,Z7289,Z2576,Z2576⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z4889,Z883,Z883⟩,⟨(R (R u100 Z1870 100) u116 116),Z5712,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2637,Z7482,Z2637,Z2637⟩⟩,⟨⟨Z292,Z3883,Z292,Z292⟩,⟨Z1077,Z5019,Z1077,Z1077⟩,⟨(R Z2055 u36 36),Z5839,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z2859⟩,⟨⟨Z472,Z4359,Z472,Z472⟩,⟨(R u121 Z1276 121),Z5310,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2232,Z6834,Z2232,Z2232⟩,(R u121 Z3047 121)⟩,⟨⟨(R Z598 u92 92),Z4774,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1659,Z5416,Z1659,Z1659⟩,⟨(R u109 Z2430 109),(R (R Z7143 u95 95) u116 116),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z910,Z4926,Z910,Z910⟩,⟨Z1924,Z5741,Z1924,Z1924⟩,⟨Z2677,Z7615,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z321 71),Z4031,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),Z5046,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2076,Z5860,Z2076,Z2076⟩,Z2884⟩,⟨⟨Z490,Z4594,Z490,Z490⟩,⟨(R u28 Z1344 28),Z5335,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2252,Z6877,Z2252,Z2252⟩,(R Z3120 u92 92)⟩,⟨⟨Z683,Z4796,Z683,Z683⟩,⟨(R Z1734 u36 36),Z5468,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2472,Z7199,Z2472,Z2472⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z4950,Z969,Z969⟩,⟨Z1969,Z5769,Z1969,Z1969⟩,⟨(R Z2766 u125 125),Z7723,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4114,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5206,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u46 Z2143 46),Z6744,(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z541 u79 79),Z4675,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u28 Z1397 28),Z5376,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2281,Z6896,Z2281,Z2281⟩,(R (R Z3260 u95 95) u125 125)⟩,⟨⟨Z758,Z4817,Z758,Z758⟩,⟨Z1757,Z5496,Z1757,Z1757⟩,⟨(R u121 Z2535 121),(R Z7261 u95 95),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3833,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1049,Z4977,Z1049,Z1049⟩,⟨(R u7 Z1997 7),Z5785,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2825,Z7845,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),Z4295,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1221 84),Z5271,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2200,Z6780,Z2200,Z2200⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z564,Z4734,Z564,Z564⟩,⟨(R (R Z1499 u95 95) u125 125),Z5400,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6980 u116 116),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3326⟩,⟨⟨Z811,Z4865,Z811,Z811⟩,⟨Z1817,Z5545,Z1817,Z1817⟩,⟨(R (R Z2586 u54 54) u58 58),Z7300,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),Z4894,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1897 u45 45),Z5716,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2656,Z7508,Z2656,Z2656⟩⟩,⟨⟨(R Z296 u69 69),Z3955,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5027,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2059,Z5843,Z2059,Z2059⟩,Z2864⟩,⟨⟨Z478,Z4414,Z478,Z478⟩,⟨Z1282,Z5317,Z1282,Z1282⟩,⟨Z2236,(R (R Z6854 u95 95) u116 116),Z2236,Z2236⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z625 u45 45),Z4780,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u65 Z1689 65),Z5427,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u109 Z2438 109),(R Z7168 u116 116),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),Z4935,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u46 Z1929 46),Z5747,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7628 u116 116),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z332 71),Z4046,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z5051,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2112 121),Z5868,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨Z500,Z4610,Z500,Z500⟩,⟨Z1352,Z5339,Z1352,Z1352⟩,⟨Z2261,(R Z6883 u116 116),Z2261,Z2261⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4802,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u100 Z1741 100),Z5472,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2488,Z7219,Z2488,Z2488⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3809,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),Z4959,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1975 u110 110),Z5773,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2771 u125 125),(R (R Z7792 u95 95) u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4195,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1186,Z5215,Z1186,Z1186⟩,⟨(R Z2160 u58 58),Z6751,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R u121 Z2949 121)⟩,⟨⟨Z546,Z4694,Z546,Z546⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z5380,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u100 Z2285 100),Z6900,(R u100 Z2285 100),(R u100 Z2285 100)⟩,(R u126 Z3292 126)⟩,⟨⟨(R Z783 u32 32),Z4850,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1787 u36 36),Z5502,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2544 121),Z7268,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1054,Z5006,Z1054,Z1054⟩,⟨(R u71 Z2013 71),Z5796,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2833,(R Z7852 u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z428 65),Z4306,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5275,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2210,Z6788,Z2210,Z2210⟩,(R u57 Z3019 57)⟩,⟨⟨Z576,Z4741,Z576,Z576⟩,⟨Z1571,Z5404,Z1571,Z1571⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6991,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3353⟩,⟨⟨(R u65 Z840 65),Z4870,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1849 100),Z5552,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2608 u116 116),Z7394,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),Z4875,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1859 100),Z5575,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2619,(R Z7456 u95 95),Z2619,Z2619⟩⟩,⟨⟨Z269,Z3863,Z269,Z269⟩,⟨Z1067,Z5011,Z1067,Z1067⟩,⟨(R u71 Z2022 71),Z5801,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2849⟩,⟨⟨Z452,Z4334,Z452,Z452⟩,⟨(R u57 Z1242 57),Z5294,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2220,Z6811,Z2220,Z2220⟩,(R u57 Z3030 57)⟩,⟨⟨Z585,Z4747,Z585,Z585⟩,⟨Z1579,Z5409,Z1579,Z1579⟩,⟨Z2409,(R Z7036 u116 116),Z2409,Z2409⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z4899,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1903,Z5733,Z1903,Z1903⟩,⟨(R Z2661 u116 116),(R Z7566 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z3994,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,Z5039,Z1108,Z1108⟩,⟨(R u100 Z2069 100),Z5848,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2872⟩,⟨⟨Z483,Z4546,Z483,Z483⟩,⟨Z1322,Z5323,Z1322,Z1322⟩,⟨Z2241,Z6866,Z2241,Z2241⟩,Z3071⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4788,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u65 Z1700 65),Z5459,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2454,Z7189,Z2454,Z2454⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z945 84),Z4942,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1953,Z5755,Z1953,Z1953⟩,⟨(R (R Z2743 u54 54) u61 61),Z7639,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4082,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z5193,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2123 121),Z6713,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2914⟩,⟨⟨Z518,Z4654,Z518,Z518⟩,⟨Z1387,Z5368,Z1387,Z1387⟩,⟨(R u100 Z2273 100),Z6888,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z714 7),Z4808,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1750 100),Z5488,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2503 u110 110),(R Z7225 u116 116),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3530⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3825,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z4964,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u7 Z1986 7),Z5778,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2809 126),(R Z7828 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4274,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5225,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2186,Z6759,Z2186,Z2186⟩,(R u121 Z2956 121)⟩,⟨⟨(R u28 Z554 28),Z4703,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1461,Z5386,Z1461,Z1461⟩,⟨(R u109 Z2334 109),(R Z6937 u95 95),(R u109 Z2334 109),(R u109 Z2334 109)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z799,Z4857,Z799,Z799⟩,⟨(R u100 Z1792 100),Z5508,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2556,Z7277,Z2556,Z2556⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,Z4886,Z859,Z859⟩,⟨(R (R u100 Z1867 100) u116 116),Z5708,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2632,Z7474,Z2632,Z2632⟩⟩,⟨⟨Z289,Z3880,Z289,Z289⟩,⟨(R Z1074 u69 69),Z5016,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2050,Z5814,Z2050,Z2050⟩,Z2853⟩,⟨⟨Z467,Z4351,Z467,Z467⟩,⟨(R u121 Z1270 121),Z5298,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2226,Z6824,Z2226,Z2226⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z595 u92 92),Z4768,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96),Z5413,(R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96),(R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96)⟩,⟨(R Z2427 u45 45),Z7048,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z4903,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u109 Z1911 109),Z5737,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2667,(R (R Z7603 u95 95) u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z316 7),Z4022,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1124 u94 94),Z5043,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2073 100),Z5852,(R u100 Z2073 100),(R u100 Z2073 100)⟩,Z2876⟩,⟨⟨Z487,Z4571,Z487,Z487⟩,⟨(R (R Z1340 u92 92) u94 94),Z5329,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2246,(R Z6872 u116 116),Z2246,Z2246⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u46 Z670 46),Z4793,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1706,Z5464,Z1706,Z1706⟩,⟨Z2461,Z7196,Z2461,Z2461⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3795,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),Z4947,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1960,Z5759,Z1960,Z1960⟩,⟨Z2758,Z7684,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),Z4095,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),Z5201,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,Z6731,Z2136,Z2136⟩,Z2928⟩,⟨⟨Z529,Z4666,Z529,Z529⟩,⟨(R Z1391 u92 92),Z5372,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2278,Z6893,Z2278,Z2278⟩,Z3254⟩,⟨⟨(R u7 Z722 7),Z4812,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1754 100),Z5492,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2509 57),(R Z7258 u95 95),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3546⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3829,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1032,Z4972,Z1032,Z1032⟩,⟨(R u7 Z1993 7),Z5782,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2816 126),(R Z7832 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4287,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1215 84),Z5266,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2194,Z6763,Z2194,Z2194⟩,(R u121 Z2963 121)⟩,⟨⟨(R u28 Z560 28),Z4722,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5397,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6955,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3318⟩,⟨⟨(R u96 Z803 96),Z4862,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1797 100),Z5540,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7290 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z888 u20 20),Z4891,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1871,Z5713,Z1871,Z1871⟩,⟨Z2651,Z7483,Z2651,Z2651⟩⟩,⟨⟨Z293,Z3884,Z293,Z293⟩,⟨Z1079,Z5020,Z1079,Z1079⟩,⟨(R Z2056 u36 36),Z5840,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2860⟩,⟨⟨Z473,Z4362,Z473,Z473⟩,⟨(R u121 Z1277 121),Z5312,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,(R Z6837 u116 116),Z2233,Z2233⟩,(R u121 Z3048 121)⟩,⟨⟨Z599,Z4775,Z599,Z599⟩,⟨(R u1 Z1663 1),Z5417,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2432,Z7155,Z2432,Z2432⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z915,Z4927,Z915,Z915⟩,⟨Z1925,Z5742,Z1925,Z1925⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7616 u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z322 71),Z4034,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5048,Z1129,Z1129⟩,⟨Z2080,Z5862,Z2080,Z2080⟩,Z2885⟩,⟨⟨Z491,Z4598,Z491,Z491⟩,⟨(R u28 Z1346 28),Z5336,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2254,Z6878,Z2254,Z2254⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z689,Z4797,Z689,Z689⟩,⟨(R Z1735 u36 36),Z5469,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2479 u64 64),(R Z7200 u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),Z4951,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1971 u110 110),Z5770,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2767 u125 125),(R Z7728 u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4190,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z5207,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u46 Z2147 46),Z6747,(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z2945 57)⟩,⟨⟨Z543,Z4682,Z543,Z543⟩,⟨(R u28 Z1398 28),Z5377,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2282 100),Z6897,(R u100 Z2282 100),(R u100 Z2282 100)⟩,(R (R Z3261 u95 95) u125 125)⟩,⟨⟨Z773,Z4819,Z773,Z773⟩,⟨Z1758,Z5497,Z1758,Z1758⟩,⟨(R u121 Z2538 121),(R Z7262 u95 95),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3551⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3835,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1050,Z5002,Z1050,Z1050⟩,⟨(R u71 Z2007 71),Z5786,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2826,(R Z7846 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z422 65),Z4298,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1222 96),Z5272,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2202,Z6785,Z2202,Z2202⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u28 Z565 28),Z4735,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1566,Z5401,Z1566,Z1566⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6987,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3335⟩,⟨⟨(R u1 Z814 1),Z4866,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1845 100),Z5546,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2593,Z7302,Z2593,Z2593⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z4895,Z895,Z895⟩,⟨Z1898,Z5718,Z1898,Z1898⟩,⟨Z2657,(R Z7510 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R Z297 u69 69),Z3974,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5028,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u100 Z2061 100),Z5844,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z2865⟩,⟨⟨Z479,Z4525,Z479,Z479⟩,⟨Z1288,Z5318,Z1288,Z1288⟩,⟨Z2237,(R Z6855 u95 95),Z2237,Z2237⟩,(R u121 Z3058 121)⟩,⟨⟨Z631,Z4781,Z631,Z631⟩,⟨(R u65 Z1692 65),Z5429,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u109 Z2439 109),(R Z7172 u116 116),(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),Z4936,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1931,Z5748,Z1931,Z1931⟩,⟨Z2719,Z7629,Z2719,Z2719⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4058,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u7 Z1139 7),Z5052,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5869,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨Z503,Z4614,Z503,Z503⟩,⟨Z1355,Z5363,Z1355,Z1355⟩,⟨Z2269,Z6884,Z2269,Z2269⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4803,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1743,Z5474,Z1743,Z1743⟩,⟨Z2489,Z7220,Z2489,Z2489⟩,Z3519⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨(R (R u84 Z1017 84) u92 92),Z4960,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1976 u110 110),Z5774,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z2800 126),(R Z7793 u95 95),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4235,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1198,Z5216,Z1198,Z1198⟩,⟨Z2166,(R Z6755 u95 95),Z2166,Z2166⟩,(R u121 Z2951 121)⟩,⟨⟨(R u28 Z549 28),Z4695,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),Z5381,(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨(R u100 Z2286 100),Z6902,(R u100 Z2286 100),(R u100 Z2286 100)⟩,(R u126 Z3293 126)⟩,⟨⟨(R Z784 u32 32),Z4852,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1788 u36 36),Z5504,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2547 121),Z7273,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,Z5007,Z1056,Z1056⟩,⟨(R u71 Z2016 71),Z5797,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2836⟩,⟨⟨(R u65 Z430 65),Z4307,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1227 84),Z5276,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2212,Z6789,Z2212,Z2212⟩,(R u57 Z3020 57)⟩,⟨⟨Z577,Z4742,Z577,Z577⟩,⟨(R Z1574 u32 32),Z5405,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z7027,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3355⟩,⟨⟨(R u65 Z843 65),Z4871,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1851 100),Z5566,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2610 u116 116),Z7429,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3611⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36031 ok36031)
