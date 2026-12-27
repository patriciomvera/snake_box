import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s40067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 7010555464011580047382) (lf 57349)) (node (lf 2885984291) (lf 5637570584) (lf 2885984291) (lf 2885984291)) (node (lf 9445602263833815416992) (lf 837769590141796404) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345375905) (lf 1117002667207360584) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 81000834017453136398098442) (lf 3252619) (lf 891813892295540772) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 1117012562409111576) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 1035947767908483124) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093896) (lf 1008926171754922074) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7748434236364146507923) (lf 864785695783780396) (lf 1044957171152568368) (lf 7748434236364146507923)) (node (lf 97318457409680) (lf 8412580074508629049372) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040845519) (lf 8486529194683838267446) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 6051198665889813790732) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214830093) (lf 109959619084295) (lf 2214830093) (lf 2214830093)) (node (lf 102816351084699) (lf 819749695819005996) (lf 102816351084699) (lf 102816351084699)) (node (lf 103972048137830297449857048) (lf 8412634137495366893632) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3326223) (lf 7010438369321756573716) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597573) (lf 3457353) (lf 1044942875756363798) (lf 1597573)) (node (lf 55528894275619) (lf 100064014286872) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412161093) (lf 981886979388424244) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859747) (lf 8412724216084984234060) (lf 1859747) (lf 1859747))) (node (node (lf 647185) (lf 3506559) (lf 1044957170347261988) (lf 647185)) (node (lf 103915728511141) (lf 7379472334386467536924) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758980291) (lf 837769591886659638) (lf 13758980291) (lf 13758980291)) (node (lf 1941677) (lf 1103463281961631756) (lf 1941677) (lf 1941677))) (node (node (lf 47830836387863) (lf 112155286732811) (lf 936859785516154954) (lf 47830836387863)) (node (lf 1387137825643986964) (lf 8412634117704157593628) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229322191048) (lf 8043681238323460374586) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 141303956185273) (lf 7453160222693544607756) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302559) (lf 126450683002891) (lf 1302559) (lf 1302559)) (node (lf 35738356211759) (lf 864785692092792876) (lf 35738356211759) (lf 35738356211759)) (node (lf 122060489179290) (lf 8265123235300205346880) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244315) (lf 7305649324896429572116) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1220741) (lf 3178841) (lf 7231916398394055458848) (lf 1220741)) (node (lf 6912532515) (lf 1116998268757737496) (lf 6912532515) (lf 6912532515)) (node (lf 918844288368394372) (lf 918844280247222324) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003074083391570215076) (lf 1008926169741606996) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 927837191354318986) (lf 9328820248) (lf 7969849215037097885734) (lf 927837191354318986)) (node (lf 4228243499) (lf 981870486713958428) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082885) (lf 900819986669961270) (lf 114912724082885) (lf 114912724082885)) (node (lf 24696963120) (lf 134705744887830) (lf 24696963120) (lf 24696963120))) (node (node (lf 48930482233367) (lf 1026920777309929483) (lf 7674737351848366751806) (lf 48930482233367)) (node (lf 135802102669479) (lf 8265123215508996046876) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704818709) (lf 1035930175722389562) (lf 5704818709) (lf 5704818709)) (node (lf 1720444884563640382) (lf 828752500785184780) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12819095707) (lf 819740897712504856) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309471) (lf 900814491930394668) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701911) (lf 918844280918343752) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457321) (lf 882806691967041556) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1638544) (lf 3457381) (lf 1044953871543894048) (lf 1638544)) (node (lf 19864616998) (lf 112158642372632) (lf 19864616998) (lf 19864616998)) (node (lf 44535120453701) (lf 112158642372660) (lf 44535120453701) (lf 44535120453701)) (node (lf 127008828350631) (lf 1035947767908483158) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14027071633) (lf 85771235803164) (lf 882806693846089776) (lf 14027071633)) (node (lf 35737416622125) (lf 7084387479601361141788) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747535) (lf 1026920777310175286) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 134703463465030) (lf 2023603) (lf 2023603))) (node (node (lf 120407194820755) (lf 105562445086784) (lf 1044953874362466378) (lf 120407194820755)) (node (lf 136352328261814) (lf 837764092583641132) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348761) (lf 9150620990736868098106) (lf 53332287348761) (lf 53332287348761)) (node (lf 3449251) (lf 7453340366678639755276) (lf 3449251) (lf 3449251))) (node (node (lf 87046201075363972919787536) (lf 864785690750451736) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 141300197744825) (lf 1035922479141011500) (lf 141300197744825) (lf 141300197744825)) (node (lf 6510338081) (lf 1026930672914841672) (lf 6510338081) (lf 6510338081)) (node (lf 3506485) (lf 7969903248337021779988) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 7969786155846221561878) (lf 155655)) (node (lf 11208532131) (lf 125351036878872) (lf 11208532131) (lf 11208532131)) (node (lf 5033746499) (lf 100061195714612) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564843680) (lf 1026932871938080844) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 112711552868493) (lf 3449251) (lf 1071957877390688292) (lf 112711552868493)) (node (lf 26941055082509) (lf 1117015860944044056) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 1035951066443415604) (lf 15638012101) (lf 15638012101)) (node (lf 15906660523) (lf 9150621008329054142554) (lf 15906660523) (lf 15906660523))) (node (node (lf 46731190542357) (lf 981879282806915083) (lf 972881985465417790) (lf 46731190542357)) (node (lf 1466419) (lf 7527172387765978988572) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 7379562422871689527354) (lf 5436448841) (lf 5436448841)) (node (lf 16577781943) (lf 828743704692031500) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914654638235) (lf 1008918473160097803) (lf 103914654638235) (lf 103914654638235)) (node (lf 846779546229620890) (lf 8412535047308448284716) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16644776136) (lf 105558888316992) (lf 16644776136) (lf 16644776136)) (node (lf 3277077) (lf 828747003763834900) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3342667) (lf 1044957169407737878) (lf 1335443)) (node (lf 6778298373) (lf 102260219002904) (lf 6778298373) (lf 6778298373)) (node (lf 55531042021381) (lf 1116994970222805044) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603336999258325028) (lf 8486529206778466173004) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647215) (lf 85763786211339) (lf 855785095410728998) (lf 647215)) (node (lf 6936768500368374268044) (lf 8043555121041219354652) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504387) (lf 8412553067204515938358) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 134702523580428) (lf 1957999) (lf 1957999))) (node (node (lf 84023517438318590189256710) (lf 119852807651339) (lf 127557308973136) (lf 84023517438318590189256710)) (node (lf 11437260579116744491030) (lf 85767679016988) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1008921229322158224) (lf 900822188511789114) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9445854497302812229816) (lf 6493947545257412608012) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6375612447) (lf 1117012562409111563) (lf 6375612447) (lf 6375612447)) (node (lf 69823350956063) (lf 8412580083304722071596) (lf 69823350956063) (lf 69823350956063)) (node (lf 745549) (lf 981890280339488832) (lf 745549) (lf 745549)) (node (lf 3178785) (lf 828753600833699860) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 1044931881311010848) (lf 11074117765)) (node (lf 100617059360931) (lf 109956934729752) (lf 100617059360931) (lf 100617059360931)) (node (lf 1026932878649892996) (lf 1008916274136809524) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13208400242012121219142) (lf 119855223881812) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5435957261) (lf 85771235524636) (lf 7969930279830390702118) (lf 5435957261)) (node (lf 7449600047) (lf 1116978477548339228) (lf 7449600047) (lf 7449600047)) (node (lf 130305886871693) (lf 8486403093894271664182) (lf 130305886871693) (lf 130305886871693)) (node (lf 974947) (lf 134702523777060) (lf 974947) (lf 974947))) (node (node (lf 1269787) (lf 102260219002891) (lf 1044949475510583358) (lf 1269787)) (node (lf 100617327796375) (lf 981870489130188828) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106488855) (lf 102263037804602) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018049) (lf 7010510422517748121612) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966841503) (lf 918820090991050776) (lf 14966841503) (lf 14966841503)) (node (lf 864796144299262110) (lf 8412634126500250615852) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 105785658228184424664121374) (lf 8486421118188385828936) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260715) (lf 999900282278887444) (lf 3260715) (lf 3260715)))) (node (node (node (lf 221195) (lf 3424615) (lf 7231889378995314442276) (lf 221195)) (node (lf 90067113590792198824411146) (lf 125351037141016) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1477229061658452036) (lf 125351037141044) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 9076870068535266394278) (lf 1035951066443415638) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1812111379) (lf 1026906483658555399) (lf 127555698294832) (lf 1812111379)) (node (lf 4362477613) (lf 837755298369716252) (lf 4362477613) (lf 4362477613)) (node (lf 6375989319) (lf 1008906378532274230) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 134705745215550) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 8043492070650799079562) (lf 1116998268757737479) (lf 1071984269159415896) (lf 8043492070650799079562)) (node (lf 16644571321) (lf 94563637559340) (lf 16644571321) (lf 16644571321)) (node (lf 53332287332425) (lf 900825484228100160) (lf 53332287332425) (lf 53332287332425)) (node (lf 3383707) (lf 7674737324360576057356) (lf 3383707) (lf 3383707))) (node (node (lf 123708011454623) (lf 94563771711512) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557171377) (lf 8412697176895033917484) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510288977) (lf 8412697192288196706376) (lf 6510288977) (lf 6510288977)) (node (lf 3424567) (lf 8781623037976501747732) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 891813891356016662) (lf 548875)) (node (lf 11476983971) (lf 837769590141796376) (lf 11476983971) (lf 11476983971)) (node (lf 15235326147) (lf 1026920777309929524) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 1008918473160179788) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552966797) (lf 3187075) (lf 7969849213937586257956) (lf 112711552966797)) (node (lf 1351106279510458380) (lf 125352782102552) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8560262142083443769540) (lf 1117018059967332404) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15235375275) (lf 1026943868799320160) (lf 15235375275) (lf 15235375275))) (node (node (lf 83418980732527781374738436) (lf 1116987273641295883) (lf 909834889216999492) (lf 83418980732527781374738436)) (node (lf 12550856883) (lf 8265042150715703230492) (lf 12550856883) (lf 12550856883)) (node (lf 101553310987325458780586000) (lf 8043645209526441345082) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 25233924214) (lf 7453151215494289850380) (lf 25233924214) (lf 25233924214))) (node (node (lf 103914654638229) (lf 9328836692) (lf 103914654638229) (lf 103914654638229)) (node (lf 12685107357) (lf 837764094328520748) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 1035933474257272896) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 7010483405318030360596) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3260753) (lf 828753601236353050) (lf 1089541)) (node (lf 125905692565637) (lf 1116994970222805016) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342723) (lf 105558753935412) (lf 112713432342723) (lf 112713432342723)) (node (lf 130307497681061) (lf 1035940072937799756) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1433745) (lf 3489857547) (lf 936849888703545382) (lf 1433745)) (node (lf 8707709974640019669132) (lf 774704906270769180) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448843) (lf 864791189650931766) (lf 5436448843) (lf 5436448843)) (node (lf 8523735119) (lf 1103486372243030036) (lf 8523735119) (lf 8523735119))) (node (node (lf 100615985488019) (lf 136347495333899) (lf 1071975470918910040) (lf 100615985488019)) (node (lf 11437512784544503480342) (lf 1035913683047972892) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6107619411) (lf 8412634134196832010298) (lf 6107619411) (lf 6107619411)) (node (lf 2105581) (lf 7305604284502109274124) (lf 2105581) (lf 2105581))) (node (node (lf 4228112407) (lf 1035953265466703883) (lf 4228112407) (lf 4228112407)) (node (lf 69823216672799) (lf 7527172396562072010796) (lf 69823216672799) (lf 69823216672799)) (node (lf 794653) (lf 1008911878103760960) (lf 794653) (lf 794653)) (node (lf 3326241) (lf 7674593213570546450452) (lf 3326241) (lf 3326241)))) (node (node (node (lf 13221798021) (lf 3244383) (lf 936849888300892192) (lf 13221798021)) (node (lf 100067236438178) (lf 1035937872303685656) (lf 100067236438178) (lf 100067236438178)) (node (lf 98531217821735768226848774) (lf 109959619084340) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643271) (lf 123153758814292) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187981) (lf 837755301926486044) (lf 7674638261661448142890) (lf 1187981)) (node (lf 16040468655) (lf 7379517370382741323804) (lf 16040468655) (lf 16040468655)) (node (lf 936861435992506508) (lf 918834385313693750) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 134705745002532) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897410068490) (lf 1035930175722176523) (lf 1044943978355015748) (lf 85232590957989897410068490)) (node (lf 7010591510958326464662) (lf 1008892086894460956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151126) (lf 981886981804605498) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 828759097855049740) (lf 3187075) (lf 3187075))) (node (node (lf 53328528777241) (lf 1008892084880637976) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356162593) (lf 981879282807242796) (lf 35738356162593) (lf 35738356162593)) (node (lf 123160269373646) (lf 981894675970031688) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391789) (lf 7305766418486741418004) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1269899) (lf 3309935) (lf 7231916400593078714404) (lf 1269899)) (node (lf 11745468587) (lf 123151745466392) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 119852807929908) (lf 13490512069) (lf 13490512069)) (node (lf 9076870067985174806694) (lf 1117018059967332438) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 1116978478823964700) (lf 7969876242132420296752) (lf 10403094675)) (node (lf 3288702993) (lf 9150422815860589019164) (lf 3288702993) (lf 3288702993)) (node (lf 14027448519) (lf 8265123229802647207990) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 134705745363024) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143888236565) (lf 109956800512007) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629402) (lf 1026915279751774252) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48933972287513) (lf 8412616123096857378880) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260685) (lf 1044946173620207628) (lf 3260685) (lf 3260685))) (node (node (lf 123708011454609) (lf 1035922479140667416) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197695665) (lf 8486511174787770613804) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025179345) (lf 8412724213885960978504) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440955) (lf 828750302432985110) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 7305766419586253045782) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 100061329932312) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 900822184887795764) (lf 14161633475) (lf 14161633475)) (node (lf 1892579) (lf 8265123241897275113548) (lf 1892579) (lf 1892579))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 7969885242734605287460) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 774704901304713244) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175256455500754599946) (lf 136347898544180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 129757540335786) (lf 9150621013826612281444) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10000416900) (lf 102263909990452) (lf 972886383511928902) (lf 10000416900)) (node (lf 12550824083) (lf 900805695837372444) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 9150449853951027707962) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303956299961) (lf 1044916486805815308) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 846764701413228692) (lf 126450682986507) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 864795044787617948) (lf 9150422824656682041388) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 122610245001371) (lf 1026926274868330560) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424537) (lf 6493992585651732906004) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 828752502127362080) (lf 2483200005)) (node (lf 125355399856260) (lf 105558753935384) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713432342661) (lf 1026926274868150324) (lf 112713432342661) (lf 112713432342661)) (node (lf 130307497435301) (lf 125351037157460) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695883) (lf 105557411430411) (lf 1071957877524906022) (lf 1695883)) (node (lf 3288719399) (lf 900805692213329948) (lf 3288719399) (lf 3288719399)) (node (lf 5436448837) (lf 8412580088802280210486) (lf 5436448837) (lf 5436448837)) (node (lf 16040911023) (lf 1103503964429336596) (lf 16040911023) (lf 16040911023))) (node (node (lf 12215107735) (lf 9329164340) (lf 7305793463174249873470) (lf 12215107735)) (node (lf 105015777091751) (lf 1026906483659030556) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734814781461) (lf 102260353433658) (lf 46734814781461) (lf 46734814781461)) (node (lf 1941693) (lf 8781343810401557757964) (lf 1941693) (lf 1941693))) (node (node (lf 10805829783) (lf 126452293746699) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405487) (lf 8265042159511796252716) (lf 106115691405487) (lf 106115691405487)) (node (lf 12839366270349736509468) (lf 9150620994035402981440) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3309863) (lf 7010555462912068419604) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1179780) (lf 3514795) (lf 7969849211738563002400) (lf 1179780)) (node (lf 1035927981531652258) (lf 981896874993221656) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 126457260597442) (lf 1008918473160097844) (lf 126457260597442) (lf 126457260597442)) (node (lf 131407277777063) (lf 1117019159478976596) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1319057) (lf 918820090991050763) (lf 127555698245674) (lf 1319057)) (node (lf 12819226791) (lf 8043600157037493141532) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 918834387998048310) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 1103500667370799146) (lf 2007251) (lf 2007251))) (node (node (lf 102814874558611) (lf 918839882200645639) (lf 1044949476047454278) (lf 102814874558611)) (node (lf 9076653869361651826838) (lf 9150620974244193681436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 1008908579568877626) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 909828289194442764) (lf 3252619) (lf 3252619))) (node (node (lf 53330676293657) (lf 85770362912792) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691421881) (lf 1116987273641623596) (lf 106115691421881) (lf 106115691421881)) (node (lf 123160269275294) (lf 1117002666804412488) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375413) (lf 7969876226739257507860) (lf 3375413) (lf 3375413)))) (node (node (node (lf 42334217805837) (lf 3457393) (lf 7969786163542802956324) (lf 42334217805837)) (node (lf 11745452195) (lf 8456421400) (lf 11745452195) (lf 11745452195)) (node (lf 128107668906183) (lf 136347495612468) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835899593) (lf 136347898544214) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013723795) (lf 819749693805658123) (lf 7969930285327948841008) (lf 12013723795)) (node (lf 106114751783085) (lf 864776895999770652) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972619) (lf 981884782781349942) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 134706148212846) (lf 8523800679) (lf 8523800679))) (node (node (lf 1946378261) (lf 109960491614280) (lf 1946378261) (lf 1946378261)) (node (lf 105016045559963) (lf 6863008545114027376684) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769369) (lf 918839882737614912) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211535) (lf 6124994653782087483412) (lf 3211535) (lf 3211535))) (node (node (lf 1008911880453079184) (lf 102258474123288) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9445602264933595545776) (lf 9150611975841031946284) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025113761) (lf 9150611991234194735176) (lf 123710025113761) (lf 123710025113761)) (node (lf 3350935) (lf 828753600967917590) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 7231916392896497319958) (lf 155653)) (node (lf 2886000675) (lf 5771788312) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 864791188308672564) (lf 1597507) (lf 1597507)) (node (lf 1153045214564909264) (lf 112155958083660) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 112709673787525) (lf 3375481) (lf 936849888569327652) (lf 112709673787525)) (node (lf 26941055131685) (lf 119855223881752) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 1117012562409111604) (lf 14027399365) (lf 14027399365)) (node (lf 136355080077512) (lf 8486529214475047567450) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1220629) (lf 918828887084204043) (lf 882809992917844030) (lf 1220629)) (node (lf 864788446912544912) (lf 8486367050803601473564) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1712209) (lf 1026920779055136822) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 6124985642184786214924) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946329101) (lf 109959619084299) (lf 1946329101) (lf 1946329101)) (node (lf 855787295844221098) (lf 819749695953223724) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136904298930377) (lf 8486421113790339317824) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178773) (lf 7305586274501646270484) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3162443) (lf 1044943975268007958) (lf 1204363)) (node (lf 3557138469) (lf 864793387331960856) (lf 3557138469) (lf 3557138469)) (node (lf 55530505183301) (lf 1008908577555300404) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 8486511192379956658252) (lf 1876069) (lf 1876069))) (node (node (lf 385035) (lf 3539327) (lf 1071984265669754916) (lf 385035)) (node (lf 97318390243469) (lf 7527046286976412385308) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698520779) (lf 837769592020877366) (lf 14698520779) (lf 14698520779)) (node (lf 15906676941) (lf 1103472078054785036) (lf 15906676941) (lf 15906676941))) (node (node (lf 47832447000599) (lf 5637570571) (lf 127556906319946) (lf 47832447000599)) (node (lf 169328347742228) (lf 8486421093999130017820) (lf 169328347742228) (lf 169328347742228)) (node (lf 8265082710607389065360) (lf 8412616119798322495546) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 136904835801273) (lf 1044917586317459468) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214846491) (lf 8456421387) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211743) (lf 864785692227010604) (lf 35738356211743) (lf 35738356211743)) (node (lf 120410617757850) (lf 8412697187890150195264) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277083) (lf 7674584206371291693076) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1351813) (lf 3211609) (lf 7305703374689027883040) (lf 1351813)) (node (lf 6912598055) (lf 105561572507672) (lf 6912598055) (lf 6912598055)) (node (lf 8412634141899923931268) (lf 109956800512052) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 1026940568519524436) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1187857) (lf 136348770959384) (lf 1044939578295173158) (lf 1187857)) (node (lf 7449468971) (lf 1008892084880834588) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323595) (lf 900819986804178998) (lf 130306155323595) (lf 130306155323595)) (node (lf 202317522141232) (lf 134705744969760) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 48930482233365) (lf 1035927976698888203) (lf 7969885257028256448574) (lf 48930482233365)) (node (lf 135802102669463) (lf 8412697168098940895260) (lf 135802102669463) (lf 135802102669463)) (node (lf 12544182333624451366932) (lf 1116994970223018042) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1720444884563509310) (lf 7010501415318493364236) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 14966579355) (lf 837755296490422296) (lf 14966579355) (lf 14966579355)) (node (lf 7084410014100092207262) (lf 918828887621337132) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 69825364451415) (lf 8043699260418551283784) (lf 69825364451415) (lf 69825364451415)) (node (lf 3522857) (lf 891813891221798932) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13422952580) (lf 3539301) (lf 1044957170078826528) (lf 13422952580)) (node (lf 19864616996) (lf 5772050456) (lf 19864616996) (lf 19864616996)) (node (lf 48933166964805) (lf 5772050484) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941351) (lf 1117012562409111638) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027202705) (lf 981870486713761803) (lf 891813893100847152) (lf 14027202705)) (node (lf 3288719405) (lf 7379535384781250838556) (lf 3288719405) (lf 3288719405)) (node (lf 5302214727) (lf 1035927976699134006) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 134704134553680) (lf 1859795) (lf 1859795))) (node (node (lf 120409073901723) (lf 105558888153099) (lf 1044953874765119568) (lf 120409073901723)) (node (lf 136352328261814) (lf 864785690750517292) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882121) (lf 1035930177333149754) (lf 66526426882121) (lf 66526426882121)) (node (lf 3482023) (lf 7969849200743446724620) (lf 3482023) (lf 3482023))) (node (node (lf 87046201075363972785569808) (lf 900814488306286616) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 106115691323553) (lf 1116987273641639980) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018385) (lf 1035937872303800392) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522869) (lf 1044949472692011028) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548871) (lf 3227973) (lf 1044931880639922198) (lf 548871)) (node (lf 11476967587) (lf 126450682724376) (lf 11476967587) (lf 11476967587)) (node (lf 13356277955) (lf 100061329932340) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214162190496) (lf 1035940071327039564) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 95118293049477) (lf 3473785) (lf 7231979450987862016036) (lf 95118293049477)) (node (lf 11068262641749675245580) (lf 123153758814232) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14564335817) (lf 1117015860944044084) (lf 14564335817) (lf 14564335817)) (node (lf 15906463915) (lf 1035947769519194202) (lf 15906463915) (lf 15906463915))) (node (node (lf 46732801155093) (lf 1026915279751708679) (lf 127556101013566) (lf 46732801155093)) (node (lf 3691421747) (lf 900805693018800156) (lf 3691421747) (lf 3691421747)) (node (lf 6510223437) (lf 7527136375461634375738) (lf 6510223437) (lf 6510223437)) (node (lf 136356019617974) (lf 7010429357724455305228) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 86322065875085) (lf 1026932871938015243) (lf 86322065875085) (lf 86322065875085)) (node (lf 855786745484361882) (lf 819749698637578284) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 136354476007624) (lf 981890277923520576) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326229) (lf 6051252713483388846100) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3178833) (lf 6125039693076896153626) (lf 1597587)) (node (lf 29140078338053) (lf 981886979388424216) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926090784102505085681668) (lf 102263037575220) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603336999258325028) (lf 9150611993433217990732) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 81605370723245044590002182) (lf 85771235328024) (lf 882806693175001126) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 8264916049926136627228) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8043708269824413548682) (lf 8486340043499488362550) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523735143) (lf 1103472078591655956) (lf 8523735143) (lf 8523735143))) (node (node (lf 84023517546404981246148614) (lf 119856096297012) (lf 1071971072872398928) (lf 84023517546404981246148614)) (node (lf 11437512784544503578662) (lf 981870486714220572) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229187940496) (lf 918836584202731578) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9187586568371679461560) (lf 828747003226963980) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2080595991) (lf 1117012563684425818) (lf 2080595991) (lf 2080595991)) (node (lf 69823216705591) (lf 8486367059599694495788) (lf 69823216705591) (lf 69823216705591)) (node (lf 745501) (lf 8412724209487914467392) (lf 745501) (lf 745501)) (node (lf 3211553) (lf 7010510426915794632724) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3342685) (lf 855785095008075808) (lf 13221601413)) (node (lf 127005338427555) (lf 981894675969933336) (lf 127005338427555) (lf 127005338427555)) (node (lf 56630687899719) (lf 1026930672914726964) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 1026943867054456916) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 3288604689) (lf 819740897712504839) (lf 1044957170481479718) (lf 3288604689)) (node (lf 11879702699) (lf 85770363109404) (lf 11879702699) (lf 11879702699)) (node (lf 114912724033677) (lf 9150485880549023481910) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 1103489671851704356) (lf 974899) (lf 974899))) (node (node (lf 50031738724379) (lf 102263910203450) (lf 8191327250706466537534) (lf 50031738724379)) (node (lf 105015642742935) (lf 8412724189696705167388) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232641372183) (lf 8265123232001670463546) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248821441) (lf 1044926382410612748) (lf 17248821441) (lf 17248821441))) (node (node (lf 1318945) (lf 85767544340504) (lf 1318945) (lf 1318945)) (node (lf 864796144030826654) (lf 9150503889449974857772) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105785658228184424395685918) (lf 9150503904843137646664) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3309867) (lf 127555698065428) (lf 3309867) (lf 3309867)))) (node (node (node (lf 352267) (lf 3457383) (lf 7674611236765148987428) (lf 352267)) (node (lf 10994466657705893576714) (lf 126450682986520) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455614661) (lf 126450682986548) (lf 114912455614661) (lf 114912455614661)) (node (lf 8781695141208057757862) (lf 1117015860944044118) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3422724115) (lf 1026906483658555403) (lf 1071957878195994672) (lf 3422724115)) (node (lf 401453) (lf 8043618171436002656284) (lf 401453) (lf 401453)) (node (lf 7449731143) (lf 1026920777310191670) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 134705745264708) (lf 2040053) (lf 2040053))) (node (node (lf 8043618172539944263818) (lf 1116998268757737483) (lf 1071984269562069086) (lf 8043618172539944263818)) (node (lf 1531963) (lf 94563771777068) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 900825484362317888) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178765) (lf 1044943974596919308) (lf 3178765) (lf 3178765))) (node (node (lf 106113677893777) (lf 981879282806915096) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115557171361) (lf 9150566939844758159404) (lf 106115557171361) (lf 106115557171361)) (node (lf 6510288929) (lf 8486484168583169130568) (lf 6510288929) (lf 6510288929)) (node (lf 3522871) (lf 6125012669280108625942) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 936849887629803542) (lf 286739)) (node (lf 12013854883) (lf 864791188308672536) (lf 12013854883) (lf 12013854883)) (node (lf 13624729795) (lf 1035927976698888244) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 1026932871938097228) (lf 1876195) (lf 1876195))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 1044939578160955428) (lf 6346382602072256233604)) (node (lf 1351104630041640972) (lf 1117019159478976536) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1663051) (lf 125352782102580) (lf 1663051) (lf 1663051)) (node (lf 130857723248842) (lf 9150621011627589025888) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 85771907383428) (lf 94566456066059) (lf 936856486981271620) (lf 85771907383428)) (node (lf 12282388643) (lf 8412616103305648078876) (lf 12282388643) (lf 12282388643)) (node (lf 114912858317001) (lf 8265006138411358617658) (lf 114912858317001) (lf 114912858317001)) (node (lf 206716307161176) (lf 7674512144379207122956) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 103914654638221) (lf 119852807913479) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559213) (lf 837764094462738476) (lf 12953559213) (lf 12953559213)) (node (lf 12765570287405265141786) (lf 1116998268757901376) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277079) (lf 7969714097152671875092) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 127555698114586) (lf 1409392645)) (node (lf 94569074278532) (lf 102263037575192) (lf 94569074278532) (lf 94569074278532)) (node (lf 125907571876035) (lf 105558888153140) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909316706469) (lf 1117004866230616140) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695889) (lf 9328558104) (lf 972878685722574886) (lf 1695889)) (node (lf 8707709976289488437388) (lf 819740897712701468) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921869) (lf 864791189785149494) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735087) (lf 1103492969312894996) (lf 8523735087) (lf 8523735087))) (node (node (lf 100066162565266) (lf 136348770959412) (lf 127558248497246) (lf 100066162565266)) (node (lf 105015777091763) (lf 1116978477548601372) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569923) (lf 8486421110491804434490) (lf 14698569923) (lf 14698569923)) (node (lf 2105533) (lf 7453178237092054122508) (lf 2105533) (lf 2105533))) (node (node (lf 6375596055) (lf 1117018059967332363) (lf 6375596055) (lf 6375596055)) (node (lf 96111964126363120197550110) (lf 900814489111822380) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 696397) (lf 8486529200181396406336) (lf 696397) (lf 696397)) (node (lf 3211559) (lf 7969741118750436147220) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3277151) (lf 999900283084193824) (lf 188423)) (node (lf 126455515504802) (lf 1117002666804314136) (lf 126455515504802) (lf 126455515504802)) (node (lf 98531217821735768159698950) (lf 112155823800372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 1035953265466703956) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10805715085) (lf 864776894657298443) (lf 1044931881982099498) (lf 10805715085)) (node (lf 11745452199) (lf 7527091322972686172188) (lf 11745452199) (lf 11745452199)) (node (lf 1062963875027697804) (lf 8043699250522946633782) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1666396739890462770) (lf 134702523793446) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 87421711769747) (lf 1116994970222805003) (lf 1044949475913236548) (lf 87421711769747)) (node (lf 9076653869361651925158) (lf 8486529180390187106332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511405016791359471638) (lf 8412724206189379584058) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 1044931879968833548) (lf 3195139) (lf 3195139))) (node (node (lf 53328528777233) (lf 1026906483658555416) (lf 53328528777233) (lf 53328528777233)) (node (lf 175926223028272) (lf 1008900880974118956) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708908190) (lf 1008916274136907848) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440941) (lf 7674701299961603538964) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1400971) (lf 3375473) (lf 7305703376888051138596) (lf 1400971)) (node (lf 102815948431523) (lf 125351037157400) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311039013063) (lf 123151745466420) (lf 119311039013063) (lf 119311039013063)) (node (lf 136904835916005) (lf 125352782102614) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 12013707411) (lf 85770362912779) (lf 1044942877501194288) (lf 12013707411)) (node (lf 532529) (lf 837755301054070812) (lf 532529) (lf 532529)) (node (lf 14966989007) (lf 8412697182392592056374) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 134705745428568) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 109956800512011) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814563866) (lf 1035922479140732972) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526426865689) (lf 8486403099391829803072) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293453) (lf 1044949472155140108) (lf 3293453) (lf 3293453))) (node (node (lf 864779649745649808) (lf 1116987273641295896) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 141300197695649) (lf 9150593961442522431532) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490649) (lf 8486511190180933402696) (lf 141302345490649) (lf 141302345490649)) (node (lf 3473723) (lf 1044923084546768918) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 7674701301061115166742) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1008906378532012056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 918836583665713204) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 8412697194487219961932) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980775231620) (lf 3408255) (lf 1044943976207532068) (lf 7527046286980775231620)) (node (lf 103915460059301) (lf 6715389547731715719196) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416455883) (lf 7084387493895012302902) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857051963562) (lf 1035953267077333092) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 85771907383428) (lf 105557411659787) (lf 999907981276201030) (lf 85771907383428)) (node (lf 837769598262853778) (lf 918820091528314908) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912724066449) (lf 7527172404258653405242) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905775456441) (lf 8781316788803793485836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 846764701413228684) (lf 136347495596043) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564735) (lf 837764097147093036) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 1035933474257289280) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490073) (lf 828752501322055700) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3539285) (lf 7969732118148251156512) (lf 4630683653)) (node (lf 1026915284114751620) (lf 105558888153112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571875973) (lf 1035933474257109044) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041039229124) (lf 126450683002964) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1433759) (lf 109960491499544) (lf 7231979452087373643814) (lf 1433759)) (node (lf 4228259887) (lf 918820090991247388) (lf 4228259887) (lf 4228259887)) (node (lf 44535388872717) (lf 8486367065097252634678) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407076245678) (lf 134705744871444) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 100066162565266) (lf 864791188308672523) (lf 7674728344649111994430) (lf 100066162565266)) (node (lf 105015777091735) (lf 1035913683047989276) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973385285) (lf 981886979388637242) (lf 5973385285) (lf 5973385285)) (node (lf 140753864851644) (lf 6493974566855176880140) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 12819112095) (lf 136347898544139) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405471) (lf 8412616112101741101100) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 1035933475868033088) (lf 1826911) (lf 1826911)) (node (lf 3375401) (lf 7969786154746709934100) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13422952580) (lf 3375461) (lf 1044939577892519968) (lf 13422952580)) (node (lf 3288653861) (lf 1008918473160097816) (lf 3288653861) (lf 3288653861)) (node (lf 126457663258823) (lf 1026932871938015284) (lf 126457663258823) (lf 126457663258823)) (node (lf 135805324288199) (lf 126452293746772) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1450129) (lf 85767544340491) (lf 1044943976610185258) (lf 1450129)) (node (lf 16040452263) (lf 8264961085922410414108) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 100061330178102) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 1103500667773452336) (lf 2007219) (lf 2007219))) (node (node (lf 120407060603027) (lf 918839882200645643) (lf 1044953874094030918) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 1035913684658733084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 8486529196882861523002) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 936849886958714892) (lf 3260675) (lf 3260675))) (node (node (lf 87045020344130017658339344) (lf 94561490010136) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691421857) (lf 94566456393772) (lf 106115691421857) (lf 106115691421857)) (node (lf 122610177917086) (lf 109959619182664) (lf 122610177917086) (lf 122610177917086)) (node (lf 3391797) (lf 1044942875622146068) (lf 3391797) (lf 3391797)))) (node (node (node (lf 80999653353768227677749252) (lf 3482023) (lf 1044931881579446308) (lf 80999653353768227677749252)) (node (lf 12550791339) (lf 1008926169741606936) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 8456421428) (lf 14564270279) (lf 14564270279)) (node (lf 1117020816129425608) (lf 8412724223781565628506) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161207443) (lf 837764092583575559) (lf 1044949474571059248) (lf 14161207443)) (node (lf 106114751766673) (lf 864776896133988380) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040714443) (lf 8412724203990356328502) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 5534689831825006821388) (lf 8523800663) (lf 8523800663))) (node (node (lf 1946378253) (lf 1026930675532202056) (lf 1946378253) (lf 1946378253)) (node (lf 103916399648939) (lf 7084369473998944649260) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426767385) (lf 918839882871832640) (lf 66526426767385) (lf 66526426767385)) (node (lf 3244303) (lf 6272568606372032331796) (lf 3244303) (lf 3244303))) (node (node (lf 1008911880453062800) (lf 105557411659800) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 9445602264933595545760) (lf 1026915281496997932) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490593) (lf 1026930674659786824) (lf 141302345490593) (lf 141302345490593)) (node (lf 3375425) (lf 7010510428015306260502) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 7305703369191469744150) (lf 286725)) (node (lf 3422871587) (lf 119852807651352) (lf 3422871587) (lf 3422871587)) (node (lf 4765294659) (lf 900819985864507444) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976446263456) (lf 981896874993287244) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 95118293082253) (lf 3408249) (lf 972878685588357156) (lf 95118293082253)) (node (lf 26941055131661) (lf 1026943867054456856) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 119855223881780) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960227) (lf 9150612001129799385178) (lf 16040960227) (lf 16040960227))) (node (node (lf 46730922074131) (lf 94563637493771) (lf 891817192172601406) (lf 46730922074131)) (node (lf 105564995960976) (lf 9150449837458353291292) (lf 105564995960976) (lf 105564995960976)) (node (lf 5436465225) (lf 9150620988537844842550) (lf 5436465225) (lf 5436465225)) (node (lf 16712130791) (lf 6272559594774731063308) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397525) (lf 112155823800331) (lf 88521223397525) (lf 88521223397525)) (node (lf 855787295844221082) (lf 8043600165833586163756) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15034163400) (lf 9150503900445091135552) (lf 15034163400) (lf 15034163400)) (node (lf 3195157) (lf 7969669061156398088212) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3195211) (lf 1044946174291296278) (lf 1335435)) (node (lf 6778363941) (lf 900822184887795736) (lf 6778363941) (lf 6778363941)) (node (lf 55531042054213) (lf 1026922976333217844) (lf 55531042054213) (lf 55531042054213)) (node (lf 195719848542276) (lf 9150593979034708475980) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 385031) (lf 85771235328007) (lf 828755801064947750) (lf 385031)) (node (lf 130304007577765) (lf 774704903452196892) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893198019) (lf 8043618185729653817398) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 1103475376589717516) (lf 15906676909) (lf 15906676909))) (node (node (lf 47832447049751) (lf 9328820276) (lf 972891881070067792) (lf 47832447049751)) (node (lf 1499191) (lf 9150503880653881835548) (lf 1499191) (lf 1499191)) (node (lf 941365585509941392) (lf 8486403096093294919738) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 9445854497302812360920) (lf 6125012663782550487052) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 2214846487) (lf 1026940568519524363) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 8043645201829859950636) (lf 69823350956087) (lf 69823350956087)) (node (lf 794715) (lf 8486484164185122619456) (lf 794715) (lf 794715)) (node (lf 3293467) (lf 7969732111551181389844) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1613957) (lf 3227993) (lf 7674638256163890004000) (lf 1613957)) (node (lf 6912663591) (lf 918844280247222296) (lf 6912663591) (lf 6912663591)) (node (lf 1026930679425286276) (lf 109956934729780) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 1035947767908483156) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 774704900767711243) (lf 7969876236634862157862) (lf 2214731789)) (node (lf 4228243495) (lf 1026906483658752028) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 8043681236124437119030) (lf 114912724082829) (lf 114912724082829)) (node (lf 202317522141232) (lf 1103475378200330276) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 1261056275853262868) (lf 864793387331960843) (lf 1044943977952362558) (lf 1261056275853262868)) (node (lf 105015642841255) (lf 8486484144393913319452) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775721031) (lf 102263037788218) (lf 52232775721031) (lf 52232775721031)) (node (lf 1720444884026638398) (lf 1044925282898968588) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 12819095703) (lf 864776894657298456) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299327662) (lf 8043699245025388494892) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825364418639) (lf 8265060189303468556360) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162411) (lf 936849887495585812) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138699) (lf 3359079) (lf 828753601907441700) (lf 1138699)) (node (lf 1400875) (lf 119852807913496) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 119852807913524) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143297191) (lf 119855223881814) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1204243) (lf 981870490002604060) (lf 936849889374634032) (lf 1204243)) (node (lf 401455) (lf 7527109337371195686940) (lf 401455) (lf 401455)) (node (lf 6375989323) (lf 1116992771199762486) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 134704671424600) (lf 1859763) (lf 1859763))) (node (node (lf 120409073868947) (lf 105562445103168) (lf 1071984268622544976) (lf 120409073868947)) (node (lf 16644513974) (lf 900814488306352172) (lf 16644513974) (lf 16644513974)) (node (lf 48934106505241) (lf 1116994970625966138) (lf 48934106505241) (lf 48934106505241)) (node (lf 3514795) (lf 1044939576550342668) (lf 3514795) (lf 3514795))) (node (node (lf 106113677910173) (lf 918828887084204056) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744817) (lf 94566456410156) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690018337) (lf 1117002666804428872) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 8191327227616722354196) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3260741) (lf 855785094336987158) (lf 155659)) (node (lf 12013838499) (lf 136347495333912) (lf 12013838499) (lf 12013838499)) (node (lf 13624713411) (lf 981884780365135924) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1117004865827668044) (lf 1859683) (lf 1859683))) (node (node (lf 112710479093893) (lf 3506553) (lf 7305766427282834440228) (lf 112710479093893)) (node (lf 1351106279510458404) (lf 1035953265466703896) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15638077641) (lf 123153758814260) (lf 15638077641) (lf 15638077641)) (node (lf 16040878251) (lf 1117012562812010586) (lf 16040878251) (lf 16040878251))) (node (node (lf 46732801187861) (lf 1026915279751708683) (lf 1071961177267748926) (lf 46732801187861)) (node (lf 3959857203) (lf 900805693153017884) (lf 3959857203) (lf 3959857203)) (node (lf 6510223433) (lf 864793388674187322) (lf 6510223433) (lf 6510223433)) (node (lf 2039929) (lf 7231790286609372577804) (lf 2039929) (lf 2039929))) (node (node (lf 103914386186381) (lf 1035940071326973963) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559227) (lf 7084387488397454164012) (lf 12953559227) (lf 12953559227)) (node (lf 1794139) (lf 1008911876090396736) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 6125039689778361270292) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3211601) (lf 828750302701420570) (lf 1597603)) (node (lf 55528894341157) (lf 1026922976333217816) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 900825483422728244) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 195719848296484) (lf 1026932873683042380) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1187979) (lf 94560952975371) (lf 891813892429758502) (lf 1187979)) (node (lf 8707655931444491223180) (lf 8412490002516081475612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 7379562420672666271798) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 1103478675661520916) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517546408279848181766) (lf 125351036878859) (lf 999917876880851032) (lf 84023517546408279848181766)) (node (lf 11437512784544503578646) (lf 1008892084881096732) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728595) (lf 8043699252721969889338) (lf 1728595) (lf 1728595)) (node (lf 9445854496202495295672) (lf 7010456379322219577356) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 4228112411) (lf 1026943867054456843) (lf 4228112411) (lf 4228112411)) (node (lf 69823216705567) (lf 9150449846254446313516) (lf 69823216705567) (lf 69823216705567)) (node (lf 794709) (lf 8486511185782886891584) (lf 794709) (lf 794709)) (node (lf 3244321) (lf 7231871355800711905300) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3162463) (lf 882806692772347936) (lf 11074183301)) (node (lf 127005875298467) (lf 1008916274136809496) (lf 127005875298467) (lf 127005875298467)) (node (lf 98530627489893313900199942) (lf 1035937872303685684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012120989734) (lf 1035951066443415636) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 5436088337) (lf 819740903416971292) (lf 828759099868315690) (lf 5436088337)) (node (lf 11879702695) (lf 6863008536317934354460) (lf 11879702695) (lf 11879702695)) (node (lf 130305886822541) (lf 900819989488533558) (lf 130305886822541) (lf 130305886822541)) (node (lf 811091) (lf 1103490771363348516) (lf 811091) (lf 811091))) (node (node (lf 85231410240267290920763402) (lf 981886979388424203) (lf 1044953873557159998) (lf 85231410240267290920763402)) (node (lf 135802505322663) (lf 8486511165991677591580) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426780905495) (lf 8412697184591615311930) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303889002688) (lf 828755799320117260) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 53328528793625) (lf 85767678558232) (lf 53328528793625) (lf 53328528793625)) (node (lf 860289795624386718) (lf 918828890439909420) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123710025195727) (lf 918844283602698312) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326251) (lf 1071957876316946452) (lf 3326251) (lf 3326251)))) (node (node (node (lf 614411) (lf 3260783) (lf 1044928583044513828) (lf 614411)) (node (lf 10994520702000933650442) (lf 136347495596056) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119310502125765) (lf 136347495596084) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076843046387410583718) (lf 123153758814294) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812127763) (lf 1035913683047514123) (lf 7969849220534656024624) (lf 1812127763)) (node (lf 35737416605713) (lf 8264979100320919928860) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449862223) (lf 1035927976699150390) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 134705745281094) (lf 2007269) (lf 2007269))) (node (node (lf 8043618172539877081226) (lf 105561572507659) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576050203) (lf 981879282806980652) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 8043681241621995257920) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195149) (lf 7674755338759085572108) (lf 3195149) (lf 3195149))) (node (node (lf 123705863938193) (lf 1008900880973791256) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557105825) (lf 981879285223211052) (lf 106115557105825) (lf 106115557105825)) (node (lf 6510223393) (lf 9150566955237920948296) (lf 6510223393) (lf 6510223393)) (node (lf 3359035) (lf 1044919786011836438) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 127555698081814) (lf 548883)) (node (lf 15235080355) (lf 900819985864507416) (lf 15235080355) (lf 15235080355)) (node (lf 14161600707) (lf 100064014286900) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 1035940071327055948) (lf 15369789635) (lf 15369789635))) (node (node (lf 7526974222789667537028) (lf 3416479) (lf 7969876235535350530084) (lf 7526974222789667537028)) (node (lf 1351106279510409228) (lf 126452293746712) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 99739700883462732043010058) (lf 1117019159478976564) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857723248810) (lf 1035951068054077536) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 85771907383428) (lf 100059182432267) (lf 127556503666756) (lf 85771907383428)) (node (lf 12282388627) (lf 8486403079600620503068) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573325) (lf 8412580091001303466042) (lf 123709085573325) (lf 123709085573325)) (node (lf 25233924184) (lf 7969660049559096819724) (lf 25233924184) (lf 25233924184))) (node (node (lf 103914386137229) (lf 119852807913483) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559197) (lf 8264979109117012951084) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066955) (lf 105561572671552) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 1044923084412551188) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 1044939577489866778) (lf 2483134469)) (node (lf 125355869642914) (lf 900825483422728216) (lf 125355869642914) (lf 125355869642914)) (node (lf 125907840311491) (lf 981890277923356724) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132901) (lf 119852807929940) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1302667) (lf 102258473893899) (lf 999900283486847014) (lf 1302667)) (node (lf 1433647) (lf 837755296490618908) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 8043645207327418089526) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584176538181550126) (lf 1103496267847827476) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10604437650) (lf 8456142855) (lf 1071978769453793374) (lf 10604437650)) (node (lf 101717107957927) (lf 85770363371548) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698569875) (lf 9150503897146556252218) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 8191048000041778364428) (lf 2007277) (lf 2007277))) (node (node (lf 6375858207) (lf 125352782102539) (lf 6375858207) (lf 6375858207)) (node (lf 96114251522628260181950494) (lf 900814489246040108) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 696349) (lf 9150611986836148224064) (lf 696349) (lf 696349)) (node (lf 3227943) (lf 1044926382947483668) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3318163) (lf 127555698163744) (lf 319495)) (node (lf 126456052375714) (lf 109959619084312) (lf 126456052375714) (lf 126456052375714)) (node (lf 113263121064130) (lf 112155958018100) (lf 113263121064130) (lf 113263121064130)) (node (lf 135805726957799) (lf 1117018059967332436) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 11879456909) (lf 900805692213133319) (lf 855785095679164458) (lf 11879456909)) (node (lf 12819226795) (lf 819740899725983772) (lf 12819226795) (lf 12819226795)) (node (lf 1062962225558880396) (lf 8265060179407863906358) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023669) (lf 134705745018918) (lf 2023669) (lf 2023669))) (node (node (lf 102815008792731) (lf 102263037575179) (lf 1044953873959813188) (lf 102815008792731)) (node (lf 9076653869361651925142) (lf 9150611967044938924060) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 8486511182484352008250) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 855785093665898508) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293661) (lf 1035913683047514136) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926223028256) (lf 1026915279752036396) (lf 175926223028256) (lf 175926223028256)) (node (lf 123160269373598) (lf 1026930672914825288) (lf 123160269373598) (lf 123160269373598)) (node (lf 3457325) (lf 7969849205141493235732) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1663115) (lf 3408241) (lf 7453277329477995986980) (lf 1663115)) (node (lf 11611234467) (lf 126450683002904) (lf 11611234467) (lf 11611234467)) (node (lf 128107132035271) (lf 125351037157428) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608659657) (lf 1117019159478976598) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14161191059) (lf 94561490010119) (lf 1044943977012838448) (lf 14161191059)) (node (lf 401425) (lf 7379562406379015110684) (lf 401425) (lf 401425)) (node (lf 16040730831) (lf 8486484158687564480566) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 1103512765085892696) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214830107) (lf 109956934729735) (lf 2214830107) (lf 2214830107)) (node (lf 1414162721943142426) (lf 1116987273641361452) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 66526963769417) (lf 9150485886046581620800) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326221) (lf 5682272796012252938260) (lf 3326221) (lf 3326221))) (node (node (lf 1008894837821505680) (lf 94566456066072) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 141300197630113) (lf 1008900882987483180) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025179297) (lf 9150593976835685220424) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522875) (lf 828752501456273430) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 7969849206241004863510) (lf 1204357)) (node (lf 1351717) (lf 1035927976698888216) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 102260219002932) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 9150566957436944203852) (lf 15504007331) (lf 15504007331))) (node (node (lf 253969) (lf 3441023) (lf 7969930278730879074340) (lf 253969)) (node (lf 95119232770189) (lf 6862963500321660567580) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 7379535399074901999670) (lf 13893214411) (lf 13893214411)) (node (lf 1941733) (lf 1117018060370149476) (lf 1941733) (lf 1941733))) (node (node (lf 10470203524) (lf 105562444922932) (lf 127556637884486) (lf 10470203524)) (node (lf 169328347856932) (lf 8043699236229295472668) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085556881) (lf 900822185693216826) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905775325369) (lf 6493929530858903093260) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 846763051944411276) (lf 8456405003) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738356244535) (lf 7379562415175108132908) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060489244874) (lf 1116998268757917760) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162395) (lf 7010501419716539875348) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3359063) (lf 828753601639006240) (lf 4630814725)) (node (lf 125355869642884) (lf 1026926274868150296) (lf 125355869642884) (lf 125355869642884)) (node (lf 125907840311429) (lf 1116998268757737524) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003074085041039229092) (lf 136347495612500) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1695903) (lf 112155286503435) (lf 7305766428382346068006) (lf 1695903)) (node (lf 7449485359) (lf 85767544537116) (lf 7449485359) (lf 7449485359)) (node (lf 5436448781) (lf 864791192469504054) (lf 5436448781) (lf 5436448781)) (node (lf 7449747505) (lf 1103512760522489876) (lf 7449747505) (lf 7449747505))) (node (node (lf 18143619768341) (lf 100061195714571) (lf 7969876249829001691198) (lf 18143619768341)) (node (lf 135802505339063) (lf 1116978477548617756) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973385237) (lf 1008908577555513402) (lf 5973385237) (lf 5973385237)) (node (lf 69826438225983) (lf 828750301761896460) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966595743) (lf 774704900767711256) (lf 14966595743) (lf 14966595743)) (node (lf 106115691372719) (lf 8486403088396713525292) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034775) (lf 1116998269160849472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408169) (lf 1044931880505704468) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13422952580) (lf 3391845) (lf 1044943975939096608) (lf 13422952580)) (node (lf 162730942447652) (lf 1026932871938015256) (lf 162730942447652) (lf 162730942447652)) (node (lf 126457663250626) (lf 1035940071326974004) (lf 126457663250626) (lf 126457663250626)) (node (lf 128108608413863) (lf 136347898544212) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1712273) (lf 85771235786780) (lf 1044949474168406058) (lf 1712273)) (node (lf 16040583343) (lf 8412535038512355262492) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 981884780365381686) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 134705745100848) (lf 2023651) (lf 2023651))) (node (node (lf 120409073885339) (lf 105558753935367) (lf 1071984267951456326) (lf 120409073885339)) (node (lf 136902151184567) (lf 1116978477951549468) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106603545) (lf 9150611983537613340730) (lf 48934106603545) (lf 48934106603545)) (node (lf 3318163) (lf 127555697999884) (lf 3318163) (lf 3318163))) (node (node (lf 87046200935750735069642768) (lf 819749693805658136) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691389105) (lf 981879282807259180) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 981894675970048072) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 7969885233938512265236) (lf 3424565) (lf 3424565)))) (node (node (node (lf 81000833945388945089052676) (lf 3539313) (lf 855785095276511268) (lf 81000833945388945089052676)) (node (lf 12550758563) (lf 1026940568519524376) (lf 12550758563) (lf 12550758563)) (node (lf 15638012103) (lf 1008926169741606964) (lf 15638012103) (lf 15638012103)) (node (lf 136355080093924) (lf 8486511200076538052698) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 12013756563) (lf 837764092583575563) (lf 1044953872617635888) (lf 12013756563)) (node (lf 864788446912544912) (lf 8043645193033766928412) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966972615) (lf 9150593966940080570422) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 5682263784414951669772) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888187405) (lf 1035937872303685643) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276699) (lf 7379517379178834346028) (lf 105015911276699) (lf 105015911276699)) (node (lf 103972048137830297584173128) (lf 8043699256020504772672) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3260687) (lf 6493929535256949604372) (lf 3260687) (lf 3260687))) (node (node (lf 1335331) (lf 109955995041816) (lf 1335331) (lf 1335331)) (node (lf 9445602264933595480224) (lf 9150620983040286703660) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709622460577) (lf 9150620998433449492552) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408193) (lf 1044928582104989718) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 7674638250666331865110) (lf 548869)) (node (lf 6644097059) (lf 123151745187864) (lf 6644097059) (lf 6644097059)) (node (lf 5033730115) (lf 918834384642424884) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564909216) (lf 1008918473160163404) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 112710479126669) (lf 3424633) (lf 127555698196516) (lf 112710479126669)) (node (lf 24741897609229) (lf 1035951066443415576) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270277) (lf 1026943867054456884) (lf 14564270277) (lf 14564270277)) (node (lf 16040960171) (lf 1026940570264436826) (lf 16040960171) (lf 16040960171))) (node (node (lf 29139004497941) (lf 981879282806915079) (lf 936853188446388286) (lf 29139004497941)) (node (lf 105564995944592) (lf 864776898818342940) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223439) (lf 1035927978309894198) (lf 6510223439) (lf 6510223439)) (node (lf 16712130743) (lf 6493920523659648335884) (lf 16712130743) (lf 16712130743))) (node (node (lf 88521223397517) (lf 981896874993221643) (lf 88521223397517) (lf 88521223397517)) (node (lf 855787295844155546) (lf 8264961094718503436332) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16644833497) (lf 918839885556187200) (lf 16644833497) (lf 16644833497)) (node (lf 3227925) (lf 1044917586854330388) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3244363) (lf 1044949472826228758) (lf 1597579)) (node (lf 6778429477) (lf 918836583665713176) (lf 6778429477) (lf 6778429477)) (node (lf 55531042086981) (lf 1035930175722176564) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848542244) (lf 1008918475173527628) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 647199) (lf 85763786211335) (lf 828759099599880230) (lf 647199)) (node (lf 103915460010125) (lf 774704903586414620) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698537163) (lf 8264979114614571089974) (lf 14698537163) (lf 14698537163)) (node (lf 15906480301) (lf 1103478675124649996) (lf 15906480301) (lf 15906480301))) (node (node (lf 84022336846697872777953286) (lf 5771788299) (lf 999913478834339920) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 918820094346887196) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322190992) (lf 9150485882748046737466) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9445854497302812360888) (lf 6272586616372495335436) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4228128799) (lf 1035947767908483083) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956079) (lf 8265006130714777223212) (lf 69823350956079) (lf 69823350956079)) (node (lf 745557) (lf 9150566950839874437184) (lf 745557) (lf 745557)) (node (lf 3326235) (lf 1044925283435839508) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000375941) (lf 3342681) (lf 7969786161343779700768) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 109956800512024) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878448541828) (lf 981894675969933364) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029808136231) (lf 1117012562409111636) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473613) (lf 85765396856843) (lf 7969885243834116915238) (lf 3288473613)) (node (lf 7449468967) (lf 1035913683047710748) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 8412616117599299239990) (lf 112713566560397) (lf 112713566560397)) (node (lf 24696717360) (lf 1103478676735262756) (lf 24696717360) (lf 24696717360))) (node (node (lf 1261056276323049492) (lf 918836583665713163) (lf 7969930293024530235454) (lf 1261056276323049492)) (node (lf 105015642841239) (lf 9150566931048665137180) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232775720983) (lf 1035930175722405946) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018081) (lf 828753600296828940) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966579351) (lf 900805692213133336) (lf 14966579351) (lf 14966579351)) (node (lf 864796144299327646) (lf 8265060173910305767468) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 105784551419033653416149022) (lf 8412634141893413404744) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195179) (lf 972878684514615316) (lf 3195179) (lf 3195179)))) (node (node (node (lf 106507) (lf 3408231) (lf 828755800930730020) (lf 106507)) (node (lf 32438747504683) (lf 123151745450008) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933703852101) (lf 123151745450036) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076870068535266394310) (lf 1026943867054456918) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1543675923) (lf 1008892084880637963) (lf 972878686393663536) (lf 1543675923)) (node (lf 4362477615) (lf 837755298235498524) (lf 4362477615) (lf 4362477615)) (node (lf 7449731147) (lf 100064014532662) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 16443572408) (lf 1728691) (lf 1728691))) (node (node (lf 6862900449933387776138) (lf 1035933474257109003) (lf 1044957173836922968) (lf 6862900449933387776138)) (node (lf 136352328261814) (lf 918828887084269612) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426882073) (lf 7527172407557188288576) (lf 66526426882073) (lf 66526426882073)) (node (lf 3547567) (lf 7453367388276404027404) (lf 3547567) (lf 3547567))) (node (node (lf 123705863954589) (lf 94563637493784) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744801) (lf 8265123224305089069100) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332689952801) (lf 109959619199048) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 1044953870738587668) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 882806692101259286) (lf 286731)) (node (lf 15235063971) (lf 8456142872) (lf 15235063971) (lf 15235063971)) (node (lf 14161584323) (lf 1008906378532012084) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 112158642438220) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552835717) (lf 3539321) (lf 7674701308757696561188) (lf 112711552835717)) (node (lf 11068262641749675245580) (lf 1117018059967332376) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 15638143177) (lf 1035953265466703924) (lf 15638143177) (lf 15638143177)) (node (lf 16040681643) (lf 9150612004428334268512) (lf 16040681643) (lf 16040681643))) (node (node (lf 46732801122309) (lf 1035922479140667403) (lf 891820490707484740) (lf 46732801122309)) (node (lf 3959873587) (lf 8043681221830785957916) (lf 3959873587) (lf 3959873587)) (node (lf 5436416017) (lf 864793388808405050) (lf 5436416017) (lf 5436416017)) (node (lf 206716307161176) (lf 7305577262904345001996) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 88521223348365) (lf 1117004865827602443) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685107373) (lf 7379535393577343860780) (lf 12685107373) (lf 12685107373)) (node (lf 6376087579) (lf 1026926274868314176) (lf 6376087579) (lf 6376087579)) (node (lf 3211543) (lf 828750302298767380) (lf 3211543) (lf 3211543)))) (node (node (node (lf 873787397950750852) (lf 3244369) (lf 7231862351899992031258) (lf 873787397950750852)) (node (lf 125905692565667) (lf 1035930175722176536) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115943860034904068) (lf 918839882200645684) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 128108474425509) (lf 9150621000632472748108) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1302673) (lf 3489857543) (lf 909828290939273254) (lf 1302673)) (node (lf 8707709976289488486540) (lf 9150359765465805717532) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388921925) (lf 7527136373262611120182) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 134702523645972) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546408279781031942) (lf 126450682724363) (lf 127557845844056) (lf 84023517546408279781031942)) (node (lf 11437512780695877238806) (lf 1026906483659014172) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839167571) (lf 8265060181606887161914) (lf 5839167571) (lf 5839167571)) (node (lf 2105589) (lf 7231817308207136849932) (lf 2105589) (lf 2105589))) (node (node (lf 6375596059) (lf 1035951066443415563) (lf 6375596059) (lf 6375596059)) (node (lf 69823216672815) (lf 864785694911365164) (lf 69823216672815) (lf 69823216672815)) (node (lf 794701) (lf 9150593972437638709312) (lf 794701) (lf 794701)) (node (lf 3277089) (lf 7305658332095684329492) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3211615) (lf 891813892027105312) (lf 13221666949)) (node (lf 127005875364007) (lf 1026930672914726936) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 1117002666804314164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 1117015860944044116) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 5436219409) (lf 837755296490422283) (lf 7231916403891613597738) (lf 5436219409)) (node (lf 12819243183) (lf 7084369465202851627036) (lf 12819243183) (lf 12819243183)) (node (lf 1062963875027697860) (lf 918834385179476022) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811059) (lf 1103500666968145956) (lf 811059) (lf 811059))) (node (node (lf 85232590831888008332066826) (lf 1026922976333217803) (lf 1044957172092092478) (lf 85232590831888008332066826)) (node (lf 135802505322647) (lf 9150593952646429409308) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151174) (lf 9150566947541339553850) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 1044928581433901068) (lf 3162371) (lf 3162371))) (node (node (lf 35736342732825) (lf 981870486713761816) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581121) (lf 94563772039212) (lf 1581121) (lf 1581121)) (node (lf 123710025195679) (lf 109956934828104) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375405) (lf 7231979442191768993812) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1155211) (lf 3285391) (lf 828759099465662500) (lf 1155211)) (node (lf 102816082665643) (lf 8456405016) (lf 102816082665643) (lf 102816082665643)) (node (lf 128106595147973) (lf 8456405044) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1035953265466703958) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 1116978477548142603) (lf 1044939578966261808) (lf 10134659219)) (node (lf 4362477613) (lf 8412553052910864777244) (lf 4362477613) (lf 4362477613)) (node (lf 14027448523) (lf 100064014549046) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 1103500669920936016) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 918844280247222283) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629418) (lf 1008900880973856812) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526426865737) (lf 8265042170506912530496) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 7969903243938975268876) (lf 3244301) (lf 3244301))) (node (node (lf 123708011454621) (lf 1026915279751708696) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115288670369) (lf 8412724198492798189612) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332287299617) (lf 981894678385999944) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391803) (lf 6125039690877872898070) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 7231979443291280621590) (lf 548899)) (node (lf 12013887651) (lf 100061195714584) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 864793387331960884) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 112158642454604) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046280383705464964) (lf 3359103) (lf 1044942876695887908) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 136347898544152) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175202411205714526218) (lf 126452293746740) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 130857723052202) (lf 1117015861346893920) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10470203538) (lf 102258474123275) (lf 1071964475802632260) (lf 10470203538)) (node (lf 12550824099) (lf 9150485866255372320796) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 8486367067296275890234) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303956300009) (lf 8191020978444014092300) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 720662262378037388) (lf 125351037141003) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12684992669) (lf 8412553061706957799468) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 1008911876090413120) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 6125057704176870785044) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3473749) (lf 6493992592248802672672) (lf 4630618117)) (node (lf 1026915284114751620) (lf 918839882200645656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840344261) (lf 1008911876090232884) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474179749) (lf 123151745466452) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1433739) (lf 102263909990424) (lf 127555698212902) (lf 1433739)) (node (lf 3288719403) (lf 864776894657495068) (lf 3288719403) (lf 3288719403)) (node (lf 5167996941) (lf 8265006136212335362102) (lf 5167996941) (lf 5167996941)) (node (lf 16040911055) (lf 1103500665894404116) (lf 16040911055) (lf 16040911055))) (node (node (lf 12215050386) (lf 8456142859) (lf 130857454469230) (lf 12215050386)) (node (lf 101717107957911) (lf 981870486714236956) (lf 101717107957911) (lf 101717107957911)) (node (lf 119860928987282) (lf 918836587021303866) (lf 119860928987282) (lf 119860928987282)) (node (lf 2007229) (lf 1044919785340747788) (lf 2007229) (lf 2007229))) (node (node (lf 10805829787) (lf 1117019159478976523) (lf 10805829787) (lf 10805829787)) (node (lf 106115691405495) (lf 8043681230626878980140) (lf 106115691405495) (lf 106115691405495)) (node (lf 630813) (lf 1026926276613275712) (lf 630813) (lf 630813)) (node (lf 3260711) (lf 828759098391920660) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3342687) (lf 7231979448788838760480) (lf 581639)) (node (lf 126456052433063) (lf 112155823800344) (lf 126456052433063) (lf 126456052433063)) (node (lf 1035941177416278210) (lf 981896874993221684) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 131407277777095) (lf 125352782102612) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14026940557) (lf 900805696709787676) (lf 972878685991010346) (lf 14026940557)) (node (lf 16040452267) (lf 819740899860201500) (lf 16040452267) (lf 16040452267)) (node (lf 1062963875027648652) (lf 8412634131997808754742) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007267) (lf 1103478677137915946) (lf 2007267) (lf 2007267))) (node (node (lf 120407194837147) (lf 900825487919087680) (lf 8781560015069509140550) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 1026906485403975708) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 9150593969139103825978) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227907) (lf 882806691430170636) (lf 3227907) (lf 3227907))) (node (node (lf 35736342700049) (lf 1116978477548142616) (lf 35736342700049) (lf 35736342700049)) (node (lf 175926222913568) (lf 1035922479140995116) (lf 175926222913568) (lf 175926222913568)) (node (lf 1008928926708908190) (lf 1035937872303784008) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522861) (lf 1044939577087213588) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1155085) (lf 3441009) (lf 7674638258362913259556) (lf 1155085)) (node (lf 12550774955) (lf 136347495612440) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 126450683002932) (lf 14027399367) (lf 14027399367)) (node (lf 136904835915977) (lf 126452293746774) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403111059) (lf 94561490010123) (lf 1044946176036126768) (lf 10403111059)) (node (lf 4362477585) (lf 7527136358968959959068) (lf 4362477585) (lf 4362477585)) (node (lf 13893198023) (lf 9150566945342316298294) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 134705745477726) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 109956934729739) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584834533905444192282) (lf 94566456131628) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332287234073) (lf 900825487046672448) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162383) (lf 6051207677487115059220) (lf 3162383) (lf 3162383))) (node (node (lf 1008911880453079196) (lf 100059182432280) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7121298999747529801888) (lf 8486529189186280128556) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345490641) (lf 8486529204579442917448) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309887) (lf 7010501420816051503126) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 1044939577221431318) (lf 1335429)) (node (lf 3557072931) (lf 1116992771199516696) (lf 3557072931) (lf 3557072931)) (node (lf 55531042021443) (lf 102260353220660) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859779) (lf 981896877409255500) (lf 1859779) (lf 1859779))) (node (node (lf 385041) (lf 3473791) (lf 1044949473765752868) (lf 385041)) (node (lf 103915460059277) (lf 7084324429206577840156) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410282221763) (lf 7527109351664846848054) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941709) (lf 1117019159881777254) (lf 1941709) (lf 1941709))) (node (node (lf 1237015) (lf 109955995041799) (lf 1071965575314260038) (lf 1237015)) (node (lf 169328347856916) (lf 8265060165114212745244) (lf 169328347856916) (lf 169328347856916)) (node (lf 123709085524113) (lf 900822185827434554) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303956185305) (lf 7010438364923710062604) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 846764701413179532) (lf 123151745466379) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 69823350956091) (lf 7527136367765052981292) (lf 69823350956091) (lf 69823350956091)) (node (lf 122060489244826) (lf 105561572687936) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195163) (lf 7231862348601457147924) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155205) (lf 3490135) (lf 7010555469509138186272) (lf 1155205)) (node (lf 1368103) (lf 1035933474257109016) (lf 1368103) (lf 1368103)) (node (lf 1026932878649893058) (lf 105561572507700) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9003056068993060733092) (lf 8456421460) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1695919) (lf 5637341195) (lf 7674701309857208188966) (lf 1695919)) (node (lf 3154468903) (lf 85767678754844) (lf 3154468903) (lf 3154468903)) (node (lf 5167947789) (lf 7527172402059630149686) (lf 5167947789) (lf 5167947789)) (node (lf 24696963152) (lf 1103472078725873686) (lf 24696963152) (lf 24696963152))) (node (node (lf 48929945346069) (lf 100064886947894) (lf 1044942878440718398) (lf 48929945346069)) (node (lf 101717107859607) (lf 85770363387932) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 1026922976333430842) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563640414) (lf 6493992581253686394892) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10671579287) (lf 85765396856856) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309487) (lf 9150485875051465343020) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701915) (lf 918844280784126024) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424553) (lf 855785094202769428) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1638532) (lf 3424613) (lf 1044949473497317408) (lf 1638532)) (node (lf 19864535076) (lf 1117004865827602456) (lf 19864535076) (lf 19864535076)) (node (lf 1646665) (lf 1117004865827602484) (lf 1646665) (lf 1646665)) (node (lf 131407143526567) (lf 1026940568519524438) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879587985) (lf 85767678558219) (lf 855785096081817648) (lf 11879587985)) (node (lf 1450033) (lf 819740902544556060) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 1008906378532257846) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 134703329247300) (lf 2023635) (lf 2023635))) (node (node (lf 102815008776339) (lf 105558753935371) (lf 1044949476315889738) (lf 102815008776339)) (node (lf 12886417590) (lf 819749693805723692) (lf 12886417590) (lf 12886417590)) (node (lf 66526963769431) (lf 1026922978078392378) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 1071957875780075532) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919820304) (lf 837764092583575576) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691389089) (lf 1026915279752052780) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510338129) (lf 1008916274136924232) (lf 6510338129) (lf 6510338129)) (node (lf 3473717) (lf 1044943975133790228) (lf 3473717) (lf 3473717)))) (node (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 882806693040783396) (lf 81000834017446539126980612)) (node (lf 6862972516324592599178) (lf 1035947767908483096) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119311039013061) (lf 1026940568519524404) (lf 119311039013061) (lf 119311039013061)) (node (lf 128108541542600) (lf 9150593986731289870426) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161240211) (lf 864785690750451723) (lf 8781623053369664536624) (lf 14161240211)) (node (lf 105564995961004) (lf 8265006121918684200988) (lf 105564995961004) (lf 105564995961004)) (node (lf 16040714439) (lf 1008906380545622070) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 5903624713299868942348) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214830101) (lf 1117002668079775816) (lf 2214830101) (lf 2214830101)) (node (lf 105015911211163) (lf 7527091331768779194412) (lf 105015911211163) (lf 105015911211163)) (node (lf 103971162662587912732344344) (lf 8265060184905422045248) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293455) (lf 828744804740546580) (lf 3293455) (lf 3293455))) (node (node (lf 2617548835) (lf 112155286732824) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933327044768) (lf 1116987274044571692) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345441441) (lf 1035937873914544200) (lf 141302345441441) (lf 141302345441441)) (node (lf 3440961) (lf 828759098526138390) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p40067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bee23e805ca5f3038c27880c0a5ef038c97ac4f301814bce00f8058a4b3496403f4ae1959a0e945704133826600748de4063808a018a978c2d106091e264378788a5df0f440ed52ed80d649b2975c87d100a200c1eb52e98f3e204a973c4ad0a494a6e94d831ca5cb4a9c0f052e388121262970c0e325bd20964498824a5bf01cc16580c0a48f02ac9238128a5bb035496dc2cd01814b560d6806925a94b6605980bf06014b5e28085daa5ab03b4193926ca5a702cc18247818f0202aa968c0af01760c023bbc77701554b3e2058440a59b02ec18247cb90aa1f2a965c0ef2593071c09a52c78212041c60e480b9102202a962c2392587082c15752c1837204d240dc7f910354afe1ee8304a43b49fc90e9278a4b3496405552bd80920a7495dc20b04651de63bc80aaa35702ac28891ab0eed09a61b68268a57316f474852b7859e0f22952c0bb25494ad60358268a56749fc958c25d0f82222a3edc8950fb54abe17483d6a55b0e7c1e952ab90061c54402888ea553226c3f7c8950fdd4a9e3c887ac8f9321bc3e452a5815e0c12951c04123794a86186921ea53f01048f2529d861a0c7c94dc7e3100a223c93f529981be0c1294bc8330ff21dd294ac4f12527102c22a5291809a04623b9c7cb10aa1dca947c8870ffd4a361cf923ea517221493f5289859a0942943c7df0f8321ec3e05285815e493a941c0ef026d4a061669230a4ff1bc43884849912a2122450c2f307a5221e44488868eff1dfc055483f907e21644504835912a20d293ec30d063d48461e987eda4221fb293dc6fb0b821d0a93cc30d063949de0e083cca4eb0c3c1d58370912f226444b92208ed30c343b4527389ea0302938c5010bad495e0689256a4d70824119423d838a08f291fc30d24d51f1e13580ab247e1f1a3e2c8910f89478e02191e2a4df080c32382468f6b22043da526d80a602ac923812ea4d70c749028370a4d322643f65267863a499690e87108fb71f6c18e476d91261db2931d17b10b54986313923b8da648ec42d525f91261f1a92ec1ef0801496e0d18173015601f492cc77711221daa92bc06f007e024a92ac03f008206723afc81b01561d7c3c0477b8ef602aa929c4050156113c3bd8815910220523dcc7b910aa2062928c4090a96114a8dcc0432371493e0208058a49b01d4925c4ef0181492692380aaa48b4914055479191021e42923c79111021dea922c77d23ae049a3c6c8910f191d460298750a48721bc3d1479f91261e7a920c4f90bb520464488810a47f224c3bc523787c60f223acc7a903b91d5605592370f5105ae038816a8ea303b405587770ef21dec3a887550eb21ea43cf879103ba053c2de81288f6f034402c47938f2621bc3db523d8f561e164498784a477226443f475d8eba1ee211ec33b026508d611a801f047948e6243805e82db01c407b816ca46f22443bb5235815e02c41e6523385b248c61048250a45f227c43cc6c10ec71d8c43c522d8b761822915c6f124321d02914c40b08b1489e010802d0465468602291a0a2fb036c18047eb80e205b21e3c6f122f90f161e380bb07891d9e3b387ea8ed30dc43f6876911061c42902d2050fd9085610982150dd147de1ca91f6a44b482c90cd219112d488e04384d6a4431bc43a151ffa3fe1fb290fc31f243b221490dc8950fb51d8644387610ffe0f4a90cc76911061c4a90bc2df07a5153e37f844b0a9d485638386eb0e920d743945213a3a600ba908c7690ff5483e105920d809208da905c6fd0e8548261ea832d0ff61f9644c87e48fbb1f741ea87610ffd481e44b920591321f62901cbef0b5a2f52900c12306591e6e185824506551d963b2879aa3ff226444151fd83de182a41ec899107947ee44487dca3f3021c0f6819aa3ef07ac043819aa3eb1b5c8c851f385aa09fa17bc2f703ae0f5a8f8c69f23df128c267452b8e7e1afc44b889910e5148629080b30a5547b637e83a5065547ae00e802b088147a6106820b0711479e105829b04fd479606d8058a3c7123c02f51a78826469a396c7470e5947861c78388a3bf0e4c39d51dd816602f40fa405b81b2016a8edc0070006000426e84650a92113409491d9902e475e43787928ca3194432d86e8a3ab02e401751d3841a083c37451d189ee11528e7c7250e0a11728e6c0e10916016a8e5c0d9037207ca8e4c5010181471e07a8536a38b06f42e951c38e0a1caa8e0c02b023546fe06c81b903e946f606c8058a3770364243805a909b224442641fb81de04520fbc1fb015e07da8dcc48d00b946de375872ca36b17e48d9c4f30a5146c606d805ca35f122402e430381be0c0a8d6c0df07de0c128d5c891105546a616886baa34f01d427b84aaa34b180439d45f78bee1cea8cfc74b0e75175603a840d233d17462ea80bd0ba1466e278919aa34713c423b8456a3430374241805aa33f130427784aaa33b13c423b8454a33711dc29451978d4e465a8cccf1f02823d8a8cbc6d9232b0e5c39d51938db246461ca873aa31f084413f518d8e22189c8c5c88510bb225442e51898db2461e353873aa30b023439987310a3a07b426b9183809e067a8c0c5170a3e03028bfc6f10ce21aa48bec7110e82220c8bdc899112d45e637a85670e2545de07f8168a2eb1bdc389517385de1b1a8b8c30f073a0dba8b7c21105a609628b6c2ef0519) (q (ReplayFast.packedGroup 6 0x184c251859d283e1a4aa10c74b0c05507e354941d8b761cfaa0dc30b074a0cb2a0cc6e30c7a18ec028840f088125f64be94178a3247c2a02d4051332156c4d054158fe247ec93e541384ee4782a08c08909a5503e309869292870e6c4dc839102ba0e1436d83110e76250c3a583a512cd4f66034806b27b150360f783faa817128c2ce540982ba167aa03c617005d50164dc94038de21c4aa00c2d507914ffe3ad882ca7fb1bb499353fb8c260244399873104ee1a641588f27094208c411793f982b200ba9fbc6170c2a00ba9fad3df135d4fce1758290a7e30e3c39d53ef83da079c06053eda7ce26329f5c06700d60e541cb8967121e4fa61778290a7cf16cc4cc53e587360f529f1c2770d294f8625189a6a7bf16b44cc53dd872225429edc27707054f6649793d7861a0dd29eac22505250dde18783ab06ed4f4e16a837f24ed4f4603684e70eed4f3e03780d301814f3600e8232a797102c2368454a793076c9af807aa78f012c04a43b586da0ed29e2c04d04714f0e3b68812a783014c2a5886923b204ba9dfc03300a603149de88610f1a1daa9dec17d00f54eee3768238a773186434953b785760f443bf83ff07654ed601f8094a76706fc07b8166a7631a9c26a53af8b2e45da9d6c0b30c324cd29d5c07b26be07729d4c0db235f01148d751cf857e080c8e753a7819200dc25d807ea6ab1a749aa53a582ce05ac07f859ca747011c08c53a1891601829cfc0af06014e760e28134a737038c18053238c424c8a9ccc58d0ba54e5e27985d8a59b4b340f94417882e10543745395859e0f749c45393882211021f6c3f507da1cea9c8c4f108ad4e3e279848b0a514e368de81b92717007409a538981c60c129c3c4df0eed4e160e280c090bf013408d885e87d30fa439d5383838e04ea9c0c69f0d3108f611e937f803a01629bec6130c754dc61e483cb07224dc217ec2d105f94dee05d81f2a6f3038c2925377859e4a629bac36d05821e743e29373002609b29b9c36d035a05329b8c31107114dbe1dd80c0a6db0b3c0e492f6a6d707248e453698d764d9e30c8698a6cb17bc2885363880a1132994c1c526514d860ee807d26bf1db43d5535d882211129adc50126694d6627e845ca3930b748e4535789fa116a9aac6130d314d4e3c3876ea6a3102c27e8454a69f00a408c534d861a0dba9a5c4bb00f94d2606e8058a68f111435184d2a68b13c422a5343863a486c9a0c7fd07a54cfe2f781dca67b04a48eb8018a677168c2ed43e187c21cea99cc75b095a10b2953c5e50a8e07749538128a66f152c09747598eee1d6299ac2dd0d754cce29f8110a66347a4119532f86d60f0a8e9d1d304754cb60218058a623101422742ad8d420aaa154c2ad0e720aa2971c2dd07914b5634f873a823700a408d526f8c6e08d292dc0d70996025a92cc40b0889494635082aea39f01ec3b9826a9133200c1ea44118822103c374489585ba0f2a449c32b11231f943ec488981de4a1409a488181de04d21acc7230d010d461a886e106b11ee63dc844e8ea306bc3a8487f80ce49623b4c6f70ed121ee062925a84d301ac134487180da4b8a437c2c525a921ae02b926e90d3139492848658dd6473a430c1a52621217e0268232829b01a40a6407f80ce01fa135c06b04d5053e034814e82a301a40a8444f80ae113a03dc06700f5125e0368496889b015c226445380ae114a228c05708a1091e02a8246825f014c097412980a604a2095c053025504b6029812c824f014c093449580da125203ec06700f90206033808084db01ac136449980da126242cc88910d1207e444881e8fd322243f447bf91121efa3ccc8890f312116444885e8fa322543e8475791021d5a411c88110891e1e44087868eef22443bb474f91221d3a402c8911045200e40288028feb20143fa47e3900a1f8a3ebc8050fad1f0e40287c29073216441c485790f621aa410c87b1041215643d88608da7226436947f9913221922dcc7f90b71214e3fc8856908f1fe442348338ff220ca407c7f9101d212e42a8870901321bc42947af90de1eba3a9c8930ea51d6e44988088da721fc36945b9909616e200cc75b00311d5e3ab80188ea71d4c00c474f8e9e0062995c36d035a0b041d9532583464c928f9c07323e51cb6375872ca3871bac8e151e780e6479a8cdc0dd233546d607091b4895701d4255409b80de026a04bc06f012d18f6376863c84ff01cc13f518f80e6463a392c6eb0e4902560378094812701bc049409980de026231dc6ed0c75190e37686428c7f1bb431f46418dda1902393c6eb0e4d1cae375872a8e531bac394517780e245da0b4c07102d1059e0388166a3a3104c8e851b1808646c28dcc0dd237146ee02291baa6530b7493953278d461cea992c06901d205c40a653238c3e00ba990c74d0e754c7e3ef87d590f61f52099c1b90265461e3a58393230d4c762fe81f6a637063c023811ca63306f42fa81f4a62f17d40fb5315837a176a3fbc5f5037a17623e4d1dd0bb11e8e3e487a287ff21543fb43f787fe1ccc1fb48298ff220a23cec8910f394c4e27a84d2a623039c09e8126a61f0354182530d80e2070c97b530b83720302984c20904714c1e1048236a60b02bc05985daa607010c8f25301808601723bec4fd0ce102ae3be80aaa5ff00fc8de47b7807e1eda97ec0432379) (ReplayFast.packedGroup 6 0x3149a95529851201faa93c6110c7554962e388530f2d548e40183d287d30fc41f446498d561922a90c6ab074a5122a8fd21f0e21547611683232a3749943165519912e49faa8bc141034a0782a36c15d06220e12103d46d24f9081610382050da5545640b881523ae1dec0068128aa27184431e55118d061a04308864090f701a443d550f8c1e1892337d21b064519ae33786dd0cd540ae0d2902aa6a705f49a9550d8de21cfaa85c4a30d255426353809109ad541e1cf9220aa0b0e441e4550388121252a80c7db110953fe1139278a5434a8438a54fd845a18b29a9c07d26a60442a7dc7dd24f953961c894e4a90f1c1c1ae9486a6870c2c9a154f9a43653de3fe94f585e60f5aa79c22729e326c4a77d265063944d61238793025d07d60fc839503e9446e88d8647226953b6355873ea9d70e9490594e987a6539e40188a2a4c30e5c93054e582ba0662a71d21b063d53861c683fca9bf184433654618e6e5182a6ec48f00c1536e02c801f04a1536634786910ccd48260d581ad2411535e07e80f3033153561c78384a9a706fc09a54d1880a118c22654cf807e52ca91cc0452471533627f8456a9971adc30c8666a993131ca63c40d0955165e2cb87eaa98b0854128477386da0a14a62814d0006004c3b954c58f4a490c3e5877104d2001403d54c387221ceaa60c59102a11dce15b8772a97f06ac076812ea97b034c0c380928837106c37454bb815a1034027802ea9730afc12354b7809e111aa5ac0fb027552ce068805ca96307c428e8608a95f0e5c0cd819f01e21faaa56c13506b54f661c693d8a3bf477ca5689d302162cbaa56c107021a29a28efca09158a04246344fa19f423e942a48f76931b0e3439d483b8e96477a366c04100bd18ae212883b0a861b34368862b24ca0c7a41dc837107621543f1898ca9571b2c38854a9837650baa53c8750d8d529639c94a3833606640238096934f184c9aa89a70d25528625184d4a9071844a41549f8c7a18ec028890ea93b184c1388694a9371cc424e84d2a9330e5c3538091055d525e219843b005d525611282e90529524e1d283d4a6cf01d40399366a9230fe4a47c2df0d81523610e8626a917211443b5489848a42daa43c7490e4d521686c8f5d050a43a29a3c07500de009c00d934709a1520e33a863aa9030a247a6547f844a18b2a3ec5090d7d51ee03a80710b4151e628c860aa8ef45ec3a0547180ea01cc9aa806f004e006c34f9470a8eb1aec34d54738d521d027c4cf8f1f1205cc784547189aa134c28c8444a8df0c7ca36c7e3111e1c4aa35c39328d31bb4352873aa8c701bc03982af05521a94a2f52678c4e499642a87de9ef70c2c083831e9eeb0c2c18f48c1872a01bc03888c09323088c49fc30b24cd23961d583c691c3499493c48dd910e1c42460c1ef033515462a88395115701bc011801b00e204640ce4551907a154446685b5127d20f641e88ab1166043446048ab8212041c492483d9156232408588dc8aa301d403889910b6a169c46888ab11922394187831f0b4616843ec852d11c216ec41e8703024615742a849918046006c089946300e601c4460894b124a0c3c18f87d90fca26443818123065a3dec1b68f74a8cf1c0c90054658fc620eaa31c0b5004604ea327c64f0dd151869dd82b0a8bf006c0128238a8bb14a4269545b821a2462a2cc0b7015a0c02a2bc2d30422094aa2ac04b012d085e10b82190dd1514e03582b70efd514610482528e9f01540ff874ea89f191c228544d808e512e06a8299012d512637c8740a88f037c0dd80c0a88b06f4060544385960c02a20c4f10a490a5e1658297287f082c13f4897912e220aa1ec62d23161c42a1dc4b3095e3c32a1cc6c1286f1d8c44543318d361a7c255432986521b2c1985435896601f2a19c59109291dce142807b0ee64ad2a18d2430ee201f2999c03b266550be03982d5018150b68d3942b8d3e1a52a14c2d904a1509e07380ed1df91336205804b099a025c3528446a48f014c923540580a200ba9fac61b27db1c2437453eb85f60e4c3538089055d026e32086a30d4a026a9f3c2b704020a0c13553e1817e02cc129801f00b94f7e0df80f70275266627b8998a4930694924812c860f0dfc8f942ff860e02c417f53dda3f61ffa9ecc3b706220e0a912c3ab24494986048819ea3cf0b3c1e649b7936e10024dcc6ab0d8126de9b6860a9363183c31349a18c9625463fc885a925f183c930411d8e921cea08bc11d003a045a476d3d911da26dc49786eb12a2268439d49af85aa0f2a4a8c69f27d924be034806b072224bc4a8830d06ea1fcc3ea93ea934f0b5c8f349a18e8e4fd24ccc41308ad263619084498d9e18aa21fc43f004211224bec0d7012d250e02584c7121f103422048ed91da2214a0248eda7ea4fb447689988b27170c2c948ed921e26c434f85a7134e128c476841d084a25f2476c90f136226e437880690b4e269c4d0855b0e1e220c8bd87ef10ba01ac31285b50c1a1b3c476869306ea1aa44a889430e81243ea0288850fa21fbc9ef89af27ce243c4c64967883a47c2487c69d0dda243c39d896727b323b42da899892cf4f649ee490f937201a4035874b12ce509448793e112a24fee1cf8372a7c30194034806700d64fec13b88ed26aa16ac9f0542580ce01ac9f45423812205740ce541f8de2))) (q (ReplayFast.packedGroup 6 0x597ab45c8552b155a261139342968316d45a056878b4e16cc70d56858b4e16cc62b4b418b4e16b45a056838b4e16cc70f568180a21112b3fc5c31ccd59f62d385ad18f938662d385b30b5a3862b3dc5a70b5a3a02736c55b1cd959e60108058acef042450754db81b6536ab3ac25b1e0559ce00f9288ace3170439f566f8e0e0d741a94adb8b5a2b6ab36c7f911054f960e593e4acd7183c379918ca80f190c31e843d280d485e1cd9216acd3499419156678ffe1e640a356658ab615bc6ef56638b361ba2b1bc10b138d1126191831d0a8211228bad63722e9540618595010e2559561c8815d2ca959869ee8322acbf072c1eb565d8de61c42b2dc22d2cb30c2c18e559f8722567a20dc4190835595e1c6811cacab167c36c873aaca70e3418883b707092c7e58f9653163616bc59656538b6216dc7034b1f8b6616b42da8b1eaca3012404a564f966616dc706564d9af216dc57c564b86165912b24c2df0555591e2778602abff0e94aff5645843a0c72b21c53502ca167ab20c227136158fe8a3914308c244f2248c045092158f605f83ca91332264451563b8de21be474c5639a3c20e0c0e08168ac6f0c2ca805635811e0abab19c1d5039e2a12b18d5ed0e25570eae18b00ac5f02f41e5562d8b82397ab15c393023958a6a888642ac4f0b54b12c1c10791588e0a493d6ac4300ac0108118ac3f00a43f5561d8b4a3632b0dc51b01815866085831eac2f0e6c3a156158dd61d1c39d56138dfa0e943a05611820605240ce560f82aa066ab06c5030d7d4816902934ca3ff0e7c93f91ff2699086610c820b0c79582ea7695bfab7e2272b04d2070e81581e21b9482ac0b1aac9155603837e03dc0b45601aa021c52affc7dd1ee957f64428710abeb19cc30895f4abf7043419155278ce6549aa76c6f929d957e64d886c12bef096c32555f58e0a199aaf9d1fb064557c661683a5180957be086810b13b157062b695c0a5574aac1eb55ed8cde2212af5c5c31cd157a61cd9518abcf043408589c4abcb014411c55e3a7ba0f5aaf0c0210471577e36a873aabbb06dc1fe55db85f60aca08ec6eb0239576605d81f8abaf4f5c9029278912f225c3894d5d873e3572aeac5190b06180aae9c4370c81574602884d6ab9f146c21c84d6a43f156c185810d243e45d2ae6c6f10df631e27e6c43d046219027e4cfbf1f9a1cf47e455bf910e49fa75cc6fd074a56fa758ceb91d621cf475e55cb8d565122ae4c43d09ad49260299248ab8f042c08689d0ab8b0b2c18255c383a228f2a32d465064515a62b4856b0aae3792ae0c5690aae2922adfc2452a9956f62af8a62ab774aa43a055b98d562392adbc6f10dee3052adac56b0aae31e2ad9c3611dc91dce15d8772a44b1bf491253ab818a4eaaa0fc69f283d4a9e0d492a68ebf13a43af407b819601eaa95c0c52a55518639a94608c931be432455b181b201829e0c1b327810ed616083b4a39301bc8e455af8d42553aa94c0352a51536e16694da934f1ce44d354c1835e5302a27c4eb289d4d2e064934aa88f0b3ca2353bd80664ef22c9c5310b25508e1c8942284d30b0413455ad89c621c2435c2c310d521a602b8868ab03084cac0555d89b65572aaac1c32aa956ae0e1953aaa5f00cca9755a985a246b2a4ec6a12939569e07b94d2ab4b0e9490555a383922252a07c0db047921860298860a5f7036c97d53af8d3a503a2cbc1c30b2d48360e193aea31f0b4c8c751e9a3d24832ad0c15d0b41567e0ae959d8b3e1b9c1c4559b80d201ac9eb55998a02565e16b80c0ab2b08b4149559383de1822ac8c31106a5563e1138626ab1b5644ac7958cab2324842d98922ab1f1a9c17588f6ab1b1a8434e869f2b1a23dc496958f12415636033806b2b19563e3e9884528fe109c491558d8d421a7447b892d044a0a3aac5c225136156261668256ab0f089412fc25f1362561642e87bcab0700a400e8238ab030cd412a557f84120952abec4ab26a955ee309869d0c790cc61988694aaf31b1ca1b8714a4d7010c935557781ae0262a5cc203297155d62d385b52ae716cc58e55718dfe1bd437d8e9eaadf29942d589caaadb038c06f8604aad71c243088666aad3036c1825567989637540868b12aacb18b4ab1d48b0d81165e07f8596a39303448e454b3807e1234a5955618916533a9dac0d1276907ee02081faaabf082c11b52198de24862aaec407095e1252aadc3cd07960e341c454cd8cae5332aacc0ff0b361faaaabc0d929b9555627c85990bad554e34f861f09421a4aaa8d5511532089c556555184460894562554f84ee0aaaaa6c6ab0e8222743f4885906561b3c32549a18c1e26c435589a0a7ff0b34129475b8096024a2b0c467097600dc06484dd080a1584a688813102a1d6c417842b0ada14422b0c467097600dc064855d0ac210ac9ff8510aa9715742b085671c9d1d7e03480570a8a06bc3af94d08243101426e84bb006e4e9c43f876f02422054226554981b65372aa3c06100be02ccaa2c02108a901ee0be807aaa87061c04a5219a4321cfaa95c0332a5555060bf81dcaa7f1d8438a553d8be24e62a9dc59902d14ad695a87cb28a54f2606293c8aa731b7c373835aaa6f06cca9ac54b025154ce260844080f70a2403d419383261ceaa98c76d00f554be0be80c500f954b63c387a0aa5705f49b053538066) (q (ReplayFast.packedGroup 6 0xe946055785af0a5f02ab6d56d0b7656fcb4d550184ee184c35086952f621bb434c84fb09561064206863b2f760e5cbdb96e90612190410e807509260abc04297bd04ee0e5ca8097b8add30e5c8f0838302aa2252a80c5550d5254041c3839b078e169cbe155018aaa1c544428849029205542d380c10d725ba4be1859318c6540466d57c3ac0231babdcc5550d5209dc1cb97b9018205548f0838706120e6c1e397c0af73155438a888524360b741c183092f7216cc18e8c64af83580464257bd8d525ef41c38155030e030435c96e90e22220c8bd91b90c0a16eca86969aaf7f1f143d457bd85ba4dac99a93ef0c0a19d429257bb84ee0e5c18893f5266a0e0abdcd60118ad5ede38697b10d421bb43a693f0af63184c35082770d2a1a6403a97b92f6e09dc30986a10d321a5427d97af2f6201d47e684a12db94dbe1dc936eaf735ebc1cb815d2b3a4dac1c357b78dda5ecc70c57b582aa0e1abd9c6a110755ec603a839723c20e0c0aa83b901815ebe1cb808505f60ababd6d7af2f5a15c42ac8a78af5f38fc53785651bb528eebd897af0ae2156451d57b19b1235a42b28a38ad375a0cb4d57af946a15746b557ad9bce157452a579d85de45cc1eb85030396182abcdd79d2f3615c42ae8de4af5731442b18c7aaf53169c5f657a7874a0f1abd2c56f0af6298abd1d7a30ab615cc4f457a3979e159c4f357a19ad2158c6c444c389861ceabcfc5590ae2280abcece3d14da15946ec579b94a6156453b5799aa360c72248c49100b15e5e63085a919095e560ae85a2af27439c89286bd22615e4605880af07955e3e5fe822d19295e361128bca99a7169c2d98cd2af170b3c1e557898b4e3212bc3c3a507a55e16a1c9402af0708948b6576f884e5dbabc0c5bb0c095dfe3919096aefb14642c4577b85de5b3abbcd4e70e815dde38287470b065dd633b8724aee71d1c2c194789c3b38742d385a91c19387672385b31c395dc691d89b0aedf10946e55021a01e1c8c810576d8a3a1454060576b80ee067aa77d4ef0c4d5da60ae8384912f1bc444b57678b761682bb2c2ef22e617b41eb57638fa21ff2bb0c2eb04c55d7e74785ad1ca95d7694b8510a56b0adc95a4cf18b4e33c2badc265051929c62b9855b14e15d662d38e7aa8ef51dc4395757815620242e3567bacf639425f3c5a717cd5d56046819eac330c2cb0c575382920662ba8c5ad18dd5d3e1138b76ae9b1094707574b8b4a16b45e85749ab4a481e9039658ae8f1bec37e8c0aabe708b4af98292ae8b08b4a7e82930fae218aba1c5ad0b4a390aba0c1cb25d74bac363573f85de45ccb9ed72d07a55ceea4586c6ab0f0914ac3573981b2067ab9bd3dd063d5cd6122864aac37144cb0d5733844e0c2ca78573183324e8c0cd54c585b65312b97c63b00a208cab96c76310015cae1799578ae5303ec09b572785e62e72b92c6ab2de95c8e17586c0ae430bacabc571f8f0a204a63ecc7d0b5a16946324c7d98ce169c63e534f803e4d3ab8ed6fb2e37012c0ce5719a92e18eab8bc5a50b5a3922b8ac33907055b8eb7185a2935f0e244d78384ae271be46f157118fa2088c149570f85e61b02b86c2ef0d815c2e014802d0a6d389e72885b31c4d5c26175970785e62e9ab81c5ad2e055c1605985d8ae0716bc6294c5998ce16cc62c5701ae065c02adfd5bf2a195c0e2d685af1c195c0672785b31c495bfe44588570c955bf616d82509c831cc43214e118ab6384270cce191c815bee0cc819d01a6025ab7cc01f005a1102720ce410b5e169470253ed8dda18449f64dd39b7e16bc6e9476185de1d82ae4c6a3011a5722b7bc6fd0e815bd617596caad270bacb4956f385d60a32aa6c6fd2a995bc618586f7065559962d696649b4316b42d38da0a8bb01bc03a80ad01725172b76c0712dc159962d38e7e9beb056408c4575adba0e0a2b4cdf50ad215d4536954b1c7937d6b7696651be95bbe2d28e46addb38dc72785631ba519ae22a866aadd703849114df59bea156473556e98de21bdc3798d06adcf2a042d38a6cadcb04d41a856e389f21762639d6e3140e159c63956e38af2157c50156e1870a0e1c03996dcadbf01c403983868aeb15e42af857514915b7618b8319005d5b6e96c83fcadb30bbc1e956d7822248f40ee56d58ce61caab69c1eb07f95b46355852aad9f53a43a054ad876e0c44a5656cd84460c72b65d43924fd5b2635586bead8f19b433496c589fe1152b03c6a32c0d5b0e37686a329855b06b0983a529d1390672085a91c0d57ceaf987d2ad7f45b43ea880107a55af61119658ad77112c32456b7845a1bc4b5b56b985de08b49a156b7a4fe1f6e8c688850d9e1f6aa77c6cb29dd499693289b0ad6b19bc44d562d8b7e58b270dc5af0b4a386aaffc107039e57fab59d6b30b52169471256b39cfe16bc70e56b18b8616fc73556afad5e39fc2d58b4ead5f16942d88b46ad5b38842d48e7aad571bc437a8e64ad531bcc37a8e76ad4f02f40b456a58dca0e0ab51c1031ee9499e9338322ad430c441df8382ad3f5a7c59285af169d5a7e2db85b11c495a76b4e8c590b6e2b0ab4ec5af0b622aeab4dce490b52383ab4cc6eb06221c1c374569799ba169466f569597a216945e9569384460a32b48d6910b4a16ac59656919c8216c459547618ec21c42b47c22d2d1b0e949a1565f85be) (ReplayFast.packedGroup 6 0xe7419553db871e4f6aafcc60f1136227444f885d10b21d8cafc5855a7c609dcb5253e38d424f8a4d0c6f9134101ee019807a876b06b41da5691827a61529d8c0912761564e3a5959296832d04b484fcd8d4e3f328e4c1c9239156be1c795aeaa53031ca9454a18d3e52829dec0c5277960ae352982a8243014c090524580a64912904c1a324114ede0d393b68ea301a43a8551580a65452c2ac1a52d61614e0219212abc7578c93e585185f60be4060584f80820172c26c10d24f9612e35486beb09303849395737ae6e5ff2aedc0852bb5611e022805eb08b439c842825b2165610ec058300b0830e7cb67583f80de01d426a583d80e201d42d1583b8dbe1b8408056ed872201c403980b5016e4dc4b76582181a2025ac0fd8211b2535f6c0f8d7d0b66362a3b9c0c70ee560e61cf8c18b06f1b9436e8354b06b198c3745833872a07bc0cf5831873e2842c17c1c90791374e6e985ad0b663712c16c7090cd960ae30b822f0c79576605895d8b05306dc3f55827833e066cc12c0f12521608e18a87eaaf7300bc0ac96e0aae355c4bdc58219aea15646ce5609873e582493c4e078af2381abd0d7a10ab615bc6b55685ad0a31942d48c52b03f169c2d48d78b0270c34c09581d82920dcabfdc2232ff5606e0388073071160661cf97faac3f088c64154818e66067a866c39f2db1419e866948120cd389eb0f827e8a9f153c713580180ea6002c0bc1c9070960561d2839f16f1604e1cf8370974f2e842d68ba6b02316b42d78d78b01f0e7460a57cb82b65f2ac06c5d90b41602e16582d10d296026ae492baafd7184c31e97eb300f014431d580585d2098a9a5c03726955cbe372820d2e5d600e0e087eaa79b00a49e65801881a00bab58c0e70251106620c84aaa73b0d5c9ce83528d8b184c3624e63ad62398c2e08e7e8fbb1f7418e57ff85b2094abfec39f07a95feeb6c93dd24f144b6884912d0e7a44c2a0dd6591122506abfcc1570b3d5fde36f96c6ad6b5ad43a057f58e125fa437457f3873e3272bf8c22304b95c5e1119278acf75c5cb3d57ef86ae5fb607d86e8afcb02c405783c8a1af439c842828321ad449ebf29126afd7184c34c92bb0c795fa618997e8a4b7012c92d46c58d8a1a52bf4c315005d5f9e16d8252afcb44ac39e91068a9f16b42d78e0e8a6314c42e1854eafc716ecadf57e19a8a49e463757df8122134abeec6e706a55f6e1cf95bb06e55f661cf83a519455f5e2b78d1eafab28142e18a02afa70e7c1b757d1873a28cabe7c31b08215f260278118af8f34341d58cb0af83055c2d157b19a72170c69d57ab8fd22272bc2c70725e1567607980f50dd153ae1af8726a5e30c541a9529b83760f22903d279073e481243cd2072c251b16350861310f218f4117863b00a21a6420686c509f601d41cb86ed25e25ec439d874d2536184c37687050d721ba401780f329ae03f40ce859f037a4f3a94dc6c50d42184c34c88790c7618f4028822f25e21034bd884fb00ea1aec05d802f02b64a6a990c2f329d54bc620684fb00ea0e5c25594c929320b4418280df005e4984078819a90f31a8497886c50d420e5c376863710f2549c99048798c261a8434c84fb0d7608c411786c50c261a8434c84fb00ea02ec1688879095200bc0ad8535253717642cf4879a9323862385c39f2b951b1630986a10d3213ec03a950125e208bc118959d0d8a18ec20684ab0e161ae4bd5470b89f65f1435d46c58d42184c34c84fb0dda4bc4a80959d0e1608c4117821d0d5218dcbe386bb29061a841cb961500ea1b1494d97cf095610649fa830910f25e141798d851aea36f428486fb2f814a6e03a929b2f925f3e25497ab872e4fbc01797ab02b65f36042819aaf9312ac20c93f5061221e618e88790fbd52be9f780c1010a52ba94dc6a1072e01d416f82af010a4a6c25497abaf9a030294dc4ab08324fd418482f32536361c2d48da88d8b1a841cb96152f5630a4b748c3d18be3264627839f0a120f4cb9686c4af5701d41cb86a12f5650e416f82af010a0304be484a92f9b055c2e7802f2f9714d42cf57ab8e2a49fcbd557c985e630fcbe195beaf8f1a8497882312f8b02c402c57c3986a170c619466f8cde21d2be0cda70b8614aabdec3692dc95aa6388927f2d515ee63798e76af6f0e7c1e3559d8122526425182d1060a02bc0f694aea5e30e5c15882ab010a4bc2385d5010dda1a841cb873b2c2a184c34c84fb045e08c41b0959d0c76103425597b10e165edc35c97b8af770e749a157b9aad243a2bd8c0752f615ede1cb86a105be0abc042823100b15e5e60183ab182d567603a959d09525e5cbd8c535005d5e5e25484fb00ea184c376870b0d721954374831b27de535a385c075005e056c2cf85fb0e16535c374559d89f6184c37684ab0056106418d86e90caa1c2aab6c245180154061cb86130d4209dc34a97b12a020574ace838705ba07249b85501aa0255b470c5501aada540435083972c2a3872bc2c2f31b395ba61798c3caadb5ec430986a104ee1a6403a8695072e02447e6949909420ac4168822f060a037c017815903355406bd886130d4209dc34a869909f601d424986a9072e1bb4255840d0832190410e97bb2f6e5ba4184950105be0a8c168830527de067c0cd8103029255b42aa8715110a486c42483212f0a5e5c2c9922b1866)))) (q (q (ReplayFast.packedGroup 6 0x284ab3bd5ef2cee2b2ace0c21d2b5d66fe1cf83a5194d66f62eb980d018166ee07e8166b373094c1ad584f81ba613abf9c3a52fe566de6738d45073a3652cdacd4919de0e746cf59b3976616d455057138df65c4acd8c3792fc966be1ca8116b35b036c03159ab81b60182cd4d49f087d08ee222802d0475669e00f802d088966962da85b71c150e2e03a807300e20e2c37385a2b1d763acad2580d817202d403a80713019668e14382851f3166861c6981ab33f1a849b351958d4e4652ccec6e10dca199accdd3690d2d5cde1869736b333073c0838f8ab32f1bb4ccac6a510755176351945d086e60facc9c31130356646039807106224782a3ac0b9016e01d40399474b31f05cc0ee598d902a113acc5c81b31e166260398071071e0e1a974c38d070d21a643492e92981661e18282a8a80f1a8ca035985844e57b493f59838d4618ea576d98315da16b457359838b6216d469e5981805614ccc67c5a3319e1672b1ec74d0bb21c1cb1e597f9b1a16c457c597d871e0a641678389038203025a7cb330b5a2d3acbdc5b10b5a2cbacbcd9790b56169c573597995d616d469d4273871e65dc1398574b2ef00bc0b296e0b2eb126c2e6859cb2e71a9c17c98512eda126c26959718c2600ac13b831927c64d548f084fb02ca12aacb7c07300ea4d52cb6c277071e56bc15880d501295de61cf97792ff965ae1cf985d2ff965a614c9256b2cf0b7434a596589f64cd2cb1c9f7142e04344e05961893a1a4a8e2c5992389657e073812ab2bb6534634595b844e3952cacc4f90a021a4a49fc6f7127d655e643822516dd2fbe113822317dd654629e9950b2ab1b3c18e5951b2a2318c3768e390dd61f6c71e59538dda1bac34159518dda38e41138c62b29f2044420594d844a2da2ca5cee30ac23b82ca4c6ed1c96089c633594782ba594ac6bc4c501ae635aca2c1ef0c0d650e13b93d8a47748ec31259418eda54bac9fc811100d64f626593c6b27706c4b585259808a4962c9cce4d0af229aa547ca0d045a2a3ac9bc56b0ae62a1ac9acb3302162b22c99c57314e52a4e549810b192964c650189cd021a298ac38c03b30e164be384835ab25b1a84c95c6190d2964a613b827d046d649e113921cae6b1c04b9a5925a16e4054193910ab2474a1cbf85649873a45c41e982652c9164861a98357038a5fbc09a591f845a1f6ac8ec27323c1646e11387dab23308748c659178d4a18f2c8ac5090d8d644e2da8a66ae775cec316591189465682c87c50109f24ee2c0bc1c3302d40a60d581af205164365d795cb1755642e2f381deb2131ce40cd5907805a009400f83910ae96416211947eadaf039c0d296d6b04300fcc105903972e089c5b051018cfa4402c80c3ab061e0dbab31d663071163ee30c8a0aa05b1bdc3884f2bb1f640b479558ff8d46190ac7ec0f101ea167ac24c07305ae6122c7dc17d1e5563e60be81711e4963de73a8a930aba3962beec6df2fb963d66dd8d17075632ea1a5c209069650a2c79c5492d2163c60d380cd0f0163be8b8839d242163b684390e904b642dac75d4e72925516ea2d894ab1d34d14c73c02100b93cae79e81711e5540b60bb902c9923088c1128c90a86f50dc363535fa6be30441118b88a6bf089c1128b5e83c703140be952f26be078a1a0c25704a60d0410a58e581da04a213cc6b904f21a52c71c3950335085e10b827eb1c313e42cc94c6b1bf07041bf93a4b1bb13e4a6342118422196412958db8c6e08eac6cc21723e5635e2778524b1ab0b143bb446b88d64a52c69c0af017a1492c68c30f06e1633e0e18166b19b071c09c4f6989c213ac7b457cf805a00acbe74127834a049a972c1a53196049e9728126b19704f478458c9a342182ac63c80f0ee94e8606e93a0b18b010c11c823331871a9431d58c1872e1a84b0a58bf969a27540ec8b02b17b03640dc81f8b1771d1c305533f819a4cfac5cc6110ce618f2c5bc21105a60942c5ad2313167010cbe258b184ae02ec09c58af80820462c56c0d903f162ae27b841308b953a6ae582f329d12a2e5458db1148607445834a8bb1562d440e78a8ab15707640ea89d8b1530b4496991a8a6cb11949b2586b8d3a61aac53c4ed0d69629625185a2b1470b6c12b56478216538aa77c5cd2c8e16723edc7db0d9253ba3edc7db0e2108ee028823ab1430934119589f84ca1a5ac4ec4f909556266c4c89ed0ad6279ac4dcbd917e615b44f958998af215cc5e958978b8e053c3cf884eb12b1a7c08e54918d5626c4931885d073621d4a4858938a12108ca45c6bf29161892c48c7090c3219a2c47c857113d6236254859ca4c7572c93189b0b1170144c0058898e8e160c392541b8dfa506ac43c647223962161c883850db6620e34f94c2a49706dc03880e124950066203803d003148de0dd9236b10306cc2a396b0b0ff13a4a68587d89ba1524a6852f581ba072497a587b81b2182ac3cc07305a60302c3bc4e308121132c3ac46b26a161ce07481a3029d0f9e07b95aa87b70f9c1ed873aa66f06cc99b5871880a118cc37c53f085561b606b84ef098a025401084aab0d7184c34a585db0ba1ff2c34c61927c5619e0ae86e707096196389888f100653d2c31d10d0c8e4412c30c15d30bf0e441c2585d8fde6162c2dc10d1ee961661868370a86f50dc38857abac265eac8f65857861e) (q (ReplayFast.packedGroup 6 0x6e478791d71e0601540d080bd015e0b1405587af0f6a3bec0e38f170bce49140f09a050ebd491605780bb079e0f441828f068ebf071c3af8f168f6b475c781805531a63c4ccf780a303420b143bd87b503723c3c19382470026681c92281411e29028ec698f1333de06e478791d71e0602f4036806901463c4477e8413037e07040e18efb1e163c5c89a854708aa11ec78a5a1190661442cf7c0cd341554d632281b91e1e67d40dc8f0f017a116a0dcc1b93421513e23093628373634c78984dd2a6a3bec0df8efd00d206848eb8f0300aa06e477f80cd038a3c2c162877b102a071c78b80bd0176117cd098f150a8a1144a27864533dd684e2478f18aa6b54d478a9a0f815e537478c5535b4161524c698f1308ca137406685ef028254d43cb8833108e14442d9857eb1a7684c78c55358282475c781812d2a6a683a8c3c48d017a02bc05d8301271214a48c398d2b4271234d08c0af00c1683e1938f0ab41b032cd05c7b91dfd54d60d081c50382072477d94272a6a3c5ad04d9e11e15681e05e80af340b11ec979d54500b9475e8eb8efb015e02ec02c801f33c609428ebd1d725e567b63cb881b08a14bce05d8251003e49260578058a3af4bcc32287b91dfe02bc78c86590cba3c6c78791d7028201842478f14a3af02bc8d78f0d064a1ee477f99ed09d6101406684612492113c7858817038207248eb9427266e3c5a979c0af01764bcc129475f9e2a02bc05d87b91dfe01640a0801f1df63c243af8f03067e09423afcf150f723bfc0a08efb037e3bf405782c50ebe3c622e5c54530fe172c40488168ebf46bc786806108fa12347878f13019a1d7ad01c54b08a149260d082c909d649242a58f1703863bf4a13806924894926a8a924900d6004478284530c8a515ad00c32504a167fe0e2813aa617037c98555a986921ba420880fb0a6d514e2038496a3471024227481988ee639c8d147b99e3256a478788191e061ee478d92fd28a63c02ad4c47d2b61514e12d8f092b523c1a35ac64533d23c4c1698f0500d60b3478382db1e36014c15a94530eee212c3d486b533fb02fc05d873d1e2e17642ee85f90be23bfc78a83d102820782cf4c2cd1e0e0b6ccf451358362014c193800f0ef649b43da8013048d003e006800f226967ee15a82cd059e3c0c7858203064e52fe1238793297d67e632c8f18afdb03e4bf659f79e2262ac787533b83921a3c99d59f588fa3c62cf9c01b00ea02b47888f1900ba1234789847d27323c3acf8c0db0181679603582c10ef54b8615c82bf1e0e4b84782519d88264672a02c41128094e66cf59398a87703dc09a5399819a072c204805709b601b4a1d8f0704224e64413877b034206940d18efb1dfa136c24c858d2c06503c0b6543bb3ca3c5c9d4943b1e1a036c06684db2a92016478a801d26ca20bc40a987d25923beacf2d3a92876033426d85e70a2220bc40a98770a8a552478a539989b6102440a844f0c8a033402b806d04224e6478b81a90bce1ddc41599e50d7a02c405999ef8d763c6a9ccd399034a068c77d95a71df94e66108805700da136c0668779104a1ddc4159399019a136c78a9365287659d62449846a733123c8f18f012cea3c3ccf785dd2472018478680af01664e64aae5675a6ae1974b3a59ef89b620ac91c8f0d287611842884211856a0adc15c82bd1e0a3c0c1088f1ab3d71184786804508be017acf2c4dd0a2246bca1d555787ba3c22a68c4550166017297ac4e925ea3c5a9bbc25b1e0120663dc8f1b05b61964129801f23791ee635487b91df62064cf78f0690334ea478684eb33ca555c78a94d110321d749818f0126ee0b34cf553779e060b1c32381ff048e3c2419383ef26ee3c2acf7c0d900c21234cf347b981b21ee4cf6cf13091a01823dccf1b01b206e4cf48f07237a006c3dc80bf33d74a641f78f088f734b6c96f8f030f723c12cf4c6bd1e35679e35e8f12b3cb67949c68efab3cb15242a58f151e2e123c2fa8584b3c70cfc7845673ace60172cf0c3391e11018e2388062b3bf096c78c8f010d7a46e478952f589c613747888f1300ea4bd2a07c391033d3da60d081388f733c64cd5845f27523c3423e848d1e1e3da432384050f724ea478680db00d60b1c02a864710d613ac202832502663bfc784940f1e16018422f848d089e662c7894655a82a6162327c6550c9d677623794ccb3b70e5c042819eb1eb5b649ee96cc93a3272c4e8856b13ad3e262b985791c953cae7958f889abb35746da4d63b1ea358c1ce8d06b3b3340c6db839d1abd675eceb8cb907563452cebc3a5073e32a2655d8f5074a0e7c6555815afa22dec5c683ab175d5f46c0a8b8b073a2e6a521ca132fa2290a509ca131441626e65b83ab1a2547861c791e0b1336264c4d59d5acee29ba766cecd33aa2a940858a98b3ab041c0848b689d9b279c4de810d13b53afe7678ebf1d9a674475559d38dda4c22096c1a50a9204b2ce8c54932a1672637599c8b39f1bac1b48ea8b3930da476f595b904a125aad9c6eb2b656526ca886eb32b665242ab855f18d96526cad86eb33926522cadc6ed0dd6656cca4855b044e3a3acadc6ed0dd6155c2af995ab39b13fc22e59cb8ab63782ce4c55b1915671e37583611dcd67162068444b387491ca8a9831802a11328f0d1e103820e0a4eac9d51662042c5634a13b062) (ReplayFast.packedGroup 6 0x212c060868f1e22102424c82698b1a4c12123cf691e1e008c05184d909ba030406e8f12840b68340808f1b029a3c0c0e98efb03563da478780e5014602fc16e82d71e163c14193836d04d24cac0a884e90b1a48da080c14d1e06491408080bf1ed23c3c0a68f030c8e074c77d81ab01ca028c16582cf1e0a3c2c10199fb06da0c9c8eb854910d6081478b8f150f6667bc3cf8f132a7a0542080cf691e1e0534781864703a63bec07280230146040412380c333de683419880c11e263c1c19384f309de3c2c7848f171e220f749978868848f0534781924503a63bec0a68f03040a3c241938f0b0202028c8ee42059ed23c3c27581d31df606ac054806900a61e0440d877f0eba05347818647048e677c00b81ff1e0e113c780845f236104067b48f0f09d60534781864703a6052477d81ab00d2014c05480e5064a0c54080852d06621dfc936875d0a9a677c12381ff040a1eec13143319ed23c3c0e98efb01ca008c05180c333de030478984f309de3c5c9e08f10829b00a40a68331341a4ffc7834331829a0cc4014927305a60b641668f051e163c1c19d932aa4e7053497243b589e617c42e943319ed23c3c01180a309b213ac26e8f1b1e260b6c06e80c0829b00a40a682d933c209420a6cf19029a67bcd068f1324e63c1a0a6cf0b1e32194c32c83311ed23c3c78d84eb03a63bec0d580690152039493685491e2a0534aa48f06829b074c77d8f0b1e32196478d86530662014c7b48f0f09d606ac05480690efe0ffc3bb87a901ca49b41da85491e2a152c78b802926563c140a6836b04fe1a84c8780a30d7a17642f88f12829b3da478781d31df601a40d580e5015249b42a48f150a963c5c029877f07fe1de43cf93b70766053477f83cf02de4c5a995cf691e1e074c77d806903560394054926d0a923c542a58f1700a61dfc1ff87790f3e4dcc1b6932b02de4edc1e793171dfd0ed60d582d3059a67a47828f071e2667f41da43319ed23c3c78d84eb03a63bec0d5806900a602a4072802b00520c943d28f07341a0944c5b8779017e3c143cf836d02a2163419852378bb63c5a8eec3dd07953da6cfa802b003a5342438c0b308a91f2e0e98efb0046028c9b680e31e164b6c1938f028f271e4ca5c47a5859a00a4d00433b864a0952134c7a507fe1f2c101832704d20ba499541d383a60074be241d38046028c43880c103a63c2c91b8f031ed23c6ccef8f071e120cec1ee97909ed321c478c80fb01f23a8432786ba90e321c40e98f0b246e3c0ccf788091e263c6ccef8f07272a3c22438c1d31e1621c4784833b1ed121c626c80b303a63c2c91b8f0300aa03dc77e806901521e04414884b1e36677c78395570609212e26c84ff0a0213ec7878f1710e23c420e9d2371e06015407b8efd00d202a40d681d31012212c26c84ff0a0213ec3c08f0f1e2e3c4441488718b2221c2425c1d301f603e4750884b0c9e3c62436c58d0bb5212e35d81d29013008c05180c333de030427a8f1283a703dc77e81ad246e3c0c05480e50046028c78d884b018667bc0608f1309e213cc7878f170c8e1cf40e9886d314d074ecf78f1309e63c5c2778f110b2202849218809029e17240b785dd03a6477477f484b9e364cec07b8efd00d202a40d692371e060154a60878110521dfc425802b2a2a3c5ca9a86471e1e3c64c558459297e3c442378f130b22557478655358e7a02a4c535515a98200ac9ac8f0f1e12633491b8f030c8e015407b8efd00d202a40d6877f0eba03ec07c801d1d420c941a194b9048e1ba478281ff33be3c04783861332520a5aa60c4eb09ce67da99dc0a326761c2409c533b81f603e475086190dd148decf19236a5cb00a4129523780520942054c0a9056a00a491b8250a5c353047885237815248dc78d82c9341148de05482b5005267e412947a78cbe60d21a7d33b0a6a176a054cf0305723c1c0518023056a67c478192e11e260afc78282b91e0e0b1478582c71e36027c15a80e501463a842808f1701520f3491b83c9064a0c5477f83cf07ba1a342f397ef069e4b9477d40a9858e3c6c27d8f1109fe3c3c20485011e2e0afc78282c51e1602a4072836b06fe3bf42c894c10f4e20a424c52e1858e3c6c05184f525c152fe23a9344a3af0b1c2a58647297d267e05181348b97179c0d48f0f09ba267c78c848f1e2a1aac2e5499f8bce06a40e585bb1e1e13742818f19091e3c5430285450b961acc4cf91d6a84f3c34787840509ba015c03a845f33de028c27c94271e361ee477f80db33e24b6c96f82cf1e063c147858647034e6634cf2542789f2028c979c2d133e14afe27f80a305a267c400d92fb1e310d663228f19091e0d62953c2dd01b64afa939c48d01c60182929c2d124e54916cef8f06a3af67bc02b87b927523bfc78681a908c2494a423c2c304d51ed6a8a844c8373037403041278eba52e2051c0a308be06e478780bd015e4bca051d8d31e26028c26d8f1103723c3c0938f150ebf11ec8e84127a3ae3c0cc698f130146137c78b81c91e16071c77d8327037a3bfc0e1942733de17bc0a09245024d028ec698f1333de06843dc8eff01463c2c0e281c103923beca138f170bce1d7cd078f150a8e4a9c0948797108e16d42bf475f83723c3c8eb8f03015e050478a847b260266ac780825b1e0d028ec698f1333de54d405187b91dfe))) (q (ReplayFast.packedGroup 6 0x33542d98cde8f7307242ec47b58d4209dc34c47b389464e023d2c09301ae47c23cacb4f0b6a16c47274793add60384c4584d28ebb5994b778e4e8d6b1cc426784d50cbb035c04946538d4e5f7a2e5c4df036a1dda054c0cb015115365098a43074a0eac511452d872a0ff226cc4d921a60a1c83d44d985120a148364499819a4e1a229c6bb09f61a621e1c06f07220f0a227c0d50532510a1e1c08d2f710d6624e834f8d3e4ee21a6c0b104a109a62fa82688677117c8e842d38be246ca10ad8b725020ac2108c6230cfd081610a825282a3011402c400f801e3c620a6c0dd103102a615e877a801f0b4c78d800f1e1e028e23e8011a99a008402f400f85a63c6c1028f070422091c78999ef0f723bfc0548efb034a014c26e81d31e2a123c00798cb308e478c7868f0100221dec40a8359036100460358f0504b63c0c32c9456801f091c78987b91dfe4e6478880a91df6003c05180110a963c5c0a680691dfa56ac2cc940f0fd505363dc8eff01523bec1238f1333de0814783821103a63c5424784dd034a014c3bd8815029a478c9bb8f0280231ee477f80a91df6091c78999ef040a3c1c10881d31e2a123c26e81a500220544ce14011840a3c1c10880a91df6091c78984dd0f723bfc0d299ef03a63c5424780110f6a0546230815083a713740d2814108ca15240e9801133850b4e1028f07048e679a0e9c14108ca074a12cc47d0cba4f8422d42058f723bfccf9820504b23c6a102c2471e261ee477f80a3257e081478793991e210966cd593a91e1a091c78987b91dfe11f478785cb27323c5ca138f10848f12340dc420589f64bca0e9c1a50a921ed20d8c4dd08c24c420a6c4dd00c248e402f80b11e1a007c230840504a61914227412f8c261902093c40b33b9040635383008153003c4cf409d81c6494a007c02b1ed23c3c0808efd001e136427484e309ba3c5c7888f130b3212acaaa85190371003ed05809d024e3c6c0a6800f1e2e096410281d31df602a4072801d034a091a093c01d024e4794783412785a6677c781409d840a0b4c7818f691e1e074c77d80a9013a06c478d8647226a3c2c1679244813b02fc10282d31e06003c78b8f691e1e074c77d80e5013a67bcd068f131e0e1f2c16882cb025e3c6c78287950c8e049a0d8c20505a63c0c0e98efb0152039416e82d71e163c140d8832725d908167b48f0f03a63bec2a48f15003a0812169c00f1e2e0cec1698f0500d602a41668f07341a074c77d805305b23c2c0d8878110520d3405f80a30bb50d360808efd1ed23c3c2c685992b5a3c4219dc1011dfa03fc015801d004600a4750825104a65fd43298f18866314043fb426989f2471212cc0230146030ccf780c109e63c4a007c029001e3c0c13482d93402003c781826905b2074c77d81b31ed23c3c2a581011dfa03fc07e80a901ca00a475093370f2e206c198926d00d601b40088f051e22114c32282590d220d34374433180520cc2134c00f1e0600a478582690676683478382cd06630cc4322825286773c2c7b48f0f01ca074c77d82690366152c054926d029a3c6c39e89a284d3003c78187a51e0e683419281d31df606cc01482550d6a0942007c1d31df6003c19383c31e15003e1348f071ed23c3c19d8f1b0c8e0d3c0e98efb0366152c05480e50662003c93643c384d23c1c7b48f0f06763c6c323834f01460c948ee8f08869f3da478781d31df6039416582cf1e0a3c2c1938793266d0cee1348f0703a63bec0d98f691e1e152c0808efd0152039405182d110120534936833b064a0c9c77f8f0b07c6037c1e1815903e50cee1348f0705a220240e98efb03663da4787854b01520394923926d31960c9c9538f0a84d3074c77d81b31ed23c3c2a580a901ca0074d0687b91dfe677c78d814d048f491c0a08f15040b684c02f414d80d601b4782868f1e2104067b48f0f03a63bec02980a900d206ac0808f0706766834322814d1e2e152c27487811036680c229845f080a0546c238f0c829b091c78581011e0e08147b48f0f25ea091c785802302023c1c10280a3341a0d3c06081d31df606ac0348053015203943bc879f029a0c941e6836b04d205420a6c069029a3c0c0e98efb035604047839a0d04b63c047b48f0f0152039493685491e2a478c78c424782023c1c0a68f0303a63bec19382468203040478d802301460b4440499f1069f040478d81d31df606ac0348f691e1e014c05484d909f6140427a87811e223c5c789881b069d0cee0808f1b03a63bec0d580691ed23c3c02980a91e0e6834296878110360cec27d850109ea3c4478b8f13069f10242a599eb08990cee78381d31df60534781833b064e3c2c1928205029200ac00e8023014612640e98efb014605240808f1b1e0e081419d8325029a3c0c1938f0b1e120d3c78b9a0d035602a403480530a5a1de43cf80e501460f34347836b25c10d3e011802b003a568c1e683d92dba0d3c1c4452d83a63bec0a68f0306760c9c78583251e0e08140808f1b02923da4787802b003a008c05184e31e221a3c24cc3cd2dba556a19dcf07040a3da478782471e164bd478382471e1668340808f1b03a63bec0d580691ed23c3c05480e524da152c9ad8f16848f0814d0681011e36053478181d31df606ac0348f691e1e014c05480230146091c3bc886f265620942a58f051e2e) (q (ReplayFast.packedGroup 6 0x28a2c40cfbf209604f480642c5858a0b04852528d843a4a32c3fc1712ff961ce72b85b516ad60d6ceb99d881f303e4cff58238dee1bc467757f79cc63a32bccc1a32f315fbe2749a0283a703340e9412d828204b2b38c6fb2ce15f7e24f9980ada70e54b6955db872a576aae7c6e32b9d1dce0d68772aa07138ca81543181c650c2bdcc74b3289513e26e944ea41f0a74907567381b659ca17ec0e305f94b7603792dc84f3187413c57a5827e6202aeac54530fd565e0b89872804f009cacb55718e1a55c2869c7472ba9063e0c790d2a26b061489a537d8d3a4df20b6c1bf02d9035e06b993c82431184090579b87225ee2b76c3152fdd4ede06593b6ab9f14ccbfb559780365bb2ab8c6f12ae12926524979aa9631d2ca5840838106573aa92d5252d614a568e8929509a513fe349869909fe565a069c0d3278d550e0699542a42701349095799818a663aba9c1ab31c95cf6025840d098e110ab77c1c1285d5bae16c82568d5f0b9c35786c0acd30b7c28186c6accb0634269553d873a54f2b1cc7e9065558d6311867cab7b1a9c1c096352db956b638295f529be544c16d92308f9306f43e455a3a8ae0e0a0e6c1cd10fd556e126821aaaaf0d74750554b8d5657e4a76553d861e519aa9ac6fb073e4ab4a738742aa47183431249b78e960e544db8ea0a87350e4388551582065d4aa85c6ab078d541611f8260a9171bc4388948b111d5346c1382b2a9831aac9d654b98396523e17992eaa917200cbc354778d4e4fc2a39c60f2e69514e3399486a88b083c31793c48477014411d5443887e111402584d2a86708b4a78543189ea14a27a2c2eb1e89509e71f857314f1503e30794ed311e19229ffc6990d264f8616b86baa75b51dc35f4a138d56284a524ca490ac65e92524ca490ace15cc6e74a49948e156c52447c780d61f1a9d1c04f08894e5606f81f8977b2ed49d18b7d177a2d94185810313c649f43ec87e528ce0eac5e04bbd971e4eb490d87fd27462df45de8b9d05e60f4c1d28bc0977b2ef49d687df10aa2d941c6957b1776089c9ff862c977b4eb43ef885516ca4e8c5be8bbd272a089c31693e1173a0e349ff540d84fa086a9ffd8951762109c5d953e196ca0bccb468bc0977b4e8c33f86230d3a595c5de8b9ca75b2d949d196a316f94e8e9d6870717661bac2d985a717622edcace93a32f9252829e0d66913614eb65b286131776040c3069267844e499a1b6d0a506da42a29ccc2f321d13c5e3078f16a72b19cc33b8bba977b4e545e08bbb16fa0e9433994e917794e5633c867717ee2e2475c8bfaa70f16c4552412f8d3a04ba9b9c6c70ec61f7a9b8c0370856631c03e527b845a45e642e921b1a93655431347458c1a1b24a3986948b2f1ecc1b8c6e331490cce1cf927a860f0ccc39a937105ba07249b99387072a067c0788501260a16649b481192522007caed830686670b740e493730a024e549b882dd03924dcc9c38395029201c428086a90b760edc2cb87b90e964d6c39d87090d3e4eb4374830906661004c28869d05be0edc1cd87451a925ddc1cd837110ea523a1b8c85d0fde0dc469b8d5f173664146944d499a921d1691787449a931b0443a88770fde221c1b88d49146645e46b253958bb605741e6538785ba07249b98501079205742ed537b89ae12aa9bbc1a503b94dce0cd98e32a094dc60e482dd0a024daca17807131c64dc299dc143267d4cde0a19332a65f041c0858af8a6570c34bcc47a58c261ecc351812f2942012414e87a4a63f1964c515317886e63fa988c4e728a54bd6027962108894bce03b828520cd105e20b84548237007c08d52ed81624dea972c029005a5be4a038444a5c3312c95fcc41084e310a953c4dd10f527564ea92a70212043450552a794d6041c635409981a60262053c74b131902862bf8841104620443d6844d014e02840ee527389d217942a2844d329e15fa936c39d075635da929c4e50bca171a91ec143267e48f4999524589ca50ca91bc19b008e06628eec04d009206728ebc38f04ee65c4a809638a38b1a84b1551b381e205a289ac0f1036e05a2869c0d3008e0252868c6710d524862659d7d91965433e34c82b109f65322836ce631d2d41ae2e797f8a0d31a7ca854f83805a09fc16b95529ed318843d94f53806e03140b99431029d3d3e021805e9e8b1aacab1958a9e371a8413b838f05613c6663f8b6d2b16320278bc4270c493c560e781072bc53c4e1cb81989e231464a844f0fa21643641b690329e1b5cf43604b0f8b6a2c3a785c10902162b0a544ca891656041c6324a898212042c5604579aa962a242b985791c6d3c26c9b99389e0f01d427c94449e0b3c14142828720e212ec83b4f059e0a0a2486784bb21a13c1683484bb20d5136626c8f531e8a0a0c7a74f0380a6015c7c14e6b8e621ce41fc4a89aa962a247354f018a32135a544d54b0ada38f253bce610b8239f2533ca67151229b42ab8a7694e30c44c114a679e0229c45334f018ad656f252dca5714b615ac52f4eff8dbe1b9c1aa4efdafce1a5277dc44b0c993a863a583952819393e1ca838d02cd33563838b4fab4e0d52521c6a70a49284e307948a933f4c7c18e486f8d4a1902435c6a930d521a61d2884ba4fe223c40cc2f32a451e8ec80927504d61e8c0a74809874a5b623e5c6a1325a0aac354948e8f77) (ReplayFast.packedGroup 6 0xb063538f0082571224095424f8af227420d6c06d276d068687185491ffd04b626e84e109b6455a095d1a1025604b481391a1342644a2096c043041208e422382db24620824bf3865f0c8a198c981824f08be11c4d0c812b025a137402199d3086618e421b81a100e6634cd00861b2b523e1c812900b1fda468c06788130eda06b4791829d304106b60198177286906862198209088e5f9c3229303049e117c2389a19025604b426e81a100e201bc0d68f87204a402c7fe8fed1e46468c0678033050a05dca988812835b010c01182db24620824bf3864533a646f41a59a1306921e9c29b858d21b2114482490f721de033416081ac88a3033c15b9123035b01bc032807109ba015c8d18813102a20943bd950309663d940d68f36834318e4219844705b648c410497e70cbe4c0c1278471025604b402199d331a6525c0d080fb2fe9068621997e70cbe191416d84dd00ae117c812900b1ffa680430d806d2346033c15b8fed102a1dec0d092d72051111e0218209088e4c0c127845f08e204ac096845121d21af489b4451aafe19141048251056a48cc26e805725fa684c7f99025203e01b4cc591a2849f0824021824f0eaa62dc22847558412010c223c44728ae1146c358238849f10340218209300201d4ce982db24625fa4cff8437261104b68119a13223904aec5a9a19090e11c48d0845f0086674c104832502563f8c8b19159027e1524caf82390f2e18e421b881b30ee457c03a980131a667eccff986a82570824021812b2f8a094a095c12d090e117c322824f0eaa137409587971036436cbf784510a9241848b380d91e0d04ae192812d3432121c97e8f9520c2039c09f854902551d56096847125fa417230dc43300e2525c07f97f4825b686424384712342117c0d290dd0eaa0c9430d94570c8a111c09688610f2e1e4440d87ad21fa456c99d816f02fa3dac14e9256a1fb191434790da825b3f9c7ef84dd025a1524cf6461ba60649ac8d08471090e43743aa98b328a21c241929a1900864c2431c861b00b1436e26e91608c370a0406882af0e660e4c39283691eba4efc7e544478e1211c4021956b342a199c98386a70c36111a3aac209316e4a041289233056a0b6c87e87550d7a45a23aac0cd034a014c2f781d321b645148ae806b07a213843aa9516a1bb0694d0c848708e246841048fe322c6456409e80e70a924994c5b928104a2437487d82b505b601ac065924709d64592932d1a108be11c48ac848722c61524d0c8fe331e61e5c40d987722be010c192930300b21edc0588f7328a24efc38494d924c96866c5a9a1901ea0c54104804300b202c4d0d9450b433010cd0c8058a2c311448d1854922c143f687e90f4b433010c10480ad3431686e9f68238a1fb43ec0e990fcb433525c11c5a15b42a4c22d0bc04304714c260219308b42b55ac2389482b4270cfcc5a5a0f8cf2677ad06c60b037a180ad05c613341366049ff5a078f6a13ec9f159c1809208e2815c2df33813fae7f581a303563fba7f5d02b1fd56816350862104ea1a52d01c38f04ee4942d00c02f04a6094429a93ecb3ff13ecbf394c70a6a1e9acfec6752ad567eec5b94570e125362cfcd44f27874f0c9d3559980e65662cfac47d08b5623e0e0837d33752bce05780bd0a512b86570988f15e559feb3f8e90b3e70e341c1434d869a0172ba7c2252e9d67ae2db85b31615668e2db8a56b10f048c55f564fa26e621c85b4b25ac9e16d42d98b24a75b31ec2ad8c6e967b129c59e5287b346003a932d0dd1ee60a1487d523b8172129c2d085a326d61b8c34d4b3d8b9a1682582c2ff21c9259e943826291332264ae5475b89a61d6c26748f1844e4994a7f409b872e2cf4cfa83970f2a0e5c599809b0da7169c5a3409b872e259c58b8b3d166614bc564838f15e20c341c98b0501362d5421299eb24760e5ccf98b250e72183425187b320d20a7c35484d316ba140c9d6409b872e259ccf98b2511e21b4c3068fcd072e0e3cbef87390136128c3d984d304ea09c4017976d0a6a0584c5246d3872e2cf45998393160a14bc564838f15e20c3436987fb05e64ab45ae4967872e2ccc3ca85a712ce2d1acfbc4370f49259e1cb8b3d071e2bc4cf98b250a322ccc2978ac9326a275c2ae927d0fc220e44b38542b3eb1bec5ae59f3872e16cc59959ef844e4caacf5c39f16b967a6251834eb0bb0524c2e59e784ea188410d437384ca0dca0a5cc35156e052c60b59e5838605aacf1c577028d0a9ec05938881373f341cb829f054e026c4a19380ad130bccb4459e18dee547acefc43726f9538e36594e2b3bb5fcc69459d981b24c02cebc6752a2567561cf928eb0bb61741ea598f8c06182c2dd998eb38713ec255598f839663aa947c3d5251e49fab3bd67733aa2cd40838c6eb31b64e419159818d724ee2b8cd82b2e3164e66158af3021a3512570cae1311f64e458383ab159d4b1e963988f13f164d6cc099350212041c636598194da275c0868a0cb2ff0e941cf8c00b01f603c615594f982e49d46015945873a6342c9ecb350b623942c9cc39f073a2b7a561c5ad158564de57f839f15d964a68bd9448b20b441c86f86bd22192bfecbf85b50b5a2bfac72c1cf2e6d634e37283152e31381e2b98e06b1975f9c1ad58c7873e53a2c53d3a109ad623ec478ae70216270ac47c10d020e))))) (q (q (q (ReplayFast.packedGroup 6 0x5da693f888322f6584c354888f10065484c8d9409b47e20245b249af82ba0e4493f89af185a5adc5ce90dd073609dc1c350dda4fe220c8bd83c72b961aa4c348d72935f220c8bd815d004e0e44ad285bb28121b9cbb489af037648dc86e56d7827a5b5ad1fd869189968f6d1d8cc906de35c46ea83a50b66169c6e38de91bc2156c44b85bb322168ee664836f1bf668cc442921b1bb63144c8f8f750b66169c5e081031b9a508c6f74cc9999268e656885b5198133266638ccd06de33046648b7d2d6e3012664cccd0de2332460287db287216cc10e82df22ba32fa664c6a90d5661a466459cbb3963752d1bd927188968d62548692b3ff0e5cc68c0910335081e2b98206b167646c6284dcb8b7e37c23d1c74b03de14b21b7c36f1a4e332c70083ab0dfa37643b48ded1b961fd4c5947698b4e37621b7d8d10f460dbc6ed8cc11616310c1d5876902f24a72ceec10d2a3d1e8ec68816f06de376c6ea8cc118860eac93f87690fb65adc94e88e52a3222140d7858f044203a435987ef0f450dbec6899ff346a0dbccee830f346e156c378853d2a3e3112d1bd4030b6622143f792753202052413299270b2e31021b7d8d133ba68d418786f106de169c29e951f188d68d6cff98d133ba649c60259ffb1a26774625929d0216293aceecccd18a21bdc187951f02162952c68cd1d193a306469486fd0616547c0858a249b97228c3a095cb0b661aa46fe99e91b9562ce93a9901029209942d985971b954896cff8dd49b87376c2da8b18998b34742da8ae286df3314c59836f075667746ed436f8dee1c3c44287ef31a20dbc6ed8dd10b1e48921b7c30f0dee1c3c44287ef06de0994cee88e50d52370c2d395b91bd61864a1559dd8b4e37babdcd8b51ba926de0f788c1136e5ee2984d3092a312c3e58799dd161568ce388927f0dee3332662ccc10b4e3312ceec5b50b563742bf9c6b70d720302936d7f3195a5fcc9368d08a9971adca6584f727715fcecee839d2fe63332cfed9fd277168c6b01835ab45f09943d95a2d85be56ba78ac2f31e2968ae57a85b11add371657185ab1a412c2658485b70b623712584cb110b5e2c220f9c0b3017a07cad14c15530a1448611182251895444630792669eb344847ac84b3095e3d5a7acd11109763d62890cf5b224212d48895517aa2e0672d13c97d0c1559a6b349508b44b59647ba821d3447040cb2f5a21a09241ea5dccbb90b4a2edab2fd2612cbe4572624cc490b5e3102d0fc2df22b963161cb98c4b43b313cb358c4cac6f6864b1b5a1b83e2182ab30c22d2cc24abad0cc10d021227f2d0ac4271489684e99193e2b403647c55c59ff8b6a2c4acfed1d10ce1619e2da9866aee3140c8b954fb839e041ca7d46ff8c1e1bfcbb859fb8b6a2c329d2d3a50b4167b604892612a124ec4925819cb3c316d458b59d387a6099416f9498b33b34742d98d1ab3171f9ca335957872a6252c6fc2650d29634e353962aa683486c1779340961f169c58758c58d4e024415858b58b4e37a2c59cd1d0b4e3482c46c3930801370ec468dc30b4e36fac46c5a90b663742c33c5b31611417e1c7905ead4b09dcb5287b4b0530e44c339794a887510c8f85823a6b60dfcc52535b8d3e128c3d986970c324d6abf7d40b32221b8cbb757ed9bce156c6ed57cd8a0217621bdc69d298665bc30992d506f61e92bd0c8752e195dbe25187b331be16821bdc7b3087a09f41bd834aae5b3764bb78df8acab0d24c46802eab435684b2a868b2b3d5c6e18c8112adff31142ad8c42abd30bcc78655c5a55e56a6b96970c90d70994435556b89461a7ca0585a1232614d40b3553187220e5c5c75517b052067a0c2c1b7030a07caa6cc37f02d55316384845ca8db152ccfc545181be5712a1ad7ed02694f0e202842aa76f16ecaf4533ba23242cc3239130a4bb1d2c1ca925c840f042c10353098b765ee2983c36507ed4b86122954ca52f1a8434a5281872649ae350873aa4cb0b7ca1b52338b0648528d1c69d2c2945a61c8946ca2cf0e6cc30516381da458a8b2c4dd0899458e2c6814ea2c30e5c155515f861667828aec39701221a9c159515b872e1a94b0a5155a2aa42028abc7050e5145563239088a247183cb7f50fda0d21b8ca0550f783d65f3286ec6e70692436e13e8388a0c3013cb8d505f84ee504c1c386e50622072444a93e2842f1ba41c08216a0bb1b9437086e70cda5314cce5049a0de1c8c83c5029a3a24eba720c437330518fe33c8e410cf21c9436e863e9123224419750278c2e082431e50258ad62da2811c19f0e72135a5f7cbef32ad402e9708c690842316a3b9c1730ee53dce82f8f73277e3f8a7ffc72f0c053ff67fe8f5b019e3d427fec0c7019243927f9cf5d02fa41527f6c2831e813dae22284410d46544a438c40b08e221c2799d15522b611848b14f238b66372a533d7a11b3a15646c9412b82563d3a4e8c4bb006e118420281b1327e10b2430d3c303611d56033806d1e65198e2ca84f9083119861c783828cbf1bd4c11407f89b612cc288929700fd15e62bc8a668c731524cfc461b9fe6407c1e8900a88a314fc93944478a8a40421a5c6e9069314d4299802e8257010c02c80b128a204ac10483490cb2197cc624349869609641a4434bb16a010c02c80b128a20824cfe82388693010c02c80b128a204ac10486613189) (q (ReplayFast.packedGroup 6 0x59a6b34915cadaf10942a15637b43258dc55c52eda5da4f3ab19c5b319ad15ae2da856aab870334b6b4dab82fe4aba0afda772c66570c6d540238046057a87bc39321ed5fae37c954aa5cb00949725365819a4d92b52c0cd2fd5501e30a9406a3fb1d2c8fe54d9838253623aac38f2d49185630a9a46868f01a43aa40f9868e03e2867d0cf0d2933561ae8cd48f27021c3c954eb8e8e53aac85c06f32f9625e0d798968243032409055ad8ce656b2979c2df25e54b9600f92e4a4a706a4929449983521262b1ec1c92c790e2e1c59976b1ef1a84cb64a6b94d663da9b2c4dd26c95fae0d4990a803301b400c56df8d3a5faa362c6a10d8909cecc482728aeb5b7c2ba5a779602274c0ec8b4ab4eb16ac62b56ada22a447423091289c37386cb565a738af244bad38d3ef033169be212842314ad69b627a8524afdb0e948854e91afda158c2b78e3e9c6b395c2d68e9096532ca42d58e34b4d716942d88b42b4d369a42da85a715b169a666e85ab15a967ae67085ad19f567162aa860b0af15a5e69d85a51a7933c6b4b85ad19e1392eba18e4ab34b33842da8adcae0736242da8afaad0f2e042da8a9aacff07bcc1980f131c558b653485b513a538462d98e10991332242d68c6a94371cc439982aa8ad716cc4e4455f943615ac2af8cda969b58b42d685b5169958b672685b116612c8eb8199a5164551b6a368abd0b662aeaa36c5b50b6e314a829ccd70b6e2b727f8c6f50dee33aa79ed05320a23cf4826904f28da3fc2af5c1c1112939b6b16967e950f2a1c2b58e6c9ac7058c6b185a10dce605a6b1c1630b45057e1c7802b003a15d4b70826f02be0302655ccab1ac5417636d905c9c435a1c70485a91c85337e69f85b31a612c866d585ad1b1d29de59099ea9437286c2b98cde8b7f29dc2df95ea96132c24ce28e20b3d767ac5975703b34a2cc20a5c14b329d3e2672d856b1d292d6e5ad85b51cb52a167c48a8498b35c0c62c4d879b0e0e7469b5a679c5a16cc72b47bb8f7616bc2d68cceb4cb36c42d68d94b4c7698459a85b3164d69862da85b71c1d5936b2685b50b662bdad2fca170b6a270256dcadb19be16c456a4b218b6a16cc5904dcb871a372acbdd4031b3d2b4e5698ccf0b6e2b52569c5b50b662b4a4d7d97b135e392ad19da3305550dbe386836eb4bb31042d48c46b4b74c143045a5986ca3a82d2bc6f10e8169562da8ab8b4a7052403b98e2b4a3045c0075a4f8b663102d26ccdd0b52333a5a8c5b50b5a2d4256dc5b515b5692e1a481610b4569262bd856f14d15d2e2d985a917a15a561cb946897cf5d2c5f39694b48f10d4cc15a45b0a207c41c983fcb4870124026819e98cf1844a6f840b2d8d2b0e5618abd0b62319ad20c74b2321686e1a4859c9c47686c71185b31c9968fe07a97c8ae331a94b8c5a3d817e11721f0c0b1017e149a1ecc3d907c168ee1f686089c2315ac7084efda8ae3bf2bf3c2532fce5272ad1c7332b453946238812b29bd2a1e728855f1c7d0756c5f81cf03aa2a1a971c1c125c568ceb2882aeae5f1b94b9759339e9e611c321572fae5e18f21a0c2cd06815026a0499331c7129aed198e3b0ace29aad19c5730ab629d2591c5b3164568762d285ad1c89686e2d685af1c154f969f29168950b2a142b58a68846f00b40108236b3d716dc70442059dfe0812b3fd67f1cf567162d98e4ab16748dc04b98e2ae0b0e540cf5385815e5c121e0c3bf078203021abc35306ae0efc9c24ae995d2170c5755867855667041574d4b8b4e16b46a55855b0aa28042b38c62b0ab156c2b98a02a84f509cbb4c55b0ace29ba561c5b515855bc68c09a1b018156f62e19506a7cb4f94a7255678862133aa8fc60b0c0e173c8c054098ace156c53453dd8b6a169c5a153b7a4f24f7495653698b9a4c26253859ca4cb569c1ad50dd849a60b2584c5af0b5a38224d7d97b0b6a2d2a4bdc38f30a9164e329950900a267121b7c9af161225ec2c9836f21ba49942da99b32d6e310a932cab92d6e2a8286ed0dd24ca128cc8893b7305149966e985891991437681596b71766169c5db502b9886169c6234df3b0ce67ac6df4cc983de1d2c37893090c160e6c28192650f452c2666489af346625ec1b7859311161d8c350902b16124da486e8b15014e16c46f94b098d422c243a5883b281243729b4c27727d61a841c69869333e1aa435b86b926d21b049b784a105be67ccade92e8a81309dc1c698690f961aa436083c705be0e6cd0192e907fa0124aa1502b91161d8c442885d0d5626c481586c0a1bb09dc1c686db0dae0e0cd0393e307721aea664c36f0b2625ec86e8cc91ba609dcc62821d0fb6687286ec8c1071a1a8413b80a72f5e1b6c36b8383340e4dba664d99f1991372e9b7857499931a8413b98692f5e372a4bdccc7135e0dbc2c99a33110a486c625897b2d7a2eea4bdcc4b3466331c18586f12a3e559c4bd86a104ee5ebc6648df730d2372e35b86b926de03040aa92e89993220c8bd888b0ec653b4b6485bb0a06567cac98dcb1bd126bec598dfa8b270dbc66485931b8649fc442921b135e2bd4616985b1ad126be93f888f1006220c3f2917b074a584ca9083d30d52502449f825b2de12126c3482ef1775164ed1e9a3b19920dbc93f89af110a2124bb48d6d185a5adc5ce90dd07360e4413b96a5070e124c0a485931ad5) (ReplayFast.packedGroup 6 0x5d2eba59adeb4376004d0d5b21a8a25202932c31124ca0e12bc9c36905fe5e4a03fc0c900fd6aaed55860ab63f0da48975b1d849a0d6ac59c1ef072a62caaadc3132ab538c62848e30a5e34bc4964835084930924d59443b887610ccbcd5b1b861e0dd2d8cc5b318c16c5e4359900b62b0994c355af59856309ca908c16978f2f1cd7a5adfb5be2f0ad84c12f3612611ad89c2451cb5677637b99dcb54f301c2db8ab295476a9c2da8aa2b62331442848c60a74b128c83487b527fe140405e93a4b61f0e3c13b90ceb1ef63dc0258f1ab61b41f4854825b21bd6c2e5508b7d30b62d92d1ac4a320d24ffc8a884f50eb568c6042808b2fe668d2a6ada3129a95c56a2b9714b61355ec244812eaa4b06cca925b078b6e2b9ad82d61b09ad4fde9fb834ab6071edc12384d0b14f48e4c535b01815a02dc1829462b30f01cc03780ad016e661ad7fd7d90d99629e39c87b7314d6bf624484d6aaef1edc98182ae81330264abb860ab19301148de98c8b3fb1864cfe4aa3954a16cc5515aef85e66bbad7dc49d01816be6ae98680851f0bac1475af7a3ba5bead7acbd30b5e2f0ad79c1050ead5daebb58294b5e33894706856d14bd6bbe1758bac8caf19d432b5aeda302182ad35c6e30d2515a61b38568a2af1a7412a9157204d60fe96c99f0afb34a8cbec8058aedb0bcc1758b8c934f128c4d3563985d650e25a5da6b16955896bb684d28d6b1cc435a983f2c714a6eb12929b03355cb6599972cb5d71a5434b861f09556aded5b8384b4e7161cd39582fac4a60bc2cf5a35b55a01cc9919a35005d16e603e85b90ee96ba6307864ab5a314049ff593d8d565c325a8cb5132796aa6d5485b535a166fecdf85b50b562f42d73d94535c245c2d72c2650b2d6b8e4f585ab137958ceb198ce0b43b16dc69559bf954a169c554589b8b5a354a689cd130b5a343269ec5b31a7939f6d0e8e4d9cfa169c7264db19b6266fcc4d5ae184ca05242cb5adf8b4e2f12d6ec435005d6b6e3558b22b5b316ecd6bc6a921f9011e0278047359d6b5683580c0b5a71864a15918f0cd16b462d38b4883830e0c1e5838303820e22d0ac74d27de066a713c69f015e021c8fc84d30946389a82dcfd7203e04f482d59b5948e685452757d98a3e182ab1fc48d09ad1a163108684ac73106c017562fb002134a59bc5a70b6a2cda8a0c619330250fc34c513ba2760eac1d28d0aa277327c1cf8caea27358fc8a0913b08ca44e28a0c46308ce4502342d3230d0a01ccd5651d5a8f60d242cf5015a25e41540a09014a2b302fcb1751539eca452425d913e9f07187c7c196e29b6335646d8839d19fd454605880b30d751a16991868d0d0a02dc8ea4cb3996666d2836c6fd0e8258e444e4cb399660eacbec8d0e8b7b16f48364f339e6645648a9846522a14566233846322b12cced689ad31ca91b4e3698e470b562ccac7fd8ff353955be015956eb36f66dcbe3d7c7073e0e946505ab18d3e4e04d588692b5a710842128e2ab5a3108c2128e0cb59f146434f84d6b59b16b44e55acb82824032d64c7470e516b1e0ea8a3eb58b196434a5ac3908a1b3c31352b9a5723a1ad60c0bd27fd5fde13f9ab2aadf12a4c6749cfaade16d42d389cea9831be4a6051d58c3e6ab48ea86baadc712849c0516badc6167a2dfc3f531c516f62df8e8b0b7a39da836c5bf1d2939e68b58e639cc641b4bfb85bd1cf16afe35082b2b57b1a0c2b4458b89424d522b4c58b0ad16aee8099107064e42c227fc6130d3a13fad5cc02b08896adead383508ad315a48975157b16e4c7cc3550c98e92455a863d129222a12ec7ae50c5a18e431423090c8b56b008422c5ab388a61a5232bd1d10cae4ebac21c0df30856ac616b827eb55f6ab48d484530c3e4752d56c6950d2e01d49915289a51250a41fe465ba0ca3d1c14390a4882f196c20b5aab89e6181a369c5b50da5470602791c127454e7e3de8262a3cf10041fd91e7059e4e7ab36d66d0e216aa659a85ab1c916a9e55285b717856a966c7855b1b3169d69f792369847308c2db9a74b5472b2c2d58c84b5436a8456085a715796a862da85ab18c96a7e56585b518dd6a7657c85ab1b156a6e9ee8e430b562cba71cce390b6a2ce26c6c3112fbe5fa26bfcd7f084e3632c3fd81330fe49f2d26cce70b6a2b7a669ccd334992e1e5c085ad170d6a6632f8710b52f01cc03782b0b1ff16d4c7f59dd86166772bacd7591af216bc6c657598b5a16cc6bf4be597b6156c5f257439cae156c7394e4b9c965d0cbac5a95873a22825a5ce7b0b562d2ab7fd6ff0ade158c6315a939a3a158c69c5a918b6a2b1ad47c0cd0eb12f1e2d685b3178d2dbe5b485ad16dd6926a6793a90565672e2d78d2a98472aec2d48ac097936924ce543a38b662f22196cc1d0b5a308a092c3a3024a0cb2c7fc5a715f949062cc81c324815446351951131fd6a366c785b31b016a2e6bd85b31b11264637b8990b513221490d96bcb22716c4c895a8785e64ab2d42c26532016a0e1139658b503041c0a35a7f8a065caa65bccb70b5a32c251cc9c50b6a28e24c0c9811bb663c42d99a10b4fb0bac5d15a7ba4c269e68ae9451318969de4df85b514015ce603094cf0d9a5ce2af3c5ed29e94cbeaf3932f1471691e1228c3ab4332804cc4c5b313fd65f660e85b3183565de55b85b5186165b6113822516c5))) (q (ReplayFast.packedGroup 6 0x222c3b1888510ba1a7cb869b5f22e61aa4251850320d20afc26748cd8dee1c444478803110645ec34f88cd04ee16d46189787074a0b7c3a299192b5d233637b8711111e200c441917b0b6a16ac61895a52f0e584c2dd82ef0d5243f45b64221956e2b2cbc396132a420bbc3548ac730d22a62101c14b364a6d74c8f820304422e2c3aa85ab19f10886d92817902966d74c8f8203044249fc442888f2436200cb4388cd0fb605fc10e9a2d07ad233618f832311970c241b8c21d242d08865bd87550b5632d2101c179323e6c945678a9b15be233413b927f0fb65b8c447821d10066d9a0a5c14b3662052cc86828104062214d4c4203b532486c101888f100608841b89b43309a339a1b8c5b519410afe20e952284431fbc90d820302f22b845668adf11960f541e99519078e4d3493c80cb05ce06a435882210f8d080e0bc8cbd19362b3c94e810d1961052ec86828102f26c94adb8711110a220c44787ef22f61f944018c0102960dc4ca79171328a0e74c2b830f24120f541e9805504060afc06587c702ea2b2c3589612b29f30842d58ab486e3128cd738c2b2f4e6d34d7a414b987e305cca7814b369205241b84c0182f256dc388888322f66c946018c1518020e7ca8383c70b761aa487e9980b21b05e4d929b570e222214441888f24361fbc8bd87e5100665dcc8f981536d2457cc8683d502fe6cded9b8ab0b21b2ebc5c6990d0c326d22db4cb8b15362decc3f8b78b2ef05e4dab8711111e200c44287ef364a6da4cbb814b36da6dacca2839d02ea0f52db6c17915c21d8454c59778fde65dcd739b6b96c220246155b699806305460090cd16bd6d9e78d9217011e5b72db2c08f08896d8eb099ad92b49052e0a58c3eb6c309f42ba5b578de21bdcdab95b6b6bf647cd515981956616ac60654118c321a7c3aa9b4f09465f7ccc0834f0f6609d401796552fe6586ca085b5d956616d46044179b23605e2dadc6a728e220ec36d86d7348905e60bc9a9eb6b305241328374b3bb2e2c5ed99dd15616d5ec8f8b8ab6ab486cd415b53819e46aada7c08f08725282da6c6a9069d6d2e35498688eab128c3da87550dc65fbad22c27727b6681c9f5936e82f305e493f888524362b6cd418ac2953b1b5cbf14179b64a1a7c0bc883b0dae1d2c1c991892fc649fc442921b34d26a0cd504179b64a05e430c9a45153a16d4da79b49183a647c5c84a9db64a6d2cda48a9cb48b1a7c05386d9348a5f8e834940b0d525f8a54eca9d2d6e2ad2da4d27f110a1fbc47299010d520994a154179a4fe2214d9287ef24366d34da485b5369e6d447ba991f02f249d45c85b5198d656e460e5b4f9812647cb435b4d8d3e029c36b9a35348b6914d505b49b696188cda6991f36916d3656395b915696d2e54d96b715656d2654d8a992aa224fada3c27730d21ae40e05929936264a442d5b45843a1f6aa06c31728196d0e442888f24361fbc401987eb6830994d9e5b3f8622485abc1c2652f05485e9ed92172b5d6cf6354992cafeb1864bfa5b3b8d5651cad9cc2652fa56cde49f830b2f0e69be12d91ecb347647c5fa456b8ad6668c4e556bb8c1e5aea52eca5d14d2108452759b5b4de66d2d25cc5d0b6e2b1ad22d91f337d5e8ebd19409323e6152a06c621281913fecb784feacab0074b2a59ed872e67b2d05c69d3415556e30e955aadc7187cb715a3b8e9668eac11c0ad34890dee376837aa19f1a848674e5189123942b2ac0b5349507561e781d4a8f751ecb2a57efb0465fba533c45f14cd682e05f9a0aa47702cc91d52c782de4b1a7a9c1a31ea5642e06a990a86830d041ad5b3586ca63b28bed6eb0cfa45f4c765b31844e24fad97cbef35ab16c4aa8590fb66251b21d1d90f32360e8cd848b08b4531a84ad78f1b2bb601bc04584fb26de681c372932302b2504a1d1d90f323668a41d19b090d425eccaed86d9365e0be471088c126d26b52d97c6a1365d6cce3da9a0709556cc6d84991b14ed68a6d14991b321d68a6d848a76b21f6cacc878c5889f709dc3aa92e912f613ecd14590f874651b4d9883a328da23040f786f107261a84bd986d7365e0b7ca1c94370d521aac2818695321e3172d98c8c103de1bc41c986a12f661b5c2d99b2f05be50e4a1b86a90d56140c34a8c6b321f564c14c990f0336070cc285b2f87266ca63db82b293231a0c77343a3b6520e8cd95991f13216caed8c8c6eb6530e8cd9496b736556ca6d94927f044a222cd96c7c12ec10e8ed8483a334cd0fee365887524365b321d1c3fb36120e8c53b927f110a486c710994719be5c5c62d85b318d14636355947c93232f342d98bda87f76c24d4983fb36122644ba79b2d231a51fcd938427323e3182d96cb8b179a2f6c37b8427287926466498d0313222fead93d91f18dd463642a888b0e22647cadb4cd7884e108c6ed43fbb61249fc44187e5110a2174378874b0e1a6c9c1ca81ef365a335cb5b822528fe46343679b2f084e301c1b289ff07f60e6ca338c54b65f07bc1ca927f11061f943a5870d18120d9450083fb0736519c631563385d60a5266bd27f110a486c66b85b32c665af46345b2d87466caec8d9b2996d216cc5b343a387462f52d93ca77364b646ca364cd798b65af466b502597de08941139024b5272c24c8d8c58afaf6a4c2ad97d6b64734ac2da8ae4b5bf1a7409799d7308d) (q (ReplayFast.packedGroup 6 0x281a4f6c9e70b5a27b29c3c4a323e25284d58801f0cb940962d6938697eb2fd42d68bda9b4336848125523aea23232a5ed7f328550a9635382a5321d51d613a8adea88f533c980944381ba135a9e2c08f08720b02240c48109a94e5e21284231af14e56c1e997501814d861db95909a931284ab34c9ba64641a2314c44527465d521b1d21b0fde2b32153c0830d3e052c386862306c635241cb8091360245f464d85190d06671c8d292610336690c0789323054e18a264dd17d072e6c0434f95090ca6465c24e84a12b064c8c04883970d3e5a04c1381e727de602c64d5197811a57426a4cd490c465e8a899c0c526c135261b180830d3e052c386862322660e5c0489b0122fa465cad9919506ce4e5428c8f010ca6526c21c95830946609c9488d48a32f052c041913322fa0e5cd80809106c6188c9cb85ff0bfa17d48cb958318025424329929128165a0421c849d1a933524a8b5397812249761cb9826a26744cc92e53958e1a188c341912ea4bb1c34041836706c61a7c311912f0d0614643db9afca2670d8c041870d24ba44cc2c485ff06ce123c77398a725a94976386977d06c544ce3868589314e188c11a845f0e1a020c1b382ff06c61a7c256848f0bba43a477390552252421c065873b0be644cc26f8511105a1db4a9487b71eb948ae13a98c4a42f5fcc1ac51e78d3e134c3499381010e56628c1c159071115a6251869f288511fed68869287b3128401743638106052c386862307b245f410e856906c631cc49f855e86c702441b191830946528423f8652a30745f4ac18091072e609c948819d2a2e05549ca9a02a2fb02441cb869f34f263148ae9261033609c413a938901e20c1426994bb09ad11fe23f8481225d352613b9a032dc6511c2ba45698d0615a228ac15935590f6628a83d91a914096b0e8d8a87b3020c0a58df507b2080cbe385ad1b6137d61c895b70dc652f26a4cbe7323e31f256fd7cb28f5146e28d9222915719c423c86688aa31a7c24e84f5099d1456311855f18e6409449f408382962b7c2a880830a2a1c343118395115607941b29abd19360be4c28961b093a194a64dc6a7012252648ae827504e208e421c9b048d233004909455182962b7c2a8808289f713ecd014629a932457410593c48aa3498404898e307b703c4c5743d98c5216b4d938bda810714540a58adf072a1c34311869f0aa2020c1b288ab357a0f6436b861f0c420f6cbcd84390d210f66386836503d6079411a869f3086548c66498a30cfa63b2041c5510c4608d456f869f02961c3404186d70c32460c1ec83b922f9020e56f869f01064d9ca3a45d7aaa650ac13e802e81071544386851515be1a7c0a583950c460d94ab59abd1936175c33e8cc9010e47dc0418df5033d3326bf995228baf08d4843912f0bae2fba64dd2d107760fda2ebd055072a52f42eb91330bce122c89445518a2a2b7c0a585511936079492e93970c32332264dc55115be1a7c0a592170aa2145456f814b072a1c341b2922b1a92479c1fb87b325a2113c64d5183872a1b94c0d86210c3e0f0cbcd91830d23188430f86e50d3e67cc1e1869109a956de2519794aad71c34c4c991f18e5548e34f942b0d2609ecd7d45d78d3e175c9389960a97b128c83499111ac65f329cbc6e30d3e128ca0598a5030e4e5c269525d829607ac0f2851515be352434f84a320d21eccd5897f32b32612400f93ff2ad61684a5e949aa4572b7c34f8515029648ac90bd21723e948ae1e68d4909461ecc9e985a09c0f1a7c25190691c0e5fcc9ff52178a2a18640a58adf19921b8c25198a52f82056c64d808d264535266a4832d2cf66d246784e078946055c2d04cc999923526c8f8be6999359ecb3e9b5119e1326ea4098e301e25f24a5087ea8a2b052c56f870d19361452460c1ef0122638c0e186a7118265cc2cc94990f460b54b124c9b81221a9c3a591f503de638cb3f919711826d6c64d81c3079a1faccb987a29937502cc019a588a2b2b7c0a586230a2a15548fe851906de15bc64d991f19922f6a64dc555199231ba28ac5150e2a221493d814b0e962b7c1ca870d0c461a7c96a91931c0e326c2dd8d49242d326e3a5839525aa564c28c868306ca3b9a28ad5b70e1e222c3b1814b0e962b7c1ca870d0d3e4b5428a91930b76381c90b839b1935485e36d8395302e1e8cc3092d90bb5381e3a5839503de0d948f34d4987365fbca8c97a917b5326ea8c97ef2f1231ba1e6c1c9079a0b5416e942a8a2b052c3a58adf0d3e47d40f783952b2652c428185190a2a50dc35f82df0d521e8ca1586932dde635c0cd4adf8746087456f8c9b0fb631ca64dc715110a486c1d1821d193621746a44c9b98b22b7e0a5862304420e8c3868ade980300b4af04b8baf5e4dba56fc1ef072a0d94c1382a324b9296e3868e0714b52b3693e951530b12a6e10e839b112f1d143134629b346323215fdb612f35088611a83a2840748acd6c889682f31074314414b82f26c940a582030442647c15f893f043a2334cee42bfb64a05e40a5820304421bdc0bc8711323e223c401888524366c9449f915f043a233415f985b02fe524c5d048cd871e09dcad78f1b2dc601bc04796dd0aea4564c8542bfb23e1bdc388888f1006220c3f29b37153d088637b8711111e200c441917b0442233461f82bf16ee1d54d5142bf8e22) (ReplayFast.packedGroup 6 0x11ec8a294df0cda1c74371828123a5423e8a6814302823f5c444901ea11b591ccc5503fa02e04f47e7501db35e0ff2296c1130a5a19dc391901d0d9a01847c080db067e3c2c7d58143207e096c8484fab9f72096c7ce4f0ba182050c7d5452d822619143db8f65212614b4877828904b6430c430871d228a11ecaa34861a29a6dec0a0833f203d1c763db8f65274248e48a48861227d14b63db8f650226072c94f80db20b63f5c0308059028605f4bbb801d229a4e849649149229e569c2f381971e162cb2089c52d0e46072c8a5852d24721c7439181130f6e072c2c18ff7072a0d7c8468059015a02c48479621315e2224bf480293371423e3db81cb032e569c0e5905aa11b0e541cb87390f6e072c02180410c86065cad3908d1add3fee7d5813d1ff514b608987b7039614b492798be8a5b14b438381130f6e072c84793c30e49423e0e581130a5a02b405987b701ba5f6405780b1242a1c84b3a9af30cf2423c7fbcff7033d423e0e5839735da08d47a1908d97de0764845d96d1872088c5d44f43a11e42347a1908b0ac24242d79c7b703961b34c5fdb571f015f6638397d933ea1c92becc7b727871ccca408ff787b6066a296c1130f6e072c7fb929f06be1d242964ff783963e049ef81968227044c0e58ff70e46160c8a5c6cd00c2017c057801d026a416a7fbc1130e8e3fdc3928707203a401c7c080412fb13fde08987470396091c3054243a122050c7ce411382260d7408b824302260d7408b81cb0e46401c82d4d6f9f3a04f47fb4b11aaa207445f74243a00e3e02089c35f0e0e090c020924f03f6044c058802901e666e2121cd6f06be07543db8f81067e36b4123967504863f547e9800f1f9e17bc2b084671fa211f4588424382863d8c860805504860904019817d00ce050c8a3913d09764d2c3b7876b0932452c89c847d26ad44e6405913d2272450c9e1840535e536b68a681431fad35be1af81d50f6e072c39193a12472045c7eb8f65229244fc8a9905b0066019ca97833f0ede1dac86180550486090424c914f259200ac07293590eae10148a241d5b17e07540e88dac962335bc588501d80c2017c36680af003a04ec7c0cf81027a05047ea4f819f02050c80e5b7ba29a050c0a08fd72506407a728ce5129056de6399873105fe4a9496f82b0a07f19dc391806121da03640a1903eb6ef19ccc8b5b7597aa088c634444589a6133c0468444a0833a241228cf69cdb41047368e72b6e74774aaf5b399ac637d29d2c69f274a68d2c88d4130dca1ed2adbc2f3276d479e3679b390e890cce45183329ac70e4434f84a32b6e64446b186d90dc617dc8f35b7199fa16b46725b6fa6aa682ca1f5831886e184cb0386a327fe15449d744bf90ba1f44a3f84bf0529574e35195d2a573096c9d490e2a4930e5477ec74b27f9287e2af8a1e8493515c1248efca08b06c4409876d274e08944e850438f1a20442a584e9306254da820ce6d2571401e09b8139003a4922802c2eb05e62782801c2f31e770bac5d04f1d9e7640148038f1d0ac2400a79dc141208a3cec820856120856db613882b0b6d70bcc54f5a7d85e669f2db4c2e92d7d4b4e05f92d2b6cf018412380d931756d86c5b958905516ae600e9ab8b6bf1aacae25b5d883612aac3dc06101ba61ea6b7c1d1039e35bac73c45b08b202ccc735ac98e0e6b22dabd5a7032d6d463999481033a06dcc565b4d89ea1aea7e4d1a91f912a3e54789f28efb14043be5b49a15a13a485a5b379f8a3f042308fc2b64f59dc35589d4b60b19cc3935afd85ba61aad7dc555136e15e2285c50b1d396bd635b986ab59b0ac4a2882b2a9a30e5ca6857ffa8ae5ffc1c15407b05600bc11894068c2f1a9430b822f0c816b16a6784d0ac771aac37c85bb0a553c8e2d98e589d1f3c8c6ec450b9d1e58ec7158e711d32142cb68c5c12da16af625196deb55f1c1c3a38726b53320fca765a538d46184cd1a5a2d8b6a3952ceec69d3481671eb6485df29d9668e3099ab2b19f128cc674203840657443d9839b231e5f72cc0c6a932ef184c83459738ec65c8acb0cda105de2f9aca7c2091df95bb638386eb00523bf4b764b4f86222d3c1c2594d8c32463cd62590d96ae64346495919886a10f4bf4590d821a395ac85d80b355d63b635084a908fe2b7ac6bc67d20f5629e72c810d16b1615e20e94a0b0935f042d3983cb087089c1128b64b07b089cca65803b18a457420e82cb27125422b9dc5032e755fbed328f452f9b36442d68daca04b089c5b94aaba04a2f4c2da8aaaaf8f08941138b6eaf83089c1128b6caf5f16c4d6657a98d5267a2102c7070dd608141a857a3844a089c4ed57898fbe1f643ea9269052a694cc2c577db14a502c9d981c333760d52bb7c4a32816168436f86e30dce569cbb7835499ab0c441db8cd52ca55d46398873908015d3624e84ceaddf169c7444e979d2e16b472e51b588720234a5046299f060e5434f84a3003e0234d5894a109a61b8c31491b528155a1e38386eb0dc61b9cc905681884a314ab3ec4a12761322e64585ad18d936be6c985ad1b5d1bfe11686feac3b1424b9d561b86224f6a32ec0490cb9578641c8542a52b474494a84d4ab6b322cada8c6c99af335cba64e798ba239e2ae8d40b20d21eccc52938503865662ad9c69f2816128c23f556b953216d45b455678b5a)))) (q (q (ReplayFast.packedGroup 6 0x89c3118de70d86378c2af89a10cfe0914a438cc28eeb3004d9946c38d8635ac4ba91c510c11b0e3618de71bc21dd468f8c4512ef089cadb477592ee330c3618de71bc21dd43548c452c266d5444d497792ee0e6c3ba86a92bd125de18893db10c125d6361855e90df65cc3ef4861976a31143618de10eea1aa493d88752e451d3e93d97a08d871d3c3398de50d8621dc44388608d871dd435486c30e9e19cc6f28c4507f62ed435289790022196438483250c2225dc4ba86c10d7e0bcc17282f51ad60e4c6f3917f2b7e06d426f877f07fe0ecc93c821d349221ba4bcc7e3111e218693f8de687f758e41fd97228e9f311436187090c221bb44bc8de70e9e2ed43529917305618ec10e8231143e3704c8c8dcf0696218250fc6c3095a303c6f294531ad6287cadb8d1e943f1c243768a1e981f1b0c38486ed243a347c50fc31127251d3e36182810e9e211638486110c2a660c21e96c731423daa361c7750d5225dc4ba8cc3108a2ed41758c4504465af43ef87d90faa1d8c8bd82951bce1bf43a0873f0d860ebc0da84df097a177c06491aa908b330c42286731bca40b4442921b36120874b2c8c44908b1a9466186110eea645c31d982b043a311449f8de50e0a5bf463347758eea37946228845176a287cc8f8de0943f31144228bb50d3a61ac1328a1f0e1267f411f822305d65bccbf887bf0fa5287e6228845176a330cd4487751bca40b466148458eea379442298691a3e3114d84821d243a379a430c5a71bb921162af8775988a18bc6f38de1044e1dd45da98691a3e56dc8e28d6a8eeb31143178de10f4e09943ba47a7844e5bcc3e991fb108a5b34367958e8eeb1864a15874f9b8216cc6e7471d8d4264b4c5b99fc8cdb0bccb464667b3f6373a317d0292be9157e6f38de51bc20dbc341832524fe222c3b1855f0d521aac6f186190e1219a4333823f23a24ee43508bb505d60894959455f92ee25d41e395bf0d7e1b040da84df019e0aec179877f07fe68dc1d9452d85e614b22a6c6e70dbe6c72296c2eb175106460c88398885b200c3f187f530fd0d0e62892791a510d0691393cd2d4e12aa19bd83918590ae6118822f005d09661af870706d1090e36e86e5068260da0ffca1f0abe33942b68cfc83a7303c2d68c0882431534885411380a25154b28822f15bd041602b806d09c61dea03dc7b70a5a1c74082812105720cdc121848f29ba017c057801d068604f403d81351e3d01ee090852d0e3a041415c83370486123c02f801d29ba02bc09a852d020a048415c83370e3a090ca6e80af091e017c00e8343027a0964018824703a6044c81f8d6f2032406c03d84bb03fd096612c81351ff6096c6b7434382421edc296871d020a0ae419b8243091e017c018801d29ba02bc12381d305be044c0078f9d1f9e3f4c14484bb274e07fc7e882591f5604d47fd41ff88c207fa121cf8104860cfc12d8f0a866f0ae4090871d0a5a010c8f180591f0202bc1a183370db21b8ca1a4337857204848f1804300b21c742968f8106860cdc057813500524eec374862f2b050ae6090824703a6041416f871d0a5a044c3db81cb0d9a01049279285091e11f405982b91e8604ac1b494450cda2224a9c8119005603cc07893cd2b0664bc1c9863507fa45443a5869322d612aa15cc6cd020a096c090847d091e117c12381d3020a1c7429681130f6e0ae421687750f4e12ec3a747a7a17e451c19f814120351dd689e90bb02820cfc80b474f806a54a43ba81ff10664d9489e442d8f4e466215cd0bd22860cfc0a0901883ff1dbc4058815080a06c421686452c6904860e981050e3a14b43db913f1eca2184366924f01ba452415c874f212607fc861828908f60cfc8a2901f05ca048215cc7b703a6218492780dd22a645243668f65227e041409590c300aa0ae46d6914508f6423a6d6c03709ba21ec1ed903490c3074c89f87b71eca00dc082871d0a5a072c6d6905b27420cfc8a491532186015415c874f1e9e11ecad39145254e40d2336c7b71e9240720e9d239308e12246d69847091246848a481d3308e1224082866d0e9f096c849466d8a5a611c244923903ff218486141d3808a0164056984708e2122491c81050e3a14b40959a3f21860ae48a28ee9229a074c80f8337068603bc2089212820b04140ff804500b2036c33641ff820a1d3c94f80db2606018402c81ff1ec612346d64f63a28e050c7e941ff9f7214b438e8f81067e3c2c12181ff00aa00c43db8dad08fa3d8c0078fd10ac23f527b1c50302863d8c03384bb22721dbca974fb9a27a050c7e7474f820a19b633690ed028622247dc41058e9e123c082930321dd04163a7848f020a424a3a7d9ab0d9a018402f8fb9015e007409e8135200104169d0848f229211ec247845f247214b49d0871d0f6e03340e5913f228a43bc7b29153007a101494f80671fae416c0be952f067e4dc43b590c3020a1d3a7a4c73109ad1e9e19f8f488e3b14b408983648cdb43b40a090008a5b072c29687a731021c74030805f015e4e2a089c1130cda14b62969109028622247df466d822619b43d3c6cd0e3b123c885466d822619b406e80db039602bc05886eb3102401c09a8029062a5e1407d82530f4e6412336c11300b201047df814322125374885452db5964422089c6eb02261914382852d008604ac7a78677211e) (q (ReplayFast.packedGroup 6 0x6aca023c75b008e04643db967e8eb70e543a593fd1d325e3c3ad8f831cb24b546fe93a3084a08d4765475b9cb2358cb7746b5992a1e8c16f81ef0e960e540cf926100ee2ff49fe8e591d325e3c14a87d323f62a4c191462b821618aa332d1df054e64d22e8d3672fe516f68a880608a1757c4628443b8b3262721f8c6f322465972183d1c9060d0fa62c89896835b422487582891ebd062e0f580c082d306b49ec827d0316650c1f4861307e21b7c0b495b30cca0e8a1a0c47f0b3905a61f4869d0c26062c66a816906826be4abd4341a7b209f4ca1866482d34f6413e818b035a0fa4309838d0d3a1bb439d83112ffe650cb2983a3279a10ec0b48341358110ee1db838d06221ad41f99ab687e30e3418897ff076e25d49b043e9835a0e340c59943076e335433e823507461a7c1f48ed1210e029c4d086df0dba1bbcad987110ba22214850885d0b7a26c473643e9835a650c11a83a30d3e33540c5867d071a4f6413e83112ffe6684b2983b707d24b5405383f106a20d6c1f986dd08760564d97443b97de6b5421d808d1fed10ee2eb915100b10fc6ad3965287d30e349ec827d0622062cbff827b3342650cb2983b70e5e3b546d6825b307e3b720d6c18b328633540d686ed0cfa07c611a8bf91da106b61c693d904fa0c440c597ff3342650c1db8cd5035a25d436e81f10e76029c1f483f307e2651c2e88e630a161ad4abd864108761a0235ada430465142e33e82352202432c12d90a087e3142c33e82352d3e68d42e88e6320c60fc4850450b8a16199602182328a1755ecb3a864083e30edc0c5838d27b209f418897ff035a25d436f965304f66684ca18cd50e621a74343868b0d3e36b433281f10a1616743e496db0bb107c66d686b50b3a173406081f133e20ff235ac2350cfa46cc5fc90a3364e3e9a332c3b719aa651c648850b846a19f428585d11cc639e486590a12f1e5d3c323940e87e32c4454741ad876e0e341889ab683174f6418899a13286594c1db838d07e2062c0d687350e5e1bb49dc8dad046a5fcc1d1866501b20ff2332c44f01c6134a0d6d9430e1218640c583f1035a4f6413e83113342594c1db838d0dd203fc332823507461a7c96a80a7169e0fcc6648169015e1d6c57986b50872495c26a46b5805e104435a4cc9869e1a7c07f815519925fcc01780872c42067a664d755011a68fc26a4665b2861c241db838d275e5b7c32c9264831733540d683f10c321c2418896530cca1cc4397874b0dd23324d1f811703161354b594cc98cca1d2c66a81ad2d5e594c18883f10e624ee4cd0838d02aa5fcc0f587b7033d19961c683b72ca6650c6d683f1035a1864384831119aa1994b0191b322ee0d6c3748735326a4ee432c8eba8ccb0edcca181ad27b209ec3328c918f4607bc18080e334b519961c683b72ca6650c6d683f10c320c44cd086650d3e0d3c66496d3010e02742694665835a38621f8c1ad27b209ec18899a13286594c1db838d19aa1a2c34786650602324439d8dad07fa1bb406091351e0e08d490b83a307e21e8c70c4c91aca60c4430c87090e5e1ba407f841b035a14da5fccbf91922089c5ba4665a7b21a2c0d686190e1209f41889653076e0e3405780b30cca1cbc374841b083245dc1e181eb238e067a332d3d92ca60edc6e093050cc93706059838d02b25b4c0f5844f01c6067cb1097c926f5199605980af02d200ac25594b116810fc63768235326a0fc20d6c6190e124f6418899432ca60edc66a994702ca06b4251868f2b56166c9f686e9046a643cc9a811707e33aac758974f17f106b6384965302ca058c6e094ad328e483436c861932860edc1c68cd506d60c9408b9435169e373c398874b07e20fcc9dc85870af21aa433281ad326a59dcb7a8ecc835b3f947f08f931faa3eec7818fdd09d206b26e7c73b25aa1a7411a990f16493706b2981630e120c4430c994727b209eccd09943076e0e3466a859d27da1ba439a872f046a4ee4bf9811701b20ff422792f709a6643cc9a8eab1d663ad40078bf909665e326d6d2d12bb92fe66488bf89adf0724a174d6b8e0a5b5268fc6a9078d33f6902927c8b17184c7e686ed071e1d5413b93e30f6a162c2ba96dd32ca504cd2291e1368e45dcbfa4cc38e525b54ad145c18b82157a622c7053609303e35286132a0209dc0979b0f0f6663da448c30b048a2244b5e4bb58c2219cc38296c7246202fc16d84552be9157e2af8c44961b21bcb8b4975871a2682361c21d0745199e175824532465af22afc9751ad6199c361855f32ae374a2afc9751ad60e542af91a31bc11b0e3338de71bca1b0c6f1927f110645ec44587630d560f1c1cd971312ea35aca1c99c705be1e8c6ef497592ea379a50fc6ed27e125e63b1970c92eb1b0c6f186ab0d86378c4ba839b29d125d64bc8879198625d468f831127b62ed4177970d2b8a21d43e8916d052a09940c0838307222c324d0c3112e2a49924bcc9751a3e1b0cb89855f1bc208744bc96cf05be0bbc5da86a5071e553a4bcc3a519860e6c4ba8d1f0446586c5da49758d865c4c2af8de1061a0e7c4ba96090e82087444d88a30fde200c21697d3255a2c3413282df05062ed4352916092eb1b0c3558de28abf157c68f830d0d8653cc6f1455f8abe35ac6f386c31bc6089ca748f450cda0e6c5da961b198521861cd961a8abf) (ReplayFast.packedGroup 6 0x4e24a84841d2ac92aae6a59696935f2fc42d68bd68f2b023421e84d48e3f2e442d68b9482cb05943548b51163e2d0435599e9169905960b2871f135e052c3ca8b5116822b6c58f869f1a0a2bb43aa8aab2cae2bfcb0988a310062d440b2880915b5341637e83ab1bb91c7e0b28adb16a21bf45a08b1f0dda1a8c38f8d050f2a1d244c68aed075636b46eec74111361fbcc809ae124e936b658f99811681341658f8b4133022c7c5a8816515b636b41d58aed1a0a2d04a8685bb2c861e9430987b304fa10f4a3d4dad82ca2b6c5a886fd163e2d04682920b35b21d02682c16515b62274443902c8e3f2d440b28adb163e2d0457f83a50e3e1e5468f99768e3f1c7c57f4ac385de5a3238fc16515b62b0c5a883a5163e1a8c33694e9043a62e45a6437b8f4a184c3d98275283e10f41a4416582ca34146ee89ae82cb05943ca837b0e3e26ba1bdc70902ca1e541bd8b1f16821bb4351945d2c0e18445a88dad05d62aac7e68d8d0696185c1179a493055377658f8b410c264e926d6cb1f16825b2c35484a3277134160b287950e3f646c56141658e3e521c0b28b5116822bfc17989af163e2b0c11395b715da1d54661c23505fe41ea38fc6eb06f62c7c38f872125a91c7e38f8165135e330c66a8d051585330e55582eb02ca26bc11282ff046a41ba38fcb41163e1d5458f8b5131a62bfc0b289af15da25dc561416596820dec58f86a316a2047457f945d0e3e185464a8b4d29d20e6cc9b8ac306220e146d68165280e2aaa64ac6a30e0e1baca9396070c2210f4c8c86e90696409cae7471f8dd60dec58f86a30e762d4408e8aff0e0e19cc38f8721169a53a41cd99370622330cac8437b95860dec1798c9486f70dec555838f15da32546ee8803255a2d426eecddd044e26bc58f8b4110fa66043604ddd86f62aac1c78aed192a4edc5a8437b86f62d346d68c949ba70ba46e7c7c304c536e611182e91b9d36b611182e91b7226bc6d68dcf90ee37063df82629b733d145a84dad963e2d04cc0970c992b0dec57f8393071a3254576830d15562d3458f8b412d9a1f7c42a958b34a626ba1bdc37b15fe0e4c1c68c9516a22bb45558d05135e514c3ca8d6184464872682caed15562c7c5a0822d24f21f7c42a947f0c4e1074306938686f71ce45a08b1f06f62aac1c78ac315da34149b38b511ac225dc4d74d618e121cdc39c86112a4e62e4c8c8fcd045e0d2a682c73906f62aac1c783cf0f2a2c7c5a084a327721aa45a89937078d0dee140837b046a34142d68ac304460ba414083cf022e571c17f8f989a0b2b0c1bd89af1a0a2cb41ccd27b0ffa21d4bb2437b85020f3c1cc873306f53416561822305020f3c11a811703ee6664c89437b8e122c7c1bd8b40992b0e545614bfd97ce392c6d08c7d19e25a3cb3d4bef8e0a16225acc7050e492c46b1b8a471616041c6214af38b6a375a2b7c55b0ade157a0eac1d5358d2a4e24e9313275d25d62da8dd88f930e5c3e4926131a203c44ba4a8f8ca64c342ce497592ea184c7e6996f057248ac0174975886a59f23e4c39712ea1bb496a83ed0f921d324bad96f0dda0e5c96a83ed01221a948d286c5293609c49f747c987da683ccec9a788cd74984c1298d087db1bb404883970d4a184c96a996f0f92645c335982707da07ac0f2949904e2030424e949b369a4eba3e4c6131f9a65bc1cb87c924c263440788975318a04bc13a9adc92eb65bc31b967d05711f2635286ed07da07ac0f2915d293218dc13893b1249a5422335d60732de184c04883970d4a1bb430a9917304e0fb40f581e52932174490b98790cd5162ea80858a8eb7602cd194047808e1f221dcd05f2b3d011e5798f231c5e2a3c0238d631ac10c8610e8803344505d60ba810324fa1f6490d92690ffa674c9a6417581220e5c930819d03966172023ce9f192a011c6dc832105be0ee490382651e4638bc0ba94990eb50ee619080471b7205d41dc875b85de2ff21dcc321043a0b7c8ae8dac8643011c6dc839f07a61ff43f7934d30b205241328dad0b2e2a3a0bac0471b720e7c64a8b59314e49f4b9b87d924d205d4c2c42f9873e024417c87fd24361fbc93e961130b10be6bfe92ad03960b7cc68915d02924a32023c7c90772011c4ba82f90f463a4c1908d6104de0e4c3ad838692eb0ee41908d61008e1a849ed82770dca6aca3adc15d0eb50ee61908d610772011c350827735661b5c4ba9a4115e525d6023839312ea2d62190ce59008e0c8435286ed0726467c5f7432186422a3e5888e888643396464a8e9f151e341437e83ab1b822a4c1904dc191461d043a185b30d5216ec87e8e2e86433a645478d05061e1f8c11383208d6b5af411187df0faa58ca023c7c9192a2bcc3a58bfd1b5a492474c8dc10fbe1f54023869f306647d403b95950d6a099434c9965285537069248e99151e596c6824dad9cb216cc7174cc98dda6772648c30d04465b34175978895e72bcc7494a8f992a3964547874b17dd2a3e72c8a8f17df16b47494a8f951e05a46b0927d0fc220e472c87c9072a2c447448e7514d614bc2d985431c5e10749fe8e99084a505c6fe4b118b4e3962579c5ad1cb12a3e5498e5892eb16c48cf8e928f932d642da8e588eb71694744404783de1d2c1ca869f27fa47d464a8e99008e0244dad98e31ac20524113923f2bae0e6c13287a33016))) (q (ReplayFast.packedGroup 6 0x594cab8b088c5346d4314468d9a8216b46aa45bf809e1106116927b0f7a5d821f6cca10b5a329a043ce1902ca021ccab875c810f31f402782232cf6487449f8aab02d233c2027c6c30b7e1d7402781650882021c1f68b411c9516fe0b2804f0882021c04886a707da0e5425180e12942194cc06846b09ea225c39d868d0f661c7c2df48978db21b5cae8471f84ea57922dfc6a709466824329809122ba576c2df930d1c0d1a3637286dd0c421a34a0298c488d70244a5080e109461a9c8349a050d2e1b8c37286d70dba09c4c528a8f280a6afa101d89b1a7d021e3618441009e05945f3846b1bea1c7c0438b870106480c5fa99770d523412043cbe702ca11046fa871f0d8611ac0278395040662644f68b6f0e2a646c950888b1106480c081810b0ec645ec37686a317a62f6c99399c707e626bcb82819932ee021c0ab85d084072dbc0b286c317ea11ac93f888322f6222c3b186f117ce11046fa871f313227b41038bd3338e26bc30c82028e2f655c0b246c382ca1104cab804e8883013c5e391c52e0217ac442921b08822d3462c86c324f1110670c8165328e0c8604187bb16126c2410e893f18b1013e0b28717064238641dc8321169a013c19085eb088222122f5d7010e221c5437a8a5b1c2216bc71b45e9833a0994b114441a4365c0462c9279043a6c24d4943b982ba09dc1dc4321809e0c8438b8daf0eba11042f543218642013c38b85eb02ca024454285e9043a1f6c63987152316225a2f4c5eb0b5a17a4c8d8c308bd305948ae82df0bd12a160b28da118fa1f6c57685e88643013c38b85eb06420a9c0b28daf36e22bfc3ae8df502c90c8602787170bd60c846d78a851aae2c7c6454a859d2e36bc0b2839705f2322a190c04f0e2e2a1419081650bd6368461b87db043a457416f9a650e9a5b2c8ca86a90dae41a2542c5eb062209dc5424b41b23631f2542c165072e63141c4821d02ba1f6c63e4321809e1c5c2f5832132360cb2190c3210e2d225ec2b862c864305941b98a87064232321b9c39724fe67541cf8885111e072c3f7880331a20dcc1e945eb82ca1f24590975f0bd6225c5a08d53150a321a1b9c2df02920dcca4c4b4182ca1f24725839702ba45a4c688e350736072c9474a8582ca1f245428321861a1c5495096010642223a44bc5eb02ca1f245908e4b33d637d46a98897190d17ae0b287c91642392c2d685eb33d637d469f889718d117ae2d681650f925d7c5908e4b0bd6457416f866d0e2a54fc447839b100645a4b2f8d3f02064a84634466d950a5d7a2f5c1650f922c8435383970cda2d022f4c5eb0bda17a495545ebaaf217ac9754b4184720bccd2191970396140c975466d82ca1f243368e4a86eb49f43ec9269061a0e5cc62915d04ca0b7c1ba95e30292072cc684b1fae021d740b2839702ba508c8b498d102060e6c0e583d50ffa486c113832295ff1c646458897873a05d238ccd430b5a355a38bc04f08d605945f38bc71bea1c7c5d38bf5073e1c5c2dd9ad7078d1c5e027846b02ca2f9c5e38df50e3e2e9c1cf951888d72f642d68bf283f3226c0e58362809f013c5d3889716de05945e38df50e3e07e410e97c724061a8cc5c89af318e2fd20fcc165178e37d438f95b717e9056e37590690d3e128c38394a109a611acda6982d317219dc9ae40e182b614d4c52404f912e0594027980d0d4e1f241cb917d1802560c38b802f23ba465cd21815701c207e238bc165009e45f4336c20b1ed1185e113866c88830594179809122fa128ca50821d0ca61074b9d441199ce16b467f440f8c4e189410e9802809f05942a78b1f16121a945a887bb009e549c71182452a9a540457f404f96a21eec58f8b090c2e0594b4a854f301a1bac2208b41292e013c010840f08221034d0d87170e0a1c64b1e85a327be0954c924b4196820592220c54f16a21eec0b2844116835f2c2dd8b4088832d4458f8b090c2e0594b4a980d292e2fc4027c04f08812fc637086e70dd61034bca97ce96a32c7c584861702ca5a54c069501169a2d4437386e5062a013c0178d2f17e23162697c61702ca1a94a9398ec97e3603430b8165072e6004a4b85a302922fc410e95d704ca4d525f8c6a5349218f2027c6a5072e022c118804e96a31bac38386172d2a1a941cb8b5102b62e549fb808b009f04bc15882b3009e6c8230bc617305619e4b7c4b95845e08c49fb4b518e0e0e5c3758b51045e4774309834a96a31bac3838b51025e4e4c33c957a96a30e5c830812e963f2c7c2a78165072e316411397592b6e2d340ae831104ee0e225a6cb4d1a7a34ba5a6c5ad33952c7e2a787bb163e31625a0d3212eb12c7e1139a830cda1f7c42a862d302235fa57fc3ab074a344a56dc6a1072e0acc156808b28e9225e5f38da12cf62b6c44b839b074a586c6784aed843a687a44bd67b02ca38643e48e4b01221a9c78d82773406087416f83d30ffa1fec42e917b112d2b6e375816517ce0e5c70c86a70e7659ec0488da115560e7c56d85ad0b4a0bcc45094e9100239143b186c10d5245f4576992c95b736845f38aab02ca3864b3d839f0dd60e5c353873b012245f417994e915da3934d9e8ada95db0e5c138929b052e437c39090ee95b72f9c6d081651c3259ec555839f0f92392c1cb80910d4e0ac4a4c821d24c6393430c980b05be059470c87c91c96) (q (ReplayFast.packedGroup 6 0x1e06e90b109ba036481e80d11e8e000c8598127002202bc9b2882f105a2054412876d2a5e3ea41f68007089a15240e943ed81a23d1c06c903d2a5e3ea406180af00fa0fb40b781730b1a0e768d9903083f7036481e80d11e8e037485880c3097600dc9b2882f105a2054405876d30fa61c403e8ff91f5205bc0fd4003824e0e7485680d11e8e48e400190aa882f123c85b400381ba42c425d8002822b010408a400381b240f406e90b109ba004406180af270a4c142ee858d0a2220b43cf88250eda0fb4a81952f000642bc7d4859904ce4b2c8188feb029d0fb606180af2a5e01f4a8183ec873b049c0598ed3216e11e420b9356824f049c85a80dd2162179c2a74127a16a049c85680d11e8e153c221806700ae037485884df0022030c0d4871f09321de4415925f0a2212b425984bb01b642bc85590a7008a42dc244839c8e3f110c06e90b109be004406d90a705760adc85490a50e3e20bc4168815104a1a3c8578409096661dc92284950a9640c42c68ff906fe05b238fc01101ba42c4061851109661a3c85747198d7a42e2101c68f2171049e85a8719024e42bc06d90a7057a0adc10190b8824f037485884df024e20b4412876d0e3e1d4606d90a68e3f037485882bb056e42a485280d11e8e1c7c43890aa8e3f55749a5858d0b2205bca6c9030824f004406e90b10186144425984af1e8e42ac06a90a7057a049a38cc00b0d9703447a3468da79642ca005c00b0a9f036481e4127a172049c85b400b80ce037485890b509be153c4028499001618a485784b3092d18a68e8858f88fa42da2a7c01101ba42c4061882b0a2212ec25990ab215e11c48e844f580a63fe21f6cfa904ce42ba008d0b707da117c0088443a172037485880db08231af485343ed88be037485890ad08c2611c855439d881a1a3c22190a50c6e4f9c83242ed802242da133c16f02e640c4078953a84071a3c85241d391023fe20b2d03102b7569c7fc40879d761cea027c54f0d3e056c043804f050205940e98df51b4259ec1d286fd0406392ccb0832107a65b3c73e87fd0d5218643e897830d29080e0ad81650a9e013c14081d31bea59ec37e80871b420e94b61874d32c20c84d0796cf1cfa1aa431741d38a9e056c043804f03a6099c10183ed34ca38d4d7399770fe61aa44bc42038406099e0e9815b010e013c6d0967b1556392c1ce86fd05d263bc43596ce83a7021c0ad8325009e0a040b2816f0c46074c6d0967b15560e7437e830f08226404ca2806b04ce482463e8bfd2cb608b43ee82ed0fb25d24a0d88790bc21f94276858f00a61d44a9e97568823021c6d0815b009e1fbc3fe880887db128c34f83ab1a0a1aa487e86970b76099490592a93201074e0e9820382b6153c043804f1a26259c40494e736c5074e0ad854f010e013c0e99a6505de0e749089ae683a7056c2a78d050d521aac87e99e9040616ec990415b82b6074c0ad81650a9e013c6788df507da13d4bfd839f082113d60ad8087196d11fe251869f20d256cc23f93ff0db2168427a966525a9080e04397cc82b7021c027815b1b4259ec10186290eb9080e0278281010e0bfc1018aab1b420ba42a781650dd6620c63e82230d1a08d4837872119851a360278c7d044605942a786eb31060e44cc980871b420ba41408613341e1a34390861526fa5b7cabd894300a24f34c1385d7057e072c354839b0d961f72346c6132d32013c63e8223010e3684174828120de111691393cd0a6d0cb61748db90d81080e0438da1009e0e7cbfd8c7c82b7021c2a784a30d3e013c101815b34ca548c11192791b721f7cb8687d50d52627c8b6415b840605942a7804f050237d47c1808702b60cb459082252fde67a430c86a90f665c8c13288750fa25bca196c0e109461a7c866839f10025cfc3b185032e1a47bc22286a9087267a4342906882b705942a7804f050237d47c1980d0d3e128c3ca97e926aa463c13299770d52682c309871f010e0bacb7a86c110ea21f43e888030522433403b815b1b5d080e2a784a302ca013c1408df51f061a7cc068967065a080ccbb871f0c26682c9aa98310f2a1aa48c797e92dea1c64a67815a865b013c04381650a9e37d46898f450d1a67a4354874f065927b638f957a8d971b2cb6749679ab216b46a246298c5231f23ddc22330311c5e3398c948d874b54a508077031a6b94aca468d82ca153c73e8df50d1918a611182e90b7e1c4436585eb92ce5b322dfc2231ba6223a2a7c04f0a9e088c62c454f98b2013c043975905d238640b285bf0f7617ac5a693b70a9d17ae1c8831102ba45a41c4839b04ca6da22dfc04f010e5d641748e1902ca5af4bdd93430fbe2d341cd87d507220574bad838686431c041d286ab2d9d021e04385bf0642021c02785bf0e1a05a42f58b4d110a486cb8b8c58810f1b0c2df8629010e013c38b89afaf525bd244bc6a92e451c7e2519b6e8d8705941ca86292c0e5ce2314c6c302ca021c02782811bea16fc38f96f5301a1aa4070862919351c7e36185bf1c6a013cc8d82252cd6322238bce353236548a361c087330216fc027972310ee221c36187152cba3e22361c5bf2dea013a2dfc5bf191616fc38b8c588b7f021c0b283950b7e1c7c36181652e0237d438c471f810e16fc027871f2e0265dc3548b0c8e3f05941ca86c38d3a04722dfc5bf2ebe) (ReplayFast.packedGroup 6 0x151c2d59524805700147a384c5005605bc9da402b812e166c7698001000a3d1c01584c503fa5fe49da41fd800200147a384c5249a4ed404b8ed3000200147a3802b216a13148598075030e5f2c81e81a9014202a615a803f304200bc140827103fa6814852826b2f7e0c1a050c5e500063ea40088403081a104c85590ad0a7e118c2a280a0812f3b4c00080051e8e00ac85a84c509de42cc0018fa9002261b4a6491a70956061c85590ad080640f429f846324e500ae2628599038610ecc36802b0042187c0c687eb012e1a849f185f724e102063d680a8800b0014040846c88e75e948ec95d488db000c7d4818302c90f9e1f391cb284246fa22ac5e3215e000c7d4801109ee42b42a2853d0afd1136b94859e8887104ca5f90b686030a048328289214e01dc32d82cb00020c020b2d0b702ca00048d7440b8abe122485b433b88ca0cec8564165a162000c7d48033002242ac9a5876f0f0e05942a0811082cb000c7d480e701d205921f6c46d23a10ed62608380873b000c7d496910f1e1db425b952e86db12b426084c506da42ac7a3876f0ee21db403380c50f221ebc1da9031233a0e721dac0031f52004407497990b4a3d4a1cec39d038616641da439da15a015c0018fa90022000485a9b490352056c3bc96b1056a3fe40df924c870313bc000848b0a490db60018fa9095a1314a978f468153000492684ef00063ea43d093250152429c96f82cf06d902a60018fa901d2068c3d0814f0b1a0004926830721720044065826703ba42a416a8381216602a4856841308e650b430c93908153068c034805709d602a21c0c5dd09de17942e990b4860f004416882dd214e099c85442e7881a0114241953285c3000c7fc8fa901d200448d090ab26661e0c3c698f3233a42b2133c0cb25dd077eaea971f2665056e2a5815a8203077c858840b01564744b6290b908aa13f405e80bf00023b4c35e90a704ce040427f843e8203040494a4267899a68ec18241df83be085e000847b00c10836a678f4683f716642ed41dfa15642c4859846700063ea429f80110b1e291a031c00100c5028e25684c7014614420e9c1a526ee152400a87a882e711c49a84129a34242aa093d1a12161045615a80c0802b20443c6844d002a04a2008c011216203e6040800481e742c4076d4cf0103123485b40118f6e004203fc485216d004600890ab0002054201ad45f0d2100467a390b700020184247847d21661584856400b80024dfc91c90ab20623ea40b892c9216a001422f848b08f642c4da480cd0bce00dc003c7b71e8d001600080608007493c000c6cb000a42d406c903d01ba42c42f384df0022030c03380070a2220b441588310eda1ebc00196a500fa000401a849920ca4c0c85382e10101000e0058fa901b240f400180af02de05cc1ce400781ba42c425d80072155002e06e90b1000a42d406c903d0bce137c00880c3006605f401b90ab000e5d7403e40078006037485880b3095a12cca6390ae8007001400186e70b1a167c3658003000e05bc07e80af02ce036481e817d1f520104b8d40078a9e03447a380dd2162001485a84df0006004406185e70352002c85480f91ff200dc855807f0b8e214442987910f625a440ee8fa90282001c859407f800a42d4059854b0a8e1a34856403789765d749a5400b800a42d406e90b101a23d1c00596a507a21d42005c005216a06a406e90b10bce019c26f801101861ea43d8884d10661724288873d096642e4857868f058a002c3bb80572159001601b80d9207a000c0688f47000a05cc0be90311f5203f408a4005800a42ac06e90b101a23d1c01b800301b240f40fd934b0ed61e7403f80f9311e4c147fc9163206101fe06e90b101a23d1c00290ab26961dc43d780db214e00dc00180d9207a07ec37286e1018602bc76990a907ee0f4457d81db286a4bc47fc8123159d00de00290ab0006036481e81fb0022037485880c302de01fc81880db01a2429c7a39909006e12ec9a592230ee21ebc35e90b9060e42a41fb83d1057625640ef8d6710f617bc26e90b308f642b203fc16f000a42ac00180d9207a07ec37286e101ba42c406180af1da6036c06890a71e8e00dc25d934b01da1dc43d786bd21720c1c85483d10576077c283943509ea21fa003c4870d9900160029239216500160688f4701b6429c00180d9207a07ec00880dd2162030c05785ef01e605bc0b98007206242bc07699bb09b601fc1b583810002001495a90a481e7074c0688f470006036481e81fb01ba42c499f87b11066049c079840b081a42b485784b326c9049e06e90b103a6036481e800303f64cfc3d5876d0bde03447a380db214e030c9d5807d024e12cc20690ae83f7069c0d290a901f23fe2079c0d11e8e000c37086e7015a3b4c01a803320ca3ea4079985283a7036481e80030dca1b840578ed3028250d47fc400782fa001a093c003016202b41408289050a4194852820d00a25b7413f40ed80061b9437086e701623b4c1408285042e4292055c46f216d028e26d90ae800f099c7d4400381ba42c400190ad01b6429c35e90b9014642da001c0d11e8e019c06c903d01b6429c00190b3024e037485880c303f642ac00384ad096642bc20698dd087616348188173034602ac0a780e501da4b247fc40ab89ba015c2f792430f3a02ac3d482e703bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42cc85a80011da605cc856805701ee42c4279925b01ae132c2418111872e290c2fb852281ef069c00290af00da004400080cd0bde63c43ac8833014705bc05193c6802700ac8598005215e000c7d480110a7e004c029800900ae3fe485680fd1e8e03dc08084af216211dc4b84101800a42bc20380031f5200ec008842b100e20344028789092a04442c6816f02e2580c81840fd896a4d4a009c005215e01b404b90a9034e0b240018fa9002603dc7a380c5096a65043bc40f788be533a009c02b2166025c854801301db033406290b101da3d1a009c005215e01b40d382c9080e000c7d4853f007600443bd877927a21e1c405925f0f5210ac25684b51e8e00fc9da982102de0a041339333214e004ca2588472149025e0018fa9005642cc07b90ab0a7e42d400290af0022000404b90b923924dac7a38071096a4d4c0749030812f000c7d480f7215600ec85a81c90002025c279942f214a072c00290af058603f49b6807100de40c40cb8f2b1e8e229425a887a81fb001485790a52156000485390b7091a46e483293e70f9a20a4973931081ef468404bc00d1e8e00ac85990b1216a001485780031f5203dc8568101215612bc04b80fc820342dc244809281fb12bcc3840f7800201bc9b590b9039213f406082cf082102a6859845f08ce11948559351215900ae20b802b01270034106402ba16a105c00082d2801b000c7d4817d02c9001e062820c800b00347a38007207a000c7d4817d02ca00141b68380801b003431490ac801b000c7d48007207a024c8188171034601a400680a90056131485880750022000407b82b50182072485482c904060b1207bc4dd00ae03342f68758812702a400681c303f5003601584c521620034855846109ba001c81e80cd095a000c7d48011216a024c0d485e703ba14440b8882f206220540ad944e815300ac26290b1001a42ac23084dd000e40f406684ad00063ea400884f9093642d404981a90bce0774288816f02e220ac81890432c063fe2015c02b000a3b4c9da9821072e02a42f9926a815360849da802b000e000caaa8f128057001c81e802b216203340018fa9002242d40d485e72a82024e00280930f5202a4008800d21561eb440a90b5000e40f40028003289e056c821800b80163fe2054c00d2156117c23091d1215900ae1c08004800f001c00280031f5200ac818817701034e840b2402b80ce00140018fa9002200ac7fc80e704d242d40d9808124960ad422190ad3692152c92380c7214e0286aa490b6810300140158ff904d242d40018fa901ce0034855801121620204049c75f2159020623084dd002f54dc2a5879710364d8a006c00500063ea40068f47002e05940be91bb207900ae07b92c0802f0ed4002400d800a01fc4a14005800a3d1c01f802b001a42ac2638471121d0036049816f0056104c27b800d2062005c85a81af00063ea407480051e8e42cc00893330f061e740a7858d09561314858923d0101024e01580051e8e00fc00b90b5001a40c485980031f5200440008095098a131c85890ab08ce178c29f80930afe16042a3870d02023fe412791bf02e240f2049c0031f5203a400888430f0a4ccc0b88080805700147a3803f002e42d485980031f52000485685450056025425684c5098e42c4855944f327e61c2015c017216a42cc856854500063ea4006903101d200440b781df21560b9c858833b0815005e00b80051e8e131c85584c5216212b485980031f5200ac8569871101620bc9b28081a5fe40f2015c017000a3d1c015808f098a104c85890b708fa4beca668719214d00ae0028f47002e131c8558001007e024c0b78081207a132476981930bf6013a00bc0051e8e60840028f47007e005c85580031f52003481880e9000a3d1c8598011000202540b7933300561e0a040c0031f5242cc006903101d200449998787034648f48588081038e0b82015c6a1072e05bc33184f9206201d400180011da63c4c9358f07037a17ec13890a526ea42a49b5916b35d5005e27c800d000a3d1c00180011da651549e383971e2649ac0de85fb0bb100360028f4700ea000400690b509f216640e180c1002e05bcad5816b0052007407e809501264f6c264826f071e4dac167949d30cd005e01590b1216600147a3800d216a13e42cc94c92156119c0018fa90a7e00ec0e1800100ea030400880a11ff2039c99987830f161f14408880f30fa42b48d384ad0856005c05499e5030e40f42f795c281530ad41b5827b04da4292050c00d216a070c2cc84f900ea000407b816d27060f04b724097901620bc9b2400d805642c40028f472166124c0018fa90022178c04b81fd030e40f40d480a1019a07743d6879110465e947fc81bf01ee003485584c70676115403a800101520302006c0cd0bc600440d481dd0f5a208c3c387a900ea124c0018fa90002119c99b8009001a115408a849883fb025c0028f47005642c401f90b30bc616ec0018fa9276a131c855853f165a1814a1083e715f23fe41798473214e42dc97d90ac812f00147a3802b216200fc85985e309be01d40018fa9002200040b793b5095a131c855803b0a7e119c04b8511105e20543c8880b10465754bd2842b085e16048568ff90806052c27b93b3298a5fa41ab4097805642c4859816f00063ea42f184df0022033481e83e71ff2) (q (ReplayFast.packedGroup 6 0x16ec41d9a410b42463c9d995388097128c34f940b314a5f8c2dd95a70dca1b7430c873f06b61aa4a2b8696807b655c1ae977c80770e5c04885e9318900e6379966d0c9500ae04582ae80331a94a9398b92b5a01449674017874a5b3a008c123112100369ef98cd089900262379228800f0bfc11a800d00120bac0034009801a0044004823505fe1f6c5b182f3000d003684582f30019004e2ee804e801b0034008822700250036008800905fe005c00682ff06d2123c874400d85fe1a0c006401786d25e8c2b390e6802708945b5401185fe14b4008867d0d06191411a836908be1224123847d002500564f782231411004e83790e121ca438c01e89d1036210147a8881326726082008c52d05fe00361b490e88017123c3414009b5de08d45fc82ff000f0da48374005808e27547848fc680076c4c67340018002018c000858f00063ea48558005215e03e485884af000e42cc29f8467358a36fa003c2170003001c81e938d215a001c81e80011ff200242a58549216a42cc98c816f0f6e02047a340098012001485790ad0812138c0058005215e42b47fc8009001a61dc22f840909c6000c7d480e700ae01b4008800132be5d4cc9d8325206242a498090650072125c413875704024f4c852400d800a42bc20484e332b6204a005d95b0f1d00267fc8005215e42b425680092162002c85584b51e8e000c7d480e7000a42bc2718007207a004401f93b52a8647340b79031216606ac2318549266600543c1400b9ff2049c004c4ad00063ea40738005215e42b42048057000e40f40368011000212cc2578f472156012c06994552a8605bc81881ab0012033c85391bb05320a8c85990a520ca15248ed8201267900260d580031f52039c8568007207a001485780090f1e1e443cf8105029e0ad42c890b5037a4f3c28090b9057a0b0c8538299214900260d580031f5242b4003903d00225ac42a491bb2165001e00480070125002600480072162179c0668005215e13940018fa908be002c856800d215600ec20384af0a2220bc23d880b30de42ca006c00b015642b2005c45f000e00347a380092162179c06681a9000a42bc00880010812002c855807f216615148b28817102a1ebc41780a3267d002e00290af0812002400390b10bce033427284af0a2220bc005881522c9001e009848b0022000c7d48005215e00240d491a12156001c2ee80171e8e55840094017896a54aa003c013002e001485780031f52002427281a900da00042908529095a13c48568057000e1de43b6952f2ac23d1a009d0b3234242ac00290af00063ea4004802b206201c400980190b1a580c0b690b70722072ca59819e80e3001485791a1215600240018fa90a7e101c008845f08ee49cc8564019a34242ac00490b300063ea429f85e5002201c4420809508be00642bf4095a16601c442080031f5200148578009234242ac015903109ca14fc2f2840700220004009809524a615fc4278463104a42b424a84f125cd02560df85bb000a3b4c2a293df215a13c49a2845b082a4fd42ce8a7080e3001485791a121560024272840700022044402884d2baa125492990ad095a0064a20402b81d205c42c893372a5a565a00bc0090002005c00c800b31d242b2005c009000615140ad854b001642ca00cc477091642b42a290b2802f001485791a12156101c00480031f52004400b845f08ee122c85684512165005e00b8ff900063ea400c80e501d2534c8184019802e3fe401590a723624194052809f234242ac00481a9000a42bc0018fa90022000404a90a5058a0b0c10090a92172006499494310f5e01c403785dd31f2077204ac0171ff200ac85382b5234242ac00480031f520044039809521720b2485481c525f242b404b81df014242ca04bc0031f5205bc0be99691e8d025600290af001213940018fa9013a50c40df85dd206205c41f4402b80020aec15b82bd2152429485c80732651005e00290af234242ac004839d1e8e533c0018fa901ce001485784e50022117c23b80172159002600290af0012138c85684db2162139c85c847705d9004e0018fa9216614fc00290af00223fe407394cf01fa3d1a004c02b216a002400980a92161004e0948013217200ac859800908be118c17690ac8013004c85c8097215242d40008ed301da002404a82bb058a429cacc80d7230e42da06bc0031f5242d400990b90002025c85480ed001202541629599038640c40b880e9038e3fe40d3802b2166004485885ef247a074c85581732159002601590b3216a001485780031f52014c00480571ff242b406b90b102e642ac29f84af0201035e02b90ad2166000c7d4987508ee42ac29f8970812b42d400990b90a02025c85481a7005642cc00290af00da000c7d4801100021dec3bc877710161db43d480d71e8e01bc01f80f302de05c404a9031095a070c06082d1214e0f440f085dd0bde0174858919b090642b4c3890aa81e7069c00290af00da1de43b687770f52035c7a38011267e03ca06bc1a700063ea4008817d001a4ef413381db0502429c1e782fc8027035c7a3800d00063ea406280132156025c85482c9034e42d400290af00da61d485680570ef242dc3b691b906024ef206bc013215600ac85a80011da603dc22f80a9216213cc92d80d70996044207bc0132156025c85482c90056) (ReplayFast.packedGroup 6 0xe041c78a24873b295445d839d043a56dc512858b013d0e7635098b9181e2944c638a24870328d401e8977144a585452685af0b4a16c45228a4b1bea271a1b6c3ab2ded059633c81652ee50d6636e8e4086af143437d96d083f71cc4d669480836f65bc0fd4063836e018a072d9a101c900ae1cb802a86771a7454943358dee58e2183ce5133ad0c063509b6c85fb55fcdb042edacea6c0a173c5332add0a663a5829885c30c9415342d38c3a4372168c61136ed0b3e014965485931adc1ac42679306099a162c6a134610af628e8e26856f1d2cb78404180826bfa15aca5b35e10abe19a97148547186434242a18b064702092c70302490a66057982284db0e7c8f3409f8622027c8eb40198ce62ed430a8019244d09ae4f187bb1469099e0668980849f0e5408e4217a4fe222c3b186ab078e582c0d596c90b62093a106cccd041a05ecd1c87c916fa088c3518217195a56dc64e839104ce332c134d615009d099e3788202842f1f245be82230d461bb4cab8ccb243a013c0538c9c841b32fc2d98cc082f7099c6b88269198e085c6fc8cd51a46013c0bd820d1775085e6fd86f11baa312c10b8d23040e293a10bc269042e331a134c2691baa312c1858a4f211a157a134cdd504d2099c6b88dfb0756348c1c685b5162609ac6f881ef014109ae2e08dfa84d348940098df104ce35c40f78325189637ec6ea82690756348c1358bbb0d6a169c03b8de902ba638a135c2671ae20dbc6fc86eb2f6509a66ea80131be2099c6b881ef072a312c6fd920b1136486c1b18d232d465394c5a426784ce37c41348cc71bf617049904267a44a099c1c8826906de37e43a386eb1bf6331c1d2826b0612312cc7a926b177509ae6ea826904ce0e446fd8cc7074a312c1358df72b960c8444d88a30b660bbc90d88031b8e68945dd426b84d2331c1858dfb074a099c1e798f5368e2eea134c269244a099c02787470dd637541c885b325aa371a134c267042e37e2133cd23244a37ec1cf8267109637e2133cdfb009e63045dd91212b6e312a10bcdfb0de21c444478803110645ec1889225042e0e6c1db83c72b9635c43548df710920f4a127c1b509be0aecda94217b0c25ee2106cdd50b6a6304589417b989637ec0bd8d611bf105ee6fd817b07360eac6639557244905ee625971705d644843ef923f0faa0a540bd8b1303de324203fc7230e0a1a74a65807e84071c44442888b0fa21d8c100d16d10d65c320fec433290506060fe822d05de0a540c081830645060690d87fd03024aba0fec22d0fa61f548fd88011b560c8a0fdc09f181d078630987b304166af4c6d92bd2941077e30a940683bb4b4c9bc41dba99e0184c23944283a70bac11185ea8393089c179826322f21ef20e2c22705d206ce93d939e8363108c113951b350506ae35596ca8193032401b41a993e62dd40858bd882b751942a1414fb26a052c8ef40f7b3c23762031c18725d9012e9978ab6807b2804cc4804b141a6154500803d141212b40a7815b0b6a26fa025ca0f009e280c50086eb0e8e018c50485a734ee2814c4189f9232a012c4ed40639402013c07b89fd2f3e1d1c0318a0b02ee280c5078a052faa6a6429841778c2605c623f93a481ef283c50186fb2eee5dcc8698a0b0b7603dc504867902cb4bf498b40f7aa96283a031ca012ace2804cc486732eee22cc351861531722ed438b8062810319cc5ac404b807a283437d804b32ae27ea025c39f2ef61aa435598fb20d100f60098a0f140e012c502870d116222bc01e927f111e200c0bb89fb02ca05c404089f90d621acca8c928f07a606a406580f702de1d620bbc70d007a1a840258a050e9605dc1c9883b23122a720bbc9ff0746283c10e86f102ee50f20d1c583009d025ebbb804e807b283401e89fb24fe221442e89db012e562c50540978c32686434f8a01009e69dc2d3874b012e281201ec9db141a49fc4458763007a5c320b2ca0d13f602040b24177884e28020b2c3c724fe1aa4441986922f6572c505403da4fe223c401888322f61bc445888af13b605944ff803d140a16ac2d297d52a320bbca1b92af0d621acc1d49a8e807b1bc401e876082e705a40414171941a27ec04083c682db602c987416ba8e62544a8741658b6628020adc70d0f92276c17595790a0627f42868a070e2a222c3b197230d5216248fe9792829f27fcb038a0b0de6053c387888b0ec66c240ad87c913b65c8cb9086a90a066024c35415b93fe10dc3d28a050b5626fa0a7c4370d4631cc28c87b709ad04a6a2d88d0824f601c31e411586225352088c2a128d1041637c96ce8203489c95d957c81fb173c2d040f98776538207bc39f2f6e54642dd9ad728d903ce885903320aa436487487731eb903b65cc8bff073e2eb2074d74f17f6088c64940e797f23b2200ad7a3002903969b799f281af1864c6f40d3afe661a2055d93534a102a60848107181102966058c150b863032051d8211fed0286a678ff6813f184c3da822f046265c4254802e812f464cbf140958a3a488a049c245000102061cd83a5073e27dcb0d89f880ff184431d8071a79656b2031c5a71409012e2d38a00807b0e6c01e84a3305269da01ec39b13f20e7c1d589fb13ee012c50699570e0e0d7401e976f1dfe14d4964404b94061bec251869f00961b6437187b320d21aa4b3895bf140e))) (q (ReplayFast.packedGroup 6 0x45c27a921509ee11ec80384af098229d44ea818689ef302c63b8b6b2b0e31d227ac0a5028e1edc1c986a705660fbcbb9804e896f2f8425b8b6a89e700f450c8a752e6629ca278c22518b513be02a98d489d755b4613442b87564b82054d96301522b540858ab2830f3e2c7d281411eed051e90a80a5085628640a38701007a0914278818709de157cc2386cd037213aa277c39b143245bcac08a7933e613ba278c42b095e64c2277c3ab080910ae2af8147095e485421584e5048a611c03098e7200e06e405880d904ae43140a1813f1fdd1396605810715ad10ae0a3921509ca157ccd59847299e01843668f4f31ce401c0dc80b101b2095c21584eb048a096c67485771f4913ae7d88fb308ce3eb2272c4e50abd139e257811689cb611cc7381b936ce3cca0a3c4af0e9248540a38cec83a30744cf1414798ee29d459d8f7b0fc21d94083855f1c7615c40a381b9039607443058e6889c74b4407c44db8616074a266ce150b6638ea265c1d317c111ee113847a8993690402744c584460c8cd9687de898312dc3338ceb1e8a33ba257c7b7095e07bc02744b797065ccc5ef44b59432199c4f444af872a3fda24dcfe71f0e05047ca44979f62003c7d799f91f5912163db932d056511662d98c6284230e54b9c40a584221d248db9215092e029460886790e92013cdb391b6814b084424b804f136e485460a849b0d561d2424287290dde1b7c86486eb1e8a5facafc8b5f0b7602943a08393233e53bc1cd81171f9239aa1abcf9f1f4a119c7d142118e920844b3a91b68423485424b8211002633fc4db9a4c8423125c24d84850e921ca436e90c9236e485425786230cf2083425a821108960d5c39c83950c82217c91384591f8512d63a491b7095e19e424d86ab092e121439490c9242a336c311820d096a33442848421222e444c8a89a6c896b1b743a486a30c820874259946b170512ce3379722895f125c90a849b09661aac24284b506461f7c3b19723095e2e2225ad215092e12d2259c497093612143a492150966524425ac4af26bd12ce1c9935f278112be90a98d3009e26dc5694357a42a013c4db8efd15a5084690a8749092e126c1ab821128d633ec4db99a48423117c1084497892e126e24d804e895716d459d449b936e1d2439486dd219212ac4db87490e521b7436f90c9093512ae59185b50b4e4e945a2449b966216ac72295b31645124ed488c6a890b124c864848513a912661c996eb2b120fe2249c493092f1d248db90c9242a0914000931f22de5bac12a9589003e00a47359aac892b042401e4211a1921d2410891b6892748542428493092a043408589c0892b1214249921515aa041c50b4493a42a30242da9215156612164db804e88ff1c24cfe447b84462f7a23cce3f0b66385a239d91b2d0911be59b8b2888db57b43884455967e16d471f445186ca19947e5444d85e628f2221c2eb2e4d10be13f84d888573c748239009027a3eea20bc613252e668c8a8875a882b1854600441382b25b8c991869f0aea57ac34a41878616224c7ba406380c6061c0f944118e0a5dd2202c04f07a30fa41e8840524662844bbb8a2f0dd600f4185866729e6277ccca8a2c880b0fa41e89777145e1014516860f007a288c51986ab2b1e101e1799562880b0fa41f3c5830e8e19e43928259236d0f462028407145a0f9c4e187c913be0fa43a3828107a2102e30989ed0ce605c2203c03d080a102c0388407084a28a2205c20307d1101e3118405007a0fa414094fd1f06217443a8a290b6a169c4e18a2b32ae15a4bb88a2288070e5c93543e99462100c1f48a2c8807100c202ca270b6628a2201ca310806220c8bd888b0ec628cc45b8405145665dc354840708131f241bd4407ae46277a202c69d009e1bb420185ab13861f24d2089df144616fc01e4403946649fc51843e9b23600f21f3c5b514510f4651585a714510ed6211961c8407080c3758747238a46540e48a3884075e8c03882030c5a10944f34203840627c4bd180710e8e1bac431885d0fc621d493c89df076a1aa41e889e5322a401466a81b113b90f46cf4988335c50ed63a386eb28fa2794c4189bd0b6a279a101d7a300e226c442d87f913d25aec4fa4071807a01c45298203073b646c0bd420384060e0610e9b08840701c4529893f142a09ac3ff8a550de248745128169146a080c17983d310c2278a135d1fb110e52ac18e40718dd609ac3a4803d00e2285466a8a25061a4a044f183810c261a7408e82232d9a0e543ef89c70faa16dc2d596f3148a68bc52543818dd609ac3a4928113c601c450a8cd5144a00f4186817b045a50cc93d831d14a221d43ef861910aa1f54b798265073901c6192826b007a1d241c089e30cce088cb5e82eb14a21f7c382861910aa1f543b1828d04ca0e740bd869d0ce6549cd7a80710e490e76175972328fe1b1c35484b9285629121c0d1c504d5006600c98b884d728d401e826b061629541d282f331ea278c35083a50dfa0c8400b83d314a21aa43fe861930d21a543f79a85144909ae1da8381007a09ac512839107390ed651a838113c62854383803d14aa09ac5128311038a05ec1da8a51076f1aac19643b58d3a184c37586733172049cb6f92bb2cc6292cb0a85a5149909ae1358a54873b271c2da8a468703285452a86a1007a28d41ce817b12ee) (q (ReplayFast.packedGroup 6 0x3cacc810b1e721aac4ce440b8816139648d958d11ee58541c884e48817102c3a386eb09ce468c27992d500ce01ac4c58985120625bc212974489e701a403384ad0b6616a421f8905132e25cc4ca822d0846057481791e91e5d139e205874709ea139c2d984f288170e44205839109cd102e205891b11ee139648b806900ce01ac9f487cf24d211469fd893688171d1c27a810b0b4e11444a688fd09ca16cc205894689eb019c03588b9115a22d4acd87f30faa4fa2279c10b08a223f44a393fd09c9139e034806b120a252411195d689cb019c035810b2be611444a744db80ce01ac4ad890327d25d8c95744c1ac2a1d1c34f89850b5256844ca44af809e1d2c25786eb0982136cc60890511ee22b4085845111fa16ccc41890289b7013c25784db0982139cc6985b309c9139e2da88c489cb16d446c44db809e12bc260890511b616dcc6989848983019c03584c1124622fc26d88db020e57cc228899712920e3477e85b71309136e2608923072a07bcb0a869f130a16a44ca84db1992265a26dc06900ce01ac11695f32bae040ca72894889831bac2da84c12b1a690446344c18b6a130445483952c2a16cc34f88bc898316d4033806b021657cc08584510b66130446788eb11b20e3477e44c1872a5854664869f131512be4cd84af0b6a23ba25bda07096912be257804f2f661b644cd85b30b4e263c4d488c1281512d63508277171512be488804f199226cc03587a71261126ebd986db27b5125e4d4847b8b4e266a228d4152b35100603680671ee10fe62d885af11b10fae47785b513350f8631183d98e1a001a1acc6a90b76072c16f9a05064f0e5c56d9a4315bd0ade3508006856b1cf4b8642519d6a3ab435e8ebc849708d47d341ff80e601d405b80b9333506a608d8238828f4b0c1594137874a603a08dc02d0d42188413a80a2815700bcb6e991c814b01d41ec40a38d2a670c34c40998146051c09b80a529b6026400887b70156581c08d81512cea03640cf84508237536c04c81370f6e004408d80d900b2007ca1483f90e963d241239a7282371edca6d83f72ea250a426b801f269102ae3db9847037256c47a484008147536c09598b70f6e0aa400880990746051c09b80a50236007c012824b00b2017c05780b301b25d4405182b733ae02aa08dc0110256536c04c80a5316e1edc15483a3035204dc128942901620fe40a8874b023607fc15a95b507c23c1435a40ab829e02ac7db8fc71f360a24c4c41f59d5e1cea0d4cfc721ae06a208dc1a9023504de09b814784aa095c00f97c4826f0e4c1c6918f072a495c39c80a529b6026409583cf026e007c014805900be02bc06c99d71c9e04ec7959551210a41bc7cd8f411fea40e4979813f006606949e4413787260e5492b8739014a536c04c812b00220944a1480b101760fdc030815103ea675c780814f07462fe47cd411bb1323f1a052d4db01324a8c1fb81d1072a046ca14409980220d9203cc20933810046008804e808311f4aa3401180221d24c3d4011814a02643a480110c16147c90a8079028e5ddc37587b700824cb4c19928109360d6423d40a58e920044305851f31924cb431f40998e92004423b860a80231d24052801107d619e4392869d2bbd004604c8327002207bc97e8749242a01e40a397770dd6126c940801481330264bbb8749026d0c9e3a4804080231d24bbb8011013204de193845d0a2e508204cc021237900468e281ef014a0fbc90a874900f2051cbbb8497013208d409b83591f423b3405489d50e06004209bc235026e126e7d080a913aa477c122825e826f4d7c0918459001e04dc7be855d05122da224bc749009e1edcc649acf30f511eeaa885b532b905960b286a303b51166766822523bd0f7e995840486b3089caa885b536e9051e099814686af62dcac482aa864f13f49ac867710c9074608b87b725463fda0c3c117252246549e64147b19a181a09bc2351f0a3e94091935e80f304dc0a3822709ce01e43a487050e4a19dc2af8673095e48548e28235308e06e41ab818709b63b320c3c4e51431051e09b80790e921c1439286770abe19cc257921514e62ce467581071ef61f843b281d11cce1d2438287250cee6d9a09bc4af022e04dc03c87490e0a1c9433b855f0ce631d4631979f084a611c7ec4137895e2afc23d803c80f304dc03c91c5046901e62578117242a029425781470f6e0d6409b84f3200e061c1ef832708b2302c55f8c55048a01e423dc10918c501e655f800f00f22dac17e8fb52cea123423e849688b3485405284af0f6e0d6409b900709e6061c1ef832708b22ce47098107001e01e48e28bde88b31164b998ad688b3183c0839266864f2cec63b8ced1c2a39bc0838227001e3ddc7ce8079064e2f8417e8f96830f4854257813709e6401c22c8b3b18ee39bc0838227030d11661ac847b08b2315223dd215095e1edc09b84f3200e11ec27281072e662ce223dc18708f6089c17e8ceb048a3e347d981411ef104de0a386792af612bc0a381170cf20d6490a84b7279a04dc25a92fd09362afc2db8c548937126c59d85b71c29126e24d8ad70cce2a9a24dc107093512d601e84b514e912de3a4946a86b3051c3a484b70cf20d6439244b7896e634c11a44b78f6e12bc052921509ea13dc08b84ff07de12dc2608e6f13aa4a1c3d344ff895e) (ReplayFast.packedGroup 6 0x70c033898506ee25243aa80690b16265a034c067013626140e1888f1006248c01f9b450665019e441917b0136070c4478803243600fc033806b0b4e0a2c147821d00da01a44d283db031216d41918277071e0a9c47181032d420244a4c9261235a3d32034c21d0eaa01a43aa84a30fde486c42e831d0596064c3678179276101b62d387ef00da0f3c4c389212b3616d44a383b911b10a3e2d387ef00da0f3c01f828f321e261c1dc89472b362482147c5a7051e2694199c03f00da0624d9f82a6851f01b41e784a30eaa01a4165809122ba0e5c3298301271101a63f7806d00d201ac22889168517169c0e187ef007e019414787c90516303c0c482cb081224da147c6231242261cacd833285171f2411782310c2601942c58189068e0d243d2991927da56ca0e1c1c336120874145828f08150a2e3e8806d00ce01ac48282e90515070e3e8806d00ce070c21d9495120910ee0e187d100da019ca4a840b920623dc2d389090fde566c2da88fd367223120e1c7d100da019c035840a8137070c04d440ba7d2243204dc5b3095a1fbc90d87d100ca265cd84821d0136241449196592b3624f404f8948838712b4441917b0fde1f44036803f00ce01ac2d9840b029624f44ce91712c26252435481c327aa24120e1c06d079e1a8413b897b0772070a205c5b3133a16cc44788030fde01b41e7806900ce01ac9fd8949081616dc46d83b927ca241408195f31245102e2d4899480db00fc03683f98e2200fc37886f513450ddeacd892285971fbcacd82ca832724b4acd894e83131fbc1ed81932b3606220c9c7ef1292566c1ed41898b4e2532036c06d0312064a1a3c7ef00d201ac1a389153636245a0c9c885032600fc041888322f61fbc03283f9128226d437b8377129e09dc21d840b073613ec24d8091135a16bc4c5440b8e82572c205437780d201ac1bb443b91d616d44cb440b8d5264b447643478fde566c1a3440184ee162c20b43f987d6064a165c5b5119d064e01f80830596243447c9b09110a486c10e965911ed062644287d100ce01ac9f9888500da06243f7819302d222141fc87ef2b36252402787ef2b36169c4a6803f2f661b6436b89552fc616cc4a343f9807e248c2d38929009e5ecc36c86d7126e5f8c2d98920832700fc0b988fd2b3623da0c4c88503121f44033806b03260fac9f988f687d7665c0274193910a06240b4819285972214147c7d100ce01ac9f941938d3a1fbcacd83470dda13220c4c7ef125a566c0b4894e8137019c035828e80db246c03688ff00ce01ac0c99711110901b6036803f0326220c8bd896d0312586c1cd83c72b96026a0c4c193110a1fbc0c44193807e1c4437a896280db246c49d803f22be257c08588b8807f0b2c0c9803f00da16d448243db9252169c4914193807e019c03582ef27d21f5440083d7039e0f6c0c9803c87b7088c01e419385de019c03593e90faa20041eb87d323f605fc191403f80da00fc033806b118a236c463819304460a2c3e991fb0646042c4544193807e12bc469806d05d22312036c06d007e064c2d585b51329070e8ac9aea8327238c2d388da80db01b401f88f300da16d44ce406d838612bc036803f0325070e03685b103850cce4a381b71315070e036803f03861d541fc41c3807e01b446781c311be1fd419942cb807e12bc165406d807e12bc03682cb91a616d44af406d8d4201b401f82cb071e1d54b0a89890b6e239a165c03f05960d1e46785b512910b2e165804f00d201ac9fd87f511461c2c476806d007e5ddc1a388df0df65f6c354862f12ee23aa1a3c39f29f616d445f42cb80d201ac9fd87f511461c2c476803f124e231c37d85b72fb65ea449041c3807e12bc034806b119e4fec46941938b62234a036c3eb007f00fc24b806d0f9e49a4257803f12d6013c034806b13764fec4a98d630386263a036c03f00da2444257942512d501b6257806d077200fc0c989a881376d2c476406d807e05bc04d84af12d60194036806712a6064c4d489bb073e0b2c4c78091094611ac7b092e3068d0b2e01f81c38b66266a0c9c47b007f00fc027419185de0c820c7c6e9070a106c07f8536831b62acb274189928a566c48d418585461ed208dc085011602441dc815502b209dcad780d302360a8cc85403fb18212bc01f4063831e689a01fc06900ce01ac2058583032206240c698bb03da00fc0c2931b1e4e1a2c1a3403f8b0662ec0f68747341a180c39c819300c65bec01f819c80c7019c031800f038659e421d41c380da019c7b78f6d1ece14f425c898483271ce42c1806d00ce5c74a2a98e1001e3dbc29e88bf027e50ec790418d8312102c0c8818d2b1a072c26d85b30bf21ce403484c112be2674cb58948831b147ca5283db0e7260840cf41898322102cbbb85830e8e585427285170312181c0c9818d038612342ed85990801064e1c89777304223b4034806700d63c9c1a3918f0d1e3c9479c86471e6211d479b41898a2e0194b0a87470dd601a4033806b0bf2064c0c493ef1e6a3c9c1a382d505961a3c7968f291e721cf448982ef12d91396b0a839111da1d1c375806900ce01acc5d8603341a07b40c981891e4e0d1cacc918f1e723c9432398ab1e61064634f84e50e8e102c2c1947903da1464d0690d32eee23b4375806900ce01acb0a94c3032606240c884f51e4e)))) (q (q (ReplayFast.packedGroup 6 0x1c241a586e9049a195c251993921a245fc2dd839b0b424ecc2a64339860e21143088637270e063c2778885243649e4cbc42739e9e611c320418f809e184438484ef11161d8c386818f073609cc33a9b090c6a195c19c84b706890ce619c9b0932de027c28396848673063c139839b0dda1c24277888f10061a8c19c84151076184432b917f114230fa20ac18f073609cc33a83390d46184438484ef11161d8c32b834588fe45fc354972316ed0ce613986750e1a12da139c18f0c221c243869b09060e5bfc13984152d8e0ce42c4912e84e7063c18386110dda1c2434e937d024e319c1a29392831f063cd95818f04e66c24308968528da45a434e9b6f0a2e4df418399a88a2f063c27782732d0a51b4664869d22d21844384888b0ec619d4ca6865732fa11fc8bf839f0d525c8c5b1427384e6063cb4242738c2208c40c786ed0e1213bc447880304e6665c283891d12326a1c49c4507b32e6c24117861104621bb438484ef110a1fbc1a5834906125fa4cbe946d09521b14dac85a2831f063c28387c90c2208c437687090a3e363428b834a8a3f24942da88c88a2f665c384870d049a0da41a9427386226644139802d0695141e0c7850706226184d4f89af2ad5141e35186ed09de223c401850716ee2da45b085b515326904d438b628a0f063c277888b0ec65ea4b9142b589de223c40182f3255a586c61041d9a57a13520c7d6072dfe1a8c30886ed0e1213bc447880311161d8cd5087c9108a07646648657056a56fc86886a9329a4ebc1888391031d0ad6be1850716da0ad4b6c45078b86169c63141d983b231ba277c7110dea49fc63d927f0e221bd4277871524fe3a4438886f30dea39dcb03847889df646c739423184626c220ecc5a703b10fee1ff84e487a32e3c693817b1a525adc60c42e5809e49e4191810b07a109ae10e83fb04d61aa43e982e4807f00fc2774217807e085a27fc03f0eb113f601f85ca89f700fcbab44f7807e63c227ac03f0ea513ce01f878089cf00fc3bc44e5807e1dfa183c7090d3a0c1a260c7090c22130226dc2eb05e62eba260c3110dda648225bc12b36121a0a257c21d04c5126e55c84998b6a310a172c2e530d5125e5b28343243a2e3a1abd57f06ad11eec95804688a34afc21196808877311439898b888171c8cdb3437786ee390a1fccaeb0b6e34b21edc6a5143d0eee05880b3295d0dde2da8b4285a30b445a3434780761fb4b2f4333933e45b2172c2652d250b462da8e46857b5f043ed428f958216d4632428baf82330a144ce832eee39ea0d1c1a300210a1617582f3174900660d88e8d003237bc72482851d0e19e4cef969a83b307640d88e8d0e0e00646f782878cf2622402741b1990a0a1c0d8822317d90a1eb558711110a486c724832302162a0a0d8d91b1d0e39240d8969a803300647468289050e3a1a144c0191d1a0a2c38a888524360a24d84821d2cb23212144db09190a33e400c8e8d05161c54442921b043a49e46a8816900323a34145871511161f0410e828f04c506c63e485b51691006614481b105a20af4a298c8519f20c2c00c86a503a62fb200cc45f05a20af414481b128a60062168c1b1051219cc22f8c450e6264ca15ec1b105123214541828b1c920d7c0858e650a5e0af416886a5043a549c20e815a857b06c4144867308be2114b4d42899d0e2a0c1458c85044e18ac72441d985123a1a0d8c1b11d0e3a2c22f867f03b23a1ca438da9039232120ecccf92e6632120d8c2bd08be07640088749190a1c8c1728cd51aa20c340e98bed2b6206c2172ce8b19f2199c049849917d907666428da905e62a0c0ec8e8105ca14240b28e1e85cb2a0c6d482f303b23a0497586c7039e21dc5a487bf04c6088c8ad8bec85970e44b0a41d98a1a076497542bd88be1a74c99428f85e636a2145ce490ab23992144ce49050b0a147468287b2363212142cc85050a089c143804f0a825ddc9e08e8a850b37bc2128285045a2fb4d5485ad31823a02142c6eb26560a12143c6eb33de0a166a8804f35525a6c3a3988284c3098414382891dad098676282851d8d07e683392f3050e41ba0e6d54700c2036482a80db21d2037489480c3299e3d7488e805709ba017c7a786cd308e00c48438fcb222a431cb5682891fe601c406482e5039906c63db839333563d3cba882b28333363c6ca97eb1b21062672181891a760c34113932b24f2013c3ef87e310aa223c31386c90e22391c3758747036237442118e0525aa074c0e48bd10726362a0c4ce430312646c72341899c86089c0c4819919ba0c2c02781b1aeee53c472241899c86062466e819999aa07246c54189809e37443758e430e8e06c4702869f31062cac4c694771b1606045e840f9872a0eec0aa80f90332066cc42944d25d1026e1c981ef0cd501b60c4806d14be026c52083950d3e230c536804f0b4e1d2c540919323ea358c251940b26d241ac3d99a0911820af406040d384ee186406984b72f69070e93c840481375b9c04d8a968327040c01d409b8312026c1f49b3900da297a0c4c9d70b6a29b20bcc1f92ef1026e1cf803d061a63d44f9806d14be05d44eb88a10ffa486cc268a6c80db16cc536406b8c321eca032c54b0abd015602a8260807f00fc032888507f1019603283f9007d01a634f849d0aa21a4a033c1b723ad01963f780650136) (q (ReplayFast.packedGroup 6 0x1d9c1e99a6f2cb1093663b80131b362f841268e6f323e011c1fd8747073239a21fdc24d1cde2f8411680131b360bbc73b93b71a8e060459d991f008e1bacc4184cc849b2f8463b822304990ed633c9888849b004c6cd82e904c61ef43e187d110fa0802009c24d18ee013c26580131c766304255424d98ee004c185830d19da33546a3401398ee004c7378227008e004c737808309de221490d83b48027011c63b824d17c2004cccb8e68876b49e40b48d46876716d471d424d9c76088c2778885243649e42d385b30b6a351c7308e1536722cea0d9c04f2c2a2c920ccc3b50462364c0d981991b220ecc1268d8e876730c4118991b1b2508c60cc8d91012e013c11886eb03661d1c1d994772c990ecec6081b2846335a461881b31a1a013c1188d8f33de4e5c178c6a103b508c60d981991b2219cc1d941b38462363c5d082eb044a06cc6184231833236441da8231031e364a118c1991b2218441da8673009e1a749be96df2eee2114cd4419983321aac6ca41998332363c32283b512c20bc46c982310d4a184c1fd96ed096e19e4b8c44b78332363c118861307ff1a9413943fb8332363c1788d930462013c1d9867908150ece1da86a50e0e6224c994231974208c46869723096e21d2118c2f11b2606646c7823117421a7461882230966013c165932e84630ed418882f11b261c1c0cc8d8f12c2184c11842f19b2a0ed4192895d09de0f1c445839b0ec60ffc1b583110a3e582c0da81ab2d920aec17884df07f60eca1ffcd0d1b2a06646c78c31070248720cccd950c46191426083ff0331130637c86ab08ff57e4a2443ff8d560ffc23f86be87ff1aac1ff86c108ff141443a43ff89be06d41da86f90d560c944ae82bb019e13941ff83b309821f7c23f9ae910ce141642e9641186111fe12d847e89831be4355860f10aa215cafb89b080731aac30780390356096cb3543b5898235a41da8d91082a364c37585231b1e183c02787470a0a365435598931af251dc7a28ba08a470ed46c88cb1048a148c6bc83b51b2213046b48d95231a21dc42c8cb10e021aac77d8d888a470ed46c88523174232c43338c308a471a8c20a8d930a0a141e1c782688a0b0ed46c88d95196210ac6864415996230c418584c1076a36443868414857f0e4415f43b5898235a465883b51b261bdc2828d8f054e35e428494371e7614146c784c11ad20ed46c98cb10dee0a9c6bc8509286e0b7c9cb943d043a052c6ca8711110645ec28385bb15b635f2282c3b50a0a364a290c381127d0ed60278d950e8e1bac65883b50d42630429086a9353a4fc46868d052c9914861da870509821c721dac5211b1e13046b48ba1200608941da8d790d3e148c354992b04ca1e9c618452397425c8c43a927b18611486027850f8ce61c14a7544c18a1e364c26085178e8e013a260c50f1b26130433c8d95196236243818517009e5ddcc448d910dc21b749708e41073666dc290889f0e7e170c6c598612c9914863b197230a3f4f6c5d045178a1e364c6ca86ab0a2e10446c845178a1e364c2608d950d56364403fc07f1889143e2608505b6120874658893f186113066c784c11b2636542828d910c3232c437b871111161d8c0a582a71862647c5d08397324e34341dc8277366630043e54507ab7e48843549869336d141665886f70e22222c42b9b3a8983130404b8d908983363c6589733186112de90d9717186111fe93c8c30882b53cc6c786451b261a04b2e888524360c741a2c21d2af50ce6d238c0285cb049c95d42b9a43665e4cdf9717354109ae386818f02d2001a0c7c18f025209acd844129849a0b941838845025205a4386836905710b96126818f025205a4277888f1006221490d9b09043a0b94191810315464f94ba542e5973e16cc5d042b98e1a12dc260424d8e1218440949991062208c61c786ed04ee681c3da858b2cc66d72094c307031e13bc442921b02525f5c1c092788253063c277888524360ae493c822309de04a411882b9009e49243e4888f100609342d3900317424ab45ed424d825208c43e48307009e4924126934734fe2402126c1290462013c92482310d4618440c784ef110a486c15c9279043a1904c8c87ef02520c1c3e4843d108a1bb4384888f10060b94d438ba506960934aad826527ae195c25181492ece4342172c2310d4613bc09483070f922114384888b0ec66534cfe86a909b61b0215cc2310d46184415c821d0c821074183818f02521f240b786ed09de223c4018885106a013c2ee82e517222e4c5c788fb0a5e69045cd8543171a042cb9588a129ea143c28283a9074e13fa172c2b90446063a15cc18f025208c43e484ef05ca0ae45c842e589de221490d82e48573013c2df92491a1908c6118818f09de221490d9b09043a49e4695870d0646042c1f44231831e13bc442921b3612087493c83070c221bb438485b30b520c7468e894b1a760c2428486e90a6614d415c9721172104a60c784ef110a486c0949b09043a49e4d91822f8b666c1a094c381031e13bc442921b24f21c24308833904620c7418486ed068a08bc1918129069665e21a2c3390c2208c40c784ef110a486c93c86ed32f213bc442921b24f21c2418e8323061204a41a5824d33cd0ce60c784ef110a486c93c831d06460c2419c997902521a8c3088641087a0c1c42297d70dda) (ReplayFast.packedGroup 6 0x47e0328d7700ca2f046288db904460ba40e2817b040237043e94065823e01940b9809b16ca58ac08f816b180a01945b28c2d29d20e6cb0d833682d705d40bd811f0d564b84d9d97eb02d60ebc42c88770d821afc17a85df09be12e4288882b123e13f20bac42b023e019404d8b65183205dc3e4915b1891047e08f842b023e0c2c0328173013605d45c79657173a0e94a9086ab1132226c43c81cb2436087418f8bbd02fe2a841c8961529ca2ee20bac11f02e6026c283817482ef05cc04d838f2c2a595c75c9a2a82eb0c940b9809b25c258ac936411f80ca05d408f8b9d336605cc127809a823f019408f8175318e2e3a0bac09b0dd605d42018b0f1be62c440bb911102f505de322817682eb145c04d41458d561be40bc411f80ca05cc04d86eb2cae047c5ce851727e1047e35580650df2026c38694e905e61b041cd83a9074e21d443b887310fa217490d87990f7e21648bd88032c820154a7694f5041a1784383831102ea0c7c36786490c9613a411f835b00e2047c0eb8145007e151442084fb0b4e15f20bacb1106d654c4b9c40658d5605d41968173013609acb2b81750d5601941408cad0622110cb91822310ea21cc25987d122f65a4c14a95cb04ca060c1cd838307222bd2135c17500ca09ac355809b1e8a5c8c1758223041a21d443b887324361efc8bd9717063a5fc4ae58d09061208fc1cd966e84d70edc0bac1750d56019437c809b180a30641338c2d06ba09acae5839b009e3a8424d426bb2e6227a133c2ef308105d60b9809b2cae30b4355817301365714027803d2c2a073c1c88ab880cb1be412286ab2e4621dc43987e910b245ecb9a864d29da1b3c032832e82e71a7c0b9826702ea09ac1a1869f1acd0d0e35081c504d61a7c5d84179873e05e4385426b8d42610c311823502ea0bfc221917910ea1b1c25e84b109723cfc83a973d20e105d6350817504cf1a740bd41758d3e05d45d885b3176505d6220809b00221ce45b298950d3a44840bd8235087e1144bbf907e82e731042d98c42813f0214045961b06220f04a099a0702b24c8a04dc04f0136027c1b784ef11161d8c0bd817502e61a0cc8d8c5100723134384861904ce2d9411097230d526b4a133c6a110761b64621902b2fc6693a0bac09b09de223c401817504ce09ac6288c2d066e30641e395192db24a3c1e986a90b762d940e582df340a0dcc1939a5c84d7026c04f839c825367540e5812884cf05d404d809f02f6099c1358b1915722bd4571803923fe5edcda08b1484d716d462185b51bb606642779b431a39099e0ba809b013e13bc447817b07a2099c2da826b16ca2f042168b9c84d7647c6214175813e05ec04d81751be62c3c3aa99b304ce647c24c4267b4022a820bac09f013605d41b741df84fa0e0a0bac31109de223c401817b02ea0664621991f0fb60dc45d94175862213bc447880302f616cc2d3817507726ce4c30826b0ade37341cd96051b9105d68158d6d323e1f6c1b88bb682530e7c566409f8136027c277888b0ec622143e89b09043a03deb91886b2de5027e1c0809b013e03dc277888b0f82221490d849702d2110c131409f82ea026c27788852436027c1c0996f063a13041a1409f81ee05d404d996f0c2613bc441917b110a486c0949b090d020874c619279013e47ac204858b0f92371204fd96f03be027ccce417596ca31440ba826707d630b2133c3cf013613bc4478803066e228207bc0f706da026c027837b0bba0bbc37b8711287250dc44784e110064abcb6c97870742099a1b6c09b01ee0dec37b8711110a220c44787ef22f60db428583991781142e04d80f706f6142c37b8711111e200c1e78c0f24da2282285c3cf043a40b449f888f0a1620621bdc623041903de04d8623041a40b407b837b0a4230b21bdc88322f622143f7921b01361a741b6893f043a0e8cb14837b17666c2c2a5ccc9009d0dee04d8613110645ec44287ef32de0e4c60787c91b860dec8678265320233121b6cb6518a205d460c8335b62e0db20bad96f2a02162c55c85b7188103de19a902d0d522214c3593af0fa2486c13296bd2de630b410e83a3094640aa04dcc4f1d1e25d458b809b1a4e6ce407b409b9c0225d458b809b1aea0e7c0ba97fb177d03de3b48dec813703dc027816f189e17742a58d27199205ec700868333de089c93c87df0faa1d8c04d8bbf05d60326b9182950d8e1ac4064409b99921d2c201972d01363b422a5c1691996152c700839b12fe15345df92e1008e12d430c9a068a9b37640b48ccb03de0e5462786b500ee169c0cd815d1bd9152e750816906c914c61cb82f88a5338c46ff452585fe41ba236c5b515dd0ce63868361000211b419c42e58d3a184c3869b090d020b92291d1f3231e54e228fc07300ea4e02282c31721b5139690d9716899b66fcd50991f3535132e2c49b1e89830c242c5806688db105449f8acf19760434379846c831b06349d741f9a0ce07e47f68f50896f560c1d142a5a8c6517c1529a9687f71c4c442921b07f64d7caa884abb0b66dd21fdd27922ea32a21d9da1915760424629424da4f26632106c20d1809004e26680131cde09343e483b28027004c023991b18ed004e71d8c77049a29d42d98e150d4e39dc00985071a8d004e0098d9b049a0e7c0ba94fb16750ece1d98b3a87330e9418588030fc6))) (q (ReplayFast.packedGroup 6 0xacc0bd40bd81be04c40818025017a1bacc9a857902a31bac3db983306d104c6012801b0dda1cdc37587351d9e6ca45fc40df8e6e074439a801b0e6e1edc15980250dda1bac0b94073ab62009400d86ed0e6e1bac39a8f4f299e02841599935022e05ca012c0df01b2018405e80df01b24bf4012801b0dda1cdc3758735090a1edc0a8836901d20884b1f8ed0804b02f406f80d900361bb439b86eb0e6a009403984850f6e05441b4822109ae12342458ef280e756c406f4025804a1aa493f888b0ec601cc2aa960d1ffd009635485bb2b7e006c39b873501be4bf406c81bd2b320aac0988be525fe0092098c13101be05d49518eb682eb0cc406f413181be4bf406c81bd2b3214042dd81750fee04c20bac6a92b7d04c600d87370e6a0aac0988edb1d9e3b6414189f517b6042c5bb4131aed2654206fc6a901be16ec0ba95bf026259da0dfc56332a105d60ba87370e6a3d3c05081db321d05d60ba8131022e3adc06f85bb0d521cdc3978735010e56fc246860b150d05d624781750262045a0bac72f0e6a1cdc04341318e6e05d206fc04f0e5e18249d08606817b02f402740c98dda496205ec0bd01923b8c354872f0dd63b9c23e848f09123b8477286031dbe16ec06f806d0ac21edc75440df9dca56fca1340c9817a123477340bd8dda1bac4c8409d88ce0192039c6eb0af1009600d82611d4e3a8c1418ea48037009400d86eb149216247794025b2a6006e04e801b00e60094037946128b1027637686d50db61cdc39786eb0e6a04c406f809d022e06fc05e83ef07c603240fa835306aa64d416692db026a00a425b82c904a506fe06f92cc813b04c404e87370dd61cd498193a92a9211f424692a30f6e067426b95a71d7e06fc0e383ef35f63b920e3c6eb06d26724ce7994b1dc906fe37687370dd61cd403680150746514415841318e6e04c40bac7b71fed054e71585b31ca904c604e81170dd6054cc9a87350261054e39786eb01b6537412399c51d6d04c606d93030f6e054412384d7321d02767738131013a1bac1b483dd09de222c3e08153026a00748f24131813a0b7c39b872f0e6a4a9405e8ee707ba13bc774888b0f821d8c0988117010e59dc0a981c71dee1cf436041538dd60d9416f86d50db6054a098c6eb06ca13bc44587c1254a0f7416f86d50db61cdc0989731037e054ea82835a82631bac1b28ec3254a1bb425b958302a604c4cff8ed11d8207c400a40bd817a02ec36a86db03ad027636a86db013a02ec05e92a502ea075e1f783e3261607941aa80c882eb0274375806d0e6e1cbc39a8ec31dce07c41b28ec1037e04c4b988117326a021a04ec6eb01b61cbc0eb80c1060a05d4127809d1dee08343048e6282eb0fbc773409d817a02cc05f86d70e6a02740ba424f8dae1cd4cac420d8db24c220f8c7370e5e1cd409e929f010d039e37686eb046a039a064c6ed0e6e1cbc3758735022e03220ebc6d70e6a602a0bdc6ed0dd607c20bbc6ab1a0505d6926869282e72fe475540c9829e07d204dc27130164942038c6a70122127c21884d480cb026c02781730dd60324d20806500e2093c6eb40718192026c03881d702ee2c4493e81750abe0c343ec87e5046268e4a29820d02f508c637d83ab2401083604d80c903ae05dc588836b33de499c20e8df3161e1834c69938682ef013c04d80c902e61bac0538cc5009e026c064874702e61bac8c840c9809e05cc04d8231019205dc57a82cb1a1105de038855f019208c4106817503ae026c02787470bba05cc37582c7021615741978ae311aa235c0928ad104d60bcc6f98b0f27e21c5c0bb823505fe4122197c55d0a5e075c08580c9041a026c027874702e61bac165826b0646056c3ef85b30b4e10743ea8d1b1a42549cb0a817b0d8654c2163c04f02e6026c58582cb1a39032610680c902ea075c13595b6819308c457a895703ae083404d804f0e8e1bac03882c704d649e43ef87d50192157c6b48a3b0216169c29785b302b635b46b3841d192a46540bd86c31739032610681d704d649e43ef87630faa08c457a81750136013c3a385dd0dd619cc0bd932b08062e7422180c8858f01c40eb830d06d649b4656855f211a35a2118c2c7013616d411842c783ae08340388107039e09aca7c832284d705cc04d821d044e62e40bd420d82ea01946b9820d073e34940328dd7013605cc02782cb049f16d458a420d80ca375c0eb804f02e6026c038810b041a2c541658d250caa33f40a4826500ca169c2d98deb0b2e3722106c06515e504961d2830b063e486c3fe83d50b6a04920bac0651bfe157c0eb820d02f6089c2af809b009e01c43a386eb2f5a376c085852f0b660c8c0ad85b502ea37343ef841d163200643ea91950d862f02106c09b009e01c40eb874702e662e4a938081043a10742aa8ddb021614bc0ad41d798a2310c0eb8c2d0136013c0b986eb0b6a690455c41d785e6310cd2a809b009e310c2af86fb079e05cc1658c19066e54d4b6785c30d52311c0328c4d0b6667a4620417f85e645e43fe88752bce1b1a0bcc103068d05de0bd98430886330a092c3a50fce1ff444d91ed28ce04941e995a52c260b1c06585c509fd05ae0ff838f2a02100208fc1ff071e1002032c065023e026c3a481730dd646446e1411f80ca05ac08f41758b4e376a0b5c1730136013cb0a83971b85) (q (ReplayFast.packedGroup 6 0x5fd4ace80ff0339023643a89ab002e0e4405e8731022a05e40eb8077011a02442638beb03d65b8c9c096dd23060a8a0f5c41d04ca5d1464141d782f2075c05e8731002e0e444d584d303d6526c0f8827b018205540fa9a1483e3006405e8731002e05e40eb949b09a607ac78d8beb0942188c4d581312e1a1b046d382df03ea03946e584d901821b9421c867b0d721a520f5cf1b17d6128405e8731003226ac00b81eb04fa04c4b9141eb872207ac3a6918527f247e20f5c39123ee07ac0ac94bb033d075e20e80190a06175435f8a130d520d3c0234179802e0064b348beb02f209f40eb86a90d56554c02382c903e2140c17586c683eb0e440f2960e83e302f439889ab002e3d2491183c307820e6c9b78cf71b4e5ae464141d7817a1cc44d580170d7e5c342818da71e92488c267808d094212749b782be82f302f439880191356005cb7181310d7e5c342818da71e92488c267808d093a372a098c6a90d5611ea08ac0bd0e62005c1c888750032045400f801d232e690c04691dd00a2140c3c9815509aa1afc92686a90d5609ec23d4115817a1cc400b839110ea188c4d5811517d6557cb7196dd0712056444b9aac822b02f439889ab002e024413b9a032dc60b7cb6e86c128261aa428a40e782e6320a06fc17906e902f60059883002d01ce2848064802f005c4e7405b884a019200bc073017a04c406f80172d56016c5a18b2b0ae60e04b18405b895a037c00b805b003201942da81d71326581c10b8e44817b02f400b96ab158231940e7857330c9037ed50801700325adc06f8aa909de223c4018885243602f4b558b2b0262081c191831f119665e206fc0170032041ccc240bd8032005c05e8c3515fa041c06f99851b45037e05e8afd186a041c00b96ab36120874b1885730331005e0f880df0c46016c00b81cf022a019402782d12eee02f4be0828507ae1ff442e921b0c4e655478c40df81ce016c00c8017039e04541688065009e17740f998890e0e037a073c017039e016c032804f05a25ddc00c95ff074a039a0f9c67905126d7c5f44017822a0b44554805b003201940279777168a1be405e8afd15821aac177874f002e2d0c56c81898cf21c1cc44411580b6019402782d12eee160c00c80bd022a2bf45a286f90d560624575839f2ef253040e58503317506261688115009e1d1c0bd8b1d0b662caa08ac0bd009e016c03297770b0600640c48c351902073c37c86ab11325de41cd83a5184230341c7870735920abc08a4189817a013c02d806503120f9cd4d41f1817a63fa0c4c6230b6a06220e3d5af071e09dc78d88cd2d424c3a02ddaa1038e02f402d857b0032500c44687650b6a06640e79a8080b7016c36941d78b6a390a0e3c05b08be2b045a396ab0af61c4c442883502622cacb18946f043a01cc3688543083a1094a888b4280b7016c027874708be61ea02dc0bd00b6071c0e798fe838f15541478b2b01922d0cab98165009d016e05e8117051e04c402d872308be56c47ca405b88be3e3c0f9931d2376016caa29b3681cf226464040bd809e6a8407386d3003202f40e3990f043a48740b483f8838f002c0e386a3014e05d407386d309de0ae444241c7817a05a4d50817501ce1b4c27788852436071c5f497171a99071ed50817501ce0af436941bf82d21c243a5869f26ce6b4c35495bf0b7652c4bf981e90b12181a0bdc00b28ed05d600597b3009d05ce113917881cf013c05e923300ca521c1ae89cf022e2a240734131820e042c59540e7808259d41239b36817b02f407382d081af1aa406b40e78016039c00c86f1009e69a403986a311ba029c3f8889d066a65e2073c14b06ed037e2da8cdc8193089c31540bd8022068c0328555354211bc05e818934d2273c085852f2c321f849ee88392dad02f6005804f00326a8405e8b2b19ba29941858f7b0fb21f942db82311c0a34ec35180a6817b002c00c9aa10e9269a403989cf2c320c2c35187d9131a1f941189978813332d4d9d8da4810f0894c024073aaea38142db8b2a804b0c940a580251b322c0461c921f0829009637b95fd10d20c940a58c93243664347ba401b84ee1a841c78387119a3c6c08d990e80171cd43db80bd0e6e074403984d7004a006c397800b0dda1bacce2857901b209442428007044207bcc9a4073813201cc00587370e5e1cd424684771dda3b04ce8808681331b5c0128073019211f436a86eb0dda006c39a848d0cfa19c409580bd0016155439b87b709ae0acc003809904420cfc07340c98016006c37687370e5e1bac39a81d102e603749968485000e3b9c0438ed1047a11643d19948817b01cc012801b0912120c098407380e64684ca98073309e019400586ed0e6e1cbc37587351dd6021c23181bf1dda2ccca67929480e7019400580730192654c77584671de101ce032800b32a63bb42328ef08017002c7799953004a002c77a801b1db602f42468072817b3bcc005c00b017a037c0b9c025003604c20a8c83309e504c677c8edd0d7a3bc206fc0dd0be24e3a05ec48f32a5002e00593a11de6091c005c00b1de61bac2c3800b00361cbc39a86ed0e6e182406c8ee725fa4a8c0a88485010e1164768400b8dda1bac005802500363bd476d80738d7a3bba012c6ed0e6e1cd40128043046a4eec1059576804b01cc012801b0e6e1cd405e848f0f6e) (ReplayFast.packedGroup 6 0x1fc63f869d02f206440978c650b66511c62b419180fe06440468c7f1256646462b85b318c9064603f817900ca023463f8017032204bc10e82f304c61ef43e187d110fa08045b687c9322a315a0c8d675001601fc0468c7f0c26006c38386e902f21a7431e807f011a31fc00b94190f9211120bcc07f011a31fc00d8707050d0236046804e82630e4435082772c36027c54d82b0811b002c03f82f300360064046970f10fa200c9568c21002e1d1cc418c57318201fc046970f10ea0bcc5b697c1097d0236005807f05e6006c00c8623079e005c3558c81011a19dc027874708060bfc11a97c1081641ba046c01b05e60f3c00b808d3182013a046c623051502060b982f3294d01fe00d804f0e8e07240468191010201fc0d840818322013c09881c9011a05e400c83a501024d04b0c408180361d1c721807f80fe02020c8c1c9011a05e400c81eb1c8a064466e41eb839205e41118131021602340bc801906461f7c3b18ac3327a33d20d8c08d19e506be04f8f1a82f305e4027417f844e05fa0bcc179035e07245f441af8016006c3a38403002d05e600d8017009e1d1cb4a804f0bba04c4311808d0032241c5c28bd1021604945ee4131803205e409889eb0036005c34f804f05961eec20241318036005c1cb8019026229643e480910d4e0be453e8405059629ec78d821d02fd05e652c81318b662992050c7390141039e0dc80612b62696a046c01b011a013c073813117a216cc0b28bc48263005c00d804f22b6039e027808d17d200647108017072e006c3a382f902f63532046c04f0036177400c82810e0e0f3c07382ff076a0194098867302f20bbc00b816f0446098c3de87c30f82486c43e88010646645417b810b011905e6177801714fe088c355993d2b6e57142598875080a072c08187d107225daa098c01b0e0e0ed417782231e9e41ea073c2ef0036177400c82810e0e0f3c53e82ff01ce01942c18289311208d435581f3044641e4080c1430965039e53e82810036397c2b282350446688204cc39b1a3d023690d87d1052a0c8c01985b8807749fc4478803110645ec44287ef302647fccea9507255a5edc0d782c3019613b43e3401b811a006c073803b013232d48168885243600ec00b8c352d7a2e94a809b09043a07aa04cc08d03620bcc046801b01ce005c93f88851116223c3e8876310064ab404c8ca52a022e14100822318190266179948b0119006e0738101002e00ec0988285072e6c0404680e7054e5aac38880191116215c1798cb5367602640fa86190d520f1c472839b1a221dd400d4131811a039c0bc96ab28721aa40f88019035607d4046801903565aaca1c86a9323604c4c348c8082630234b558711111e200c95682a7026107d6046801900763694c348d11324e30d20f8c03b000d05e6073810199e60234816888f19e600ec6d18019073231fa073c03b0202039c04684ef111e200c0bc8da305e60f4c1cd961b1a9a0e7c00c4179802e040404684ef110a486ca809b09043a05e40f5c03b186a49e4688417985e60234277888f10060f4c1cd80170f9205e415a801882f30234d84821d09de221490d9279026334b42d98d3a820300ec1428007011a13bc44587c1095e6c22073c03b0c46001c073821d0076005c8be82272d09039e311808d09de222c3b187c1110a217401d8017000e1a840738101186a3204384861905e65c3c363825d0d5218b4281823f0d2619c420e9509234d04063ed808c81cf59ac046403b82ea002c046803b0c46005c110869f099100ee00b854b0075035e3b684e68077002c01d97b30016005c01d81ef0e96023400c86f1072a2fa4b7a82eb0d521aaca1b8e8325aa140c30c83a32b2608dcd21989d2abe1a6a01dc03b1a9a035c0b48cf317d2023400c86f10e22221490d96bd18fd035e01d8d4d02d233cc63f808d00321bc438888852436005cb259a28807731fc0468019007635845f4403b8032023400b927f253a48744428103043a1fbc01d8e1a817b49fc44287ef11ca035cc80408d811a3872052c6130d3a4d54051840d094a0084080812e811b005c0468e850f922fac35180191356184c05295d32c0e10dc10e80470a36039c17586ab0d8221d443b921b0f7e097482081d71a9e49e464140a5811a3a1430980170f922fac3518019135604c43208069043a02946a780bd02f2369c3a6809503ae33dc5618c8283af0e4418883c10706617c13d8155018105e600b80a51a9e0e440468e8500ca1f245f58efd02d239fc67b8c830a1a0bac9b996bc814b023474281310d46184c320821d00ca005c3e48beb014a0e5477e8e7f0a1a320c175937324f1029600b808d1d0a1f2435186130262190410e8beb014a0062098c00b002e023474287c917d61a8c00c81311a9e013cd208c83044602960528c82826302347428017017a26ac21a843d057e0e6c00c808d1d0a005c3e48beb2c3e1a8c175804f0e96369c7869b6904ca04c2073c5132e990236073808c814b60646d3408d801621d400c801702f202341cb86a7276259a4a84850309861afc3548131340a09c4cf6804d014a03c4cff8601009d0236005808d1a9e226c43a8019002e2fac641822d03ae49e43ef869f10aa04c431386bf2e1a1b246d3873f0bbe690473f41d797d609943d38c8282f310740468d4f33de320a08ac00b0e12))))) (q (q (q (ReplayFast.packedGroup 6 0x2214447885d10060b84d9882f9043a26c4d4a8c3b017a30fa17cc3250e1a020cd98830f0dee1c44447880311061f944458857110a1fbc3508361078a592461f979711ca6cec19586a9187608fc183992c85c31bdc19280830e22221409b8173182d04de8168887064a052c04182e10e1a001c17c8397026d0be6192870d079e0d841e286f70e225fb44428c2b36aa357a09bc3250e1a0f3c1b088770d421bdc33e8711111e0be409b8331065e62dc3e543318732089c6af432f864a0f3c1b083c518560e943e58307b61a09c4ab44137864a0f3c1e2907d127e04da17cc6f70e22221442e83250e1a0f3c1b083c5113a21dc10e893f184a30ac60d943d0c4e0e9417986c709761d149078f5485ef6a5469b42d19a02323c6d983991d350ab695b940105590b362398e20858f052c0128cb8857f108403242b98b060042159c55900c9054e15f82b91d3a054c1598db482a7054cbaf42c38f66005a15fc0170b4e39520a9c74b072a09840a942bda9ca005a0c2c15904ee06143da869700561864c5442b582ba09dc1dc92e921ee48ec9b742b385660f3c00382b5057368b45aa42b5879e0ee2159c3cf1aba0acc1e78d5d11410ace3fd917b1ce21bec3a187410b761aa487e8152855f0e5c003428f8b52005a11bc04f031b1a9c10b40c98b0601943a380c9031a10845308e2d0216698cb4a84c51799032606481d38b662982064c55503a6042c368815b021615540e986d10a8620dc410830d34c2088c06441d38aaa074cd8c810b08f20c7c29795e10fc1074e2c180650aaa1d1c6378e0f0a12074c2348bdb103a486c18f828b2ced03262c180650aaa032423485091c5a2f345938d370d4a0b2a0efd18f2d0e08da0c3d2fd317505c601e85830406477a0b5c04f02e2366461982af1af6089c0b987bd02d669f4131416b82d61d1c0bd818682e35c0c0b59a8b0d3a05c41659b3903be365a0b8c16b3516184c34e8199009e169cb0a8747002e269cc5c817082d75c0c619828f110a486cd45816b1b321f245d181990b4e005cd9c97171a1d05ae6ce8d9f35160a3c44287ef243630ccb5b8ba30326343c0b58198851f0a3c0328d9d14ce65ea147d7031b3a0a3c6cc8c3312ca06646cf96b724fe2e8c442888310ba486c3f785b322f635ec15381930262343a0c9d27924fa08740c9428f9b3e0a3c5d182af1af61f24b81428f9b3a0a3cd4542af8b660662147c28f1b32581cb928012851f0a3c9454187844e367c687992724f236743ef885533de06640c3804e82d7169c0b54297a2d2005a147c1731865061e212964100ca5ddc009400b8016061a145c00b0805090e0058242806b002c01a428980165fd2143c00b24d50a1600591908507002c8cf427d8016106a139c00b0ca109ae0059a4084d3002cd1d426180164b5212ec00b069509460059882814f002c053424f8016501211ec00b2cc508de00598d88463002c8ca42198016567210bc00b1075083600593f4840f002c2fb4201801646920fac00b0e7507ce00586e883e34b1c573810b1569039613d80e483d70c4403341df8b4a005a0e6c10b29c658c20dbcf4f032106c600593a500d641a413e83490c9d0646d8480f2831b335c0324179804a66920b5db39002d059e2d38016828f002cbd94113ab7202f464740f38e1a1a0c38683650399006e0a3802e801b1c1c3934005802e00349be81790866006c39986130d3a049cabd80f30d2a082c002838b02261a7430986952af60a5c0b3943e82c3173c0b091d482cf55ec34e86130d2a0a7410597e726fa4bf4a688117090e11c4b278a6b13aa3f1a089d49d04650016cb7817926fa55ec34e861301e61a541059497024e0d2434984a700360b54089982f287e1d2cbf387b915be63f42c3818d0009044eabd869d0c2603cc34a812702d64aea079c0f30d3a184c99a9965022606c41a040f3a6fa05e421999cd01e604863a5804e8227129c28085a081e7044cabd915126fa048400d87330e9a62a459e86bb27c202ec07986c5279a5f24d7b40f3aaf61a74309994f00361ccc9be81790866049cb7081212ca2105c07997dd296a6494787948516f103ce3a6859f0bf603ca089d57b0d3a184c8a8937d02f210cc090801b0e66049c0d88341094e1a3cc7086bb0aea044c05d809b03221d3439993cd02ce06dc3009826836f1ccc24885ff304d06460d8817902421d2c0c841b1801655eccb786df0dce14d42cd8b952dbd064634e861322a24df41a084a70a4e48e424841798d3a05e410c986b2af6454498041798d3a0484a0c81790c26049c9be9801068105e609091eb26f90486309869d024e55eccb784a332ee1ecc105834935a2502a006c00d039902863aa81b6801b4df400b8471060e4174abd869d26fa10cc309801b024e028439992fd265a0034090874b34e50486bc88179202a04820bcc1df0715039e03d904a8143121c9be401b8d3a1ccc1344017809e006c00b874701cd0236139807fab62028200cc3972e71005e00d81a300fe006c00b867933be35f200bc04f011a006c2c1801100fe5ddc6d28019002e3d14c608ba4811b01fc00d81a31b4501fe03f801b011a31fc0bc83cf009e143c03f8c7118ca14bc0c88065007a15940bc8c0d02461c0c640844b0032154c41f95208323013c0bc807f181a00641d2801b2eee53a46404179811a) (q (ReplayFast.packedGroup 6 0x1d8c05e83c7036a12b4277888b0ec600a4b7a890b17be1b0435f85c505ea0aec0a841b7aca6001a08ac04f00aa13bc44587630e120014014870d000e1a0c0b49ad3037e1aa405ed72317f5015602a804f017a0634002870d022a1a0c26541158052667c35086190e1207cc12193c5036e14dcd4d999f0c320e5c0488114836f0a9411f4055800a013c05e818d005212b42ee84ef111e200c44587630f822f24d52974308be0bcc3788055286e1b041eb88a10d661ac40668306817b186438480bd0323013c35084ef111e200c0028029042e337cd339a87351902f60f99a070f6a02f420c418f85360e5cc8740bd871e1ed413b823c8147186428f80b1017609c4a5e4005831e0012033d227361100160db869d0cea520c002870d06ca48e48974005809e186434e8675024e07f4b03819132de1c342aa80bd2dba019c95d8233014609e42c680a706c2001497e951e817b1a7410693ad05120a3c2ad80bd18150a3e05e8c08851330742ad8c1e841b1a740c8821d041a197c388888524360a242ad965919450a26b2c8ca0841b1a740c8865f043a23820c8d9d70321064e38683e924f268620c1c2230646060c14a416d95466b6cb7a416780526a6a0a5db431a7d04de8b38016826313bc4478803110a1fbc90d80291b6e324c4508193073645a46af40cf82ba02661c891dd2661020e35082ab02da0ac201cc20d051100a609880390296033c35081ff05ce02640148039010604dc1578cae826f04c404c80390296033c35081ff005204dc66c86f70e22223c40182f7056a5a0a09bc1310072052c06786a103fe0b9c93f888f1006220c8bd80990072052c0678083005244ecd2b95190d5216ecd028137193e5ff495681cb05be0c9c66941379006188cd4a81368263026401c80cf010600a420a8ccf1c1e49fcbd386ab111e1aa4705880330d26a5469540998072052c06786a103fe026415a828e813316cc1674039813216cc06786a103fe0a9c098809909de221490d802905da0be401c830918360c7c0858a268073033c35081ff05f200a42da8ae502ce00a401c8d330c321c240f980cf072e342c35081ff09de222c3b1870d03ea1d341878b3d2e1e1aa4d029297069209c4d3a430f8c321c240f98d0b02ae55649dc86a92e1d0be606786a109de220c8bd888510ba00a4b0d827707361d142d38017056a5234c8742ed819e1a840ff8131013200a469b85b5164e0b9e15a8166854f05d40674131819e1a84098826d842e013a098c09909de221490d8029026216cc136415182a21442136d4ff18c104c604c85b3019e1a840ff809909de220c8bd888b0ec622143f7921b0052013c2d38017026259341cb80391b060a9c3e5826d04ca09c4a8686a92772129c9f78c2f24fa54549eb42a7843a49e4617426d8b76033c1cb84ef11161d8c44287ef0f962b6c132827104ea0b7c56f86c1253248dc39e981c8263033c35084ef111e200c441917b110a1fbc42e80292a0e5ff495697b704da16ec0e582df0d52189cd02821d064e643a04cc131005202646958e0f324e314a04cce0f0072382c067961b013261a2098c029054e0b3c067999109de220c8bd888510ba04c415a969a859f646c06782a709de013c0a381990b52005c4478803110645ec6378c1d255a5edca8383592ff90ab66a09a871cb50a9e0149b2484bb02bc1dd425b854a5284047823881c31a9c2699b65099d01c6038827501c200ba014d91b0051090e28c8d48847f6d3c12e40298052013a0b0d45f330d00a6198832f054e033c3118029071e08fca2f829b02c23da417c423f865e033c014838f06620a9ccc38161340a09d4189862104360a94354955b047e005c1f885ab158d05860b080cf0d4e0c3c00e8315354214d404484a3314a502c144827127664d6c19598cb0d2d00a6198832f054e13bc4458763019e188c12d82f90052023c152823904850a9613a8f688487033c277888b0ec6188c152825b0052023c25182e70d4e0c3c1a482cf01126294cba8289055a09c4d0493b30486619a014c623019e0a9435382ed0052560c180808886630cbc277888510ba033c3538623072e02448be821d081e18b4306841d01365424cf69389009a4b12197c237019d0be600b84ef110645ec2d59aa305f22ada195c6dd27490c3e277816111161d8c353802f011e6a84176c4a3319e134c3718503309641a20b0d7df3541022600e86a709460d240b0962501124e5212dc0cf0eaa6a82067c3e109de221442e80cf0c5a1074313860d0c460884445876304b6005c83491f10d52583212dc62307c2088434f80cf061e013c13587db0b562a62067c62307c2020c110830f09de220c8bd888b0ec65d3c01c81690d3e4094067918f325601ac35480170d7e54342d5804f0a0616ecac99550819f0c3c1f080832e9e00e48128623044212b4113825b11ea033cc1e85a7002e128c176422984d6013a067c22909de220c8bd888b0ec6624435486bf0d820f1ca8682bb019e06d426f87b710fe3d2a12dc30f07c25d3c01c90250c460884277888b0ec6096c36086a933d26122187c30f0d520f8427788850fa221743118221044a189c306942b04ca5bca187c4ef32e6222a183da1109ed0be655a95bd157d0abe31182ae85c30c9489d8d86855f0c94041814b0e1a0abc19280830dee1c3400387110d42) (ReplayFast.packedGroup 6 0x5a415b4071877209dc0d7809f28265a84d018159014100ee00d8391000a00ec0798169332601c435083b904ee06bc04f96a12b06680c050dab331524b4c9c482a3232e6baa038c03b01e6019e0b483d88077006c1c880050e1a1a74309950100ce0b9434099a330d6049c16e8574803701c435080050076047c050990f043a006c05396a9110a486c93c822f15c9029e002957100e21a8401d811f0142006cc87821d0e22221490d927906460434d0e40a1809e00ec0509b0900e265bc21b87a50b16087400d800505820a74b54986b110a1aa490d9279049a0c8cadf97b1021a2ba2050c0050e1a1a0401d8613003601c435080052af608740279997023e4e94b548017110a223c2d3921b1006066493c97e1055a5ec4b05403b807605d4038403b805200ec0509872807713bc014814b08da13bc0a588852436006c014927d309a643458084ef110a486c00d8071050200a44748aef24f2087c01d40a1814201c4b0d839b071e09dc277888f100600a400286a1078e1aa4d02986705be0f4ca858db2814300a40bc401b805202846498ac5000a323c00d84ef111e200c038950b0736586c0a885b7046e316a050c07101420e4c35080c305065a72050c61309de220c8bd80710d42001408f80a7004a692c2db8acb156e1c2c55a402598ba318460d870b185d006e00d802518c216dc565401b804a308c01280050036692cadc9aa6803701c400d80a1000a0094c87957f0d421c34275800104da0d8200dc025321e087403886a1000a00a46478c112b06006cadc82df184a680c13b965100924544d56402580e20014386802532de455c02799973612162c1b096a9043a0004447833909d6200c450839f301d00960148c11046e009205ed65924f22de2038c005005202f403880c116e25c9464740c180e20304061c0050c26029e9d29aa080e302f405380052d52221490d80290186034c111955100e212ac5c44071805200141118bf70d5605a45cb984d00e1034e0028029243a24fc0699725171205a45cb40d39a0205a46ad40c3800a5aa44458763110a486c3e89b09043a03dc7668322818302f4002816c817b0014b54888b0ec6221490d87d101826c2410e80f7017903060148c93321a03a419140bd95622ddc191810d17b5029e00296a9110a1f44386800711161d8cd84821d01ee2a8cd2999be810b02eca009afc810702fc072405585d60bcc5d5403585e62dea00dc24525625972002c005003602f2002c04f0052001402a8ff1006a1a7c00d870d010660d4135823506ca053c08b94091f360fec074935f02263092041c00500aa03cc28c803505921a7c00d86190e1a020c34a808506ca029cc8283c5246a52a43a58608814f09a417f4085803600d430c869f01061a548c799e900aa0b2438683cd0bb602ec968943f06ca6c32041c00500aa03cc28c82c90d3e186428f86b90106128c26980850b9e034406040858c32020c3d9800500aa03cc34f85190946134c227801b006a463c8a086b90e1a1684042927706ce6c32041c005005201540798519006a006c3868083010a0f1417f852d06ce437a042c6190a3e1d2ca58860903d25fca041c00500aa00d4164801b0c321c3498a83cd25ae4b44983800680e300a4b7a8bd4806b006c002870d006a001a01bc6190a3e02c405d827b297900d634f80a7009d006e00280290e1a667c00d838f30d209dc35480370eaa00d4dad93eb0cda39b4069921930e500d630c8055333e006cc3486b9006e1ed42508755071e001401480f3038e6d1cac186e70dc20c5cb6e988b006a4f14cf68b4a806f006c02a8619071e09dc01b8029000a667c6009b33056a0214ccf861918026ccc15a8277340e01c49da9a0280e30e3c17d985126de058c1c340378746020a00dc01b046e064200dc01b006e0014166401b806e015400280f30e1a059c118874d072e024405182c9333e1a849e293ef0486097493099ff060a03c400d4037b33e001402a80f30c3200dc3d99b4f00e2504201bc00500aa00a4c1a80370d520f1c01495e91b6d00de02a8005022a1b7c1e28029306a00dc042c02520a500de30c86a10d26129c2549297031e09c4ccf800500aa03cc22f870d02de07d43a685dd27de41ac8c080c101860214ced94b706c2440c883910d1eaa138401b41158c321a8434984a700aa4a5cc5b818f04e268140028029306a667c07986690ce222ac23a8ff10e22223c4018115031a4fbc302859504e6535c18d418d91420b1a08ac18f0e1a1d340fa4055800a045407d8005022a01541664131805216a46984055800a013c02a8311333e1a8408a831506260c2437384ef111e200c442921b042e054418e821d321e0a2c83582c5026105460148c9318726a1c6124131872e0c7418f821d020607ea08ac04f00aa0c5418886e7000a186408a818d02a25f8c09898ce82a301540278115031a0c4418a86e70e1200140a88091072e45f401a951682a300140b3414b8052395c0cc8c6902962cba08ac00500aa0c44189804f0d3e18643869ab1000e128c13584cc817b001407d4055800a015405e80fb8e1a088400340bd822a1a7c02a86190e1207cc277888322f6222c3b1800500521c34027824301f61aa405e81512a1903ee30c942b33d25c2c29b80fb01fe06dc2914151822a013c2ee80050052117c02a84ef1116))) (q (ReplayFast.packedGroup 6 0x3c6a045c11f028e009c1c8808b0d4e0244cff8201033a588426b90612dba504a045c1a90722022c0ce81ab00524a4478d408b823e051c013808b035600a401d818f015506ae08f814720bd047e08f815d072209dcc88828b070e01d40df84b50e99047e0d5811e805700acd0941ab84a208dc3a6401782ba005a0d4c5a90b4e052a0c6c147023a001402381a9046a06349e0807105d64a7cc6b418d8cfa06a412540fd81fa297208ec2492b6204720b1c05b08a203f40d9810716350476121818d0e96058c1c68cd5023a3b3427182eb02726254126869d035509360c691df08b208d421f824d04b640e47fa907f027a03f212dc0110e460f7483d424db3560ff208ec243031a058c1c686a1023907c6ac784510c49077e0f8840482c766ac121818d0e96058c1ae870707ee62340ef8ecd299e3d3c0fc41638486063400894cf00be3d3c030801f016248d41fb81630e4610bc766424985720634121c1030f6e60ca11fc631046908f607b822301e108ee059886c8467404c09e9050845f16245f78726823f16942d4811e8453028435486ab008e08860e3834e843f071c00b421788be1442032c46900c90836230806483fb119403241fb8ae201920f9c46300c907a62b2806483c3112c03241d78b1a14da00bc5a1002d07362d18016838f128c00b41bf894e005a0abc157002d06de25480168363127c00b41918b9a005a0aec15d002d063e299801682f314d400b409f8e021e6a037c06f013d03e60f280f882ef051cc5940838162020a0b1c0b3053105464d08b4e822b147c2eb40fd8c4666d204dd96f0b15023e04780a102ee01a404d86a9056a03ec0278147022605441cf86fb02f25b3a04dc069072e023c0bb846b012b04a42d980f6811f005c2d380f6811309949c0406b845a1d3c354992b04ca45b41999ac30fa501a60278191031e023c00286a3036e1844cb787a50946682c21e843501120784a8980692dba06c2034c04f0322063c047800532de128cd0587a5087a10d404481b700d609940df80690b6a03c4b9188750fa25a4c07b4069809e06440c7808f000a65bc2519a0b0f4a10f421a8089037e045404d972310ea13940344089854a0224017408f832202540c7804f28e21a7c25180fd0eaa5f7c0b1808f294246842694163854a128c01783490112167405185bb2fd6011a07ec18f009e188c0c88095038e1a0c0e685030a3a03f4a6794a081fb128ca388623083a08ec50992e5008e67a430c97f33562058c07e41cd89461a7ca6784d2838f063c027819109461a7c28c925709a5025605e85b5012906fecc08190836f0644cfb81910d021e94abd8633274906d638393a10e4906ce2118064835f04a4116813082a7030c2d980bc800b00140a941ab800a06ca036c00500d903b600280ec808f001402341a9800a2fe20c9c005303d064600286d2831f0014592418d800a64d20bcc0052dd105de002893282db00144b44167800a38f20a8c00518f1053e0028d18829700147064131800a2f2a094c00518bd049e0028d84823f00147124115800a2aba089c005187903ee0028c2881ef001463640f3800a3392078c00517b103960028bac81a700145ff40cf800a36f2061c0051c6503060028d64817b001472e40bb800a34d2053c005173102960028d428143001464c409b800a2bc204ac00516b902160028be280e300145ba4069800a2b22024c37f2c4d00ee2cf801680535f2c00b4025862207ca00dc1030b4e0af2002c029004a31bc01d84ef110645ec4458763000a31ac60e801b2c161c2cb6485bb0332140cac9804e80530124012802900366c2410e803b000a48746a0804f199202140cc4049804a00a4d84821d00760014b54888524365f82012c04f09de220c8bd80290092006c3e4803b000a332403485b3004901a62778885243600a400d80490f926c2410e803b032615cc0e6405185e632f2014c03b0052006c02480052d522214447921b0fde200c0388151009a014400b9a670076001401480691ab63454042c2f3035501a600d8049072e00140149279025208746d9960b035616ec16f8ada80a30014b54888322f600ec01481310b5238b4714870b1b0101361cb809122fa01a4ac1823900a2013412d951680e305d402440698d421884d0282750136114a024c01b0e1a012400380fb00cf1a7c11440498036152c3868049000a5aa44458763110a486c3e89b09043a455c01d8361000203dc05e8b73048a2d7a024c04901f61a7c024801b0e1a08a40034049800a6c2402492bb30d645449964049800a6c2434e8613049200ec00d801f003a013402497f70176019cb8283bd050a0fccb7240678d3a1c34002803b0c26007cbfb80850176007412497bc8077006c01d80673612013ca8080cf00d2029402192ba80d3540404c8cc90c261a74cb78391086e01a404a85191e02075cae492bd0825019e00d800500ce01c405080a705fe4b648d4823500360e441d1940d04a2554c1f283f507863fda053c0050036019c050870d0cfa01c411a9b34814362dc12a96eb320d01c613b86a1003600140ff82b52d52222c3e0807134520284a4c802b0351028610e82df04c501c6386800500525aa4447867d0d42019c00d839106ae0d84168948902ee32e489b98a92731019e00d8391000a05a41889993014201c403340a18e1a) (q (ReplayFast.packedGroup 6 0x53d43fe87d1243605cc0c18bd502f634fa03ec011000a013c3a381992c5a29bc2b5818112ee279c03bc17b080901c6002804f031201c40b2856a80e300440368199039e041c0f4806facce53d2036c005009e16dc70181650b6e013c7018e390022001471f87470332318c53181cf020e639469c817b2cc22f3a034c17329ed0086c2393a100c2017c7e08fc50166008410684571f85019e02d99ee809b1be437d801280931bfc5484011800a068c008403b88a2402a008d847000a004401d87230422045c2c2811d1fb60014008803b0422045c2c2811d008f0014391954727423f7c1068fe28077001410881170022161408e98471f82551c9d08fc3041a3f1201cd097213e083484d4029a22e44ac106911e804f000499d911b0a8e111a012c5490025005e002958b10ba21d443188030e8e5e72003c005002207dc79e815f15160754893912d24c65fac2f18db0800b01a400280f7000e0e5402785b30e960984094400580d200140ba8006800b005c0038005023a013a002c00700ce001c0908007072a0094027802903ea07bc664817724fa642491b80050fb2035401c815324ce45ec3d185bb0d92585a012c0070292152c0038005009e00a432a817307361ef43d182df004d001e034800702a60094026803b004a022c003802905161d34047839700920514023839f011e01b43fe9a8680db1a841cb87ef06c64d340f681e704ca1744c96404d809200940458007029604a405d8131073e0e5c02681cb06c61ff4450404d80da5cda012c0250093066400380ac804b001c01280170f7600a605285b30175009604a8007809a01bc003811301ee028403885a704525734133400780de0134012830d000e024401480f101ca03b42d381c726aa4ebc04282650d521becadd97d280530244003806f0d3e0134256816f044649e43ef87d924361f548bd92690ffa01dc86685a702da071c024802926aa4ebc0b58193083a0994354852f0df6056c149828d269a1cfc08780c700fa0b8c1d685c501ad024602785dd000e0134186806f095a05bc06780bd01a60bbc2d381c726aa4ebc13286a92b520ccc95783d304561b040d388750fa2591c89993e88113016c312400780de001a03bc06f009a02f40cc90cd01e101be34f81ff009a023c3e4809105160c34002874d00de0874a7880470592028c9f7925c80df02443e483970d3e037c18081990b4e071c32996250a32055c037404d804a02940268025014e03ec060814f016e01dc05580470d561d3c002861305de64f443a85a70fa2071c0448290815702dc03b8025029e029c17780fb04460a543eb887d015502de012814f014e0bbc07d80b71b7202ae2d380ab0d8102de34f80c1008e1aac3a780050c260cec9ff85a7038d013601287c9009a1f24002802501f602940a780b7017221d4b8785a7015502e642e921b089102de3e48005004a089c07d40258d3e009205ac1c709a502b62d9812680db042c03640ab8d520882041c2650c320b0a03ac24520d901be0e3821f00de081c070406381fe075a014c1c7275e184c34c82d70c8200a426a943f004a1972024c613038e1a6421b81d92ba500de0f699da8057619c1048a1a8053071c2674027844e098a00bc0170d3a009601385a70051005e027802b000e00dc34f801707221cc40f780f902d206340318619004a1b8418b92890092564c3be886c809307bc01583910be269641be92370071009601580370d3e01240b4818d0c321cc400b80f903de009404180752b264e6c1b2975080eb21b4920850125b21a6c1bf87a280c702ac3034049806e1a7c06185a9002d00de1358048804b00941358017006e0012012c02b002e00140128063006e00e60f798e312fa564a01bc391011600ac01c85a9006e049a031c391005602b201cc5a9035d00961c8925507220e141c482d50056005c398981700ea07bc1e583030bea6dccb7d8063004a03d408c40258d121a1c1c8981b011600e40128047067a1aac0d640758476528a00bc39102ba009c03a981b070a0e2416a868b002e07340c8817927de5cc203ac39102ba1414037802b0dce0c640e68075005e02b691b81ef000d02aed55886c811700ac045813101561a7c01340ab8056169c078408b8056022c003869d0b52009a045c02b009e09ac34f8131007716cc078403785de0e241c2826507365afa014c0bd005603c40138029008e1aacb91887322f653b42e181668053009c01580f1017a013c13581990b52052c17581ff072203dc003823d2d1a36e430880f322e65c3438485030d52572408a80370592056410c9a70804f05740148075015a02d405b80b9004e005c13599bc80530e440fa802901161414037803b0dce05e41c28389005e0b54d3a403b872200ac01d81cd0bf6071cc10819a811706440df801680530e440fa808b005206fc00b81cd0a0269aa045c39104f60e241c386e532cd00a603783910a0a022c91b979b2dba00bc1c48029270a35ba045c74d03ca062a037c18f036e0732024c00700570e4408f8147004e022c0aa815d02b2046c024837d0d420614055802b077e01bcd01929934864c8cd598709007209f40eb402b8d42009cbc588950055046e9ed811f01160c440ae8147023622744bd86a90b4e02f40cc961301e5046e8fd811f011e0c2404581472c8a02ae35080270236) (ReplayFast.packedGroup 6 0x9140749845009e07c467782b3000503a6122867f23724c0431b800d016645441368647009e116c0f8801121c5023e11a80e9011d09de35e90e0830b047c0c2427584aa095c0169a3c84e705e4303427183c24462136d131013a445a0a3c311028d09ae027826982f2180a133c1f1009d037606c80dd04cd096e0bc804e83b3096c0ec8cd884cf06a4027426582ae016c15f814e80a3003484f810f213900460088050836b0044b84404b8022012a002c1b5000906260c4800484bb0044b83417182e2001201ac01100690586008816080ab004402a425b80220b8212cc01136d503260648004849b0ed4002424b85960012124c43b0009090e0089a7c847b102c002416582ca001211dc411000908de008976c8467004426d4203840600120eec01103b908ae008900484530044bc5422180226de210fc01104b10866008852c84230044661420980224b4a103c0112005081600892a4840335ac00241ffb6ce00120fbc01134f507d6d57800483e36b2400241ef988a00120f6c01132d907a6008998683cf00448ac41e5802232ca0ecc0112275075e150800483ab0044997415f8022057a0e8d0210009073682480048383004457041bf802260d20ddc011195506de008981483670044cd841af8022422a0d6c011315106aec608004835362ec00241a5b11200120d1c0112fc90676008979083375dcc0024199aeee00120c9c0112c990646b4c8004831f549c002418dac2a00120c5d0d30009061e3968004830b470c00241838b0600120c0c725000905f6390800482f31d1c00241778e3600120bac707000905b6382800482d7004458141698022342a0b3c011160d05660088cae82af00440cc415580222bda0a9c0111b05053e0088d8082970044580414980222a7a0a3c011079105160088a368287004451e41418022271209fc011187504e60088c388263004461f4129802228fa093c0111b6504863398004823f19dc002411d80222dea08dc011180504660088cb8822b004417f41138cf20012087c723000903fe395800481f71ca400240f980222d8a07bc011175103d600889e081e700445d540f180222e7a076c011197903960088dba81c300445c640df8022345a04bc0970009035e00882f32115011600291af016201141a682570ce6669a06ad1af01664a4a067c0cf009e035c05cc011000a066417980b901aa5d04c5d40d5800a160c00c80d48173004400282f3001a523c06981cb05fe02e4c5d40d780220014067804f0332003403e8b2f05e6031c0c4948f039662ec39199ab21f503560088199046a6dd45ea82e9335641da069d15b0009033e046801101020662063c01106bd030e03e8b2e818301f456a40bd80fa272a05dc311016f617c2d3815c815b00440b5408d809e001405b808d001a02b401e832505e6029401881fb335643e405cc72321f5019600282f30d8e21dc3df881f010e019401898c116d101960fd805b00c902de002808d0b0652e4c5d40a5800a00443a3800d0d9a533ccd58f4f00be56c4c3d80192e72018400f801d0e460e4405880af2fca09fc09a84d91ee6186a046c0110332029405b8011033202e461c8613011902e6008803d03f6016c05c8065072e20745b1885d28fd02e6b9c80b7800a00443a385830822180cb1d8c3a815b00441af800c8157004405240a7800a1d1ccc740a58b6a2ada051c01132fe5e5a050c03d0212621c054403180fa2af2006c00d0062013a04fd023033e0114d5c99a70e7258ba006c04f000a003404f85830d9a017c0308fc5003a02bc09a8232801b001405095b1001a160c04f400d80220014ad892a30f6e07dcaec98ad317a6d440dd800d0cee0812050d2a3026656c47e29013027e44942479128813f00148929ac9013e3f14941901302824a8c828409f828604fc8288133202500c600880050e8e00f405180a11f8a027c394872d35921c1405290e5006219e42268227030e420a052c011254a62a4ac481392f1644acd5d8a210d562872051c011200a2c12050c117072e074204fc0050b0600c4cd590e48063177417594cf2b62017c0308f5b20a2007401880af02fa4eac09a81a52025025611a907a81230014008838f2dba5a640e0408f8022136c292408b8022001417f90e10e4643c2042c07318b901f6027806d80d201b46378005002201f4cdb8ce70e8e021472b850f1cb6199c5ed86a502f60e3c13b8416810b00440e4819880fb00140088ce7033201f404f8e5b0a1e5a2472b407d802206643f487ff114101b6034808518120214036808b007a00440028199074a073c09198eb2926170c3fe87ff10ba1fa4a3383290d9e0914635977700fa07c2045c005002206641d2808500d231a428792e118d502160028011033201a404283a50616022cc7a80910a1e023c179832117ad024600881992bfe29a2047c011000a1d1c2879469071e00440cc83a505e64b84b608d410d526c54c77408b810a004430b8198810b0014008806903320214670850f19c653a435599b701160cb45c0408b800a1d1c1ed4085800a004403481990e8e06044bb8b81194205ec5694069802201a46378199007a073ca3685ab00fb00440cc82f329ea20043b1970f13721aa41108c6a80e3071c9dc4069802201c40cc807d039e02140348a76810b00140088199039e013c3a382f31e2a)))) (q (q (ReplayFast.packedGroup 6 0x3d3c097401f846a55447cc401d8b6a01b2006c157001a003e2da8140801b013c00081170012055c0558281018e088c19187df10aa00340cc8189022a08d47cc80552b160862006c15703f602b429785b502b6064c02d81650295002601180090002275400682e9043e59dcd9389b92b8a013c43981cb02f209348bd94ed30f64e84916400d85d20a048ef84592b16373c4314009800220f4140821f018e0034004803d35be477c035869f0ad500361758281022a0034d6f91df08b208440e6811f03f60724018400d800220f4140821f018e002611a93cd0d3a04840c796df2e5e093c16983ed04b60602001c5b302890006001804f03ea00040c180090206003c020954923c6537400f9239274256c412480af005a003409a8659005200740108027041a09da00ec001030656c491c800303ea5374a678103050200bc17899db02c6477a007c04f0002060c00e805e8013013c0198009001e06ac08b400f8002060c00181f50cfe19147a78f9b299e010491c93a1001e3f0c7e09045001900ce0278001030605e40214009809e00040c18179001200cc021c1ef003d002608a80010306188c11a8043035e60f4179805b21c23edc00481d6808700040c186cd1f3500fe128951d045a042c1ef403780da2cd2019c0010306045410c86cd1f6d00be0018325201e3f047ab93bf209900b60018175273a0c4405781a32dc9007e001817500c2017c05880af003e00741298135273a051c1a84003a00e000a015cce30216304a013d011209e04f47e140258b2608d2010c235002a08ac8374003809e00042ee81790306000c08b802103de00947bf8053004e00f4d2f8f4f1f36089c0a18a7314d2049454840278002000c08b8021004a3dfc0c1817903de1554013802b018200b47e0805b15ba04640e7806e805b48e4000402b824602b41d28454804f00940008021030605e41178003022e3efc0ce94dc804b0004010818302f207bc00196770152477c01280310142016c91c81d0804b185c0ea40218002000c01080a913aa060c04994cf22de04acb3981f905523b32010c0010006045c0c1802080470754025849502ad00260008183299e46848dd92f5013e10fa001c001030605e49d095b1299e66ac03092391e9e017cb9c86cd0c12065c81180b1033a00dc00f8391248209fc7ac81f903b2039c4f2400180060004027848d030d000e02781ff030d0006040804f00060004003c0dd260100060018007022a099c00090e7308a090c02a827504e100060068003004607f404e8001221e4d5c1344001830e000c1338009257201140004023a10a07f404e9081245241fa001c267009e061c0898003002305e42dd86028007001c11a81150006004410c906f26be4c840d74011800e045400197eb00aa41bc1129024800f099c01580810022001c1028209035a036c11492df0f6e008c01380250cc21b8418b80fb01fe08840899a16804f00ac23e802c804b0004001802503ca06ecb278027022616ecbf581be804b4034c319105004a4422011c7b7000e036c104820525be08a40088001050222249ef81330276065c7958023038243548258fbf1eaa031401991ce800f00ac008800703d200b42468489009e05e407d86e10dba00fc0c5819b0d4e06349e284d702664a8c0de84cf053e490427c821b307621b40d8802e807f013c0bc85dd005600b4246800d091211f4089800705021edc7fe82a90c16683430180d92b32010c01f813300b900fe006802b0022000400180591e0e04b47ac8217007e20aa02cc01100020204001826f0376028c0df822722a9010e0f38d6e807f00fc1d483b102b1001e016825b0086001c02c405da21244147aa91030c724032003c02b091203ec36f8043022608e4105820f2b0630040b0848d08fa08740408281016202bc05980d101b245440ce80910276497430585d9000d00ae040804f02f2061c07d867f0dba0ffa008c01104ce62dc015805d02da080407d807914350176133825531466812015c20504124b72008c267316e0bf40b6820101f61cc439982150055000e05f805d0022061406a80ff030e05d4ac4800101c609146778cff0aae000a071ce950026341c2ab9b1281ab013c02e8113017e00440c281ad022a08140f882292b12000406a8245182a340c11393c10a7a000a06acc9701ca3a6c68380d52d1102fe02e912f002206140d68115040a013c0f88229221202fc06ac97b037502fe008805d030a013c0f89589035a0824cfa933a80bb0174008804f02f2061c0f880fb02da56241048115035a19fc22d969526762d6a02ec0110102013c0bc818701f61b7405f800d01c6077408a867f1f9a017205fc081002202740fe80db335a0174d5a910e80230044040c16d04b603ea008c01101ca00b404082f321ce02fc8718999299e053406a84d10a52003205fc1fd03e600348d090e0810300b40088c9701ca044c74d82f302e602043fe817f0a060f5c74a808f839606a2008c011005b061c0274011805a044c0088001048a03b2016c0e90023004416c82db28ae02fc1338257005a61ac33f402da1be439c12a8213005a515c089808f0cc21174c5881a103c9095e008826704aa0b6cd02823280230044133825680230004122826d01fe05d400890e884db000412280e9022603b61338c151a06072407640e98002) (q (ReplayFast.packedGroup 6 0x3c1458030801f0044007800100d2017400c970f10ea21cc43e804f10ba45ec40194f5039606a413985030b7614ac02386c90476022200cc00100d20064145946c8033003c35086ab0d52000403482310926169c038400f805e000400c811f0022003c6378935192e543c431885d100621d4b8786af0d8e1ab445094f5019a13dc41985b30b5a085a017c019083a31bc2138c61009e3c44d4f401980326a7a015d47f2b0a021a008c02b012e04fc00880f9005600b409c8f45026100b608980008057004407c802b02720bac0008121027e017409889b910e645eca7685bb048e09aa015c15700b6004407c81ed0c5a218c3e1976080230004034828702ae0e5c055400f85e604c2003c001000e56c424682330082000408982eb00aa086401785ad04ba000402e80112fd5001e119800700021b3408f80550d561be40898219249e02c402f98af269e007c18a80ef04a60d6c1cd847e800f0bcc1758007046600bc000805d001e044c09080550d5608ac030804503f645447f4400f85e60bac07c839b005e000410c81af0b6a498c00780f3023e533c0338197046e0de40cf4007846600bc000805d0056001c08f8113091a015410c802d045615b4bf59781036900b61198001000e047c02a86f9022611f4244848d043200bc11a80d70576000402e903b1f4a425402890990196069c214841f0a72015c26e825f125e139c12080eb09e9001e017800100ba001c115967503f60bcc0168fa505d60112016c12f035d00ae115800100ba01ecb3a90591f22024482b402780ba0094191853d0a8241e493790f0804b013c02e87df24361d8c3fe86c707ae140c047400f85d60962005c5b302a5001603e8b348003000401e8005001e013c0bc802514de009c0268a2102ea060406482f30f9255ec005967702223ef2013c03d13ea0bbc0138a21068a29bc0bc97bb080a16d42d989d92d862982013ca6f03120302012c01f00020014007804f004a08ac08a8345007a56dc83d8405279a489c9488fbd0166092c04c823f02ba018c0c840258002007c0078005007a55ec10e95b7080a026c0f5400f804a00040028157009e034c00740258002055c00285b3028a169c0494005809e00940028001007a05e4016802714de2a4453c8251005614bc20289f5061a01241168a950666169c041402d82f2055c0a18251080a0c3401580f5286604a40cc805b007d00ae0bc8281072e1a9c10195df0349009e0bc8025000a000401e80270a6201da013c001007a00140128179004e09444bb8404804f00044f782ef022a005404a4025800200940018156804b0bcc027800100d6069421f80fd335643ca002c001017a16d40028001017a00f4453814113b2274c02797af139a00944e083a5024a5ae40b880a70405009601e8175034a002410140058ad6000600080050216007c0ba804f034a0094059807f0145009600080050216041c00f802702ea013c0d2802500322c6c03981b9019d009600f8175009e05e40c081a500020014085810302f60094019834500b100963e4926103ee17f40124027809e0004002810b02ae007c04e8036800b013c00f8175034a00ec0bc802b0002040c7a78005308e551c046803900e6009c01880b3076605ec0164027b08e56c43db8019004e408c5b3993309e100ee0268001182a59dc0ba81a50076010460a8175034a04c40bc8005004e076cd8880a4807704c41798c7b192e0784cd5954721e900ae026804f000202b401d8b5f182a046c0548c092e8e0bbcb6785b30d521aac603802b017205b4d69403b800202cc0ba81a5007502ce0048ecc8077000408187b71e9e56c4c2380272e7201840ed81970c8606cc01d913e815b000405a80ad18c6302c084817501662afa05ac001182a02d4b3b40ad815a00c460480b582ea02ce0d28018815b1bec00081090d4206ac02580af29d20bcc55a89d52d9e54d430c86a90b861a4c0e3946c8143323ca74813880df0634027400180d60284035806f009e05e40008180814f1464053406f80de02d4027406f804602b411a80b3308e055c09c81af00dd008e00f81750046013a05ac06b034902b60278179003e05d40c081a5015a0006c238019022e00047ed40ad809e007c0ba81a5016a055c056855d0a5e030c0ab81af0646056c3ef805b0f82086413140c3803e02d40278175034a055c060c5a72dbe1a740498613293d02d605a804e817f16cc5bf40b5816a007a05cc17904a102d60ba81a501671b3417999ab1f7902be1c78179050d01fe03f9932814700bc05182270421028e0179b75042100de707817502f200dc0d281c900e6001405c40a1834a013a04ec1c902ca395a049c1c72dbd024629f820681031edc123967508fa3cfc83b90710ac241ca03cc38f02a101be02d9096809b0c9400f4047809a1cfa000c047000101b611e800080d7087c000406982fa000202fc17700010176087800080b3030c01882270065014e03e8aa48083010408f95b08083013c0b68040808b03e408580f48087070c01e4041834a56c2019c03700fa00c40ab95b715cd00be1798156805b59dc0ef8109073e012a014c261032a1a7c0e384810169009e3db87391fed007e0638000803b088c08e400d8002031c2da80688013000408b821f05020024006804f022a0bbc011801d003d008e1268021b08e) (ReplayFast.packedGroup 5 0x408a8235001e005c11180bb3205005e04081cc80271aac37c81050e820ba444d889d13de486c42c810b063e0c8c36795f6800f001435586f90006003c009839b000e06bc0a1810b2d69001e009839b000a1aac0078007021608ac91795ca8027004400286ab001e004c0008115002e047400e82eb0966150429e808b0c6e073200bc013000a1aac00780070216011411582230d82169c43a82972436010a003c00100ba00b4322800f002e088c00380f4802f003c00b84b301e9005e000805d005a1914003c1fb000e00aa009c0050d56000c00780f7035e050c08584b280231aac001800f06160914bd580110cce03da008c00f0cce096c00792e10d560c2c12297ab064a00140db96c30b6603c2002c6ab001e055c002830b074a01d2002c01102ae00140098b910002017400c401384b60942008d8c702ad001635580030c8a003c002801102ae1aac007822317020bcc082839b073e16a414b8b908023055c35586f92c12004c5ea8ce11a7e0ba418880110209004e0ab8001005a0bcc02e81570d561be4b04802500e6013c2d48323291e005c08181cb057a2e42002c1571c122f0c000802d05d2088c52b805d00560404ae240038006055c00286ab001e101cb2040118b5204da002c00f000600140ab8011038a2f6a008c1ab009d000e00780110216000caf7825b11e2101412881d28007096c007801102161aac009802104a2590442e88752e1e000a010c0210d561be400780110216089c20280432c121f7cb4580f48043096c00982310d561be400780110216089c0108405008658243ef814510aa3c5a010c0130d56007c0078227062264a41cd80b680271aac37c800f002204340858227028202ccb0485b303be27241c786a700dd0046888800f801e0084008802d012e323a008c0210022000402e8069005e048417981b9009e09a464b85bb011a021435180132a6a309c0bd824b00122dca017c1b9009e003c0108c8f00820004034805d0c1500aecd585bd21fd0086000802b02260082015c00100ba00440278645001e324c0508017073e2dc40578c248043000432280210cfd00a633f80008033013c00bc2e90df21aac4dc95c510e6072c139917b2839003e008800100ba003c00c8029023e2ddc64b8017009d00a6017805b00220064007802b16ed0066017800f022a188c11a801105e60004034805d003219fc02785a70b6600c41128f4520f2317429e8f990052124a018c623000219fc0078b7316ce5fac2dd818a8033013c000805d00d208ec0208019002100be0078011000201a402e8b69009e005c63580410476006601e81a90a060192007c00100d2))) (q (ReplayFast.packedGroup 4 0xc8a004c029000f00040ab8003023e002a002c1430006049c0ab800f0216000408f81fb000a1b34006400584b6055c0018127023e07ec02e800f0216010436694cf03723e4c04f860b02bd000e12d800702ae00440018005001208c42d9814e802716cc0ab401184b60014b4a8008801b099421f8fdb00ba3f62004c0090006001c0ab85b50295002600381570b6a000402e802d000e055c32281410096045c0b381fb0d5616f47f44007809e008c00f806b000e001400181ab16ae1914a74839b073e01e4577400782de0032002c0050012001c016800500220964029800100ba045408b80b3137a07ec7dd4011800a16d40294007800a000c0068aac800b0014001800f00020454119805d000e2fec5ed89f5005a042c0fd86cd1f75001e0028233022a00040018645001e088c01182351522005c0144005800a1aac322800700260004016805d00220bcc082839b073e005405d8404802b07ec0154011800e004400a82e90069005612d8013000e003c00880050d56041400a82232fa25b0c05f4015800e00040028115004e003a009c007001e004400286ab0df2000c009935f171258241748ca9020a0e6c00a831d061202da00ac6ab10dd004e003800500061914007801307360e7c0148219003200040018219022a003c00a80268033) (q (ReplayFast.packedGroup 3 0x724546400580460012004c2f3044600941914007809e01b4000400584b6000400281570006003c113800700b6047c004828b022a08d402a853b03990026000800502ae001c02d811f000616d40b5400784b6003c00282270002001c0ab800333de18b443187e30012047c06f82512bf605aa004c00f000a001c113862d10c61f8c01480410012089c191810324c20752004c25b00520104002800f044e18b443187e30fae67bc00384ad02ae045411a8323021a042c00480e104a20522004c00102ae0bac14a81cd206e57040f14007800a055c003805b001e002411380670082004c0b485b502aa18b443187e30036) (ReplayFast.packedGroup 1 0x28007012e000c0118001001e002c02781c91ca6042c2da800916a606ac5fb400b8046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40067 : (runProg 6 (evenMask 217) (s40067,get4 s40067 0) p40067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h64 h68 h76 h84 h90 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,Z7239,(R u1 Z3 1)⟩,⟨(R u1 Z817 1),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1658,(R Z5313 u90 90),Z1658,Z1658⟩,⟨Z2500,(R Z5707 u127 127),Z2500,Z2500⟩⟩,⟨⟨Z271,Z3854,(R Z7524 u28 28),Z271⟩,⟨Z1076,(R Z4881 u76 76),Z1076,Z1076⟩,⟨Z1856,(R Z5392 u90 90),Z1856,Z1856⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z5822 u127 127),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z436,Z4204,(R Z7730 u52 52),Z436⟩,⟨(R (R Z1231 u84 84) u120 120),Z4985,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u71 Z2023 71),Z5494,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z6887,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4509 u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1490,(R Z5212 u106 106),Z1490,Z1490⟩,⟨Z2268,Z5602,Z2268,Z2268⟩,⟨Z3390,Z7044,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3656,(R Z7270 u52 52),(R u65 Z23 65)⟩,⟨Z873,(R (R Z4812 u76 76) u127 127),Z873,Z873⟩,⟨Z1723,(R Z5332 u90 90),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5732,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3885,(R Z7564 u52 52),(R u7 Z306 7)⟩,⟨Z1113,Z4925,Z1113,Z1113⟩,⟨(R u117 Z1903 117),(R Z5421 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6030,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z500,(R Z4271 u90 90),(R Z7754 u28 28),Z500⟩,⟨(R (R Z1312 u28 28) u58 58),Z5006,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2077 u120 120),Z5524,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3115,Z6911,Z3115,Z3115⟩⟩,⟨⟨Z705,(R Z4603 u107 107),Z705,Z705⟩,⟨Z1558,(R Z5237 u106 106),Z1558,Z1558⟩,⟨(R (R Z2345 u110 110) u125 125),Z5625,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3445,Z7088,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3725,Z7436,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u20 Z921 20),(R Z4836 u76 76),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1760 u106 106),(R Z5352 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2611,(R Z5761 u106 106),Z2611,Z2611⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4012 u76 76) u106 106),Z7601,(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1143 7),(R Z4944 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1951,(R Z5444 u106 106),Z1951,Z1951⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6226 u52 52),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z553,Z4347,Z7777,Z553⟩,⟨Z1376,Z5029,Z1376,Z1376⟩,⟨(R u46 Z2154 46),(R Z5546 u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6949 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4736 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1591,(R Z5257 u127 127),Z1591,Z1591⟩,⟨Z2407,(R Z5654 u107 107),Z2407,Z2407⟩,⟨Z3512,(R Z7129 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z3780,(R Z7484 u52 52),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R Z4858 u76 76) u127 127),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,⟨Z1819,(R (R Z5372 u90 90) u127 127),Z1819,Z1819⟩,⟨Z2655,(R Z5791 u107 107),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z369 71),(R Z4088 u107 107),(R Z7689 u28 28),(R u71 Z369 71)⟩,⟨Z1184,Z4966,Z1184,Z1184⟩,⟨(R u7 Z1987 7),(R Z5467 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R Z6542 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z638,(R Z4432 u106 106),(R Z7838 u52 52),Z638⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5194 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2249,Z5579,Z2249,Z2249⟩,⟨Z3333,Z7003,Z3333,Z3333⟩⟩,⟨⟨Z783,(R Z4771 u76 76),Z783,Z783⟩,⟨Z1639,(R Z5280 u107 107),Z1639,Z1639⟩,⟨(R u46 Z2458 46),(R Z5674 u107 107),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3569,Z7159,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7244,(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R (R Z4793 u76 76) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1672 1),(R (R Z5317 u90 90) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2504 u110 110),(R Z5711 u106 106),(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z289,Z3861,(R Z7530 u28 28),Z289⟩,⟨Z1088,(R Z4887 u76 76),Z1088,Z1088⟩,⟨(R u68 Z1860 68),(R Z5398 u90 90),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2752 117),Z5830,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z453,Z4223,(R Z7737 u28 28),Z453⟩,⟨Z1235,Z4991,Z1235,Z1235⟩,⟨(R u56 Z2042 56),Z5509,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z3059 121),(R Z6891 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z681,Z4527,Z681,Z681⟩,⟨(R Z1498 u125 125),Z5216,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z5608 u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3417,(R Z7058 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R Z7290 u52 52),(R u65 Z31 65)⟩,⟨(R u20 Z880 20),(R (R Z4816 u76 76) u106 106),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1732,(R Z5338 u90 90),Z1732,Z1732⟩,⟨(R (R Z2584 u52 52) u58 58),Z5738,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3975 u76 76),(R Z7588 u28 28),(R u7 Z316 7)⟩,⟨Z1123,Z4929,Z1123,Z1123⟩,⟨(R u117 Z1914 117),Z5425,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2825,(R Z6062 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z515,(R Z4283 u90 90),(R (R Z7761 u28 28) u52 52),Z515⟩,⟨(R Z1362 u28 28),(R (R Z5012 u106 106) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2081 u120 120),(R Z5531 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3120,Z6921,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z714 7),Z4643,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1563,Z5241,Z1563,Z1563⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5631 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3469,(R Z7097 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R Z7442 u52 52),(R u65 Z67 65)⟩,⟨Z954,(R (R Z4840 u76 76) u107 107),Z954,Z954⟩,⟨(R Z1764 u106 106),(R Z5356 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2634 u52 52),(R (R Z5767 u106 106) u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4060 u90 90),Z7623,(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),(R Z4950 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1960,Z5449,Z1960,Z1960⟩,⟨(R u57 Z2939 57),(R Z6362 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z599,(R Z4383 u106 106),(R Z7789 u52 52),Z599⟩,⟨Z1381,(R Z5035 u127 127),Z1381,Z1381⟩,⟨Z2198,(R (R Z5558 u107 107) u127 127),Z2198,Z2198⟩,⟨(R u126 Z3303 126),Z6962,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4740 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1603 u127 127),Z5262,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2425,Z5658,Z2425,Z2425⟩,⟨Z3522,(R Z7134 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3787,Z7504,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,(R (R Z4862 u76 76) u106 106),Z1044,Z1044⟩,⟨(R (R Z1844 u4 4) u52 52),(R (R Z5376 u90 90) u106 106),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨Z2661,(R Z5797 u107 107),Z2661,Z2661⟩⟩,⟨⟨(R u1 Z392 1),Z4097,(R (R Z7695 u28 28) u52 52),(R u1 Z392 1)⟩,⟨(R u20 Z1193 20),(R Z4970 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1995 7),(R Z5474 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6594 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z647,Z4461,(R Z7851 u52 52),Z647⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5198 u90 90) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2253,(R Z5588 u106 106),Z2253,Z2253⟩,⟨Z3341,Z7017,Z3341,Z3341⟩⟩,⟨⟨Z794,(R (R Z4775 u76 76) u107 107),Z794,Z794⟩,⟨Z1643,Z5286,Z1643,Z1643⟩,⟨(R u46 Z2465 46),Z5681,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3575,Z7169,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,(R Z7250 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R Z4799 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1695 65),(R Z5321 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),(R Z5718 u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z293,Z3866,Z7535,Z293⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4893 u76 76) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1865,(R Z5406 u90 90),Z1865,Z1865⟩,⟨(R u117 Z2764 117),(R Z5842 u127 127),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z462,Z4247,(R Z7742 u28 28),Z462⟩,⟨(R u121 Z1274 121),Z4995,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2052,Z5513,Z2052,Z2052⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6895,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z690,(R (R Z4556 u106 106) u107 107),Z690,Z690⟩,⟨(R u126 Z1536 126),(R Z5225 u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2310,(R Z5612 u106 106),Z2310,Z2310⟩,⟨Z3425,Z7073,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3692,(R Z7322 u28 28),Z35⟩,⟨Z909,(R Z4824 u76 76),Z909,Z909⟩,⟨Z1739,(R (R Z5342 u90 90) u106 106),Z1739,Z1739⟩,⟨Z2593,(R Z5746 u127 127),Z2593,Z2593⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3987 u76 76) u90 90),(R Z7592 u28 28),(R u71 Z321 71)⟩,⟨Z1127,(R Z4936 u127 127),Z1127,Z1127⟩,⟨(R u46 Z1926 46),(R Z5433 u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u56 Z2833 56),Z6134,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z531,(R Z4307 u90 90),(R Z7765 u28 28),Z531⟩,⟨(R Z1366 u28 28),(R Z5016 u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2095 57),Z5536,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3201 126),Z6925,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4675,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1572,Z5247,Z1572,Z1572⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z5637 u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3475,Z7102,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3753,(R Z7448 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z4844 u76 76),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1790,(R (R Z5362 u90 90) u127 127),Z1790,Z1790⟩,⟨Z2642,(R (R Z5773 u106 106) u127 127),Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),Z4068,Z7638,(R u71 (R u68 Z361 68) 71)⟩,⟨(R u71 Z1165 71),Z4954,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1972 u110 110),(R Z5455 u107 107),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2947 57),(R Z6394 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z625,Z4403,(R Z7801 u52 52),Z625⟩,⟨Z1388,(R Z5041 u127 127),Z1388,Z1388⟩,⟨Z2212,(R Z5565 u127 127),Z2212,Z2212⟩,⟨Z3318,(R Z6982 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z771,(R Z4744 u76 76),Z771,Z771⟩,⟨Z1614,(R Z5269 u106 106),Z1614,Z1614⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z5664 u106 106),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3528,Z7138,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3824,Z7514,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z4869 u76 76) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1848 68),(R (R Z5382 u90 90) u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2665,(R Z5805 u107 107),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z418 65),Z4116,Z7708,(R u65 Z418 65)⟩,⟨(R u56 Z1198 56),Z4977,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u71 Z2010 71),Z5481,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),(R Z6682 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z653,(R Z4473 u106 106),Z653,Z653⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5202 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2257,Z5592,Z2257,Z2257⟩,⟨Z3376,(R Z7025 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z804,(R Z4779 u76 76),Z804,Z804⟩,⟨Z1650,Z5293,Z1650,Z1650⟩,⟨Z2485,Z5687,Z2485,Z2485⟩,⟨Z3593,(R Z7192 u28 28),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7258,(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R Z4804 u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),(R Z5328 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5725,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z297,Z3881,Z7548,Z297⟩,⟨Z1105,(R Z4921 u90 90),Z1105,Z1105⟩,⟨(R Z1897 u53 53),(R (R Z5417 u90 90) u127 127),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u117 Z2770 117) u125 125),Z5855,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4260 u90 90),(R Z7750 u28 28),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u121 Z1280 121),(R Z5001 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,Z5519,Z2067,Z2067⟩,⟨Z3104,(R Z6899 u52 52),Z3104,Z3104⟩⟩,⟨⟨(R Z701 u110 110),(R Z4571 u106 106),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1547 u90 90),Z5233,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2336,(R Z5619 u107 107),Z2336,Z2336⟩,⟨Z3434,Z7084,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,(R Z7401 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4828 u76 76) u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1751,(R Z5346 u90 90),Z1751,Z1751⟩,⟨Z2605,(R (R Z5755 u106 106) u107 107),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z326 71),(R Z3999 u76 76),(R Z7596 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R Z4940 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u46 Z1935 46),Z5437,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2864 117),Z6158,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R Z4312 u90 90) u127 127),Z7769,(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨Z1372,(R Z5023 u107 107),Z1372,Z1372⟩,⟨Z2145,(R (R Z5542 u106 106) u107 107),Z2145,Z2145⟩,⟨(R u126 Z3208 126),Z6931,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4707 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1581,Z5251,Z1581,Z1581⟩,⟨(R u46 Z2370 46),Z5645,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3505,Z7119,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z3763,Z7457,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z969 u67 67),(R Z4851 u76 76),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z5366 u90 90),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2646,(R Z5781 u106 106),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),Z4079,(R (R Z7650 u28 28) u52 52),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u71 Z1172 71),Z4958,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,(R Z5463 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z6478,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z631,Z4425,(R Z7825 u52 52),Z631⟩,⟨Z1392,Z5049,Z1392,Z1392⟩,⟨Z2244,(R Z5571 u127 127),Z2244,Z2244⟩,⟨Z3322,(R Z6995 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z777,(R (R Z4750 u76 76) u127 127),Z777,Z777⟩,⟨Z1633,(R Z5275 u106 106),Z1633,Z1633⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z5670 u106 106),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3563,Z7148,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z267,Z3829,Z7518,Z267⟩,⟨(R u117 Z1062 117),(R (R (R Z4875 u76 76) u107 107) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1852,(R (R Z5388 u90 90) u107 107),Z1852,Z1852⟩,⟨Z2706,(R (R Z5816 u107 107) u127 127),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z427 65),Z4195,Z7723,(R u65 Z427 65)⟩,⟨Z1210,(R Z4981 u106 106),Z1210,Z1210⟩,⟨(R u71 Z2018 71),(R Z5487 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),(R Z6710 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u46 Z659 46),(R Z4480 u107 107),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1476,Z5208,Z1476,Z1476⟩,⟨Z2261,(R Z5598 u106 106),Z2261,Z2261⟩,⟨Z3384,Z7040,Z3384,Z3384⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4785 u76 76) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1654,Z5301,Z1654,Z1654⟩,⟨Z2489,Z5696,Z2489,Z2489⟩,⟨Z3613,(R Z7217 u28 28),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,Z7240,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,(R Z5314 u90 90),Z1659,Z1659⟩,⟨(R Z2501 u110 110),(R (R Z5708 u106 106) u107 107),(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨Z286,Z3858,(R Z7526 u28 28),Z286⟩,⟨Z1077,(R (R Z4882 u76 76) u127 127),Z1077,Z1077⟩,⟨(R u68 Z1857 68),(R Z5395 u90 90),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2718 u84 84) u120 120),Z5823,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z440,Z4211,(R Z7733 u28 28),Z440⟩,⟨(R Z1232 u120 120),Z4986,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2030,(R Z5498 u127 127),Z2030,Z2030⟩,⟨(R u57 Z3034 57),Z6888,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4511 u127 127),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1495 u125 125),(R Z5213 u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2285,Z5603,Z2285,Z2285⟩,⟨Z3412,Z7046,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3661,(R Z7276 u52 52),(R u65 Z28 65)⟩,⟨(R u20 Z875 20),(R Z4813 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1724,(R Z5333 u90 90),Z1724,Z1724⟩,⟨Z2560,Z5733,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z309 7),Z3886,(R Z7566 u52 52),(R u7 Z309 7)⟩,⟨Z1114,Z4926,Z1114,Z1114⟩,⟨(R u117 Z1905 117),(R Z5422 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 Z2815 126),Z6046,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z503,(R (R Z4275 u90 90) u106 106),(R (R Z7757 u28 28) u52 52),Z503⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5007,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2078,Z5526,Z2078,Z2078⟩,⟨Z3117,(R Z6915 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4619 u107 107) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1559,(R Z5238 u107 107),Z1559,Z1559⟩,⟨(R (R Z2346 u110 110) u125 125),Z5626,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3446,Z7090,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3726,Z7437,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u20 Z924 20),(R (R Z4837 u76 76) u127 127),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1761,(R (R Z5353 u90 90) u106 106),Z1761,Z1761⟩,⟨Z2612,(R Z5762 u106 106),Z2612,Z2612⟩⟩,⟨⟨Z334,(R Z4044 u76 76),(R Z7603 u52 52),Z334⟩,⟨(R u7 Z1145 7),(R Z4945 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1953,(R Z5445 u107 107),Z1953,Z1953⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z6342 u52 52),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z559,Z4351,Z7778,Z559⟩,⟨Z1377,Z5030,Z1377,Z1377⟩,⟨(R Z2160 u58 58),(R Z5549 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6950,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4737 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1600,(R Z5258 u106 106),Z1600,Z1600⟩,⟨Z2413,Z5655,Z2413,Z2413⟩,⟨Z3515,(R Z7130 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z3783,(R Z7486 u52 52),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R Z4859 u76 76) u106 106) u107 107),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,⟨Z1820,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1820,Z1820⟩,⟨Z2657,(R Z5794 u107 107),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z370 71),Z4091,(R Z7690 u28 28),(R u71 Z370 71)⟩,⟨(R u56 Z1186 56),Z4967,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u7 Z1990 7),(R Z5468 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z6550 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z641,(R Z4435 u107 107),(R Z7844 u52 52),Z641⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5195 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2250,(R Z5580 u127 127),Z2250,Z2250⟩,⟨Z3335,Z7005,Z3335,Z3335⟩⟩,⟨⟨Z784,(R Z4772 u76 76),Z784,Z784⟩,⟨Z1640,(R Z5283 u107 107),Z1640,Z1640⟩,⟨Z2459,(R Z5675 u107 107),Z2459,Z2459⟩,⟨Z3570,(R Z7165 u52 52),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3635,(R Z7246 u52 52),(R u1 Z11 1)⟩,⟨(R u65 Z843 65),(R (R Z4794 u76 76) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1689 65),(R (R Z5318 u90 90) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u110 110),(R Z5712 u106 106),(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨Z290,Z3862,Z7531,Z290⟩,⟨(R Z1097 u30 30),(R (R Z4888 u76 76) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u68 Z1862 68),(R Z5401 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2755 117),(R Z5831 u127 127),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z456,Z4229,(R (R Z7739 u28 28) u52 52),Z456⟩,⟨(R u57 Z1239 57),(R Z4992 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u56 Z2044 56),Z5510,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6892,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z683,Z4531,Z683,Z683⟩,⟨(R Z1499 u125 125),(R Z5221 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5609 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3420,Z7068,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,Z7294,(R u65 Z32 65)⟩,⟨Z881,(R Z4818 u76 76),Z881,Z881⟩,⟨Z1734,(R (R Z5339 u90 90) u127 127),Z1734,Z1734⟩,⟨(R (R Z2585 u54 54) u58 58),Z5741,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3976 u76 76),(R Z7589 u28 28),(R u7 Z317 7)⟩,⟨Z1124,Z4930,Z1124,Z1124⟩,⟨Z1919,Z5426,Z1919,Z1919⟩,⟨(R u56 Z2830 56),Z6114,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z517,(R Z4284 u90 90),(R Z7762 u28 28),Z517⟩,⟨(R Z1363 u28 28),(R Z5013 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2082 u120 120),(R Z5532 u106 106),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3121,(R Z6922 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z716 7),Z4644,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1566,Z5242,Z1566,Z1566⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5632,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3470,Z7098,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3749,(R Z7444 u28 28),(R u65 Z68 65)⟩,⟨Z956,(R Z4841 u76 76),Z956,Z956⟩,⟨Z1773,(R Z5357 u90 90),Z1773,Z1773⟩,⟨(R Z2635 u52 52),(R Z5768 u106 106),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4061,(R Z7630 u52 52),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R (R Z4951 u90 90) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1963,Z5452,Z1963,Z1963⟩,⟨(R u57 Z2941 57),Z6370,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z609,(R Z4384 u106 106),Z7791,Z609⟩,⟨Z1384,Z5036,Z1384,Z1384⟩,⟨Z2207,Z5559,Z2207,Z2207⟩,⟨(R u126 Z3306 126),(R Z6969 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z758,(R (R Z4741 u76 76) u106 106),Z758,Z758⟩,⟨(R Z1604 u127 127),Z5266,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2426,Z5661,Z2426,Z2426⟩,⟨Z3524,(R (R Z7135 u28 28) u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3789,Z7507,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u53 53),(R (R Z4863 u76 76) u106 106),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1845,(R (R Z5377 u90 90) u106 106),Z1845,Z1845⟩,⟨Z2662,(R Z5800 u107 107),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z395 1),Z4099,(R Z7696 u28 28),(R u1 Z395 1)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z4971,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u7 Z1996 7),(R Z5475 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6622 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z649,Z4463,(R Z7852 u52 52),Z649⟩,⟨Z1447,(R (R Z5199 u90 90) u107 107),Z1447,Z1447⟩,⟨Z2254,(R Z5589 u107 107),Z2254,Z2254⟩,⟨Z3372,(R Z7020 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z798,(R Z4776 u76 76),Z798,Z798⟩,⟨Z1644,Z5290,Z1644,Z1644⟩,⟨(R u46 Z2467 46),Z5682,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3579,Z7175,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R Z7252 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R Z4800 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1698 65),(R Z5322 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5719 u107 107),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z294,Z3868,(R Z7537 u52 52),Z294⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4896 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1871,(R (R Z5407 u90 90) u127 127),Z1871,Z1871⟩,⟨(R (R u117 Z2766 117) u125 125),Z5845,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4251 u127 127),(R Z7743 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 Z1276 121),Z4996,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2057,Z5514,Z2057,Z2057⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6896,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z692,(R Z4557 u106 106),Z692,Z692⟩,⟨(R u126 Z1541 126),(R Z5226 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2321 u61 61),(R Z5615 u106 106),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3427,Z7078,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R (R Z7360 u28 28) u52 52),(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4825 u76 76) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1741,(R (R Z5343 u90 90) u107 107),Z1741,Z1741⟩,⟨Z2596,(R Z5752 u127 127),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3988 u76 76) u90 90),(R Z7593 u28 28),(R u71 Z322 71)⟩,⟨Z1128,(R Z4937 u90 90),Z1128,Z1128⟩,⟨Z1928,(R Z5434 u107 107),Z1928,Z1928⟩,⟨(R u56 Z2834 56),Z6146,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4308 u90 90),(R (R Z7766 u28 28) u52 52),(R (R Z540 u67 67) u76 76)⟩,⟨Z1368,(R Z5019 u106 106),Z1368,Z1368⟩,⟨(R u121 Z2126 121),Z5537,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3203 126),Z6926,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4687,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1574,(R Z5248 u106 106),Z1574,Z1574⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5638,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3500,Z7103,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3754,(R Z7450 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z966 u67 67) u84 84),(R Z4847 u76 76),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1791,(R (R Z5363 u90 90) u106 106),Z1791,Z1791⟩,⟨Z2643,(R Z5774 u106 106),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z362 71),Z4071,(R Z7641 u52 52),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),Z4955,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1974 u110 110),Z5456,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6410 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z626,Z4415,(R Z7810 u52 52),Z626⟩,⟨Z1389,Z5042,Z1389,Z1389⟩,⟨Z2213,Z5566,Z2213,Z2213⟩,⟨Z3319,(R Z6990 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z773,(R Z4745 u76 76),Z773,Z773⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5270 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2449 u107 107),(R Z5665 u106 106),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3530,Z7140,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3826,Z7515,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R (R Z4870 u76 76) u107 107),Z1054,Z1054⟩,⟨Z1849,(R (R Z5383 u90 90) u107 107),Z1849,Z1849⟩,⟨Z2694,(R (R Z5806 u107 107) u127 127),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z421 65),(R Z4119 u127 127),(R Z7710 u52 52),(R u65 Z421 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z4978 u127 127),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u71 Z2012 71),Z5482,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),(R Z6694 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,(R Z4475 u106 106),Z654,Z654⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5203 u90 90),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2258,Z5593,Z2258,Z2258⟩,⟨Z3378,(R Z7029 u52 52),Z3378,Z3378⟩⟩,⟨⟨(R Z805 u76 76),(R Z4782 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1651,Z5296,Z1651,Z1651⟩,⟨Z2486,Z5688,Z2486,Z2486⟩,⟨Z3594,(R Z7200 u52 52),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,Z7260,(R u65 Z20 65)⟩,⟨Z859,(R Z4806 u76 76),Z859,Z859⟩,⟨(R u65 Z1704 65),(R Z5329 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z5726,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z298,Z3882,(R Z7550 u52 52),Z298⟩,⟨Z1107,Z4922,Z1107,Z1107⟩,⟨Z1899,Z5418,Z1899,Z1899⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z5856 u127 127),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4263 u90 90),(R Z7751 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1282 u90 90),(R Z5002 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2069,Z5521,Z2069,Z2069⟩,⟨Z3106,Z6900,Z3106,Z3106⟩⟩,⟨⟨(R Z702 u110 110),(R Z4583 u106 106),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1553,(R Z5234 u127 127),Z1553,Z1553⟩,⟨Z2339,(R Z5620 u107 107),Z2339,Z2339⟩,⟨Z3437,(R Z7085 u28 28),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3715,Z7407,(R u1 Z44 1)⟩,⟨(R Z915 u90 90),(R (R Z4829 u76 76) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1754,(R Z5347 u90 90),Z1754,Z1754⟩,⟨Z2607,(R (R Z5756 u106 106) u107 107),Z2607,Z2607⟩⟩,⟨⟨(R u71 Z330 71),(R Z4004 u76 76),Z7597,(R u71 Z330 71)⟩,⟨(R u7 Z1137 7),(R Z4941 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1937,Z5438,Z1937,Z1937⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6162 u52 52),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z4319,Z7771,(R (R Z545 u67 67) u107 107)⟩,⟨Z1373,(R Z5024 u107 107),Z1373,Z1373⟩,⟨(R u46 Z2147 46),(R Z5543 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 (R (R Z3210 u110 110) u125 125) 126),Z6935,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4731 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1582,Z5252,Z1582,Z1582⟩,⟨Z2401,(R Z5646 u127 127),Z2401,Z2401⟩,⟨Z3508,Z7124,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z3775,(R Z7459 u52 52),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u20 Z971 20),(R Z4852 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5367 u90 90),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2647,(R (R Z5782 u106 106) u127 127),Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4083 u106 106),(R Z7671 u52 52),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u71 Z1174 71),Z4959,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),(R (R Z5464 u106 106) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z6518,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z632,Z4427,(R Z7828 u52 52),Z632⟩,⟨Z1393,(R Z5050 u127 127),Z1393,Z1393⟩,⟨Z2245,Z5572,Z2245,Z2245⟩,⟨Z3323,(R Z6996 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z779,(R (R Z4768 u76 76) u90 90),Z779,Z779⟩,⟨Z1635,(R (R Z5276 u106 106) u127 127),Z1635,Z1635⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z5671 u106 106) u127 127),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3564,(R Z7150 u52 52),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z268,Z3830,(R Z7520 u52 52),Z268⟩,⟨(R u117 Z1064 117),(R Z4876 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2713 u120 120),Z5817,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4197,(R Z7725 u52 52),(R u65 Z428 65)⟩,⟨Z1222,(R Z4982 u107 107),Z1222,Z1222⟩,⟨(R u71 Z2019 71),Z5488,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6884,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u46 Z661 46),Z4492,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1478,Z5209,Z1478,Z1478⟩,⟨Z2262,(R Z5599 u107 107),Z2262,Z2262⟩,⟨Z3385,Z7041,Z3385,Z3385⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4786 u76 76) u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1655,(R Z5302 u127 127),Z1655,Z1655⟩,⟨Z2490,(R Z5697 u127 127),Z2490,Z2490⟩,⟨Z3614,Z7218,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,Z7241,(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R (R Z4791 u76 76) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1663 1),(R Z5315 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2502 u110 110),(R Z5709 u106 106),(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z287,Z3859,(R Z7527 u28 28),Z287⟩,⟨Z1079,(R Z4883 u76 76),Z1079,Z1079⟩,⟨Z1858,(R (R Z5396 u90 90) u127 127),Z1858,Z1858⟩,⟨(R u117 Z2746 117),Z5826,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z444,(R Z4215 u106 106),(R Z7734 u28 28),Z444⟩,⟨(R (R Z1233 u84 84) u120 120),Z4989,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u56 Z2036 56),Z5501,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u121 Z3046 121),Z6889,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z679,(R Z4515 u106 106),Z679,Z679⟩,⟨(R Z1496 u125 125),Z5214,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z5606,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3413,Z7049,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3663,(R Z7281 u52 52),(R u65 Z29 65)⟩,⟨(R u20 Z877 20),(R Z4814 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1726,(R Z5334 u90 90),Z1726,Z1726⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5736,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z312 7),Z3898,(R Z7568 u28 28),(R u7 Z312 7)⟩,⟨Z1115,(R Z4927 u106 106),Z1115,Z1115⟩,⟨(R u117 Z1909 117),Z5423,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u126 Z2816 126),Z6054,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z512,(R (R Z4276 u90 90) u106 106),(R Z7759 u28 28),Z512⟩,⟨Z1341,Z5010,Z1341,Z1341⟩,⟨(R Z2079 u120 120),Z5527,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3118,Z6919,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z710 7),Z4627,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,Z5239,Z1560,Z1560⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5627,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3447,Z7091,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3727,Z7439,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u20 Z926 20),(R Z4838 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1762 u106 106),(R (R Z5354 u90 90) u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,(R Z5763 u106 106),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z4055,Z7608,(R u7 Z336 7)⟩,⟨(R u7 Z1146 7),(R Z4946 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1954,Z5446,Z1954,Z1954⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6354,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),Z4371,(R Z7780 u52 52),(R (R Z570 u4 4) u28 28)⟩,⟨Z1378,Z5031,Z1378,Z1378⟩,⟨Z2194,(R (R Z5550 u106 106) u127 127),Z2194,Z2194⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6957 u52 52),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4738 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1601 u127 127),Z5260,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2418,Z5656,Z2418,Z2418⟩,⟨Z3517,(R Z7132 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z194,Z3784,(R Z7491 u28 28),Z194⟩,⟨Z1023,(R (R Z4860 u76 76) u106 106),Z1023,Z1023⟩,⟨Z1823,(R (R Z5374 u90 90) u106 106),Z1823,Z1823⟩,⟨Z2658,(R (R Z5795 u107 107) u127 127),Z2658,Z2658⟩⟩,⟨⟨Z387,Z4092,(R Z7692 u28 28),Z387⟩,⟨(R u56 (R u20 Z1189 20) 56),Z4968,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u7 Z1992 7),(R Z5471 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z6554 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z644,(R Z4436 u107 107),(R Z7848 u52 52),Z644⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5196 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2251,(R Z5586 u127 127),Z2251,Z2251⟩,⟨Z3337,(R Z7007 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z787,(R Z4773 u76 76),Z787,Z787⟩,⟨Z1641,(R (R Z5284 u107 107) u127 127),Z1641,Z1641⟩,⟨Z2461,(R Z5678 u107 107),Z2461,Z2461⟩,⟨Z3572,Z7167,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3637,(R Z7248 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z4797 u76 76) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1692 65),(R Z5319 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z5715 u106 106),Z2507,Z2507⟩⟩,⟨⟨Z291,Z3863,Z7532,Z291⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4889 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u68 Z1863 68),(R (R Z5402 u90 90) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2758 117),(R Z5837 u127 127),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z459,Z4231,(R Z7740 u28 28),Z459⟩,⟨(R u57 Z1242 57),(R Z4993 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u56 Z2047 56),(R Z5511 u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3071,Z6893,Z3071,Z3071⟩⟩,⟨⟨Z686,Z4535,Z686,Z686⟩,⟨(R u126 Z1530 126),Z5222,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2295,(R Z5610 u106 106),Z2295,Z2295⟩,⟨Z3422,Z7069,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3690,(R Z7297 u28 28),(R u65 Z33 65)⟩,⟨Z882,(R Z4820 u76 76),Z882,Z882⟩,⟨Z1735,(R Z5340 u90 90),Z1735,Z1735⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5742 u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3983 u76 76),(R Z7590 u28 28),(R u71 Z318 71)⟩,⟨Z1125,Z4931,Z1125,Z1125⟩,⟨Z1924,Z5431,Z1924,Z1924⟩,⟨(R u56 Z2831 56),Z6126,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z518,(R Z4291 u90 90),(R Z7763 u28 28),Z518⟩,⟨(R Z1364 u28 28),(R Z5014 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2083,Z5534,Z2083,Z2083⟩,⟨Z3123,Z6923,Z3123,Z3123⟩⟩,⟨⟨(R u7 Z719 7),Z4651,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1569,Z5245,Z1569,Z1569⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5633,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3471,Z7099,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,(R Z7445 u28 28),(R u65 Z69 65)⟩,⟨Z958,(R Z4842 u76 76),Z958,Z958⟩,⟨Z1787,(R Z5358 u90 90),Z1787,Z1787⟩,⟨(R Z2638 u52 52),(R Z5769 u106 106),(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4064,(R Z7633 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z4952,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1969,(R Z5453 u127 127),Z1969,Z1969⟩,⟨(R u57 Z2945 57),Z6374,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z620,Z4391,(R Z7792 u52 52),Z620⟩,⟨Z1385,Z5037,Z1385,Z1385⟩,⟨Z2209,Z5560,Z2209,Z2209⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6972 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z765,(R (R Z4742 u76 76) u107 107),Z765,Z765⟩,⟨(R Z1605 u127 127),(R Z5267 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2429,(R Z5662 u127 127),Z2429,Z2429⟩,⟨Z3525,(R Z7136 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3822,(R Z7510 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z4866 u76 76) u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1846,(R (R Z5380 u90 90) u106 106),Z1846,Z1846⟩,⟨Z2663,(R (R Z5801 u107 107) u127 127),Z2663,Z2663⟩⟩,⟨⟨(R u1 Z398 1),Z4103,Z7701,(R u1 Z398 1)⟩,⟨Z1196,Z4972,Z1196,Z1196⟩,⟨(R u7 Z1997 7),(R Z5476 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6646 u52 52),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z651,(R Z4467 u127 127),Z651,Z651⟩,⟨Z1461,(R Z5200 u90 90),Z1461,Z1461⟩,⟨Z2255,Z5590,Z2255,Z2255⟩,⟨Z3373,Z7022,Z3373,Z3373⟩⟩,⟨⟨Z799,(R Z4777 u76 76),Z799,Z799⟩,⟨Z1646,(R Z5291 u127 127),Z1646,Z1646⟩,⟨(R u46 Z2469 46),Z5685,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3589,(R Z7186 u52 52),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R (R Z7255 u28 28) u52 52),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R Z4801 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1700 65),(R (R Z5326 u90 90) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R Z5720 u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z295,Z3875,Z7542,Z295⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4897 u76 76) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1893,(R Z5410 u90 90),Z1893,Z1893⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z5846 u127 127),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4255 u90 90),(R (R Z7746 u28 28) u52 52),(R (R Z488 u76 76) u106 106)⟩,⟨(R u121 Z1277 121),Z4997,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2058,Z5515,Z2058,Z2058⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6897,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z695,(R Z4559 u106 106),Z695,Z695⟩,⟨(R u126 Z1542 126),Z5228,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2332,(R (R Z5616 u106 106) u127 127),Z2332,Z2332⟩,⟨Z3428,(R Z7080 u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R Z7368 u52 52),(R u1 Z41 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4826 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1744,(R Z5344 u90 90),Z1744,Z1744⟩,⟨Z2599,(R (R Z5753 u106 106) u107 107),Z2599,Z2599⟩⟩,⟨⟨(R u71 Z324 71),(R Z3995 u76 76),(R Z7594 u28 28),(R u71 Z324 71)⟩,⟨Z1129,(R Z4938 u90 90),Z1129,Z1129⟩,⟨Z1931,Z5435,Z1931,Z1931⟩,⟨(R Z2851 u53 53),Z6150,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z4309 u90 90) u127 127),(R Z7767 u28 28),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1369,(R (R Z5020 u106 106) u127 127),Z1369,Z1369⟩,⟨(R u121 Z2128 121),Z5540,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),Z6929,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4691 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1579,(R Z5249 u107 107),Z1579,Z1579⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5641,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3501,(R Z7105 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,(R (R Z7451 u28 28) u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R Z4848 u76 76) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z5364 u90 90) u107 107),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2644,(R Z5777 u106 106),Z2644,Z2644⟩⟩,⟨⟨(R u71 Z363 71),Z4073,(R Z7643 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1169 71),(R Z4956 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1975 u110 110),Z5457,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2949 121),(R Z6442 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z628,(R Z4419 u127 127),(R Z7813 u52 52),Z628⟩,⟨Z1390,Z5045,Z1390,Z1390⟩,⟨Z2242,Z5567,Z2242,Z2242⟩,⟨Z3320,(R Z6992 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z774,(R Z4746 u76 76),Z774,Z774⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5271 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z5666 u106 106),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3531,Z7141,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3827,Z7516,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z4871 u76 76) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1850,(R (R Z5384 u90 90) u107 107),Z1850,Z1850⟩,⟨Z2695,(R Z5809 u107 107),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z422 65),(R Z4189 u90 90),(R Z7716 u52 52),(R u65 Z422 65)⟩,⟨(R u56 (R u20 Z1201 20) 56),Z4979,(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u71 Z2013 71),Z5483,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),Z6698,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u46 Z656 46),(R Z4477 u107 107),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5206 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2259,Z5596,Z2259,Z2259⟩,⟨Z3380,Z7037,Z3380,Z3380⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4783 u76 76) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1652,(R Z5297 u127 127),Z1652,Z1652⟩,⟨Z2487,Z5691,Z2487,Z2487⟩,⟨Z3596,(R Z7205 u28 28),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,Z7261,(R u65 Z21 65)⟩,⟨Z864,(R Z4808 u76 76),Z864,Z864⟩,⟨Z1712,(R (R Z5330 u90 90) u106 106),Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z5730,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3883,Z7557,(R u7 Z304 7)⟩,⟨Z1108,Z4923,Z1108,Z1108⟩,⟨(R u117 Z1900 117),Z5419,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z5862 u127 127),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4264 u90 90),(R (R Z7752 u28 28) u52 52),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5004,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2071,(R Z5522 u106 106),Z2071,Z2071⟩,⟨Z3107,Z6906,Z3107,Z3107⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4587 u106 106) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1554,Z5235,Z1554,Z1554⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5623 u107 107),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3441,Z7086,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3716,(R Z7413 u28 28),(R u1 Z45 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4832 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1757,(R Z5350 u90 90),Z1757,Z1757⟩,⟨Z2608,(R (R Z5759 u106 106) u107 107),Z2608,Z2608⟩⟩,⟨⟨(R u71 Z331 71),(R Z4007 u76 76),Z7598,(R u71 Z331 71)⟩,⟨(R u7 Z1139 7),(R (R Z4942 u90 90) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 Z1939 46),(R Z5442 u127 127),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u56 Z2888 56),Z6166,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z547,(R Z4331 u106 106),Z7772,Z547⟩,⟨Z1374,(R Z5027 u107 107),Z1374,Z1374⟩,⟨(R u46 Z2149 46),(R Z5544 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3231,(R Z6936 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z740 71),(R Z4734 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1584,Z5253,Z1584,Z1584⟩,⟨Z2402,(R Z5652 u127 127),Z2402,Z2402⟩,⟨Z3509,(R Z7126 u52 52),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3776,(R Z7472 u52 52),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z4853 u76 76),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5368 u90 90),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2649,(R (R Z5788 u106 106) u127 127),Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4084 u106 106),(R Z7680 u52 52),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u71 Z1175 71),Z4960,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),(R Z5465 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z6526 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z635,(R Z4429 u106 106),(R Z7832 u52 52),Z635⟩,⟨Z1427,(R Z5056 u127 127),Z1427,Z1427⟩,⟨Z2246,Z5575,Z2246,Z2246⟩,⟨Z3326,(R (R Z6999 u28 28) u52 52),Z3326,Z3326⟩⟩,⟨⟨Z780,(R Z4769 u76 76),Z780,Z780⟩,⟨Z1637,(R Z5277 u107 107),Z1637,Z1637⟩,⟨Z2454,(R Z5672 u107 107),Z2454,Z2454⟩,⟨Z3566,Z7154,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z269,Z3832,(R Z7522 u28 28),Z269⟩,⟨(R u117 Z1067 117),(R Z4877 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),(R Z5390 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2714 u84 84) u120 120),Z5818,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4199,(R Z7728 u52 52),(R u65 Z430 65)⟩,⟨(R Z1229 u84 84),Z4983,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2021 71),Z5492,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z6885,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z663,Z4495,Z663,Z663⟩,⟨Z1485,Z5210,Z1485,Z1485⟩,⟨Z2263,Z5600,Z2263,Z2263⟩,⟨Z3386,Z7042,Z3386,Z3386⟩⟩,⟨⟨Z811,(R (R Z4787 u76 76) u90 90),Z811,Z811⟩,⟨Z1656,Z5305,Z1656,Z1656⟩,⟨Z2498,Z5700,Z2498,Z2498⟩,⟨Z3615,(R Z7236 u52 52),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,Z7243,(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R (R Z4792 u76 76) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1666 1),(R Z5316 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u110 110),(R Z5710 u106 106),(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨Z288,Z3860,(R (R Z7529 u28 28) u52 52),Z288⟩,⟨Z1082,(R Z4884 u76 76),Z1082,Z1082⟩,⟨(R u68 Z1859 68),(R Z5397 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),(R Z5827 u127 127),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z452,Z4221,(R Z7736 u28 28),Z452⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4990 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u56 Z2038 56),(R Z5502 u127 127),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z3048 121),Z6890,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z680,Z4523,Z680,Z680⟩,⟨(R Z1497 u125 125),Z5215,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5607 u127 127),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3415,(R Z7051 u52 52),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,(R Z7285 u52 52),(R u65 Z30 65)⟩,⟨(R u20 Z879 20),(R Z4815 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1729,(R Z5335 u90 90),Z1729,Z1729⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5737 u127 127),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3973 u76 76),(R Z7578 u28 28),(R u7 Z315 7)⟩,⟨Z1119,(R Z4928 u107 107),Z1119,Z1119⟩,⟨(R u117 Z1911 117),Z5424,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 Z2818 126),Z6058,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z514,(R (R Z4279 u90 90) u107 107),(R Z7760 u28 28),Z514⟩,⟨Z1358,(R Z5011 u127 127),Z1358,Z1358⟩,⟨(R Z2080 u120 120),Z5530,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3119,Z6920,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z713 7),Z4631,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1562,Z5240,Z1562,Z1562⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5630,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3449,(R Z7093 u52 52),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,Z7440,(R u65 Z66 65)⟩,⟨Z943,(R (R Z4839 u76 76) u106 106),Z943,Z943⟩,⟨(R Z1763 u106 106),(R Z5355 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2632,(R Z5766 u106 106),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z337 7),(R Z4059 u90 90),Z7614,(R u7 Z337 7)⟩,⟨(R u7 Z1148 7),(R Z4947 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1957,Z5448,Z1957,Z1957⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6358,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),Z4379,Z7787,(R (R Z572 u4 4) u28 28)⟩,⟨Z1379,Z5034,Z1379,Z1379⟩,⟨Z2196,(R Z5554 u107 107),Z2196,Z2196⟩,⟨(R u126 Z3302 126),(R Z6961 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4739 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1602 u127 127),Z5261,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2423,Z5657,Z2423,Z2423⟩,⟨Z3519,(R Z7133 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3786,(R Z7502 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,(R (R Z4861 u76 76) u106 106),Z1025,Z1025⟩,⟨Z1829,(R (R Z5375 u90 90) u106 106),Z1829,Z1829⟩,⟨Z2660,(R Z5796 u107 107),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z389 1),Z4095,(R Z7693 u28 28),(R u1 Z389 1)⟩,⟨(R u56 Z1191 56),(R Z4969 u106 106),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1993 7),(R (R Z5472 u106 106) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R (R Z6562 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z646,Z4451,(R Z7849 u52 52),Z646⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5197 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2252,Z5587,Z2252,Z2252⟩,⟨Z3339,Z7010,Z3339,Z3339⟩⟩,⟨⟨Z788,(R (R Z4774 u76 76) u106 106),Z788,Z788⟩,⟨Z1642,Z5285,Z1642,Z1642⟩,⟨Z2463,(R (R Z5679 u107 107) u127 127),Z2463,Z2463⟩,⟨Z3574,(R Z7168 u52 52),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R Z7249 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1694 65),(R Z5320 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R (R Z5716 u106 106) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z292,Z3864,Z7534,Z292⟩,⟨(R Z1099 u54 54),(R Z4892 u76 76),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u68 Z1864 68),(R Z5403 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2761 117),Z5841,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z460,Z4235,(R Z7741 u28 28),Z460⟩,⟨(R u57 Z1248 57),Z4994,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u56 Z2049 56),(R Z5512 u107 107),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6894,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z689,Z4547,Z689,Z689⟩,⟨(R u126 Z1535 126),Z5223,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u46 Z2299 46),(R Z5611 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3424,(R Z7072 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3691,Z7312,(R (R u65 Z34 65) u67 67)⟩,⟨Z897,(R Z4821 u76 76),Z897,Z897⟩,⟨Z1738,(R Z5341 u90 90),Z1738,Z1738⟩,⟨Z2590,Z5745,Z2590,Z2590⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z3985 u76 76) u90 90),(R Z7591 u28 28),(R u71 Z320 71)⟩,⟨Z1126,Z4935,Z1126,Z1126⟩,⟨Z1925,Z5432,Z1925,Z1925⟩,⟨(R u56 Z2832 56),(R Z6130 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z519,(R Z4295 u90 90),(R (R Z7764 u28 28) u52 52),Z519⟩,⟨(R Z1365 u28 28),(R Z5015 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2086 57),Z5535,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3200 126),Z6924,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4655,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1571,(R Z5246 u127 127),Z1571,Z1571⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5636,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3472,Z7100,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R Z7446 u28 28),(R u65 Z70 65)⟩,⟨Z961,(R Z4843 u76 76),Z961,Z961⟩,⟨Z1788,(R Z5361 u90 90),Z1788,Z1788⟩,⟨Z2640,(R Z5772 u106 106),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z344 7),Z4067,Z7635,(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),Z4953,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1971 u110 110),(R Z5454 u106 106),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2946 57),Z6386,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z621,Z4399,(R Z7794 u52 52),Z621⟩,⟨Z1386,Z5040,Z1386,Z1386⟩,⟨Z2210,Z5564,Z2210,Z2210⟩,⟨Z3317,(R Z6980 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z770,(R Z4743 u76 76),Z770,Z770⟩,⟨Z1606,(R (R Z5268 u106 106) u107 107),Z1606,Z1606⟩,⟨Z2431,(R (R Z5663 u106 106) u107 107),Z2431,Z2431⟩,⟨Z3527,Z7137,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3823,(R Z7512 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,(R (R (R Z4867 u76 76) u106 106) u127 127),Z1051,Z1051⟩,⟨Z1847,(R (R (R Z5381 u90 90) u106 106) u127 127),Z1847,Z1847⟩,⟨Z2664,(R Z5802 u107 107),Z2664,Z2664⟩⟩,⟨⟨(R u65 Z415 65),Z4115,(R Z7703 u52 52),(R u65 Z415 65)⟩,⟨(R u56 Z1197 56),Z4973,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u71 Z2007 71),(R (R Z5480 u107 107) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z6674,Z3018,Z3018⟩⟩,⟨⟨Z652,Z4471,Z652,Z652⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5201 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2256,Z5591,Z2256,Z2256⟩,⟨Z3375,Z7023,Z3375,Z3375⟩⟩,⟨⟨Z800,(R Z4778 u76 76),Z800,Z800⟩,⟨Z1649,Z5292,Z1649,Z1649⟩,⟨Z2472,(R Z5686 u127 127),Z2472,Z2472⟩,⟨Z3591,Z7189,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,Z7257,(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z4803 u76 76) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),(R Z5327 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),(R (R Z5724 u107 107) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z296,Z3880,(R Z7544 u52 52),Z296⟩,⟨Z1103,(R (R Z4903 u76 76) u127 127),Z1103,Z1103⟩,⟨(R Z1894 u53 53),(R (R Z5411 u90 90) u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z5852 u127 127),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4259 u90 90),(R Z7747 u28 28),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u121 Z1279 121),Z5000,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,Z5516,Z2061,Z2061⟩,⟨Z3102,Z6898,Z3102,Z3102⟩⟩,⟨⟨(R Z700 u110 110),(R Z4567 u106 106),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1546 126),Z5229,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2334,(R Z5618 u107 107),Z2334,Z2334⟩,⟨Z3430,Z7082,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,Z7400,(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R Z4827 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1750,(R Z5345 u90 90),Z1750,Z1750⟩,⟨Z2602,(R (R Z5754 u106 106) u107 107),Z2602,Z2602⟩⟩,⟨⟨(R u71 Z325 71),(R Z3996 u76 76),(R (R Z7595 u28 28) u52 52),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R Z4939 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u46 Z1933 46),Z5436,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u117 Z2863 117),Z6154,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z4311 u90 90) u127 127),(R (R Z7768 u28 28) u52 52),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1370,(R Z5021 u107 107),Z1370,Z1370⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5541 u127 127),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3206 126),(R Z6930 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4703,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1580,Z5250,Z1580,Z1580⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5642 u127 127),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3503,(R Z7118 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3757,Z7453,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z4849 u76 76) u106 106),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1814 u67 67),(R Z5365 u90 90),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2645,(R (R Z5778 u106 106) u127 127),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z364 71),Z4076,(R Z7648 u28 28),(R u71 Z364 71)⟩,⟨(R u71 Z1171 71),(R Z4957 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1976 u110 110),Z5458,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2951 121),Z6450,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z629,Z4424,Z7822,Z629⟩,⟨Z1391,(R Z5046 u127 127),Z1391,Z1391⟩,⟨Z2243,Z5570,Z2243,Z2243⟩,⟨Z3321,(R Z6993 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z775,(R Z4749 u76 76),Z775,Z775⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5272 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),(R Z5667 u106 106),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3534,(R Z7143 u52 52),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z247,Z3828,Z7517,Z247⟩,⟨(R u117 Z1058 117),(R (R Z4874 u76 76) u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1851 68),(R (R Z5385 u90 90) u107 107),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2700,(R (R Z5810 u107 107) u127 127),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z424 65),(R Z4191 u90 90),(R Z7721 u52 52),(R u65 Z424 65)⟩,⟨(R u56 Z1202 56),Z4980,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u71 Z2016 71),Z5486,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),(R Z6702 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z657,(R Z4479 u107 107),Z657,Z657⟩,⟨(R Z1473 u61 61),(R (R Z5207 u90 90) u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2260,(R Z5597 u127 127),Z2260,Z2260⟩,⟨Z3382,Z7039,Z3382,Z3382⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4784 u76 76) u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1653,Z5298,Z1653,Z1653⟩,⟨Z2488,Z5693,Z2488,Z2488⟩,⟨Z3611,Z7206,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R Z7263 u52 52),(R u65 Z22 65)⟩,⟨(R u20 Z866 20),(R Z4811 u76 76),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1720,(R (R Z5331 u90 90) u107 107),Z1720,Z1720⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5731 u127 127),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3884,(R Z7559 u52 52),(R u7 Z305 7)⟩,⟨Z1110,Z4924,Z1110,Z1110⟩,⟨Z1902,Z5420,Z1902,Z1902⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z5868 u127 127),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z493,(R Z4265 u90 90),(R Z7753 u28 28),Z493⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5005,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2074,(R Z5523 u107 107),Z2074,Z2074⟩,⟨Z3114,Z6908,Z3114,Z3114⟩⟩,⟨⟨(R Z704 u110 110),(R Z4595 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1557,Z5236,Z1557,Z1557⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5624 u107 107) u127 127),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3443,Z7087,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3722,Z7435,(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,(R Z4833 u76 76),Z917,Z917⟩,⟨(R Z1759 u106 106),(R (R Z5351 u90 90) u127 127),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2610,(R (R (R Z5760 u106 106) u107 107) u127 127),Z2610,Z2610⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4011 u76 76) u106 106),Z7600,(R u71 Z332 71)⟩,⟨(R u7 Z1141 7),(R (R Z4943 u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u46 Z1942 46),Z5443,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6178,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z550,(R Z4332 u106 106),(R Z7774 u52 52),Z550⟩,⟨Z1375,(R (R Z5028 u107 107) u127 127),Z1375,Z1375⟩,⟨Z2151,(R Z5545 u106 106),Z2151,Z2151⟩,⟨(R (R Z3232 u61 61) u64 64),Z6948,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4735 u76 76) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1590,Z5256,Z1590,Z1590⟩,⟨Z2404,(R Z5653 u106 106),Z2404,Z2404⟩,⟨Z3510,(R Z7128 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z3778,(R Z7481 u52 52),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R Z4857 u76 76),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z994 u4 4) 20) u28 28) u52 52)⟩,⟨Z1818,(R Z5371 u90 90),Z1818,Z1818⟩,⟨Z2652,(R Z5790 u107 107),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z368 71),(R Z4087 u107 107),(R Z7688 u28 28),(R u71 Z368 71)⟩,⟨Z1182,(R Z4965 u127 127),Z1182,Z1182⟩,⟨(R u7 Z1986 7),(R Z5466 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z6538 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z637,(R Z4431 u106 106),(R Z7835 u52 52),Z637⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5193 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2248,(R Z5576 u127 127),Z2248,Z2248⟩,⟨Z3328,(R Z7000 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z782,(R Z4770 u76 76),Z782,Z782⟩,⟨Z1638,(R Z5279 u107 107),Z1638,Z1638⟩,⟨(R u46 Z2456 46),(R Z5673 u107 107),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3568,(R Z7156 u52 52),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z270,Z3833,(R Z7523 u28 28),Z270⟩,⟨Z1070,(R Z4878 u76 76),Z1070,Z1070⟩,⟨Z1855,(R Z5391 u90 90),Z1855,Z1855⟩,⟨(R (R Z2715 u84 84) u120 120),Z5821,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4203,Z7729,(R u65 Z431 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z4984,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u71 Z2022 71),(R Z5493 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z6886,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u46 Z665 46),Z4508,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1487,Z5211,Z1487,Z1487⟩,⟨Z2264,Z5601,Z2264,Z2264⟩,⟨Z3388,(R Z7043 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4788 u76 76) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1657,(R Z5312 u127 127),Z1657,Z1657⟩,⟨Z2499,(R Z5701 u127 127),Z2499,Z2499⟩,⟨Z3616,(R Z7238 u28 28),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40067 ok40067)
