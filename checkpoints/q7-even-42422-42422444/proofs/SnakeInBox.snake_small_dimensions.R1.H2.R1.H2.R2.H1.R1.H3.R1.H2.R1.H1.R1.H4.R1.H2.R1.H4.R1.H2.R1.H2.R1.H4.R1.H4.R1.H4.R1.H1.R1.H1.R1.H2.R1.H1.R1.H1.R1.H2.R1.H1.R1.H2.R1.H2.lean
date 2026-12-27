import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s38263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424615) (lf 1071953475720249392) (lf 57349)) (node (lf 57727649128457) (lf 136347495350312) (lf 57727649128457) (lf 57727649128457)) (node (lf 6375989319) (lf 9150593976835685220424) (lf 6375989319) (lf 6375989319)) (node (lf 66527500738633) (lf 6272559594774731063308) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1663115) (lf 1080958477897957420) (lf 1071975465952804952) (lf 1663115)) (node (lf 106114751783085) (lf 131948912394280) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 8486511196778003169364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958563) (lf 6124994653782087483412) (lf 958563) (lf 958563))) (node (node (lf 5704425477) (lf 16107233392) (lf 5704425477) (lf 5704425477)) (node (lf 15235375299) (lf 9150611975841031946284) (lf 15235375299) (lf 15235375299)) (node (lf 122610379350219) (lf 1080989262411546724) (lf 122610379350219) (lf 122610379350219)) (node (lf 3252619) (lf 8191102048734865047574) (lf 3252619) (lf 3252619))) (node (node (lf 86322065875085) (lf 7822338307344378200092) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259986953) (lf 109964048269376) (lf 57729259986953) (lf 57729259986953)) (node (lf 12986944728738332016672) (lf 675614713043927048) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440961) (lf 108863999754272) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335431) (lf 3408241) (lf 972886383511928902) (lf 1335431)) (node (lf 11068532859376786292748) (lf 1008916274136809512) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53331750363153) (lf 7896161338824648720460) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315742797) (lf 7010438364923710062604) (lf 7315742797) (lf 7315742797))) (node (node (lf 6346382602072256233604) (lf 12886040640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16711688377) (lf 8265006130714777223212) (lf 16711688377) (lf 16711688377)) (node (lf 8191327264458147414166) (lf 136353669906516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958549) (lf 972858889278324756) (lf 958549) (lf 958549))) (node (node (lf 118208171532435) (lf 1026906483658653724) (lf 118208171532435) (lf 118208171532435)) (node (lf 125907840311491) (lf 918844280247222326) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510321749) (lf 74774642688008) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 101165136936982) (lf 3244303) (lf 3244303))) (node (node (lf 4228112407) (lf 8043744272225569259548) (lf 4228112407) (lf 4228112407)) (node (lf 110514274869385) (lf 8855401031261475225664) (lf 110514274869385) (lf 110514274869385)) (node (lf 15504007363) (lf 101164196823048) (lf 15504007363) (lf 15504007363)) (node (lf 3490121) (lf 111056043720736) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10000343173) (lf 3375485) (lf 130854232637544) (lf 10000343173)) (node (lf 3288719403) (lf 1008922871206674472) (lf 3288719403) (lf 3288719403)) (node (lf 14698602707) (lf 119860458373196) (lf 14698602707) (lf 14698602707)) (node (lf 62129856929895) (lf 7010510422517748121612) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695879) (lf 1080980467862077524) (lf 1695879) (lf 1695879)) (node (lf 12953575599) (lf 7822338316140471222316) (lf 12953575599) (lf 12953575599)) (node (lf 53332287332425) (lf 1080981565830152278) (lf 53332287332425) (lf 53332287332425)) (node (lf 1693419988130267224) (lf 7305766418486741418004) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1261056275651919880) (lf 8855211860285916020764) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8412670172895966150788) (lf 1117009263874179126) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8265136760400524181660) (lf 101166881873968) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391773) (lf 1071939182068891670) (lf 3391773) (lf 3391773))) (node (node (lf 87046201075363972919820304) (lf 9150593952646429409308) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 120410282221763) (lf 126456722931776) (lf 120410282221763) (lf 120410282221763)) (node (lf 61029942616103) (lf 792708308187611144) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424597) (lf 101166210482214) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1630343) (lf 10469212167) (lf 909835983359918150) (lf 1630343)) (node (lf 16040452267) (lf 14630469672) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 131955086458956) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856913489) (lf 882806691430170636) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879456909) (lf 123152416636939) (lf 11879456909) (lf 11879456909)) (node (lf 140750441922744) (lf 8265105209906579554348) (lf 140750441922744) (lf 140750441922744)) (node (lf 123709622493385) (lf 136354072559706) (lf 123709622493385) (lf 123709622493385)) (node (lf 892989) (lf 693636808134836246) (lf 892989) (lf 892989))) (node (node (lf 1286173) (lf 8265006121918684200988) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 1035953265466703926) (lf 127008023109831) (lf 127008023109831)) (node (lf 122610245099727) (lf 7305541231908302716936) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244331) (lf 792724797103849504) (lf 3244331) (lf 3244331))) (node (node (lf 1876101) (lf 954857684640038952) (lf 1876101) (lf 1876101)) (node (lf 130305886871693) (lf 8265096218100487585864) (lf 130305886871693) (lf 130305886871693)) (node (lf 1108012517094375590) (lf 891787498379329544) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 999890383721447462) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3359083) (lf 104465953325118) (lf 155659)) (node (lf 1333122667527872520) (lf 963875879145439272) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 14966972619) (lf 8855464086054305038408) (lf 14966972619) (lf 14966972619)) (node (lf 66528037642281) (lf 7231790286609372577804) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 80999653353768227677749252) (lf 116557292929078) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 132504104607917) (lf 16107044904) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748119) (lf 123159530176596) (lf 119311441748119) (lf 119311441748119)) (node (lf 974931) (lf 7305586274501646270484) (lf 974931) (lf 974931))) (node (node (lf 117108525670547) (lf 16644104312) (lf 117108525670547) (lf 117108525670547)) (node (lf 46734412161093) (lf 126455380754476) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245001371) (lf 131956697071716) (lf 122610245001371) (lf 122610245001371)) (node (lf 3482023) (lf 7305703369191469744150) (lf 3482023) (lf 3482023))) (node (node (lf 120956816408724) (lf 918820093004709916) (lf 120956816408724) (lf 120956816408724)) (node (lf 57730333745221) (lf 8486421113790339317824) (lf 57730333745221) (lf 57730333745221)) (node (lf 123709958095064) (lf 7010438362724686807048) (lf 123709958095064) (lf 123709958095064)) (node (lf 3547567) (lf 122058139484192) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597579) (lf 3539313) (lf 111063023091786) (lf 1597579)) (node (lf 11879686315) (lf 1117002666804314152) (lf 11879686315) (lf 11879686315)) (node (lf 101553901350691461298487312) (lf 954875278302806092) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584194605) (lf 6272586616372495335436) (lf 7584194605) (lf 7584194605))) (node (node (lf 7527046286980775231620) (lf 963880280748900424) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1556634) (lf 8855301941074556616748) (lf 1556634) (lf 1556634)) (node (lf 9076798001593970114710) (lf 8855419057754612645974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 828753600833699860) (lf 8121147447) (lf 8121147447))) (node (node (lf 117658348609670) (lf 1116978477548240924) (lf 117658348609670) (lf 117658348609670)) (node (lf 112713432342661) (lf 1035937872303685686) (lf 112713432342661) (lf 112713432342661)) (node (lf 6241820701) (lf 792710508485935116) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 8191210135125922136086) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 9150548916650155622428) (lf 12819095707) (lf 12819095707)) (node (lf 972888033719779464) (lf 119859653066816) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 59930430971973) (lf 74772159660040) (lf 59930430971973) (lf 59930430971973)) (node (lf 3375437) (lf 130849266335776) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1155205) (lf 3473789) (lf 104460584615998) (lf 1155205)) (node (lf 3154468903) (lf 1080980466318344232) (lf 3154468903) (lf 3154468903)) (node (lf 14698569875) (lf 9150593979034708475980) (lf 14698569875) (lf 14698569875)) (node (lf 61030076833839) (lf 7231889365801174908940) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7600842271574581133446) (lf 981902375571374166) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35738356260913) (lf 918828889097732140) (lf 35738356260913) (lf 35738356260913)) (node (lf 5973385289) (lf 136353804124246) (lf 5973385289) (lf 5973385289)) (node (lf 141303956054201) (lf 855765300040679444) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10404098780955983101962) (lf 900805692213346332) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 98530627489893313900199942) (lf 1026938369496236086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690034719) (lf 972874284790382640) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211553) (lf 101165404782618) (lf 3211553) (lf 3211553))) (node (node (lf 6644097059) (lf 125354795368476) (lf 6644097059) (lf 6644097059)) (node (lf 981896882577490058) (lf 131954281152576) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 108203214782563847118798886) (lf 101164197216264) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359063) (lf 1071957877524906022) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760605864921497911300) (lf 94560953106443) (lf 1071965570347958342) (lf 79791760605864921497911300)) (node (lf 1450033) (lf 1080987063388209192) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 8412679184486756958292) (lf 121510330671253) (lf 121510330671253)) (node (lf 13577312605488510992464) (lf 999900281742016524) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 1080989263955099748) (lf 1543675923) (lf 1543675923)) (node (lf 4765294659) (lf 117659287601196) (lf 4765294659) (lf 4765294659)) (node (lf 9150593986187843240136) (lf 125359358771296) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2105565) (lf 882787994900365334) (lf 2105565) (lf 2105565))) (node (node (lf 15944730714125) (lf 8855301932278463594524) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486466157489772093574) (lf 15301640246) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1008928926708973726) (lf 5534689829625983565832) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3457325) (lf 91266444738592) (lf 3457325) (lf 3457325))) (node (node (lf 88858040197222780681601030) (lf 1080958476085461032) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062962225558880396) (lf 116561655005256) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66527500755045) (lf 972852292208951304) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440993) (lf 855785096081817648) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548899) (lf 3506539) (lf 1071961177267748926) (lf 548899)) (node (lf 11745468587) (lf 1035933474257109032) (lf 11745468587) (lf 11745468587)) (node (lf 16040845519) (lf 9150620998433449492552) (lf 16040845519) (lf 16040845519)) (node (lf 108807751488355205487591464) (lf 7969660049559096819724) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 86321394720901) (lf 1105974) (lf 86321394720901) (lf 86321394720901)) (node (lf 1080969475564880044) (lf 1008900880973873196) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 135804250415303) (lf 125358553464916) (lf 135804250415303) (lf 135804250415303)) (node (lf 811059) (lf 675621314945531924) (lf 811059) (lf 811059))) (node (node (lf 14295474325) (lf 85765531172892) (lf 14295474325) (lf 14295474325)) (node (lf 55531042086981) (lf 9150666019036560490540) (lf 55531042086981) (lf 55531042086981)) (node (lf 999920078253801626) (lf 9150666050922397696102) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293449) (lf 8191147084731138834454) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 7896161312436369653788) (lf 1302559) (lf 1302559)) (node (lf 48933703852041) (lf 8412670166292385923136) (lf 48933703852041) (lf 48933703852041)) (node (lf 140752589652184) (lf 675614716265152520) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211591) (lf 891820483057057824) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 122058139484240) (lf 7158066364012550996100)) (node (lf 15906218155) (lf 1008918473160097832) (lf 15906218155) (lf 15906218155)) (node (lf 5839167571) (lf 8412679180088710447180) (lf 5839167571) (lf 5839167571)) (node (lf 16175177957) (lf 765688905285763084) (lf 16175177957) (lf 16175177957))) (node (node (lf 1302673) (lf 13422878792) (lf 1302673) (lf 1302673)) (node (lf 4362575901) (lf 7822320301741961707564) (lf 4362575901) (lf 4362575901)) (node (lf 66526426882133) (lf 9150593984532266614870) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 8191102047635353419796) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214780937) (lf 7379472334386467536924) (lf 2214780937) (lf 2214780937)) (node (lf 125908377247941) (lf 1008918473160097846) (lf 125908377247941) (lf 125908377247941)) (node (lf 14832853197) (lf 792714906532446228) (lf 14832853197) (lf 14832853197)) (node (lf 3490073) (lf 7969876227838769135638) (lf 3490073) (lf 3490073))) (node (node (lf 14966841503) (lf 981870487788011548) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 8855446067257749012544) (lf 1663051) (lf 1663051)) (node (lf 13134604257418382426180) (lf 828753600028393480) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490125) (lf 828755801064947750) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1613957) (lf 85770967105564) (lf 891820485338775620) (lf 1613957)) (node (lf 7449468967) (lf 1026938369496236072) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 9150611993433217990732) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058031) (lf 7969759128750899150860) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 14362001419) (lf 3288473613) (lf 3288473613)) (node (lf 1441187619047604256) (lf 7896161321232462676012) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8120967257) (lf 8855464095949909688410) (lf 8120967257) (lf 8120967257)) (node (lf 136905708208312) (lf 891794097059708948) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10671595675) (lf 1026906483658768412) (lf 10671595675) (lf 10671595675)) (node (lf 113812943986883) (lf 119853881704502) (lf 113812943986883) (lf 113812943986883)) (node (lf 12913153249393756454942) (lf 122058139721822) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227943) (lf 765696604417376282) (lf 3227943) (lf 3227943))) (node (node (lf 11476983971) (lf 1080949679992946716) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 8043699260418551283784) (lf 44535388921869) (lf 44535388921869)) (node (lf 127008828350631) (lf 1071957875511640072) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391835) (lf 7453376409769309945894) (lf 3391835) (lf 3391835)))) (node (node (node (lf 109960827576452) (lf 131948911853579) (lf 999910174930747466) (lf 109960827576452)) (node (lf 62126769446957) (lf 125351439925288) (lf 62126769446957) (lf 62126769446957)) (node (lf 990909030104334484) (lf 117661971955796) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132507192107185) (lf 891789699013197836) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161191059) (lf 15301640203) (lf 14161191059) (lf 14161191059)) (node (lf 13356277955) (lf 119858310889516) (lf 13356277955) (lf 13356277955)) (node (lf 1117015867454570696) (lf 15033253984) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17249018081) (lf 999881586956828694) (lf 17249018081) (lf 17249018081))) (node (node (lf 51129505521685) (lf 7822320292945868685340) (lf 51129505521685) (lf 51129505521685)) (node (lf 48933166964805) (lf 868406) (lf 48933166964805) (lf 48933166964805)) (node (lf 1843297) (lf 6493920521460625080328) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 891809487940616224) (lf 3309873) (lf 3309873))) (node (node (lf 95668720124038) (lf 109955995058216) (lf 95668720124038) (lf 95668720124038)) (node (lf 1695823) (lf 9150548940839411433544) (lf 1695823) (lf 1695823)) (node (lf 62129454243913) (lf 972852293282758664) (lf 62129454243913) (lf 62129454243913)) (node (lf 3539297) (lf 8191210149419573297200) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 999906881764573252) (lf 1204357)) (node (lf 33538393350187) (lf 918844280247222312) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843418185) (lf 13422641224) (lf 62127843418185) (lf 62127843418185)) (node (lf 109412288167125515646877738) (lf 675616912067182604) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 95118293049477) (lf 1026926277485690944) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515669) (lf 1116987273641377836) (lf 1515669) (lf 1515669)) (node (lf 135804653068487) (lf 1117009263874359380) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859795) (lf 747678904554356756) (lf 1859795) (lf 1859795))) (node (node (lf 5838659603) (lf 954848888546983964) (lf 5838659603) (lf 5838659603)) (node (lf 112713432342723) (lf 963875879145439286) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510321755) (lf 16107044970) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 891813891356016662) (lf 3260685) (lf 3260685))) (node (node (lf 6375612447) (lf 954848890023739420) (lf 6375612447) (lf 6375612447)) (node (lf 99135754527523827993837576) (lf 8043744292016778559552) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7181492323) (lf 8781325793804024987656) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 107759119400992) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 3506553) (lf 118759604682840) (lf 1409392645)) (node (lf 130304007577741) (lf 1080976068271767592) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150867) (lf 8265123241897275113548) (lf 14430150867) (lf 14430150867)) (node (lf 15906676909) (lf 909804095509102604) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433739) (lf 13690830859) (lf 1433739) (lf 1433739)) (node (lf 35738356211759) (lf 8412616112101741101100) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510288983) (lf 9150611998930776129622) (lf 6510288983) (lf 6510288983)) (node (lf 2039929) (lf 792714905257377812) (lf 2039929) (lf 2039929))) (node (node (lf 5972959253) (lf 8043555121041219354652) (lf 5972959253) (lf 5972959253)) (node (lf 8412670172896167502018) (lf 963886874261880886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101304989) (lf 96765278027808) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 909809593470238742) (lf 3277083) (lf 3277083))) (node (node (lf 53328528777233) (lf 8412724189696705167388) (lf 53328528777233) (lf 53328528777233)) (node (lf 99739700883462732043010058) (lf 8855464081656258527296) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676933) (lf 747672311913824264) (lf 15906676933) (lf 15906676933)) (node (lf 3293521) (lf 855785095410728998) (lf 3293521) (lf 3293521)))) (node (node (node (lf 581639) (lf 981870489734168604) (lf 1071964470836330564) (lf 581639)) (node (lf 12819243183) (lf 14362001448) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726246480931749908) (lf 1080976068272013388) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 131957436039342) (lf 7305703363693911605260) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 3288604689) (lf 14630838362) (lf 3288604689) (lf 3288604689)) (node (lf 141300197744817) (lf 8855392013067104190508) (lf 141300197744817) (lf 141300197744817)) (node (lf 136903762043093) (lf 126458467762266) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007725) (lf 8191327227616722354196) (lf 1007725) (lf 1007725))) (node (node (lf 10671579283) (lf 10469425180) (lf 10671579283) (lf 10671579283)) (node (lf 127007486189767) (lf 1035951066443415606) (lf 127007486189767) (lf 127007486189767)) (node (lf 123710025195727) (lf 6124949611188743929864) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424553) (lf 101165405372442) (lf 3424553) (lf 3424553))) (node (node (lf 15369347235) (lf 136349911810076) (lf 15369347235) (lf 15369347235)) (node (lf 100344827939109294114947084) (lf 9150503904843137646664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 135805189808295) (lf 7453367386077380771848) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539291) (lf 91266445082662) (lf 3539291) (lf 3539291)))) (node (node (node (lf 614411) (lf 1138728) (lf 122052770775120) (lf 614411)) (node (lf 62126769446929) (lf 126450951569448) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232775720983) (lf 981901274113589332) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507124990128) (lf 999876090070286348) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 945840594210685075) (lf 1106026) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 13624729795) (lf 9150593961442522431532) (lf 13624729795) (lf 13624729795)) (node (lf 104576584825608357357961290) (lf 1035953265735155812) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17248821441) (lf 7010510428015306260502) (lf 17248821441) (lf 17248821441))) (node (node (lf 85837127663781805736280084) (lf 8486403079600620503068) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729796874311) (lf 7822320312737077985344) (lf 57729796874311) (lf 57729796874311)) (node (lf 53332287299617) (lf 7969660047360073564168) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244351) (lf 96764002959392) (lf 3244351) (lf 3244351))) (node (node (lf 1035923583015338118) (lf 123151745204264) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449747535) (lf 8855419050058031251528) (lf 7449747535) (lf 7449747535)) (node (lf 57731273269289) (lf 5534689831825006821388) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457381) (lf 972874282441506864) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3457383) (lf 882809992917844030) (lf 286725)) (node (lf 1333122667527872550) (lf 442408) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 7449731143) (lf 123158724870216) (lf 7449731143) (lf 7449731143)) (node (lf 66527500738601) (lf 6493920523659648335884) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1155085) (lf 11543085063) (lf 1155085) (lf 1155085)) (node (lf 132503030849709) (lf 136347495776296) (lf 132503030849709) (lf 132503030849709)) (node (lf 103367511405016791359471638) (lf 1008922871877861460) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958547) (lf 6493929535256949604372) (lf 958547) (lf 958547))) (node (node (lf 46731190509573) (lf 16107044875) (lf 46731190509573) (lf 46731190509573)) (node (lf 8338874188302428700867) (lf 125355869110316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610379350171) (lf 1117018059967381604) (lf 122610379350171) (lf 122610379350171)) (node (lf 3318163) (lf 747680008495218710) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230805) (lf 8043699236229295472668) (lf 121506572230805) (lf 121506572230805)) (node (lf 48933703852101) (lf 7896125303430559924288) (lf 48933703852101) (lf 48933703852101)) (node (lf 12986944727638820388896) (lf 6124994647185017716744) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3473729) (lf 111063023042592) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597575) (lf 3441009) (lf 999907981276201030) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 1026930672914726952) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192721) (lf 8043735291414593568844) (lf 62128917192721) (lf 62128917192721)) (node (lf 7315742765) (lf 7231799293808627335180) (lf 7315742765) (lf 7315742765))) (node (node (lf 7526974222789667537028) (lf 918844280247222283) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16644571321) (lf 8412580083304722071596) (lf 16644571321) (lf 16644571321)) (node (lf 9076798002144061571222) (lf 8265123247394833252438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 999880487445200916) (lf 2023543) (lf 2023543))) (node (node (lf 86871553228934) (lf 1035913683047612444) (lf 86871553228934) (lf 86871553228934)) (node (lf 125908377182403) (lf 954873077803057206) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510321741) (lf 74775045341192) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 1071957876451164182) (lf 3260687) (lf 3260687))) (node (node (lf 6375596055) (lf 8265105201110486532124) (lf 6375596055) (lf 6375596055)) (node (lf 119310502125705) (lf 117660629778496) (lf 119310502125705) (lf 119310502125705)) (node (lf 15504007331) (lf 855758700152094728) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 111057654333472) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1122437) (lf 3391869) (lf 882809987549134910) (lf 1122437)) (node (lf 3288719399) (lf 1026937269984591912) (lf 3288719399) (lf 3288719399)) (node (lf 14430134467) (lf 8412724216084984234060) (lf 14430134467) (lf 14430134467)) (node (lf 62129856929871) (lf 7453232280287582666764) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1433759) (lf 1117009264881107028) (lf 1433759) (lf 1433759)) (node (lf 12953575583) (lf 8043699245025388494892) (lf 12953575583) (lf 12953575583)) (node (lf 66526963769429) (lf 14362165334) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956299993) (lf 855765298430066708) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1261056276323024904) (lf 9150359765465805717532) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 8412670172896167501956) (lf 14227767350) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1826911) (lf 101166881923120) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 8191327228716233981974) (lf 3440925) (lf 3440925))) (node (node (lf 1335331) (lf 123155772080156) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 1116998268758081600) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 57731273252903) (lf 855785093397463048) (lf 57731273252903) (lf 57731273252903)) (node (lf 3473749) (lf 972878685722574886) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122313) (lf 10470088732) (lf 8781560015069509140550) (lf 1122313)) (node (lf 12819226791) (lf 1026943867054456872) (lf 12819226791) (lf 12819226791)) (node (lf 121510599237829) (lf 136353133035596) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856913457) (lf 909828289194442764) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879456905) (lf 15033171975) (lf 11879456905) (lf 11879456905)) (node (lf 140750441922736) (lf 8412679162496524402732) (lf 140750441922736) (lf 140750441922736)) (node (lf 136904298930389) (lf 8486529217773582450784) (lf 136904298930389) (lf 136904298930389)) (node (lf 761917) (lf 747680004065984534) (lf 761917) (lf 761917))) (node (node (lf 18143888236565) (lf 8412580074508629049372) (lf 18143888236565) (lf 18143888236565)) (node (lf 7896134315035445444742) (lf 125351439925302) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 122610245099679) (lf 7453115184498247565320) (lf 122610245099679) (lf 122610245099679)) (node (lf 3375405) (lf 101166210138144) (lf 3375405) (lf 3375405))) (node (node (lf 125355869618308) (lf 963864884028997672) (lf 125355869618308) (lf 125355869618308)) (node (lf 130305886822541) (lf 8486457146985404858440) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108016365720617126) (lf 7969885227341442498568) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342687) (lf 1071947978162110502) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 286731) (lf 3391851) (lf 972881985465417790) (lf 286731)) (node (lf 1400875) (lf 981890277923356712) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 9150611991234194735176) (lf 16040714443) (lf 16040714443)) (node (lf 62129453998121) (lf 7305577262904345001996) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 81000833945388945089052676) (lf 117656804573238) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030833297) (lf 16643981352) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610110881991) (lf 1026937270387376212) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007715) (lf 675621313334919188) (lf 1007715) (lf 1007715))) (node (node (lf 14295408787) (lf 16643981323) (lf 14295408787) (lf 14295408787)) (node (lf 55530505183301) (lf 1080958476085968940) (lf 55530505183301) (lf 55530505183301)) (node (lf 120410684874907) (lf 136354743648356) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 7453277321781414592534) (lf 3514795) (lf 3514795))) (node (node (lf 120956816408716) (lf 8855355975473992138780) (lf 120956816408716) (lf 120956816408716)) (node (lf 48933166948361) (lf 112163071557696) (lf 48933166948361) (lf 48933166948361)) (node (lf 1153045214564942040) (lf 7231799291609604079624) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178821) (lf 12348882976) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3359091) (lf 972888582535184458) (lf 1335443)) (node (lf 97318390292621) (lf 13422362664) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 8855392030659290234956) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315693645) (lf 828747003226963980) (lf 7315693645) (lf 7315693645))) (node (node (lf 81605370723245044590002182) (lf 1008916274136809479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12752076954) (lf 9150449846254446313516) (lf 12752076954) (lf 12752076954)) (node (lf 1777753) (lf 119861129461846) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 7010510426915794632724) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214780949) (lf 10469310492) (lf 2214780949) (lf 2214780949)) (node (lf 125908377215173) (lf 1117002666804314166) (lf 125908377215173) (lf 125908377215173)) (node (lf 6241755165) (lf 76974069186572) (lf 6241755165) (lf 6241755165)) (node (lf 3227927) (lf 855766399552307222) (lf 3227927) (lf 3227927))) (node (node (lf 14966579355) (lf 117658213859356) (lf 14966579355) (lf 14966579355)) (node (lf 110514207752328) (lf 8412724209487914467392) (lf 110514207752328) (lf 110514207752328)) (node (lf 107598678076773038304280644) (lf 972852292208558088) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3391821) (lf 118754235842592) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221601413) (lf 3506557) (lf 972881980096708670) (lf 13221601413)) (node (lf 4228243499) (lf 1117009263874179112) (lf 4228243499) (lf 4228243499)) (node (lf 8043744303020015894674) (lf 123158993305676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503521126143398363182) (lf 7305676342096147333132) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1187857) (lf 1035945571099918422) (lf 1187857) (lf 1187857)) (node (lf 35738356162593) (lf 8855355984270085161004) (lf 35738356162593) (lf 35738356162593)) (node (lf 8120901717) (lf 9150593986731289870426) (lf 8120901717) (lf 8120901717)) (node (lf 140754200477912) (lf 7453367392674450538516) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 85232590831888008332066826) (lf 918820090991263772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217785703672605851654) (lf 1080981565829988406) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 52232909938767) (lf 96765278486576) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244321) (lf 882790193923620890) (lf 3244321) (lf 3244321))) (node (node (lf 1368227) (lf 8855473069064303984668) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 136352327729216) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 108203214755541699262988326) (lf 972878683709308936) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408215) (lf 7231979452087373643814) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79174032212100) (lf 105562444922920) (lf 972886378143219782) (lf 79174032212100)) (node (lf 62125695688745) (lf 1117015860944044072) (lf 62125695688745) (lf 62125695688745)) (node (lf 990910679573217476) (lf 963886875604074580) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13577312605488510992432) (lf 101164465848332) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111379) (lf 1080989264223535204) (lf 1812111379) (lf 1812111379)) (node (lf 5033730115) (lf 8265123224305089069100) (lf 5033730115) (lf 5033730115)) (node (lf 1008925627905638600) (lf 8855473106447699329120) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1941725) (lf 909809593067241494) (lf 1941725) (lf 1941725))) (node (node (lf 33537051025421) (lf 9150449837458353291292) (lf 33537051025421) (lf 33537051025421)) (node (lf 8486466157489704943750) (lf 1080990361923141686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1008928926708908190) (lf 5682263782215928414216) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522861) (lf 101166881308704) (lf 3522861) (lf 3522861))) (node (node (lf 88859811084653856798556166) (lf 1116987273641295912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097464460) (lf 8265105225299742343240) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 57731273498697) (lf 999873890375827464) (lf 57731273498697) (lf 57731273498697)) (node (lf 3473761) (lf 972878686393663536) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162479) (lf 891820490707484740) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 1080969471201902632) (lf 11611234467) (lf 11611234467)) (node (lf 1071978770998051014) (lf 126457259802696) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 61030076604459) (lf 8191020978444014092300) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 95118293082253) (lf 442379) (lf 95118293082253) (lf 95118293082253)) (node (lf 1080961229026328720) (lf 1026915279751790636) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441649815) (lf 8855473099850629562452) (lf 119311441649815) (lf 119311441649815)) (node (lf 111830139851395718072385586) (lf 828747003763834900) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295408773) (lf 864776894657396764) (lf 14295408773) (lf 14295408773)) (node (lf 97926090784102505085681668) (lf 131952938975276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 990912328639266970) (lf 131956831289446) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178765) (lf 792716004769005590) (lf 3178765) (lf 3178765))) (node (node (lf 2214846491) (lf 8043735265026314502172) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874249) (lf 8855392024062220468288) (lf 57729796874249) (lf 57729796874249)) (node (lf 1859683) (lf 7969669054559328321544) (lf 1859683) (lf 1859683)) (node (lf 3227975) (lf 909834881834975264) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 3424633) (lf 12348883024) (lf 872488965)) (node (lf 130303739125901) (lf 1026932871938015272) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107603027) (lf 8855401037858544992332) (lf 6107603027) (lf 6107603027)) (node (lf 16175177933) (lf 792710503452639244) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433745) (lf 112157300195335) (lf 1433745) (lf 1433745)) (node (lf 4094009373) (lf 7896107278036934131756) (lf 4094009373) (lf 4094009373)) (node (lf 5973401685) (lf 123159664394326) (lf 5973401685) (lf 5973401685)) (node (lf 16712130775) (lf 747678908983590932) (lf 16712130775) (lf 16712130775))) (node (node (lf 5972959255) (lf 7527046286976412385308) (lf 5972959255) (lf 5972959255)) (node (lf 117111747289221) (lf 1026932871938015286) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832853149) (lf 747680009770287126) (lf 14832853149) (lf 14832853149)) (node (lf 3522841) (lf 882787997316579350) (lf 3522841) (lf 3522841))) (node (node (lf 53328528793629) (lf 8855419025868775440412) (lf 53328528793629) (lf 53328528793629)) (node (lf 58829979623499) (lf 9150593972437638709312) (lf 58829979623499) (lf 58829979623499)) (node (lf 13134604257418583777348) (lf 747672310303211528) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3178833) (lf 828759099599880230) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 918820095219302428) (lf 8781541999571487998020) (lf 73735)) (node (lf 7449600047) (lf 117654858416168) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726248130400632900) (lf 125358016593996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131957436235982) (lf 8191120057635816423436) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5435957261) (lf 14362435670) (lf 5435957261) (lf 5435957261)) (node (lf 1441187618913386528) (lf 8265096202707324796972) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 8120901705) (lf 125358956118106) (lf 8120901705) (lf 8120901705)) (node (lf 140754200232120) (lf 909808493958610964) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10537361555) (lf 85769020948508) (lf 10537361555) (lf 10537361555)) (node (lf 118210990497987) (lf 1117012562409111606) (lf 118210990497987) (lf 118210990497987)) (node (lf 12913153249393488019486) (lf 5460866824533992112136) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3260711) (lf 792718202181648410) (lf 3260711) (lf 3260711))) (node (node (lf 15235080355) (lf 10469851164) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 8265060189303468556360) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805726941383) (lf 855758701360300040) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440987) (lf 891803991053746214) (lf 3440987) (lf 3440987)))) (node (node (node (lf 106507) (lf 327687) (lf 1071967769371410506) (lf 106507)) (node (lf 35737416572945) (lf 1080989262411497512) (lf 35737416572945) (lf 35737416572945)) (node (lf 990910679573102740) (lf 8265123246295321624660) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 141303419363505) (lf 7969903243938975268876) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403111059) (lf 15301959780) (lf 10403111059) (lf 10403111059)) (node (lf 13624713411) (lf 8412724198492798189612) (lf 13624713411) (lf 13624713411)) (node (lf 1117015867454554312) (lf 9150666047623862812768) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17249018049) (lf 82470351667222) (lf 17249018049) (lf 17249018049))) (node (node (lf 33537319477261) (lf 7896107269240841109532) (lf 33537319477261) (lf 33537319477261)) (node (lf 57729259987013) (lf 1117024657037197366) (lf 57729259987013) (lf 57729259987013)) (node (lf 53332690018385) (lf 828743704423596040) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 96762392346656) (lf 3359031) (lf 3359031))) (node (node (lf 1035923583015338118) (lf 112155286749224) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 117661166649416) (lf 5436465227) (lf 5436465227)) (node (lf 62129454243881) (lf 999873891047030792) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375461) (lf 7969885249331675054128) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1335429) (lf 3309935) (lf 107764488405060) (lf 1335429)) (node (lf 33538124898317) (lf 954873077803057192) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535388905489) (lf 9150666034429723279432) (lf 44535388905489) (lf 44535388905489)) (node (lf 1941613) (lf 6272568601973985820684) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093893) (lf 1035933476740448320) (lf 112710479093893) (lf 112710479093893)) (node (lf 1507476) (lf 11543167020) (lf 1507476) (lf 1507476)) (node (lf 122609976533143) (lf 14227947604) (lf 122609976533143) (lf 122609976533143)) (node (lf 16510632146) (lf 792714901499150356) (lf 16510632146) (lf 16510632146))) (node (node (lf 3691241495) (lf 963856087935942684) (lf 3691241495) (lf 3691241495)) (node (lf 117111478853827) (lf 1008911876090232886) (lf 117111478853827) (lf 117111478853827)) (node (lf 6241869909) (lf 16643981418) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 101165136740374) (lf 3326221) (lf 3326221))) (node (node (lf 2080595991) (lf 8855392004271011168284) (lf 2080595991) (lf 2080595991)) (node (lf 99135754527527676485877768) (lf 8265105220901695832128) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15504023779) (lf 693629111553441800) (lf 15504023779) (lf 15504023779)) (node (lf 3408201) (lf 108857020432416) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 1071975470918910040) (lf 4630618117)) (node (lf 15906218125) (lf 1117004865827602472) (lf 15906218125) (lf 15906218125)) (node (lf 14698586323) (lf 8412697194487219961932) (lf 14698586323) (lf 14698586323)) (node (lf 15906480301) (lf 76972793528332) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695883) (lf 963886877550231636) (lf 1695883) (lf 1695883)) (node (lf 35738356211743) (lf 900814490588217388) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526426882121) (lf 125358687682646) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496543863466164312) (lf 855785094202769428) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972860937) (lf 8264916049926136627228) (lf 5972860937) (lf 5972860937)) (node (lf 7822338331541218279556) (lf 981901273039798326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832804045) (lf 7852392480) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 8191264178321450680342) (lf 3293467) (lf 3293467))) (node (node (lf 53330676293661) (lf 8486511165991677591580) (lf 53330676293661) (lf 53330676293661)) (node (lf 99740291179273090748661770) (lf 9150611986836148224064) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129757741859012) (lf 828759097586614280) (lf 129757741859012) (lf 129757741859012)) (node (lf 3342673) (lf 882806693175001126) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1122439) (lf 1026906486007955484) (lf 8191327254005001420868) (lf 1122439)) (node (lf 16040468655) (lf 119853881704488) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400518164) (lf 1117004865827848268) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1080995317645164718) (lf 7453277316283856453644) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436088337) (lf 14630469643) (lf 5436088337) (lf 5436088337)) (node (lf 141300197695665) (lf 9150539918246993887276) (lf 141300197695665) (lf 141300197695665)) (node (lf 123709622509769) (lf 1117012562409242714) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007709) (lf 972858890352525332) (lf 1007709) (lf 1007709))) (node (node (lf 14698143899) (lf 7379562406379015110684) (lf 14698143899) (lf 14698143899)) (node (lf 127008023060679) (lf 1080987063388209206) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025195679) (lf 6493884492663606050824) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457321) (lf 909811792493494298) (lf 3457321) (lf 3457321))) (node (node (lf 1876131) (lf 94561624227880) (lf 1876131) (lf 1876131)) (node (lf 100344827939107644646129676) (lf 112163608428616) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1108016365720846534) (lf 882780299124572168) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162463) (lf 1071947978161913894) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1155211) (lf 94567328563244) (lf 130849266532432) (lf 1155211)) (node (lf 91882494582086001678942224) (lf 1080990361923141672) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106488855) (lf 9150566961834990714964) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011731837104) (lf 1071933684510949388) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1220629) (lf 868363) (lf 1220629) (lf 1220629)) (node (lf 14161600707) (lf 123156845821996) (lf 14161600707) (lf 14161600707)) (node (lf 104576584825608357357961242) (lf 8855473108646722584676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1157561459784024256) (lf 7305658333195195957270) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 85837127663781805736280076) (lf 8855337961075482624028) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 44535120453641) (lf 7896107289032050409536) (lf 44535120453641) (lf 44535120453641)) (node (lf 12986944728738600517712) (lf 8191020976244990836744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3309887) (lf 1071953475719790624) (lf 3309887) (lf 3309887))) (node (node (lf 26940786663433) (lf 125351036895272) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 9150566955237920948296) (lf 5302214727) (lf 5302214727)) (node (lf 66528037642341) (lf 5682263784414951669772) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506533) (lf 8191327243009885143088) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 548869) (lf 3228009) (lf 891817192172601406) (lf 548869)) (node (lf 1333122667058085896) (lf 900825483422728232) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 7449862223) (lf 8486529204579442917448) (lf 7449862223) (lf 7449862223)) (node (lf 57731139051561) (lf 828743704692031500) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 42333143965709) (lf 11543830572) (lf 42333143965709) (lf 42333143965709)) (node (lf 132504104607919) (lf 868392) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110882003) (lf 8855446078252865290324) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007735) (lf 828744804740546580) (lf 1007735) (lf 1007735))) (node (node (lf 10182981046450943836164) (lf 16107266160) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1613893) (lf 1035922479409578028) (lf 1613893) (lf 1613893)) (node (lf 122610245066955) (lf 15301689444) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 828759098526138390) (lf 3350935) (lf 3350935))) (node (node (lf 121506572230797) (lf 8265060165114212745244) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729796874309) (lf 8265060184905422045248) (lf 57729796874309) (lf 57729796874309)) (node (lf 123710025212121) (lf 6493929528659879837704) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506497) (lf 12348686368) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1204363) (lf 3457393) (lf 108864000032838) (lf 1204363)) (node (lf 11068532865973856059404) (lf 1035937872303685672) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 101553310987325458780586000) (lf 8265096220299510841420) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194661) (lf 7453160222693544607756) (lf 7584194661) (lf 7584194661))) (node (node (lf 7527046280383705464964) (lf 954873077803057163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819194011) (lf 8486367059599694495788) (lf 12819194011) (lf 12819194011)) (node (lf 9076770979996205891734) (lf 8412697199984778100822) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 81370840039444) (lf 8121147495) (lf 8121147495))) (node (node (lf 963857191810515078) (lf 85769020833820) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 117111747322053) (lf 963880277192015926) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510321693) (lf 76973665943564) (lf 6510321693) (lf 6510321693)) (node (lf 3293455) (lf 855766397941694486) (lf 3293455) (lf 3293455))) (node (node (lf 6375858207) (lf 8412679153700431380508) (lf 6375858207) (lf 6375858207)) (node (lf 119310502109321) (lf 8265123235300205346880) (lf 119310502109321) (lf 119310502109321)) (node (lf 1035953273856082082) (lf 882780298318970888) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195211) (lf 118753162035232) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221568645) (lf 3416479) (lf 891817186803892286) (lf 13221568645)) (node (lf 4228259887) (lf 1035944469373550632) (lf 4228259887) (lf 4228259887)) (node (lf 14430134419) (lf 1008918473831350348) (lf 14430134419) (lf 14430134419)) (node (lf 62129856929839) (lf 747674510937079820) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695903) (lf 14228185172) (lf 1695903) (lf 1695903)) (node (lf 105565935485086) (lf 8265060173910305767468) (lf 105565935485086) (lf 105565935485086)) (node (lf 6510288981) (lf 9150666042126304673878) (lf 6510288981) (lf 6510288981)) (node (lf 141303956299961) (lf 7969849205141493235732) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1261056276323008520) (lf 94568469331996) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1630279) (lf 981902372551442486) (lf 1630279) (lf 1630279)) (node (lf 53332690034775) (lf 96764875636784) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490077) (lf 972859989864153110) (lf 3490077) (lf 3490077))) (node (node (lf 2886000675) (lf 1026906484061798428) (lf 2886000675) (lf 2886000675)) (node (lf 927853687049044106) (lf 12885770304) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61029808136231) (lf 882806691161735176) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 999900283486847014) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2751537157) (lf 10469212171) (lf 972886377069412422) (lf 2751537157)) (node (lf 16040452263) (lf 1035951066443415592) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237781) (lf 8043744303011894837332) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856716849) (lf 101164465651724) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 96766755176584) (lf 15033491552) (lf 96766755176584) (lf 96766755176584)) (node (lf 140750441873584) (lf 8855401020266358947884) (lf 140750441873584) (lf 140750441873584)) (node (lf 136903762026697) (lf 1026943867457142880) (lf 136903762026697) (lf 136903762026697)) (node (lf 14020074998952721350716) (lf 792716001010778134) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 18143888236557) (lf 8486367050803601473564) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486430125394151096454) (lf 1080989262411497526) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1008928926708973774) (lf 630578719991365640) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391789) (lf 855775192826560544) (lf 3391789) (lf 3391789))) (node (node (lf 1368103) (lf 1008900880973791272) (lf 1368103) (lf 1368103)) (node (lf 1062970472097464516) (lf 954873079279550536) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9076870067985174806694) (lf 891787499989942280) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375457) (lf 101166478917674) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 548875) (lf 3441003) (lf 999903583229689918) (lf 548875)) (node (lf 10994466657705893576714) (lf 1008911876090232872) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972615) (lf 125357748158536) (lf 14966972615) (lf 14966972615)) (node (lf 66527500509225) (lf 7453151215494289850380) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 81000834017446539126980612) (lf 119855827861558) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132504104607889) (lf 900814488306368556) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804653084887) (lf 8855464092651374805076) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007699) (lf 7969669061156398088212) (lf 1007699) (lf 1007699))) (node (node (lf 10537312389) (lf 16644137080) (lf 10537312389) (lf 10537312389)) (node (lf 42336097181701) (lf 1116987273641803820) (lf 42336097181701) (lf 42336097181701)) (node (lf 999920078253867210) (lf 1080990361923174502) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178761) (lf 792716003158392854) (lf 3178761) (lf 3178761))) (node (node (lf 990878240020267148) (lf 9150503880653881835548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259970569) (lf 7896161332227578953792) (lf 57729259970569) (lf 57729259970569)) (node (lf 140752589668572) (lf 7305586267904576503816) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227973) (lf 130854232637472) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 3252619) (lf 111063023288394) (lf 1597587)) (node (lf 130304007577771) (lf 954875276826345512) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553901350691461164236816) (lf 9150539935839179931724) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7315693613) (lf 7231817308207136849932) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187979) (lf 1026930672914726923) (lf 1187979) (lf 1187979)) (node (lf 1392794) (lf 105564659515436) (lf 1392794) (lf 1392794)) (node (lf 53332287348821) (lf 8412724221582542372950) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 747678907372978196) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675913) (lf 774704901438930972) (lf 1543675913) (lf 1543675913)) (node (lf 117111478853765) (lf 13422362678) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101305051) (lf 675621316220600340) (lf 15101305051) (lf 15101305051)) (node (lf 3277079) (lf 7453367393773962166294) (lf 3277079) (lf 3277079))) (node (node (lf 12819095703) (lf 8265123215508996046876) (lf 12819095703) (lf 12819095703)) (node (lf 118760746303624) (lf 8486511185782886891584) (lf 118760746303624) (lf 118760746303624)) (node (lf 13134604257418583777378) (lf 999873890375434248) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3440973) (lf 122052770775072) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1220741) (lf 3539325) (lf 891820483728162884) (lf 1220741)) (node (lf 7449468971) (lf 14227767336) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 1026932872340865100) (lf 1744981) (lf 1744981)) (node (lf 13503516619794991923246) (lf 7453250294686092181516) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140957193) (lf 1117010364392734806) (lf 1140957193) (lf 1140957193)) (node (lf 1441187619047702576) (lf 9150503889449974857772) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 66526963769417) (lf 123159932829786) (lf 66526963769417) (lf 66526963769417)) (node (lf 140754200477880) (lf 882786896194338836) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10404368998033136959498) (lf 963856087936057372) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 98531217821735768226848774) (lf 1117010363385823286) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 52232909938719) (lf 1071953476190060592) (lf 52232909938719) (lf 52232909938719)) (node (lf 3162407) (lf 828753601236353050) (lf 3162407) (lf 3162407))) (node (node (lf 1400995) (lf 9150620974244193681436) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 7822338331533634011208) (lf 1679437) (lf 1679437)) (node (lf 131407143526599) (lf 999900281473581064) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424599) (lf 855775194034716710) (lf 3424599) (lf 3424599)))) (node (node (node (lf 900799099506311300) (lf 117656804573224) (lf 972888576092667978) (lf 900799099506311300)) (node (lf 35737416605737) (lf 15033172008) (lf 35737416605737) (lf 35737416605737)) (node (lf 990910679573217428) (lf 8855401042256591503444) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13577312605488510795824) (lf 1071957875780075532) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10134659219) (lf 15301640199) (lf 10134659219) (lf 10134659219)) (node (lf 5033746499) (lf 8412697176895033917484) (lf 5033746499) (lf 5033746499)) (node (lf 1117015867454570708) (lf 126458870415456) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17181802716) (lf 82468741054486) (lf 17181802716) (lf 17181802716))) (node (node (lf 18143888187405) (lf 105563585773596) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646665) (lf 15435874358) (lf 1646665) (lf 1646665)) (node (lf 1008928926440472734) (lf 666607513789169672) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3178801) (lf 855780690384781344) (lf 3178801) (lf 3178801))) (node (node (lf 88859811120685952419553286) (lf 11543085096) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8707854107422429315212) (lf 963880278534307912) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 57731273498665) (lf 74773770665992) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490145) (lf 101166881767472) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3211631) (lf 909834889216999492) (lf 1106053)) (node (lf 783720904639398026) (lf 1116998268757737512) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750412361) (lf 1080973869248757832) (lf 53331750412361) (lf 53331750412361)) (node (lf 109412288176133265261609034) (lf 666609717644263436) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 112710479126669) (lf 1138742) (lf 112710479126669) (lf 112710479126669)) (node (lf 1080969475564880016) (lf 94565113970732) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 135804250415255) (lf 126458065109076) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023651) (lf 7305604288900155785236) (lf 2023651) (lf 2023651))) (node (node (lf 954848892909928580) (lf 900805692213231644) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97926681079912863791333380) (lf 136350985551916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 999919527894007962) (lf 136354877866086) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195149) (lf 855785094336987158) (lf 3195149) (lf 3195149))) (node (node (lf 2214846487) (lf 8265096193911231774748) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745161) (lf 9150539929242110165056) (lf 57730333745161) (lf 57730333745161)) (node (lf 6913040483) (lf 8191029983444245594120) (lf 6913040483) (lf 6913040483)) (node (lf 3260743) (lf 107757508788256) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 3449251) (lf 130854232637520) (lf 1409359877)) (node (lf 11879686285) (lf 1035940071326973992) (lf 11879686285) (lf 11879686285)) (node (lf 5704933443) (lf 9150548943038434689100) (lf 5704933443) (lf 5704933443)) (node (lf 16175177901) (lf 101164465258508) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695889) (lf 112157300195339) (lf 1695889) (lf 1695889)) (node (lf 1423172670715166748) (lf 8043681230626878980140) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 53332287348809) (lf 1026938369899003990) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781975) (lf 7010555462912068419604) (lf 16577781975) (lf 16577781975))) (node (node (lf 5972877321) (lf 7822194192156302082076) (lf 5972877321) (lf 5972877321)) (node (lf 125907840311429) (lf 1117004865827602486) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101305045) (lf 792716006044074006) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 891795196571336726) (lf 3162395) (lf 3162395))) (node (node (lf 4362346525) (lf 9150566931048665137180) (lf 4362346525) (lf 4362346525)) (node (lf 58829979639883) (lf 123158187999296) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906676963) (lf 7969741112153366380552) (lf 15906676963) (lf 15906676963)) (node (lf 3211601) (lf 7010555472807673069606) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 963856091224653852) (lf 972885277557784644) (lf 188423)) (node (lf 11879702699) (lf 1080981565829988392) (lf 11879702699) (lf 11879702699)) (node (lf 102762974726248130400632852) (lf 8855473095452583051340) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131957436235950) (lf 765688909446594572) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288473609) (lf 1117012563415990362) (lf 3288473609) (lf 3288473609)) (node (lf 106115691389105) (lf 8412670155297269645356) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709622509781) (lf 8855473103149164445786) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007723) (lf 972858889278717972) (lf 1007723) (lf 1007723))) (node (node (lf 120407060603027) (lf 1080949679992520732) (lf 120407060603027) (lf 120407060603027)) (node (lf 127007083520195) (lf 14630469686) (lf 127007083520195) (lf 127007083520195)) (node (lf 12913148743045081579550) (lf 5682227753418909384712) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3309863) (lf 855785094605422618) (lf 3309863) (lf 3309863))) (node (node (lf 15235113123) (lf 9150666010240467468316) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 8486421118188385828936) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805726941351) (lf 855758702970912776) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473755) (lf 909818391173873702) (lf 3473755) (lf 3473755)))) (node (node (node (lf 221195) (lf 1105960) (lf 118754235842640) (lf 221195)) (node (lf 62126769446953) (lf 1117018059967332392) (lf 62126769446953) (lf 62126769446953)) (node (lf 1761367) (lf 8412697198885266473044) (lf 1761367) (lf 1761367)) (node (lf 140753663541484) (lf 8191327223218675843084) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161207443) (lf 15436144742) (lf 14161207443) (lf 14161207443)) (node (lf 14161584323) (lf 1008900881645305900) (lf 14161584323) (lf 14161584323)) (node (lf 1794139) (lf 131956428636256) (lf 1794139) (lf 1794139)) (node (lf 17248952545) (lf 6494001593950499291158) (lf 17248952545) (lf 17248952545))) (node (node (lf 51129505521677) (lf 8043681221830785957916) (lf 51129505521677) (lf 51129505521677)) (node (lf 40136939708425) (lf 16107044918) (lf 40136939708425) (lf 40136939708425)) (node (lf 53332690018337) (lf 7305577260705321746440) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195197) (lf 972874282441244704) (lf 3195197) (lf 3195197))) (node (node (lf 126455045701766) (lf 116553870131240) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465223) (lf 8265123239698251857992) (lf 5436465223) (lf 5436465223)) (node (lf 66527500755017) (lf 8781650052977196253192) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391845) (lf 8191246178216592326704) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1071964475802632260) (lf 1597573)) (node (lf 33538393350157) (lf 963880277192015912) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192781) (lf 131954818023496) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194667) (lf 6493929530858903093260) (lf 7584194667) (lf 7584194667))) (node (node (lf 112711552835717) (lf 12886007872) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307581975) (lf 7379562415175108132908) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116066455) (lf 9150666041026793046100) (lf 135804116066455) (lf 135804116066455)) (node (lf 991349) (lf 101165002129428) (lf 991349) (lf 991349))) (node (node (lf 5838921751) (lf 981870486713860124) (lf 5838921751) (lf 5838921751)) (node (lf 125907571876035) (lf 1080969471201902646) (lf 125907571876035) (lf 125907571876035)) (node (lf 6241869901) (lf 136355548954736) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 972878684648833046) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 9150539909450900865052) (lf 4228112411) (lf 4228112411)) (node (lf 99135754527527676485861384) (lf 8412679173491640680512) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369789635) (lf 747672307484590088) (lf 15369789635) (lf 15369789635)) (node (lf 3424585) (lf 972886377069330464) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 122058139566174) (lf 4630683653)) (node (lf 1062946280693907596) (lf 13690830888) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14295916739) (lf 981896876067078220) (lf 14295916739) (lf 14295916739)) (node (lf 1080994217999302828) (lf 6494001588452941152268) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1302663) (lf 1026937272333533268) (lf 1302663) (lf 1302663)) (node (lf 11732417495893667069982) (lf 9150485875051465343020) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 5973401673) (lf 8855473100950141190230) (lf 5973401673) (lf 5973401673)) (node (lf 1693419988264583272) (lf 972878684514615316) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5972959241) (lf 8412490002516081475612) (lf 5972959241) (lf 5972959241)) (node (lf 8412634141899923931268) (lf 1026937269984591926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14832803997) (lf 118755510911008) (lf 14832803997) (lf 14832803997)) (node (lf 3326235) (lf 972859988790345750) (lf 3326235) (lf 3326235))) (node (node (lf 4362346513) (lf 1008892085552283676) (lf 4362346513) (lf 4362346513)) (node (lf 113813212455107) (lf 125357211287616) (lf 113813212455107) (lf 113813212455107)) (node (lf 1892455) (lf 792708306576998408) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 891813892429758502) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1237127) (lf 1080949681536499740) (lf 972885278631592004) (lf 1237127)) (node (lf 11745452199) (lf 1080983764853276712) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 13691076684) (lf 119311307530437) (lf 119311307530437)) (node (lf 131407076245678) (lf 792710507210866700) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 5436219409) (lf 14630871130) (lf 5436219409) (lf 5436219409)) (node (lf 106115624272048) (lf 116559775957036) (lf 106115624272048) (lf 106115624272048)) (node (lf 136904298930391) (lf 14630600794) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007677) (lf 8781650059574266019860) (lf 1007677) (lf 1007677))) (node (node (lf 14698111123) (lf 7527136358968959959068) (lf 14698111123) (lf 14698111123)) (node (lf 118211393151171) (lf 1117015860944044086) (lf 118211393151171) (lf 118211393151171)) (node (lf 123710025162959) (lf 828739306377019400) (lf 123710025162959) (lf 123710025162959)) (node (lf 3522857) (lf 84669375315994) (lf 3522857) (lf 3522857))) (node (node (lf 1417349) (lf 864785690750451752) (lf 1417349) (lf 1417349)) (node (lf 100344827939109294114897932) (lf 7896161336625625464904) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1108016365720846502) (lf 7969876220142187741192) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3244383) (lf 8191327237512327004198) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1269899) (lf 864785695783780396) (lf 999917871512141912) (lf 1269899)) (node (lf 91882494649641645491191824) (lf 1117019159478976552) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232641372183) (lf 119860995244116) (lf 52232641372183) (lf 52232641372183)) (node (lf 140753663541424) (lf 5682272796012252938260) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 5704425491) (lf 1138794) (lf 5704425491) (lf 5704425491)) (node (lf 15235342531) (lf 1026915280154820652) (lf 15235342531) (lf 15235342531)) (node (lf 104576584825608357357895706) (lf 9150621013826612281444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3187075) (lf 747680006884605974) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663780156267462668) (lf 9150485866255372320796) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 57730333745223) (lf 8265042170506912530496) (lf 57730333745223) (lf 57730333745223)) (node (lf 12986944728738600517664) (lf 666607518621007880) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3350935) (lf 104465953177632) (lf 3350935) (lf 3350935))) (node (node (lf 57727649128487) (lf 126450682740776) (lf 57727649128487) (lf 57727649128487)) (node (lf 6375989323) (lf 119860189937736) (lf 6375989323) (lf 6375989323)) (node (lf 62129454227529) (lf 666609712812425228) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539301) (lf 972874283515314224) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 286727) (lf 3309929) (lf 909831590682116158) (lf 286727)) (node (lf 10920940892388331929608) (lf 918839882200645672) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13893198023) (lf 1026930673317609544) (lf 13893198023) (lf 13893198023)) (node (lf 66528037642313) (lf 7010429357724455305228) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217805837) (lf 11543085067) (lf 42334217805837) (lf 42334217805837)) (node (lf 106114751766673) (lf 1117024657037197352) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311441748167) (lf 9150593983432754987092) (lf 119311441748167) (lf 119311441748167)) (node (lf 974947) (lf 7010438369321756573716) (lf 974947) (lf 974947))) (node (node (lf 10537312403) (lf 16643981319) (lf 10537312403) (lf 10537312403)) (node (lf 42336097181763) (lf 8855473077860397006892) (lf 42336097181763) (lf 42336097181763)) (node (lf 122610245066907) (lf 9150666049822886068324) (lf 122610245066907) (lf 122610245066907)) (node (lf 3449251) (lf 7010555464011580047382) (lf 3449251) (lf 3449251))) (node (node (lf 86321998758028) (lf 8412634117704157593628) (lf 86321998758028) (lf 86321998758028)) (node (lf 44535120437257) (lf 8412634137495366893632) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153045214564942040) (lf 828744803935240200) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522881) (lf 118759604551712) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335435) (lf 3482023) (lf 1071965575314260038) (lf 1335435)) (node (lf 11068532865974057410572) (lf 1080973869248479272) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 101553901283135817486237712) (lf 8412670172889455689804) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194637) (lf 675616915288408076) (lf 7584194637) (lf 7584194637))) (node (node (lf 7527046286980976582794) (lf 963880277192015879) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1556650) (lf 864785693569187884) (lf 1556650) (lf 1556650)) (node (lf 9076798002144061472918) (lf 981902373625217110) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 6494001592850987663380) (lf 8121147479) (lf 8121147479))) (node (node (lf 117657878806662) (lf 1080949679992406044) (lf 117657878806662) (lf 117657878806662)) (node (lf 125907840344261) (lf 1008916274136809526) (lf 125907840344261) (lf 125907840344261)) (node (lf 6241820749) (lf 76974068596748) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 7969849206241004863510) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 8855401011470265925660) (lf 10671579287) (lf 10671579287)) (node (lf 118760746303684) (lf 8412697187890150195264) (lf 118760746303684) (lf 118760746303684)) (node (lf 1876069) (lf 891787497707929608) (lf 1876069) (lf 1876069)) (node (lf 3342667) (lf 6979977248) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 3441021) (lf 8781541996272953114686) (lf 10000375941)) (node (lf 7449485359) (lf 116555346772008) (lf 7449485359) (lf 7449485359)) (node (lf 14698569923) (lf 8855446073854818779212) (lf 14698569923) (lf 14698569923)) (node (lf 62129856897071) (lf 828755799320117260) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695919) (lf 14227767307) (lf 1695919) (lf 1695919)) (node (lf 1581121) (lf 8412634126500250615852) (lf 1581121) (lf 1581121)) (node (lf 66526426865737) (lf 131955757547606) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775325369) (lf 8191210134026410508308) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1269787) (lf 864776894657511452) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 1008923970718318646) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690034767) (lf 972874284387729456) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522845) (lf 1071939182069088278) (lf 3522845) (lf 3522845))) (node (node (lf 3422871587) (lf 8855464061865049227292) (lf 3422871587) (lf 3422871587)) (node (lf 981897982156300426) (lf 9150666030031676768320) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 108203214782563847118798918) (lf 891813890416492552) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539285) (lf 101166210678822) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4899282953) (lf 94560953106439) (lf 108858631127110) (lf 4899282953)) (node (lf 16040583343) (lf 123152416636968) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 8265105231896812109908) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129454063665) (lf 972878683977744396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 15033171979) (lf 1204243) (lf 1204243)) (node (lf 1597507) (lf 9150548925446248644652) (lf 1597507) (lf 1597507)) (node (lf 136904298930377) (lf 8855464099248444571744) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105581) (lf 101165136347158) (lf 2105581) (lf 2105581))) (node (node (lf 33537319477275) (lf 864776897476165660) (lf 33537319477275) (lf 33537319477275)) (node (lf 8486466154191170060422) (lf 1117018059967332406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8265145767599913156766) (lf 630578721601978376) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3440941) (lf 999890383049900064) (lf 3440941) (lf 3440941))) (node (node (lf 56628540153895) (lf 1035922479140667432) (lf 56628540153895) (lf 56628540153895)) (node (lf 990904631520952460) (lf 9150539933640156676168) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129454243941) (lf 909801896888844296) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408225) (lf 101166479114282) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 286739) (lf 3457387) (lf 104465953521726) (lf 286739)) (node (lf 10994736874783047434250) (lf 1026926274868150312) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16040714439) (lf 8855473093253559795784) (lf 16040714439) (lf 16040714439)) (node (lf 108807456308923179341512744) (lf 666609716033650700) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81000834017453136398098442) (lf 136348502523958) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 864788446912544912) (lf 918828887084285996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610110881943) (lf 9150611997831264501844) (lf 122610110881943) (lf 122610110881943)) (node (lf 811091) (lf 8191029990041315360788) (lf 811091) (lf 811091))) (node (node (lf 117108525670533) (lf 774704900767809564) (lf 117108525670533) (lf 117108525670533)) (node (lf 55531042054213) (lf 11543593004) (lf 55531042054213) (lf 55531042054213)) (node (lf 999920078253867162) (lf 15435907174) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227913) (lf 7969786155846221561878) (lf 3227913) (lf 3227913))) (node (node (lf 120956816359564) (lf 112160655638556) (lf 120956816359564) (lf 120956816359564)) (node (lf 57730333810761) (lf 8265096213702441074752) (lf 57730333810761) (lf 57730333810761)) (node (lf 140752589668568) (lf 7453160220494521352200) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162439) (lf 104460584468512) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3375481) (lf 118759604551760) (lf 1597603)) (node (lf 11611234445) (lf 963882476215304232) (lf 11611234445) (lf 11611234445)) (node (lf 1728595) (lf 116561923440716) (lf 1728595) (lf 1728595)) (node (lf 7315497005) (lf 747674506507845644) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187975) (lf 1080973870792310856) (lf 1187975) (lf 1187975)) (node (lf 4362575917) (lf 7527172396562072010796) (lf 4362575917) (lf 4362575917)) (node (lf 48934106603593) (lf 8855446079352376918102) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 7969741118750436147220) (lf 7986667575) (lf 7986667575))) (node (node (lf 5972877333) (lf 7084324429206577840156) (lf 5972877333) (lf 5972877333)) (node (lf 125907571875973) (lf 963882476215304246) (lf 125907571875973) (lf 125907571875973)) (node (lf 14832853205) (lf 693635714730115092) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 882787995705966614) (lf 3408153) (lf 3408153))) (node (node (lf 14966579351) (lf 8412697168098940895260) (lf 14966579351) (lf 14966579351)) (node (lf 118760746287240) (lf 1008911876761583680) (lf 118760746287240) (lf 118760746287240)) (node (lf 13134604255219359170628) (lf 74773770272776) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3457357) (lf 130849266532384) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 7969885260326791331908) (lf 13221666949)) (node (lf 4228243495) (lf 1008923970718318632) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 8855464088253328293964) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192058063) (lf 765688907835981836) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731789) (lf 14362402902) (lf 2214731789) (lf 2214731789)) (node (lf 1441187619047702560) (lf 112161729380396) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6510288969) (lf 1026940568922259546) (lf 6510288969) (lf 6510288969)) (node (lf 1153058410315055288) (lf 891794095449096212) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 87421711769747) (lf 1008892084880850972) (lf 87421711769747) (lf 87421711769747)) (node (lf 98531217821735768159698950) (lf 14362001462) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 105784551419033653416149022) (lf 122058139672670) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 828755800259641370) (lf 3211559) (lf 3211559))) (node (node (lf 1859747) (lf 126454307012636) (lf 1859747) (lf 1859747)) (node (lf 44535388921925) (lf 7896125307828606435400) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526567) (lf 101164197412872) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359067) (lf 855775195645329446) (lf 3359067) (lf 3359067)))) (node (node (node (lf 109960357789828) (lf 131948911853575) (lf 972888577166475338) (lf 109960357789828)) (node (lf 62125695672361) (lf 1035953265466703912) (lf 62125695672361) (lf 62125695672361)) (node (lf 972894631594852500) (lf 9150548947436481200212) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13577312604388730732592) (lf 855760901994168332) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094675) (lf 15301927012) (lf 10403094675) (lf 10403094675)) (node (lf 5570617411) (lf 981879283881033772) (lf 5570617411) (lf 5570617411)) (node (lf 1117012018962530504) (lf 1080987063388291168) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 17249018097) (lf 972859988789952534) (lf 17249018097) (lf 17249018097))) (node (node (lf 33537319477269) (lf 7527172387765978988572) (lf 33537319477269) (lf 33537319477269)) (node (lf 44535120453701) (lf 131948912394294) (lf 44535120453701) (lf 44535120453701)) (node (lf 1004422578034032798) (lf 6124985639985762959368) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244337) (lf 882802288551657504) (lf 3244337) (lf 3244337))) (node (node (lf 88859811120685952352403462) (lf 105557411676200) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097415308) (lf 8855401035659521736776) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 66528037642343) (lf 8191327221019652587528) (lf 66528037642343) (lf 66528037642343)) (node (lf 3514795) (lf 1071957878195994672) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3244399) (lf 107764488208452) (lf 1138821)) (node (lf 1417261) (lf 12885426216) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1117002666804592712) (lf 53331750395977) (lf 53331750395977)) (node (lf 109412288176133265261609002) (lf 8781316788803793485836) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112711552868493) (lf 900825483422728203) (lf 112711552868493) (lf 112711552868493)) (node (lf 1080969475564863632) (lf 1080958476085542956) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122609976631495) (lf 1080980466318524500) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023635) (lf 693635711844433940) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 918820090991149084) (lf 1237015) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 900825483422728246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1810525) (lf 1117024657037197418) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 882806692101259286) (lf 3244301) (lf 3244301))) (node (node (lf 4228128799) (lf 8412670146501176623132) (lf 4228128799) (lf 4228128799)) (node (lf 99135754527527676485877828) (lf 116561118134336) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7181475939) (lf 675614717875765256) (lf 7181475939) (lf 7181475939)) (node (lf 3293511) (lf 999906875724562464) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 3473785) (lf 999917876880851032) (lf 4630585349)) (node (lf 15906250925) (lf 112157300195368) (lf 15906250925) (lf 15906250925)) (node (lf 6107619411) (lf 117661435084876) (lf 6107619411) (lf 6107619411)) (node (lf 15906676941) (lf 882782497342226444) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302667) (lf 13691314252) (lf 1302667) (lf 1302667)) (node (lf 1564735) (lf 8265042159511796252716) (lf 1564735) (lf 1564735)) (node (lf 66526963769431) (lf 8855464093750886432854) (lf 66526963769431) (lf 66526963769431)) (node (lf 136356019618006) (lf 7969786154746709934100) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 2214764553) (lf 7895981168451274506268) (lf 2214764553) (lf 2214764553)) (node (lf 125908377182341) (lf 13690830902) (lf 125908377182341) (lf 125908377182341)) (node (lf 15101305037) (lf 96764875374624) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 8781541974282720559126) (lf 3195163) (lf 3195163))) (node (node (lf 6509830173) (lf 119857237147676) (lf 6509830173) (lf 6509830173)) (node (lf 58829979607107) (lf 8486529200181396406336) (lf 58829979607107) (lf 58829979607107)) (node (lf 15369789637) (lf 8191102041038283653128) (lf 15369789637) (lf 15369789637)) (node (lf 3244369) (lf 7969786164642314584102) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 963856091493089308) (lf 107759119499332) (lf 319495)) (node (lf 11879702695) (lf 1117010363385823272) (lf 11879702695) (lf 11879702695)) (node (lf 102762974708232082422267924) (lf 126457528238156) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1080995317645164718) (lf 7231916387398939181068) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957257) (lf 14630469639) (lf 5435957257) (lf 5435957257)) (node (lf 141300197744825) (lf 954857686116761644) (lf 141300197744825) (lf 141300197744825)) (node (lf 119311441764553) (lf 9150621008329054142554) (lf 119311441764553) (lf 119311441764553)) (node (lf 1007707) (lf 81370840432660) (lf 1007707) (lf 1007707))) (node (node (lf 14698127515) (lf 1116978477548355612) (lf 14698127515) (lf 14698127515)) (node (lf 118211393167559) (lf 1026943867054456886) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025195735) (lf 630578716770140168) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408169) (lf 909828290133966874) (lf 3408169) (lf 3408169))) (node (node (lf 1417379) (lf 131951865233436) (lf 1417379) (lf 1417379)) (node (lf 100344827939109294114947140) (lf 918844282260521032) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407143297191) (lf 7305793433487435923464) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 8781559997477323096102) (lf 3490139) (lf 3490139)))) (node (node (node (lf 352267) (lf 327691) (lf 1071975465952673872) (lf 352267)) (node (lf 62125695639569) (lf 15301640232) (lf 62125695639569) (lf 62125695639569)) (node (lf 52232775721031) (lf 8486484175180238897236) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153054011731837104) (lf 972854492306014220) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 14161240211) (lf 15435874315) (lf 14161240211) (lf 14161240211)) (node (lf 15235326147) (lf 8855446056262632734764) (lf 15235326147) (lf 15235326147)) (node (lf 52232909840411) (lf 136354475212896) (lf 52232909840411) (lf 52232909840411)) (node (lf 17248952513) (lf 828753600967917590) (lf 17248952513) (lf 17248952513))) (node (node (lf 33537050976269) (lf 8265042150715703230492) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933703852103) (lf 16643981366) (lf 48933703852103) (lf 48933703852103)) (node (lf 53332689952801) (lf 666607517010395144) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309885) (lf 999895880608120864) (lf 3309885) (lf 3309885))) (node (node (lf 126455515504774) (lf 117653515976744) (lf 126455515504774) (lf 126455515504774)) (node (lf 6376005711) (lf 981894677043822664) (lf 6376005711) (lf 6376005711)) (node (lf 66527500754985) (lf 1071931485487693832) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424613) (lf 7969903263730184568880) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 108863999836230) (lf 1204359)) (node (lf 11068532865974057410602) (lf 981894675969933352) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 62128917192777) (lf 136352864600136) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315742821) (lf 828744804203675660) (lf 7315742821) (lf 7315742821))) (node (node (lf 112711552966797) (lf 12885426187) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512780695877238806) (lf 7896071249239915102252) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061571270) (lf 131955623329876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958565) (lf 81369229426708) (lf 958565) (lf 958565))) (node (node (lf 84023517546408279781031942) (lf 1008892084880736284) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 117111747289283) (lf 12885426230) (lf 117111747289283) (lf 117111747289283)) (node (lf 6241869853) (lf 666607519896076296) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 999900282413105174) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 116558702215196) (lf 6375596059) (lf 6375596059)) (node (lf 119310502125765) (lf 8486466149786613104704) (lf 119310502125765) (lf 119310502125765)) (node (lf 15369789603) (lf 792708304429383688) (lf 15369789603) (lf 15369789603)) (node (lf 3457353) (lf 108858631045152) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 1071978769453793374) (lf 9463472261)) (node (lf 1433647) (lf 963886874261880872) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 9150566957436944203852) (lf 14295916691) (lf 14295916691)) (node (lf 1957999) (lf 828753600296828940) (lf 1957999) (lf 1957999))) (node (node (lf 1433735) (lf 1035944471588290644) (lf 1433735) (lf 1433735)) (node (lf 1432179319744348190) (lf 109962706092076) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 8120901719) (lf 126458199326806) (lf 8120901719) (lf 8120901719)) (node (lf 1693419988264583256) (lf 101165002719252) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1261056276323024916) (lf 774704904928591900) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 8412670170696942895236) (lf 116555346772022) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14832738461) (lf 91267720347686) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 82470352060438) (lf 3375389) (lf 3375389))) (node (node (lf 6510092321) (lf 8855446047466539712540) (lf 6510092321) (lf 6510092321)) (node (lf 120410416455883) (lf 8855473088855513284672) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029942616135) (lf 7969786148149640167432) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391829) (lf 909828290939273254) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1368199) (lf 1116978478555529244) (lf 999906876395864132) (lf 1368199)) (node (lf 12819226795) (lf 1117012562409111592) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 9150666036628746534988) (lf 119311307530389) (lf 119311307530389)) (node (lf 1974385) (lf 855785093665898508) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 123152416636935) (lf 9731940489) (lf 9731940489)) (node (lf 1153027620231119024) (lf 8043744281021662281772) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136903762043081) (lf 131956025983066) (lf 136903762043081) (lf 136903762043081)) (node (lf 893021) (lf 1071938082557460500) (lf 893021) (lf 893021))) (node (node (lf 8043492070650799079562) (lf 7896071240443822080028) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 127008023044291) (lf 15033172022) (lf 127008023044291) (lf 127008023044291)) (node (lf 123710025162911) (lf 7231754255613330292744) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195179) (lf 1071941381092147226) (lf 3195179) (lf 3195179))) (node (node (lf 1876141) (lf 900814488306286632) (lf 1876141) (lf 1876141)) (node (lf 130305886871749) (lf 8043735289215570313288) (lf 130305886871749) (lf 130305886871749)) (node (lf 1071983720075411622) (lf 882780300735184904) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277151) (lf 972868785957175334) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1400971) (lf 900814488306286603) (lf 8781650096957661364312) (lf 1400971)) (node (lf 91882494649641645491159056) (lf 15435874344) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038939215151174) (lf 8412724220483030745172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753663525040) (lf 675621310113693716) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 5704491029) (lf 1117024658043895920) (lf 5704491029) (lf 5704491029)) (node (lf 14161633475) (lf 8855464070661142249516) (lf 14161633475) (lf 14161633475)) (node (lf 104576584816600607743361050) (lf 126459138850916) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3195139) (lf 7969741119849947774998) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 109961632350236) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 48933166964745) (lf 8855337980866691924032) (lf 48933166964745) (lf 48933166964745)) (node (lf 12986944728738600452128) (lf 5682272789415183171592) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3408193) (lf 107764488110112) (lf 3408193) (lf 3408193))) (node (node (lf 57727112241161) (lf 131948911968296) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731147) (lf 8855446071655795523656) (lf 7449731147) (lf 7449731147)) (node (lf 62129454227497) (lf 6124985642184786214924) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359079) (lf 8781623053369664536624) (lf 3359079) (lf 3359079)))))))
set_option maxRecDepth 524288 in
private def p38263 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174092406d80b601b284dc07d2135057e03e815e86cf01841b3436980c20da21b1c06106c5478e358913aa1bf0be486f50c1808643020fcc05f03f11d4e02e8752a3c301d4075816302911da64138768a3bf1bd433f51dd8df2428a8edc4df23b31acc365519d8df242923bdc01f005a0d921b5c06106d51de622085128eab1f843bd4751a33a1d5215fc2bf0ea220b43bc47a78efa1e9a39ac713107a1cd28ebc1cb03c5475633185c11a25474e130865ca3a3016c021806ca39f0a745ba472399ba190466c40ab8e4602aa035c03f00b601aa8a7c0b1017a453a8e6c04321ed1e4e3c9808c80e3011403851cb8c822a228e4c78f0e191c1602980790e0a46da414c8290f121e1c16941ed83da02aa0f4c24903d11e9641f87a4a38f01fc12a80c8878f02041e3471d80a602ac38e883d0e1a01a40019156a38b0a2c06451c389b616421e5c0810795470602f8257019146fe1c38424a37b02d414a51b3a3660f2a0fbc05f03ed46ee019808ca36f0fcc02982ed236d46e602991b786f60d2a8dac7b3084d46ce01180c88e4f1c9c05551b188ce13ca8d7c57721751c060298700a35b09bc1388a16a3571c740555157a2ae07aa8d4c11108e1469e387876ea34b0b2c13f514b818602f48a551658aee10aa0f6d16503d9457600980ab22ba1bfa8d1c25b0cb9468602e81af091e04923c6c82d0f19467e07691768f331df43cc519d8fc21cea3c9c79301551c7e38f80aaa17702ac21590bb0e39466e12d8674a333462c1695197863a42d28cac519086e151427d51938a8a33a28bfc05f22fd083603b820ca323080c3ad8836a31f0abc13682d2a31b1eec3be871aa2db01ec070823522d9462e41987808e071c0c3dd518984ae07c28c3c6bd230b1b94418884510851d6e413875aa30702c405e916aa3030d6c25446bf8d3a10cc265851b0d7d1c2e38587c4a2ff095c8a5517da20e15f23e8c8450fa145ee13a82cc906720d441947258e4a02aa3dfc8450f7d45e6208856a8e9b037c3a6517780ba06b40915175905a1d42387c82d0e1d01ae06f806aa2cf01540559167023d1c5641f8714a2e7454413d516d809202823afc83f0ebd45968b28750a2c3015c8b647938e3a20f4389474d80f600fc05047058f321c0e05587050e4d1bf63a687550dfa1c0c386879722c11c8639080aa8e0302ac38e87210dfa1c04386879322c345840345171905a1e4a8b7c4090add45b60e281eaa2c7458c055516b808201aa8b4c05f22951cae416872aa2cf1cac8b2c82d0e41458e392827d0ee31c0c3b85161800a0d2a39cc8190e711cde41f87368f1f20f43c7515f81561cdc8aec83f0e3d456e058828e8ea703b4091472d8e5a20643a950dd810243728acc7030ea9202e422880aa2af1d5405587030e49455600c802b03c5454e1d2806e83d307140f4515181561db441e871ca29f010c035514d80be098c8a5c1cb03e101be02d806ea293017c13181cb03e5209633587098e1220928a3c325228b14ec235514389b21b3a0e9c1d30d35450627286ca8d7f11543e286bf0e171c2c41c513f8a4a06dc2be513d812a0fba895c6ab068e11fa2bfc6e50afe44ac421513b8dde1b2a89cd0e1006144de0e6804903c544d621c84d9226144ce21c853d226304442364773909e1dca897c0c70ad944b60d882c4a25721143f351298d3a1afa893c5310dd91d0e3a187c1906a1f023e7c7cf109e1cfa398c70b0e61449603384bd1b25448e02681e2a2431ac436682d50cf9447e3de911d909e1f3a88dc539031544663de87c9909e1f2288bc28d050a032288ac53f012a062a889c1d504c20852888c6af09721c1e08e848084f31b9442387070fee16b20dec279037a0b4a887c25d0429443629d863706620f92885c4e30de21b2a884c57b220f20cc41a87e8a20b16ec375846aa2071a84257843108a5440600c802d067543fe0e682aca1fb0aa415690fb80fe073412f8214a1f3126c24b80f8a1ef016c071806a894f0be425350f58102101c17c83caa1e343c46f483791bc543ce37886d2a1e343ac6f6837d1bc100060018001048607ac13d90ef8e9a20f43b650ed816202d42b550eb871e0ddc6f250e980c20d9435a8362a1cf02ec0608030a1cb1a7c2d990e38dca1fdc41a8846a1c3073c34d50df80c2101c1b150dd88120f2a86dc6b30ac9436603086cb0d621acc1b550d78cea19fc12d90d588220322869c53707d5434634a86990945433e37986d2a19b1ac436850cb80b601aa3edc83d0fb543260768114a18f14dc1f750c589ce1b4a861c63b0dd9430602d80e300d942fe21290bd8f1e42ee41e87b28ad3096c32d44a78102101c1e144a1894e1a5c25045658ad203142b250b98886111485a50b78dca0b3442188450efd42d60f081db006142ce35484d10d7d42c629f86eca15f1b943e7884f108142b634e86bd0b5a42ae41887f5908a1fd2854c21f214f1b943b488271091429631d90a38a6e1bb2850c6d70a3a0ecc27f509f8a3213ea84ec69d0d4e12fc35f509b81ee057a84cc6990d2e17842ed826503e1425e34e860d099a1b0284ac69d0d521afa849c2b105662aa2848c969055e2502847c43d087e00c2846c6231501422e31482710cdd07e60e8825d03f1422628c86d70a8a10dc27c508784e218a410f508583ce080a35dc69d0d75420e20c841f1891) (ReplayFast.packedGroup 6 0x17bc2fa85e918114bc635a85a10bb94bbe2fd85b325db42ac35e52eb8886126417e869a9e6b017479a527b888249ea898c53909aa10e489852e98b2e16c2973c05123ed4b9696b80c900fa0ab2971c3d1079e38228c2c69d212a0abc8c252e1855e09c485b52df8cd63cde38488369e6b01842504efb9e6a3cdc2e08efaa5bb13dc1dc52db84b20b1296cc7ed10854b5e03f825f01914b560288030a5a7100c2df834aa5a3031c05a81f3003601b213fc66504fd4b3e0d380f302494b3624592cb881a0da2954c40725514b2615b92c784160a9a11cc239052f03840524291852e02cc14852c58a7e027c0c752c38b2a16b2960c431095a115295fc6f30dd94af629a86eca57714d492352b98a6a11aa95bc4410a1d4ad61928472a56711ac958c6990b754abe21d9146a55b097c16252ab887611aa954c2f906c94a9e3fb880ca54b1bbc37643438c6219fa19cc339003a0d0a951c7770e1219ba950c7c510854a7e37886eca53b14642be529b8a5e10ec23652598c3e496294cc7bf0fea16ac3478452a52f10ec2385295866211c2949c32b252310e4237528f865611ca946c6f90b0d4a2e37a8590a5131ddc4048618a50f10e423647638ffe1d8a93bd27708a94a1637c82e0a5070adc15452818a6649ea93fc745108549f63f3857aa4f7055c28752798656441293bc7c5107244a293ac7d324e71f0422a52718dee1bb2937c7e70fd21efc41984550d1244a2936c41d0c4e0f62935c10f08e149a62cf859d0061494e2929252a4cf130c229830507dd499621d850ca38b0a0c8e252458a3649128c5d18b059d498e4199094a4c3461435d525f8f5e1f5292ec4e52275496e0e68214a4ab01e40399254a4b301e403b9248a4af20cc4065255883a0f62929c07500e64946158924f837605ea926d1950fa6492e4199128a493165c30c52478df21bb2922c43309fd490e02b879722e24564390800b03d5490603c83ff0fdd48fe2988512a47b0bc41cf8362a4770f1c1e582f3218d48e638a8790a46f06940d18f069fe33fc40d08f10a3930d2c8e480688eab00dc06a8201071a01a215ec24505961c943aa82bca46b03441e9803b0f253e4e29c818e9c7338e41ea8f92a46700fc05152318ac21104286522f8c760fb2283c507213548b602881e3005e04441a0458f816a02cc32c45898b1e1ba42c4522b834e048a914c4410a5a155c286522781a600ec1ea808ca44b06c42b652238b9a174c34d522189ea15ba90fc5a50d35487603d818ca43714f4376521985fa0bec34d52178a6e0f9290ac2f50675484e29e818aa4230b6c376520f87ee1fba906c1af0245482e00c90caa413096c147520789ea0532902c6330dd9480e29d86eca4030b0c06451ff8c6642c286ac1b121a947f626b8439228d47ee2bc8424a3f30ba41a451f785ea0cfa8fac5270dc947ce0f580110695435613390d4a3e30f5404551ef8a7611b28f6c23b0dd947ae178833aa3d300bc19e51e7a1c2078a8dac7ef23694796178836aa37f1c3c03451bb881e46e61788364a357010c86551a58b8645ae174834aa2cb1e1c37251578f661092890d0e30b6143ae31b90b0a13f0bc419e509385e20cfa848c6e50f0e0b3a17ac2f705ea1a6a843c19f0fdd213e13382c4909b1bbc369484b8082432a3c9c0730f25212602b915683db015c0f6470587f61c1237ec0590df9211e06b91be908b0fdc8b24841848a469241fc6f7224120f61fa91b8906b01cc8dd482d872243aa034c05300d1186636a86188c2f1b5430b46158daa185227ec6d709f913e636b84f88b5f1a7c2d745b18d3e16c20a4c07502910236039808c829701d40a5414d80ea05321a5c059069502260398088877701e41dd434980b20d221a7c059069d0d3602c834c83df015c0f741eb80ae07aa08fc055023d0ee603c83b8811701cc045408f80e6023a22bc6a108ad116e350845a88b31a8422c44558d421152107c077041d1af634e86bc89ff1b5c27f44fb8dae13ea413c6d7213d1b0634e86c088a71a84229481da126424240dc2af210d16ce34f85b28b571a7c2d545ad8d3e16b2409c05d22d5200641a88008f9b20d43e6479d906a1e723acc8350eb11fde41a87f6901f211442047ab908a1eaa3b2c8450ec91d064228740900b20b44024729905a1ca23f7c83d23551e8e41e88128f1320f43d147878f121e1a3b5c7890ed51d763c4875c8e8f1e243a347338f121cca3f6c7ef0fd91f5e3f787d68f8b1fbc3e247b18fde1ec23d0c7ef0f411d163f787449013209c4074803904e200a3d7c8270f5d1e7e413879e8ff3209c3fc4693909e1a4a3ffc84f10111f8e42787fe8efb1df440e47e18efa1f8a3ddc77d0f750ad63f082b490331f8440d48078fc2201a3efc8190fbd1bfe41f86fe802720fc00946e5909a1b92421c84b0dc9210642186e490572104372477790921b923bac8470dc91a4e4158692856b1ddc15a46ff8eea0ad2009c6ff002507a602b81e8a3c3064c8f0518980be46228cac6d7232945063589140a26b14f489a51438d66450a889c07f2225443e03f910e878702041e140a980f602a2052c07b014907c602f81f0878b02041e243c981020f220fac05f03e907ce02f81f2842b01fc10a436580c20d92091c05d024504a602e8128814701ec05140a180f60282053c07b014d049e02e8126824b)) (q (ReplayFast.packedGroup 6 0x282a29c4b3097212fc643544f803a0d8aa20c62b0b554e963528595274a1af2a06c62b21594f7e29f818e8bc7017402d85e327be50346c853dfa882178c02e837b27bd502e28d843308a5178ea0585e3289e04b4a28c05b1b51513e09585e2a817178c095944106f6502a96cd2d90b055136284815e8027004c38f544b85aa0b123d1c7a30c95512613882af05a5511ea238387071a419aa23d04d07264142a20d441288e01847cf83931f35511ea2081370bc5511629883eaa88705b4a21401380ee07140095443819e022aa20c05b00c2178c02e8d8d0256369a39ac03d0e694f362e181fd04860364921834f001a00449e6543f89e613c429d843908e150f61c28de0a877018402f94278d6a1782a07c379284d3b3e41b86c08bc7503c14c8ecf2876178c02d8d76a8773b3c02d837b1da30de46be47038e0610a2767c06100b650ec7678d7507263b42a1dc299281d50e638586c0a853018402e86990d2a12a2a07c05b2852503ca1c8dc8a81f50a41bd940ea853018480f805b00c250a46e35439870240caa1bc6a7225150d6a1a904f072a4142a1ac38b071a41aaa19c37507020dfc82e543186fe0dec1c09074a85f0714424516184924582a16c6350dd9379e6f383d31ac950ae28d9330a85301841bd839320491a4e7c2837b1f0107260e48391072641aa0e4d065072a419a0e3c1c9038e1a4aa13c3731bb550962cb861f0b59508e34c8695094950862ca85aa9daf0dd482b45e387023b5a2efc5e30d2a177aa0fc53b250d50760ca8df8a8373c5c0988f7ea83316dc34d5295887214ec94a54178c76027c1f754158a7a46a26cdc2ed0771355e29786ec9aab35546ab81691b3535560b681631aa9504e31983c4a027404c6e3541183ce3bdaa07c06100b6371c1bc8dcea6eb14842be51c98d5e10c49ba84568007004400191c8a81b018402e805b1b2e0de46c6540b80c2016c6d783791b4d502631885baa80f18b42d9540585120b929f6c05d00b64fb2a01c11d1b0d404e1bd838720251c36386878f0691500609b8ef2a7ff18e437653fd8d664fee1509366a7f310c422953f784ea0b4a8d3d1a704f54fd66c2812f1ae1232e32c85e290db232c44581e710d94fce0988f86a7e3372c0998d86a7db3a149f68d7300ba016c9f7c12b1b0d4fb602e8e8500b63682742d3ed026204dc74253ed9d3a04b4773472d83de1cb408f53eb9b2204ac6bb53e982623e229f3c05d00b636b66ca8dad025635ea9f2d0230b8a40fa9f1c53302ae06229f0c29d1f1d3a2e09881371d154f7e1c08f3ea7bb36740fe8d9ea7b707fc1008f60a7b308a414753d780be016c7528e9903fe35b29eaceb91ae207fc75353d380c2017402d8f191b8e04c47c053d18b3617829e7c7c90fc94f3612188488dfb1bf40f553cb834e124c092473581a6067c0b484f723e21cd49dc53c985d20dc41a453c7884a46fe8df87b6a75b00fc9d65153808a454a9e2c01d004600a4017908f08dd4f0e8738364a783103c1b253bf9ef207ec7b453bd816a02cc32e53bb85e60f0a9dcc0eb02d2052a9dbc1d303e14ed605090b101494ece27b814ca763110c9d7c3010d3519f6027833d0682119c1d646798cf21b9c33e52318a620efc91853ad81be01b29d5c1bf2753462c36053a78eee202430a48bd90121f5242dc8bd01fe216a9d2c8310fea16aa3e7c7cf02f54e8e020806ea28f13948a353a1861e4e7e2cb85aaa73b14e42c6539b861e4a62227c68f089e16c29ccc6eb272f062c0c4804701494e562cd85baa7270f5c9c8c7b10ff54e3e32085990c294e3631d809f04794e2e18e832f00614e2631682af270f09b41135385809602a280ed01d1ba20dd481353838d664d9a9c0c7fd0eba080a9bfcfb11f7e184c7e4537d8fee208a9bdc1e71f8d4de63589366a6ef3c147d9829d1fd14dd63de93738f9212029b8c54526d14dbe29480ff265d4c6607d84549e5f137c98c4e27810201f429985109c473cbc71383cf1c453cbe1e883d31e5d4db612487eea6d71ac43665369823a3c7a9b3c6f30d994d9614982e4a6c74b642be5361a5424b029afc4dd26314d7615b82e0a6b71f1422953598c621bb29abc3b321114d5629f83eaa6a70f5422d4e939d3a3a4c0b28e04a6a3180c856534f89c211aa9a6c6a921594d2e03d807d030d4d2603d807d2425446e03d807d22354d1e29a84d5250d4d1632588190e494d0e9258774a68302ec05b808100fa1de42b68510a67f1bb431881e2a67b020403d83eaa677165c2d653398c121af299bc5ff0b594cd61d984f8a6671314998c43308a94cae040807d0a5e4caa73ece7d1bf2059473f532f886212cc22a51198a521abc08e84b301fe120488c8454a65b0ecc30c532b8876144a994c6eb03154c9e2a184faa64b1ddc3848668904b20943bb53238eee1fe42d553219012185a98fc23d017202b414a531d846e0a4a3bcc08100fa1de298dc70b08a94c6635986cea62f02e40568292a62b1c243bb5273a4e61dd2989d2a108a54c4634e86bb10621fd4407868b0b594c3e12b81f6a61b012c052530b948628b41858a1a83ab075434d53098d3607541565307a11212dc2a293058fa21f9c2be53038b8a0d32980c3c5079614c495b52ff80f20ff43f752fd84023f1a97dc53707be1bb297cc25504294bde30085fb181d4bd631292c2a5e7) (q (ReplayFast.packedGroup 6 0x187cabd55b9ab72263429189c0ab7314ac2928c48ab6f102c33c4c439886148c292898692bb25745c2852b12c12576291852512b956d63018a16ab6714ac48f4c43988614ac4dc55b1ab62312c29589c2ab63148c292898eab5f33a42918c52ab5b14bc21d8051009a11c2ad5c147250556a613690b6aaa718c4aa955a798fa147461755a58c42187c61354618c6a5182ad1c2c5054d4bb630f92ed273d5686316880eab2f146cacb559f861e56769ad939eab3710c4187930326b74d6c3fd55998a72057c156513d8a7e44f2acbc31129e1565628d85271875564e188830f17ad56461889312ab1f146c2938c40ab1b1fdc3c0558b80a20cfaac4c20b0559561e2199312ab0b0c4494c55838c062982ac0c2af108555fe28d85270a4230e2abeca9b023a2ba2abdc623154554b68cd952caaf3102c33a55778ed22024113861504d218fc33c557584164922a9dd53b0ff555ce2938776aae31f8c417556f8c0629328cdd19b0cfd468e8d1867eaadb06fc96c556b8f0e463a989c6a1262555a60708678aacf1f1c3998144aacb0adc1535563823a55863e38733027d557e35a835b093d55761ed93910b61556e31f8674aab3012405455578c421a84aa6d54d0ee955561e293af85fe4ebaaa9c6ef0ce955462ef917f0cf1553e25884c319592b1e30f8ac6aa9b1fdca1a554b84d219faaa4d5490c5a18ac564554995fa18bc6264ac78c4618845635547810e210c3d883da9303551caa489810a462652aa4c5250a563092aa3c5270a4214a44c255458092028aaa1c1bb21215506310861f188554fe310861f18a154f6310861f130d54ee3e2845aaa731a9c5d155378892057428755358c564e92950d2a108b554ce35a85daaa630be420383c4aa5f0e9c02283acaa5b102c32e552b975242245d155298daa165c30f8278a74f1b542cb861f274d549e05a83caaa4b18342fa8a6eaa471ad42f25521836e258aa8fc0c50589441e88386baa4d714ec199926aaa3b178c45853db8d4e4f6a93ec7d124f954063129500aa37130c93386c0aa33107c3058668aa23008ca885517888600c28ccd1992251492630f9248aa2b051c92255138c062a12a88c0c10795499e29f88310f7e499aa87c4dd0d66127aa5bc4590d071f143fd4681a96e1a043418619117a13faa5bc82b25124474a5b550d86020bcc2dd52578d4a495c9c7550b864e4e52a84c3050b75541e3f68582aa0b17ec335550388161962a80c5fb29ff203c41886c0a9ef166ca7b54fda4fe05faa7dc41f25b153e640588210cd153de35885daa9eb12dc2668bdca9e700c4416c4450d3507260e4882ca9e310cc922911fa23e114aa77d299106153b686583aaa9d716043f2d11d0fc953a607f86bea9cf1bd42c654e5a23a4912a71d1070d81538605f8030a9bf139c2c354dd9072425aa6dc05107dd536619483eea317462c84a54618512518219ac33507dd4a2636a9288a9af06ec96c54d58c4a1b92a69d2a70b59534630e8d06a99f13042618c16a99b0c3c97454cb90621aea3a1c2610cf105e63a18178a9871a7ca6154c98bfa4c0aa63c1bb02f1531626084c3095a2fc2a61c6d50c3e165c94454c19a2e1894681548b84c219629edc4b726854f1e06b93c6a75713449d5530188164c029d2c5e927494efe9ed93bea90b17dc9bd427f81ba09fa382c0d70e0950d630f948aa8671a9ca42540f8702503a9d9d43328694cce28d9332a743067c9d953038c3e4e8297bc403260548de2f492f6a3e3034c8f85119886244627f8d2371fe149563139254a97f18cc33f484581b62112420c0d910814d3e29a934ea96b14cca5a54a58a5e5292a2fc3f328bd52f60d5944ca88700e4a2154178a7e505aa02c6f728094ba630f92e8a79703cc9e5538f8c3a4e3a97ac5e725e9213e0d8884ea5831484960527b8a6649ea915c0f3245520d60668834a18b1bc486250b38d3a42ca9afc6f126bd141e0d58506a9730f8411994b1a96252e405254bb867a11aaa5cc01b003a085406383c4a96f1a3c27f54b582ae1442a59c157055952c605980b5042a00bc1e254af881a122c91e54ad883a15eaa55c70b213952a62708586a94f20cc35e54a582ae519a456c4e709c622b418888a4a9471fdc2d654a189ae11aaa4ec4e12939527e03183050755527621d92b8a93717b431692c2a93317b43169497840a4b0c3fa8756a92b072c0fa54938c4a16aa92bd25722511bf63378f370d81000e00186fca92310440d8856aa91f1efc22a548da05a41043098fe6a9170c449745489a90e5224313862518995226a438d010c563162a43c61d0c42187c6275485896210c424154838a6a11b2a3ac5fd28e952062fe85f10c0e33f2a3fc37b288d51f66098641183143c687885ef0c122892878ca290be630420e4c1c921e151ee0718294a8630ab411490fc905b07246f6882d1be10726a1881c8a8f336bc6cb812b1af951dea3a8c0b0c12288aa3ac60b0c0e29d2a39c311061e2862a38c5e70bfa17ec60852f398164bcc602546f8c4a16cc9be866aa467037c919546d80824322a35c1cd03c551a60338a8aa8cf10ec28754658d360bd4a31c5a30061518637b867aa8bf0bac1e783b8a21f0744887545d81e645daa2dc28f0c6a0a52a2cc53928af1bd4a164655835a0b12329c653018e195285dc24501ba199c85d54558096) (ReplayFast.packedGroup 6 0x2ed41579662a547051c87e4ac18602308c57a960b25462b046178ca115ba2fa45cb84170d3a5422951c6a10602308cb0592a32c4231045d48bfd15e2105ca84c2af2ad94a8e1808af503c243f49518631028e308cb29960b2c4e58cc26096a917162b3c45b82af2cc25424b0252a395921a8487e81471846582cb2b8c4119c22ea45fe8af119be105c30392a2acaf2b2435096332d522e2c6318c61159e181c20f92a384e20abc95156338d425aacb368bda904b09c44124af5ad3e2bd429f83350c6e4cf4b1983212cae0a9c15681a902a65ac257acaf52d42312ab51d11d09f55a861808af5185e2bd4620960b2d3e2bd41808c2317b6130435096a52c4e2b3c5c58c37055e15145fac1bf26c52bd6b4f830121fa051cb518c89079a59941808c232c162bd45fa8aeb174a0c2426482af2d412bd61e696650866300c18484c929e24c4c1d98baf055e2bd2b51d69f079a0c04b5290fd028e308cb5196ad17d2105cb5756a583c243f40a881532ca65a94b58d0b50042590ab57c4cf2c9631c2b56d6a306020f34b4f90fd028e308cb0596a92d5a18843178abaad5b582cb4f8301079a308c87e81472d465aa4350966d2d572e041578abead4b110cb525643aca600c4b2180bf2b4559b6b36882b223a31cab54c4330d420f3418484c108a653c43e296270766210cb53cbc5055e2c3ab51c30118fa5a8c5fe56a58d66591434d56a3879a5884180969f18460c2426096a117520abc57856a1aca6582c989842f086207842f196610d361acc655569f86025a7637982a12d371b3436986b309d559b6b368c18ad3310dc2a29110ad2f105cab65633866a14fc31b96332cc216eab4ad195186e31cc63855878612561ab49cc2f18fa325464f83b3271d5a4695680b127314ab615692ad0551207e3f1881ead1f149c623568984e25a22b46c1cb0bc15a2e6258c7319995a261378a0cad0f1b9c17256858daa346ab41c40907895a0636a880eacff0d6c31f9532acfb166cb39567b84ca07c2b3cc35b075959de3449342aceb073497c567386b654caabfc1bf05a5308eabf8c22ace310cc1d984c10612105c22983d70f5e1f0ab37c27105a559b626083092c094426884912895832b04317862115ad2b066148623158159ae2198826acd3491463183b31a3531ce21990a0984b006c017833a98473094291851918453096612851d18e5582e36a960aacc755fc6018ccd2cc6131cb02566794da18346015621ac4218843118ac2accb5994310862315895996622862f15e9598e6258309180559862cf859d2c750cd629f863701360cd2b2fcc89099a2fa2b2ec4d1191150e6a1c8456ac8b054c0a8815700fa167c2ce90e72c8a58eab2dc59f2bb5332e290851b199553d613682cca98b346c3118b14897710242b644b589765314a7a84b4a9e3146ca785657839a590ab28d0751f5615dc83e44bb8976595cb2856598a3231eab21d6432c7512ee6338c8709762f82b2bc4b1098e2faab2ac3630bbd594e03e80272bb5594660084af19614fce78e93f31b9512d663784b517cd593e35486a516d958cea8883e486030c0419b8323066214f408881db2c65593620b9624ac9746542a2927cac931a749a1563f8a3215ec3f284fca35313c423543018a7a0c0421d91a8860314f4180811108e2487421e843f03c242d4057963eac8f1b9c2dd430186024432b22c56b2851590e05f8214ac830384149563f814a063ab1ec07d00fe0aaab1dc0312c73054caed5637897e134c5f55635816a159ab19d21d031e06249868153015e00c290ec07d243958c606380b5052558be36b86d519b5444e15391130d3558b6415911d214158ae2cf869aac4f589c31096298c462b3ab13cb0f0c5e3172afdd5fb0c46187458956258a8a49f48444ac995921884311861d159555b6267956cabfb57f4311861d1621588eb1186210c462b32b11cb0d0c5e316ab10caef0c5e30f2b0fc631254958762cf859b2785586e21c84d908d558662f085dd2c2f103c1b1561583620aa2b09c6372a150c0631b83310b761a641805611828e13fab07c6870c291d9e3b38781059a0adc153818f0416020c111560d84e21d9c1138083031d582e36b8cdcac13206c3b487830599581e682831118b9581636b9586ac07203c3bf82d2ac031d341d555ff856e42daafecd170c522c32afdcd190c522c3a62cc5210a3231e2564cac918b218bc58555f98a4a148c4c455f78fa61f3488855f585e60f22564c6270c522b22aeec7cd0fa52bf6aee86290c4a2bf2af9c6a916e15776680862d16150c0629d833108e218dca88859f0602576c1e580ef018a57740af55f1808e0282af7cb0f0c5a3412a63c525298d57b64e2862d127d57ae2a28b4eabd357a428e8519189157a66658523187d579e02395e581c20282af1d5e31996147c4e055e38a3214944da55e180ce0512aefc2af2ad9577629d808124d600c417983ef030211c2aedc2ad0552576612f8214abab575428c85231881575e319853b24e15756625851d1999574e30084cd215616b2930c69d24c157461c7838906fa41328bed17d2251573e1828470ab9b0c1497655cb8c0624aa855d0ab0d7557263018a3cab8f0bccae2c04f0679570e354940ca49f021c9274bb3976614944b555c18c624e52adfc6a518ad56f635a869aab77187c311893caaf7)))) (q (q (ReplayFast.packedGroup 6 0x33c4afd8afb191233d46768a6d0bde1a94320826f099623e2560c26b098e2fd44728ac097eb0c04135866d19e2322467a8a6d0c12132c36088310fa24a8cb45488395f633c4b32960b04e20abc415911d2d16051caff82a884d709ac2638327110523e692588230cd5220e31b853f07ca5444ab646ff88860d4c181426b8cda131c13588f915922c3c62e8d1904ee2a12135c3010cda131c1358ac121fa051c46c88b7118a0ecc2618c7329e21f4c182924b2b821a9447a426b8cda2b241358cdf15e2310413b8a6084d72b241808c230cda131cb05826b185e2b7464f8a4d04ef1344b50426b95920784b298301098631641638bf504d622dc5678a3d04de18243608831106e1f443ad87090cd618fc32090fd18ae076c0a382032c765a540f292f084d7130c21983b3083a495c93e96250a8e1524a67841d09861a740b08ff70c125a8437e86c1110e220c135827710621c7c37f880e9fef594c43a8a591fee29fa5facc6126621f4c5fa5331906642cc5ba4c5995921a7462c94dd09860ecc20e9625299e130c92b869d2662577c5748b09037e0d6c2c195330fce1fa431f880b2c1e492a998d653113a2f045d18ff78d6a42e434d4c59959231845898bc9055e20ac88e8bf5a54631ca336c66d19e219b42638bf5064e43ac19a86371fee346a5fac66d1a3633742638bf511f323e45604bf59592131c1808c592c16326c5878c5d1a321a8420e84c52bbe2f1437991db198643f40a3964a8cdb19b4666866d098e2fd419390eb066a18dc7fb8ce097eb19b467084c70602308c5fa88d915812fd6b10960b18fa2bc45308c4119be1a8420e84c52bbe2ea437982a123b62d543668cab0d6243f408e933119b119b6263866d17ea0cd467b863721d60c9c7fbc6f31fed2fd63368cf70602322426396650602308cb058a6d11ca2bec6258ac119ea09bc5fa8bb50de60a848ed8b5f0d9a32cc35890fd023a33b4998d2cf0be63c825fac6a1055e2fd26a2c6a1188e2ec45348af7055e09b45fac82b216e447415b950918e519b6263830117ea19b487586f3194243ac37986f72bfa18dca858b151516345468e826f0b3217cc320866b10421efc40593330c2e03ec105829b05ae0a9a336c3012662328499881e12ca6588c2638c6312122c545459661098a35143368ac11a3919b61d98519083a09bcb12866d199135163ea8d448cdb2024384938f0cda59fc68a527d8a3249f427c533197ea131c18086f323b61bcc28c82a10d9a0a6c86786b121fa03ec25581470306587cb4a87d30faa1f0440493312d252fd62638bf5064e0cd431b8ff6aa330f94a888ac09fef43f42dd807d02a605442ce96b097eb1464b0583012c4e2fd45e58b1519420abc350882b223a3516951966897eb589c28c84c72c160c045fa8c2f172e2b7446282af1582327c1488a4d037e1074138918f0efe35144074bf5898e07845fa8ac10042007c01180bd2c852fd6b0585192c4e1a84a6e84c70522498c5fa8ff70a8a533aa6ecb8b147a465c5674ff7ac16589c5fa85450d4214641d9841d098a3fdaa67c1e12ca6596cb2288cf2cc13fdea6789ed142e29641388ff6a99f589ca678aad15d209d47fb54cfac1609bc7fb95df17453fde35984df0d363fdc22183c897eb1a8428c94cf17162b3c15784c517e9533e21985190766107427c87d10fce13142bd526397922a245899197855e06fcab586e49583594c0f0966121fa2b04a044af588120f1a560c153232d131e2638cdd24c6131c57a8ac12c160c046788c9b18322a14a8c94cf18ba0c24a0587c529b9498e2638af51a35131e5608301098e498c5fe8af1199a298426686230c1a58cc87586f72cda337ab19ca6117fa425c41c87ed106e1e7c41887bf0c1a31f429084cd18820c2420b845b073a04dc2c154c584de19aa931c4c715ea3382263caf51582582c18094c524c643ac37b95fb2a32599c5368afb1806322467a826f098e1b0437e8831106e1efc3ad940b070e0822a8cd0eb0dee57ec31b82c706020584b2b9633149a546464f5633ac6621d4ab6563388660c0431b90eb0dee595c28c9632aa33107c30684cd0a321a7436086fd106220dc41c826b04de09dc40787090fda221c44182b52a3215ec20285490e4958ce30684cd0d82546c41893ad0f7e115487e84f32c65595e29f8be91456307426186090d8220c43df87d12cad498e57a94c50602498c6258c0319120c24263940b0f8a20e49c3d09516bd498eb13830118462bd4a6281e124c6133487e815302a213cc0378123270e30bc526841700ce37a29c3c4cd2ce228f459b86a90d7e019c9c3566d883e59b2931cbe917b6130c87e814718e61f4c9318b2cad431074b4fc6092cdb09bc37e54c5860233dc60f89091942531428c96712ada318ab31c3b107c958ce0a9815100ce048c9c3cdab0256364a560d387158258cc6015387a70e2b04180963317d14e1e56093872c663062a84c14705514e1e57a8ac121d61becb0593872c662ff29c3d3870c462214ab653878a424e1c26196332a11595ea05830507ca43f41d89514ac67178cab6c63721fa054c0f096532cc216ec19090b4aa131a84b5587752c0a492c18286a52b82304a9c3c5210d4218dc29f8bcb183e2c5426082af2c0a1b94182876b07de020c9c38a8a95830c045608c891582599457a8cf715f6) (q (ReplayFast.packedGroup 6 0x53c2502cb9b09662e923acc1112d52595c148875915422a445708af713ca599c08e82751e251d6630f8a05055e28845348bff04da1814033875894430abc30f960d0fee4cec2ff85fd1441552615790b725c209b45344a0596362e6c5d88a052d1259b25d2cba529e22e129b4c53d022206228d9c08123651f6608e91c88eaf1d5c9fe87d926d14d8630d90b12a9148b6290851918f91f6634f87d90eae1bcc15090fd0536055c07d81110306582c376861b245a32ac63e852126c11f663ab93fd0fb157fe30280672c1e501aacfc7a10ff553b63fb87e8a6e3136494347d98fb24da63ab826b054243f49b481570aca334c65d937116d11f66926922d0fb14da696781270056576a916c5650eae1bcc13582a121fa0a6c0a392cf009a03ec0c181110dda0b94acf93690c7a0a34916969d26ce433ca7686a309560d14b4a87d30fee1f34aff84370a8a11faaffcc37286a31c2acfccc326e22dc29b4d6a92b3e15148ca87d30f824b049b48b42ab3f31c466393330f861fe497a9379197d54ae1e79440a94714fcb5447d9a49a1d5c37982a105ca47343ec5357860a0ec41f347d985420a6c08880fb0dc632ac66e8b5518fa1abc25c811d08624cbc3e187bd0ff21f249748483060a0d141d5969c8eaf09ac92687570fb24d5caef966ea6af09ac92687570fb22ef46698c531a0a32ec1d98545037e4c1257fcbbd055e2c0a3ecc7d904d61d5caef924d2c162bfca5193570a321a7ca6e91352d6244d428c869f055e59ac89d96971832555c5f453058a3212e49829088a6af1a7ca9585190d3e06fcacf854509724d8c2be82af0fce2c3c3e89356ab3f146434f8ae9232e2962a95c519186e2b3c2a2952aa9472bfc34f826b0eae577c92694a2aa5706fc25c95fea947582caea8af1232e298257fc757249a5abc57f513b8d66137c89d4aff95fe1d5c9268b8b17462f141d984370a8a5ab4a954affa49a2ea23ecc69f04d61d5caef924d0fb2567c89a8c23226a1a7cb058aff29462b3cb58cb0f2d562b72acfc26b0eae577c926960b2baa5ad4acf8acf161e2ba420e83b309725892acfc65f2c160abcb5881472b3e0aa2b5accab15e2310415781bf09725ace20e92d88fb31f64b57d13517162ea45e28b972d571314a7847d997162e8c5d48bc5083a10dc1d98545097249f23abc75704d614fcb5488290fb24934b37d60b226a324435096608eaf493429f96a904d620a43ab869f2c16337cb35c51924c5567e15b92e0a9a7137c36842198b2e19ac10c94d30c2d4cde1d88271055e1a7c372876b044e020c3bb87f925d20c141f34afd855e55fa3abd24d0a7e09acb5488290fb22bf499b85192c1644d4acf8b0f15ba165c0df84c52cde051c0a981510eae150c982966a8eaf1d5c3fa85ad0bfe27b23abd13515ba13140df87570fce160c20f8abf09be048c54d89ed094209d42ff908506b62c22b37c1bf03120aa407d82b726661f1c4f6878704ea0b42acfc5190d3e528e157880f0efe5aca99bc69f2c162bfe57881bf055e44d463e8521101e1dfcb374afda49a2ea45e2826b0a7e5aa441487d915fa051c0a981510b2e44d45cb933715fe150c50b966b0bfe528a99bc5190d3e54a42ff8a1695ff10cc2628519155a048c1488a1715fe09bc2ff87fb0ffa567c3e2875d2d564ccc10484df215f04b47874affa9924bd4b558bc106b6137c2504afda49a2ea4135853f2d5220a43ec818901f62f142cb9135172e4ccc3e18a170ff24cda414cafd0c3a188c30f8afe8fb343f40a3853f2d5249341358829177a34245818cbb19a60abc8ca87d90f0e5aca414d0fd028e4934b05882915d22bc455684b90a3246542a281bf260920a634f853f2d525abc85796b10a42146463e8cdf2cae06fc1388bfd0bfa20a2b58c80f10561dfc88e96b12d6706fcb3756b199be465466350af97522e8c28c90af23295abe1578ba9174646542a284372d5b1f4c3e69111163d20a620f8828ad5318cc95246178b2e185ab30cbbd1606334cb308a76ad4b5a4c99d5309a612576a871c6d521c64e7ab49c76b0ff90f862998157255a585428883e1031520a6414866e97ef047403381430b061fc639987f0956b2ad450f8bf72c1a17fc3fb933aacff4df4337566d823a3c4a502c5fd0bfe2812b34c30f2c09599e2fe85ff13bd598628c9196a933079ca4c54a3a9461f4ab2dc1e71fb14c863bb85972641595e29f84e502224ad2b25c275161559162cc86ad0c8258ee0f385c8abbb57742405633917a1852b10c4590d064e7ab0fc3b307ad1d6610487590ecd583e3fd87a1073957fe1579362aaeb44748ca54f187660c44a0594f10f86051c4049575055957de17a833cab3f1304acf55df958e5522ac0cb3d023a31a2ab6c4372ad90756aed82ad00560752ab6c5452bee4652ab5d11d0fe5558633f91cd07550756017844b03a9546634f9528aa230c44a05950b8d0616caa84c3112b39533e25184a5081a15aa9c7c4cf09722f725f5c4c909662faa998c0b50ad94bc60df9560a58f1b54311958084d709ac926c15721f93fde350852129fd3516353924c98b309b437290b70ed6087e15b92c7043d1bf630482750df92fd66a28c84958303d409348f98d42465a336c2751539131e3bf918e86035774844426b898e2b0429f83270c6e54645608637098e542c135866d0602) (ReplayFast.packedGroup 6 0x30b25facc7b0a4e30fa57fc30f17b1108e1888422904f0c3c2f5959c8bcb32645e18c5b055e5642211c30f17a108662f3864104310ede29e846c84d712fc656421f917a428207ec26b0bca33a413585e51a0a1794135924d2d7a2bfc07e924d043e179413590fd028e108c26883b68847044414d853d087257fc238926b03c6073415382d7031e0f8c85843b796d232ec5fa8cd281fb179413596bb0bca09ac07e8b68838f453488782a681fb087c354826b0bca2bfc9268b030c461a7436a88f111da324466984c30866492c85986bf0fa6208c41b882f020203f43ad90fd14ee051c41384ff214215242a383b718a659b4684860904de5a7c101866b084609440e3915c95ff2bfc10f85e504d6281436a8b030c461a74b304aff8bca09ac57f85192d7349346694aff843e1b542f2826b2d721a7457f880f1062427465d56bd8a32334ab5dc52119215ae63118b02ad6f12dc63453db8d3a4f6a10fc5e5043e09ac68556b5a5920b32b58c6f7222e0b92b57c4ab212958b636a851d2c595ab634c843d2c315aae35a869b28c71684a3156a78c660c941f2569782ae0aa29a8c6a9254517962f28cf126a217945af86a9254629b2b48c60314d9598e2fd8eceabff10e4943847109ae55b6028833d26e700bc0f153518bca087c67b534d8c3e58e2951c5970c3e4d42767cecf0b592b4625b84c315a135169b9882e940b055c93d8563255917962f2826b022243f40a38157140a55b49a68d45254557be30d927110514a8e29e92a32bde10e494384d708e20c1402893a503c600bc870833d0d461ad4b3692ef1a2557be5a78a5919861aa430184d12aad4d369518cdd16aa4d3453055838c3e555a9a6c5970c064d32ab7c60314b155b6088829b043e0a8a6a2c4b71a89498e97483b30fe6447427e4ff789ae4a1a502c11121fa055c0a3853d043e09ac5028b1519c22ddc545956d199210e494384710956135c1828051183e078caff802f083e0cf4b368d1c97eb10dc5fa4a05843e43f40ab8a050a323382502c21f21fa055cb17966f0d3e2f2c54591971629179613592a324c63fdc502924d0bc94a8e30f95ee8bcb130cab78b0f19ba2dc4af9924b21661f4c4118831106e1fd43df875b28164a8c187960719863064b368a851a32180ca4d826f0cd642b468782030c7e164c35a835b03ca1792ab7c4c32a92130c2fd86032b0653c4a6eca3d2cda2a22931ca052bba326c5a184d10d5255bcaab4ff7940a09ac9269691245a582c34e96971fee2c3c5e295ef232e2a127fbc4c32c161a7430f882b1fee44742fd86032a9a2984b02830521fa537493181470a7e18ccb319244ad2f5a9cb4886e109865a5c15795492d4b180c4f656978dc2130cada9548ad2b0b1413382630bbd5a465cb869d2bba582c9168add232e2932502c26b043e2814685568986b60e9a502c21f140a33dab35c63307dd281610f8b152cd65a24926821f04d62812b45c26f04114d5e22185a12b794cce188953b28692816290965316ee346c67084332d561314631853f2cda34745028c1f21fa051c5fa8cc926660a9c0e68215018e078c00e809b06520f2c1f3533382a210cc29096ab18c659b468e8a05183e24241609333229a2a2c9ef85ff012a026c10c80c903c618fc3208357039e548c68a5333828e14fc0c093330f861ef43fc911d25d24d5c9225689acd6087c58a821f2cde1a7c29096851796465c545566f8c5a187c586533381f64ccab36c6f723fd59ae10f8ca0a5474a8c8ca55298c5a54a2b33d18d0849595e34f90b6aa5317ecb52881aaa2b1a0ca0547138f121c4a767c7f91d9d0866316869f2a520864a8a8820aa93552436056398c06555aaa6c69f0daa5532aeec62d0c3e2b5aaabc6bb2a9320c4a8ac7f526752fd6357811d17e94da6151829aa5eb1abc97a4bf58a8a2fd297ac11d17e9308e2728bfc97ff1a0ca1a4bf5abba13ea5d2c68325d12bae92f83d6944304443abc2a10535087e3ab826b043e33a23acc0670411087e10f875719e1087e10f8759249a1d5c89a93fd1442308c30f8ccd19122bac5d28bf517a60c3c264960497eb1b54aab4ba58daa44ec5fa4aeb8d3e1b5430f87770ff250d4a9485ff14612a4605587df0a9d087e3ac924d0eae4ff45108afb226a14fcb54861f0daa1a7c6668a911762321428d87770ed229a4136821f2a912a4666691350a7e2bdc34f86d50c3e1ddc3b4882b223a54a42ff8a0d266e206c10582ad2a2a3222510cafb055e2ed2502c61f0bfa0c3c264959c8eb3281492687590eae0a8414d8111219e12ac6668c4b29e23222502c53f2d5249343ac875705420a6c07d811115ee32cc67a8c89265e1f0c3fc92f526f233b2441c02b2c711d66926869f0eae1d6444185170a7a281451092c70fae4a8c54848838eb249343ab888326d204440a38bb515f63334aea82af0c3e1b5434f92c70eee1f5c3fc92e9060a11c421790a11895220e3ac924d0eae220c510caeb158a288456948838eae49343ac8a0518461a7c96387d711064a9454881472d212a46b458c889107308c67a8883191128165028b8e8eb31d5c29f8a9126d2054c0a881250eb12a463ab8afb0eae493429f96a9176a2a44153820b15ee0abc30f86d50d3e1ddc3b4881b19e92a46b5482b715222bde666851b19112a4630f86d50d3e5522510cae10966))) (q (ReplayFast.packedGroup 6 0x10cc5ba861f194e56743538b2d23862d3a63bc3cd0c3e1aa49a68ca729b92bfe5a186a9269a29323b3c11d1e3917963b385e5193603f437a91ff26c22c3c5e282af249a563c66e96072c0920feb038a850c0650e22f2c76703aa179407e86f523fe20fc9268aff0c3e1b5434f82af18ee41b428d96050eea0c14187924b0d4e56fc5ed8bdf186d41b61578c4118ef187c293954c907f03f437a91ff18ee20fc5d44cdb8fea50d263bc61f01fa31945d18b8b0862149cada95088bcb1d9c0ea80fd172e179463e8add0dea47fcad382af0dea47fc2cb861f0daa1a7c96387d7185e0ecc944820b055a051cb3b84fe97bf136cb444bdd8daa326a3b3c82903aa49343b34aff95e253c4567483fa9e22e2a3b3cc77107e146c66f8aff0ecd20fe836883f1a3241b441f8b1320da20fcb05869f01fa4b1c15787d70eea337c92586a721fa59a466384db17b920fe5ef8b0f2c1620fa5efc5fb2c1603f466d8af10866567465386a7157e2ba426d86c110621f445ef506d97922bfc5e2470788621c1a77dc6031425336e157952904e2082cab29656994f17ecaab4c779936327c57fc5972cc520fe157869f2a0120ae18293a48bcb03f46328c71149a1a9c951425f86222bfa0eac0fd03aa097caef876318ca31dc41f8b0d19b610cc41585e497eb136c94545e598ca58bc5fa85e4907f075412f876318ee03f4632883e98ef07543b18ca098cb155c93d4c218de213748ec425f83aa1d8c12f482ba49a336c219851b01fa1be429c939d0b22150c242848d09b64c2460b8147223d097e12f8ca1249a3384219851b01fa1be429c939d0b22150c242848d09b64c240a384fb0fa61f04a05830f183d097eb42966f0d3e03f45028ca104be2c345e18cdb055e146c4159605223a0c3c60b84db17bf43f45eec4330a36051c27d8b3b8a86162212fc0fd0ab6097a3eccba52815097e6508a0519c210cc12f476381fa1bc426e84238a7216420eac1d508461d8c3ec8d1b107f3384a788c628fb31d8c07e81d5084614e40ab818901f620fc3ec8d1a907f149c63147d9a666318a3b1c1d51942108e83680fd0a724a7c31e90fd259e055c0a386f105420b9414d82e10ce245fc07d939d107e43142a192cb08461d8c28d843324ea13ea3b1cc9b0ec630845ee851d0616498a3b1c4372b4e4bd45a144239676108c3b18ca70fb22d4259dcc65167631dc5ef811d068e3bea836d06d21fa054407e8539253e18f44419249024a0ce464d959319862dc460c811d150a181479952498a724576273928aa0db43f40ab876320da31c4a788c36a0db43f40ab814701fa14e494f863d2bbe10dc836958f29e22cdc21b81470a724bd488ac54329cd41b62cb8b9715ba30bc15783b321421f4c3ea87f725d20c141858be92aee139c1ea83a721ea41b23b1cc41195631f418884312b1e2ffc22941d583aa1d8a66ac1512c291d8e3b18c9919a9422eb51882a99ab03f437c853919923284670939d0a862ddc5fcc51b08621abc08e92f50902051c3e581890f7e4c623b1c7631a352ad607e83e18dea0f823b1c0fd19923284218825f0ab71bd48ff43e18a721bb212fcb1517960abcb42966f0d3e03f429c8d1d04e2097c670851b258e1f143eb845501f606240a38bf884bf03f429c815705520ab4105825f222a156ca5a818b0762020c92487630445075607e81d5193243f40a883e0904f0a84170476799ba146c64d43e18a725aa4b3041d583aa03f429c96a910520f8428d8c9b0a361b8c07e85392d522e5c56e8c71193e10dcb618be9168617f4357811d26761fcc3fd87f50fee1f2439888212c1a120c84580fb06f605021f0c0fd0a72075437196a9105203f429c929f07c25aa46558cdd15e231f45d48cdf086209c4b618bfd061e53243fd87f70f8a115c07d876684331ac4b5f41d581fa14e4b548ab503aa14e4b5e8c9b161e346460c8433061e17f422987c30ff2501a0eac0fd156a075429c96bd2d5213d44148cd508665aec35888272b3a2afc10c8c1299ab03f464f93370d625a7a0eacab501fa14e4b54882903aa03f464d96c3178a2c3c66a8c18904f30744138d12a23f0c3c88f84fa83ab03f429c96a910522ad48ae81d52d815b0e29c96bcad8314e4b5e966997922c4c60e8cd5855e59a20ead15d086603f4ace81d50d6214e466a96bd157d335610c96bd182507568ae84f501fa14e40ea81472d7e10ccace8abf08665674b5f8cd4ab3b0c3c2fe959c99ab10cc36b869f1702335496356bf8de2139c365515d81fa14e4b548c9f22ba1ac499bcadd043232528aec4f501fa14e40ea81470dae1a7c56e8b9718e24b1c21b8cd58fae2fe699b84fe956b03f429c96a910522ad464c96bb0d625af466e8c7d22ba32a466a8bf90862209ab5ec6f109ce1642b5dc0fd2d3f07540a896618de20a8417082e505820a4c9ce9591816a15ba8aeccab086229842ff933b0ff60a8414d87c5263132660ab82a905820b0c88a4ab581fa14e4b54929f07c22ad43588cdd15e2336410c8cde956b03f429c929f07c25aa44148cdd01fa14e494f83e119322ea455a843119552ad607e85392d522bc4b05869f055e4b1c98987c5061e115407d80fd0de214e436584e7156a2fe264cc0fd0a72326494f5115aca603f40ab95db222a008406483bf0ab252d264cc3e118f92fd65fa851b0a3a) (q (ReplayFast.packedGroup 6 0x3e7629794668f371efc3cd45c7903e171a778cfc3053a402a777c06100ba3bbc23e8f9c9d470cac31c93949d1f01749f38ef11d4604c47474ef1825a04dc77857319e2a11f480253e99e3e4fa46e6572fa022171480254ad8a4652b2b96c32b281145f629084c322f93cde79b86bcae5704b40958daeae4f017402d97271d215ca602f805d00b6360c771813705323a02b93c1ff1ad14c6e98d86baae4b047478157238c625c861959394ae3f49c442754c78562531aa6fc53729bd4c1e28c930684ff091c13f56d98a665b62a03c09f280d5af629b96bc83ab187c0ea4ca78a66329a30bc61f0c2d5a9e29d96a6ae3b1be49ce539f8dde52fa955c61f273d495629192549d0b14b474243e98a5e4aaa15ec19705790f9e1f486eb07cd5c6e0219138ab431a7cad057198a3a1dd2b8bc04f22020452b8ac7f50b655c4e13a90b6ae2306ec292857ca347468c33a570fae1e345c3138c5aae1f18743108c5eae1b030c0628658ae1701f403d818aae1301ec04083ecace301f40408512a7674ecc6ee96711be15c1e95483e4ae0b1294b6084a2ae070ff427b8d9aae03330c678854519b95bfe3288678adfb1a5c07c56fb816e02e4162963cadf3037c05256f78b3a0c8c2dd54e181725382b7ac13702563612454c4bf09a622a22eac5d50d355bce2198458a7b7148c9ed56f18b862892b77c49124315bb6018815305515bae0a980f8a7df18c41f04e858aae4ada6b9ce851b424fbc6b956e98c622ad2b73c43f21695b96191843d08e15b8eb678678905b1ad441656e180fa01fc1565529aa5232242938c4aaa030204a8056df82a6041c0c656dd8a42160ab6dc0ad01720a3ab6cc10702aa0632925c5df2496437ab6bc60d0bea29fab2ad24b2ca95b3e06396ceadab011403756d3853240e2b68c26d0411456e061915aa4134ef490456cf816a0a3a8f8c03b23e15b3631896cb8dee19fab64d22b1b25540617980309d433284a808cf69b27364c7508d7902623a326c9d6c71b2604dc77756c7825604b46d555019a36307c631950119c153d615794f4ab2302c4ac844bb8976144ab62c2670cb95b062068364ad773eac6f881311e89053e0a78188ad471a74a7f569f87820f92b3bc62315091a4e3498da0ace30dcc6f15669ad06144ab31c6312cc30f84b2fc1df01f9595e85a81070535594e9de8678ac8718bc1135637982617dc515562f89a258da57bd22d15ed58361bc83931b8d581e242848d21c158160838030a6871a74b27934289131254244869aabdf2bec578854515d156fe32e8678ab6b104433c55a78d12114aabbc5f71509559680485791ef9555e20b8582aa9b312c1d98cccaa5314842918c2eaa031884b3854f19b9e3fb40fd8fc6a9bb3e2c6e781311e41042629e908f0062042423644c18982132cb2f44c1983e32842608cf6a71f13149c754b58d6e1a6a9aac09f26a952c629c929ea93303c434d54399e0a0a747d95435a66e3ecc0ff8dbaa80f14fc9175361a1e2289c60785f718354d3648488750bee23d299dc09303154cde0fe82011b6148061609200a64f14e492352f589922ff25bccb7909924bd25bccb8d097a2de298cd58f2b4d4bd62598b7a89f7025427d80fd25cb14e425586f90b2148ee20683ac877b0ef486944fb81fa156c27d43bda4760ef486e44fb89f61ae441f809509f620a497284cb19354b962658b430d524a8c93d85fb149149ee2cb90aca4ef134c2658be8a4eb10cc28d908aa4971ad42ee45e5a49617925f6d275099212cc5f6527598d612f45f24cd599aa492e26484b317e533565f484bd18e1179663784bd17cd13ee2f28095095603f492587630b1232842a18cd5255a346c0a38c65162a1a7c670851b086613ec3eb92c71795492e07e858919aa4ab40ab856f018e0b14924d25b054d4836252920d093d47661d6952f219546ce3538cc6a0db1aa45ba4ca782ae144a64cc0b301620b12441c2f106cd07562cb8614838f102c8d9409583aa03f429c91310222594c87e815102ae220c51086f92bde1bb40c781c70092078c010802f039a073c15382c1193218f404a83e308e64e74972847109c241b486a840d0d2e329c2ef964f0d7620c43fa933b2586343a64cd5d7193141b62708539031e01240f180210c7a4e7404a856f21aa10342ef906ca23f17ac688506d962a2ddc5458c1f1a2a51a4a4c488383aa044487e815702a203f489888830dea47fc64c4ca78bd2180430196191449326629c818f009214e40c780a52b22539a5a8c6970bc12bfe30086030bf6289a441c1d50bcb03f42f286f1107f04449b445e5822243f40ab8151110603f489885390dda18f42f2948308e6161c21e83330ade590c06381cd2b451796088829b01fa138c15141d58bca326457f80fd0df2075429c95ef23fe20fc64d8b5118ba2a14301951096a330f45a88a5b0622149c30194ef212920fe57f81d50bca326407e86f923fe14e40ab82ad0312062c07d94b10a2610bc41f8c9a99332bfc07e85e50df2075429c86ed0c7a3264af98c9b19ba146c219924b0fa6329c07d9276994f1be429c8189028e4c9c9ce4c77886610c46544aff81fa17940ea924d18ee2bfc37c91ff194e53c459b86f923fe1aa49a68a3c994f2d54354934d14c131de92685e501fa14e437c86ed03aa18f457f80fd0df214e463b8b550a36) (ReplayFast.packedGroup 6 0x452749c4cb09a231fa715ce2b1d255f5624884870d3504d67c38da1026a3b9a73fc135027604f473f57d393da17dc584541ba8363712766d2e31d993b4ebe98ed307a6383abe9c3d5079e38328dfc0d7237e397271ec0d307a20fcc71e8088ae9b0fd42bc8377085553c600e8364a9af01441a0518d879e397430987b50f4a0eea72ec3cf2e9938f68c684269a770ac469d94d69b330ac4a6b4d67855a06a41534d599ace36646ad81fd1ab136660ff82011c79359e72e8d991acd50d6a1a94f0afa35d7c9ee57ad92e24f74be88d6fa8f235bc0fd97acafa35f440ff820102563bd2be8cd7103fa04ac6c153dda77e4f746d753e19de64f847b457cfaf9e06fc0db8912af9f28340da891ea7ab15ac9a080c892e34f544b88d7d03f63acabd6c12b1e2535be0958f0292e35eb40fe8d6e899325c44c884c912e525c625e84b312e125965c4808712c924c615782b112615f361bd836f1bbd5f2e860867eaf930e148324e738766021c73957c7887256f2be2c76904455ace29196b2af8710742c157c1886212c422a57b78c6e5edabdfc4332f7b03fc22a52bd8dea4af2bddc4e125155ee619592b1269d5ede29d83312e115ed619592faaf6714d4270928eaf631384a41563387661884b1984f8af5f18cc33a57ad83fe080475357ab85424de2bd4c52d0dd94e9e34f93a6af4f18ec85852e18c524b82bd2cf7d02623c52a23c381288d535e29294d6af4715b42968512af43516c33a579f88ce0cfabced17106954ad627292b4af3718dc2dd57998c6a4a92bcbc6d50c4214ac40750aba1564aaabcac99d0a422702bc9c9b70a4a3332bc7d78f2f23084c153578f80620574154522f863e0f04917578d81c2028abc5c6d50c3a5922bc4c2b30a4a203abc3c6eb0ce954163129504ad2718b411396930b615e168e682e4a723136c2ab8586a5df189497743dd8c560f749c885b2af07150c2bf478f8f1e1e2a871c61f21c55e062688c8088a3194433b403d807a11428a8c0dd22a158ee356963aaeff5d549878676aefb3f1c790829d201d4ede24590de8a0b098c9db42ff85fe14141e5577ba532532a8f4c01b23d15de602380a8aeef0abc166577583be0a42bb9c4190cdd5dc629d833108d559feb3f85b2ac2b06acb0a576f8682138419e576d93c209d456c41c18aee0702b7cc52d0a72057a01fc03f2df15bd69a3853509aa5286027846aa4c710dc99a4ed18d524ce26c4c4111b1138ae9318ed11c554fc607780f10a1d4ee629e8470a5f710e4a50526382da38aa839d0050b863ee2831c3c10605418612185c32485033606680689faf065c06d87269fab14ec2394fd1861651027a5c6a10a52203a71bce2d1faa41842e290729c5b38b47e885bf1fad38b62e185c120c505a6716816902c638da716ce2d02da3d2a715ce3502c638aa768c1691e913a5e7688e9714ea2a1c2f38a7c9e6f3cdc3374ed19da2498c53985ef14dd498e2f485fb14f53b462fb86030c1233ea74bce971a0e17cc67e4e978bda17fc6884e898c0a341a6ccc1fb1c89363e14c82e49b13099c32c4d7fa7e204f40988f1c9a5f14d42c84d1f80520cf23a4c51d24c510a6301892682eb05d437c853508ce16420bac6f90a6a164468f976f02ea04ac69793471d1252bc9f380cf01061be416385711b2236346b983f50e92065c0c98d891afe0b5403e80e52dea3a5c6c783d128861c6c3dd84250852178c33290d51b313a5e97d84090a124eea3a4c039019e07043a487370e2a022c1e683d11b1e10249dd84f50a124ee46bf4e898df214d42c64d2f826e347e9a381750df214d42c884e11d1234bc37c858d0b2252bc9f38d1e9a5f14d4bb781750df216442708e890b1a52bc6974e8981063e4c4bf4d6b89ea057a17bc2f7067905d637c85350b2213842718175183e5dbc37c85350b221634a57846709aa05940b68d6b259e347c697cd751da235da68fc1311d160dec74441758df214d437686f90a6a164423384d502da05cc0ba81652ede347c37c85350b2213546978e958d521a9c5a74d2f8c361be429a859109565922696c0192ed9347e68f8d2f02624b3c6964d6b9d2a3a5c1bd8d6aa7cf06bc0944d71a7ce5bd46b8576f8df214d4022859109c201ba714c07700ea38a28a8c24722a209fabb6c02d06795dae37885909377253c48f81e7137507460e8825d03e15da6076918302455d9e8b480430166432abb2c129024e02c400c806caec7101c17c836aa487490c1a5800d00222122bb0c1bf036e257abafd75d176a06dc4b6575d837e06d44e151fb86ee47eabadc2f32d055d6620283f90af55d5e0768126aeab09940fb5753835a04a22acc5590b0d5d4690082a7238e0b7aba7c4cb0a5259228d3c0d5234e01a294ec54525391c2e3859436ae9b0fcc21353638a4a4d8aa69c6b329a55d2e29a86f529515d2629480ff08b50d7e2d0835f0bc14c462fd86250d3e4c44343868504f15d1e29992a4aa971f1c3c3954b05a55d16ab3845aae8714ec1f754618c7e5182ba0c5970ff216b2b9fc69d0a560ac4a7f54f9a9f21852b9ec0512a014c8634f9320ae77017415480f300615ce62e285c120495cde3138a3698b7340c3158c5aae6b084407e573386d652f601781f4a7930fd423d93c8a8cf03cca5e445185d20dc42288312a7cf04dc0988e829eef3ddc7b8847d1dc9))))) (q (q (q (ReplayFast.packedGroup 6 0x15c03a824901ce00b40558739240d43e63ef85548bb3140470b83ff004a007c00191a50192032ca278dff00ae03cc6fd80750492039c2ec8e0b282643e48db8e12a827140470b83ff0762009400f8003234a0324065944f1bfe03cc6fd80f50492039cc0297a31c2517662808e17289e37fc2e297dc8a0346942ec8e0701ea03cc01696c50cb216f49118e0b2fba3834bff83cb28261404b8f57ddafba009400f8003234a032406585d91c0e513c6ff80f31bf6092407383fb300a384cbef980f832637f2befd7df2485601602b8075236d5f7601291a5289e37fcc038e14a34b03cc94191a5055946de0cf80ab0e724e828d2d7dd07e2513c6ff805701e637ec03a824901561ce4c028e17236e101c70588191c0600ac8d251b781e637ec03a824907e2513c6ff805701561ce4c028e170e4245c405a80e7003238349d08e13081a382c70785c505da46dc1a58d5306da01b2c02c0e70822102cc028e12833b067412480e7005a42ecc05c14d07f6602627a83cb1c19601e00181fd03fe380cbf38d52b00b4e8470657ff87960f14298850ea6034c0439657ed89361cb2941d5d91c1d1c06079840508060ffc7098e0b1c1a43e4bb145d981e64a0a2e8c5d10bb21a6a2e7c5cf1c2e100c2de80751c2a0e04bee87008493092411f944f805607c2a25c37b01ae354a2eac1f30b9f173c2ea42499bfe092470082431c06093c70382a528614ede0d1819f034a37e46fd945d1c0d46be0cc91aea29f382c8a785bf1c29453e70582e907ea0db41a591710f6e21143308e148497382470582e907ea0164040836d2bb2000c204914f1c2e37f41d5805b01c65f9c8e091c704b237fc7008e070b8a065cbce824aa29f1024001825b2fce0eaa8a5d3d91c291c76207800304b65b84bf342518006512a0c8c003047e091cbf38e02801307f4bf54003a29e000c70783931c29000e707800907ee384c00198071aa5000e707800907e638341fb8e130006382c0c88e1107464eda0c8ce0f00120fdc70981af301e37e2004cdfd0322354c0048e07035a37e40018e0b016204cc70883a323a1002612881911aa637f40018e0b018a02c40048df92ffe0e8c249944e8013452c6ff8e0f2bb2093c0018e0b001211d4c0297ec832337f40c880751bf6069cc0441919c1e5764128914b1bfe064470a81ff0e3a093cc058e06abb3036c6fe42518b7a452c6ff80c5018638542e08250a34b08a410a42518cba385a001d14b1bfe09446fc81ad1c0e093c7078dfd01b646946a9837b07ea000c2e295d91c2d000e001980d83fe3852aecce0f04a237e46fe80db034e37ec03a8191229637fc02b81ad1c0e093c0d78e13234a354c1bd91af0cbe031406185bd0cb546968d2980ca5ef0dbc8fc51a59c1e0fd41288df9034e37ec03a8191229637fc02b8dfd01b606b4703824f0e4245c40d78e13018a030c1b691af0cbe10ac7088477069a4bdc2de95d884a3383c1fa914b1bfe015c0c8980f1c2237f406d825108fa384c0d881ab1c0e37ec12780750e4245c40988d53301a10ae1b683a51c2a469470442519c1e37f406d83f5229637fc02b8191016204c46a998111c0e06a46fd8075302609443909171069a0db48e84251b026383c6fe98111c0e06c4709857707ea036c8a58dff018a094412482431c2e3804701981706da0d348b887b70856197ca4558179bfa04c4c0ad0c11aa5604e8a597e91bfd60467078dfd07ea036c8a58dff049e5fa4004580f826637f2c06c0b123a1602e0d697fcb01304c46fc5807835e5ff6bfe8df8a40f481c1e55805818a02c41d1944fa89e01b2c01d7fd1aa55ffebff914fa29e354ac00c65f0ad15ffe708813d1bf95ff60988dfcaff711f41a657f98cca383ab78d0cb1aa51cb6207836a85d707fcb78425d8812384a007c3f305d60eea005c5bd1c1e0974700807704ae380c1328e1700aa08fc06e83f90cca4d12004c1a100aa0a74004872122ce45d400781ee80130024005872cafef199c70757f58262048c6fc57f38936384a8d7c3f7235d5fc61fc8e0eaf475e8c2b757ef9bfa0e8cbf6c1331c215fae8608e02afd3170c70a57e780b6038c06454679f26519a125c07704961c8296ac2f525a95f968d08e10afc7104432c57e1835e0492aecc65b1c2d50be05980b50cb5035e1b78e09008a0db4037406981ae01a29ecc0dd0cce10aa969c25527b10bfe20482fea17701dca17481984fa383a40bc0d9033209fa402c3f51c1d1e8e06e8e0e8f2f142487a460f9bfa06546fc849b259d09fe33185c103fa09fc03b80751c020a946fd427f8486015c42491730386071410b95d91c0109f670a827b848e199406e83f500b20de43d1827b04fe07f46ff914d1bfa381c0cb827d25a60b9c00682ed217646d47068577079a5a0c709427d8f4609ec13f8dfd03fa37fc8a68e07032e199406e824704fa085c1fa805922e21c8403b910f1c0109ee13d81fd1bfe45346fe82cb1c0d09ee2df8379048e19941fa827b06961e5c40c864a84f7199412385bf07ea09ec40b864a84f70ba47048011000a199412380dd0f4609ec10b85bf06f21c3c8ba880500d207ac3078d531bfe169c02291d68f4716fc123866507ea1e8c3b657df835a04a42478e1106ee383abeecdfd032648ac6fd57db8126063abecd7d91bba0dec82a57d986de0dd46f457d7809a) (q (ReplayFast.packedGroup 6 0x37e417c97ec80133854b70805b001600242de85c10b7e37fc70581f91c02383caec83f90cc2010c0e581f7006202cc17382f105f201c47048e0d06da4632038c06d25a253c2004ce0f0012382c70a827b1c0643040388e110012382c70a827b1c060de433095d91bfa0e94704819d229e45c470987b7049603ca038c07111ee00247058e1506f21984aec840300b25b846fe974d0f6e1eec8b8834b069a0bb423a847708f638347098df903de10240c8872680e300247058e1504f6380c07183790cc25764201863f2dc237f400185df238201c40c98e09074a3844ba687b722e20d2c1a682ed08ee097470641938012382c31f85df00e23854b70800304f6380c07191c106f21984aec8dfd033a453c8b88e130f6e1024079ce5d1c1901c670a827b2fd5002607980711c06064c31f80f31c2a383c33080711c060afc6fe840d1c2615dc13f8ceb0b120e8c00492d11bfd09fe31f80f31c1e37f42068e130aee09fc67642bf9bfa10347098e0f0aee064c53d8a6504ff539c0e1c6f52f0d064e1ac90c080e303cc2038e0d00f237f42068e130332383c2bb8e150cc257641f880b50c7e09a41238679032629ec43783590e0601c49714193816a031c70a81fd1bfe07dc1ac91d081e73854b70805b001603cc8e68e0303fa37fc02181cb00620bec2e840f3adc2000c0798dff0326380c07191c0832703cc6ff81cb1bfa176470381970596383c1fc8e150cc609a431f8e0f0cf221c4437915081e73854b7081911bfa03cc70981990326381c13f8e030f46198c0e1884084ff03cc7098dfd03321014b70819100b6000c07191c71c024a0c85d4193880a3854b708dfd0006205c70182592fcd03ce6fe80f30326183c6fd40f39c2a5b840c88dfd01e6380c3d186630386210470397f104fd070e02b96e100b6002c3b7876d22ea49040f58e0d03860be4021803081e75b840c8805b0006038c8e397e71c02096470382bf053a03cc6fc42bf857e4582215cdfd001621048bb8e0684fb090c1fa83790b864f643db917122ea47ca124c40b04b65f9a0f7cdfd000606640c98e131bf61024a3385090acd07b66fe800b0aee15e4bf28e12833b0fd41b7916a81af37f41fa84111c26035c2bb914a81eb382c6ff82432bb20fc413e8e170822384ca2593b72fd2490a079c00b0006048a008c19925fd002e0ce8e0b100a37f40088e1701ea4a0c0058dff033a382c0798df900aa092400c819502621c846a9813322e207ba008c0f31bf200640f68e031bfa04c487b8d52801700443a780f31bf2098c70381a10015004670780f31bf2004470b842b300500460088dfb01ee00ac2ea442b833a382c70a91cd04f6380a07ac0111bf600b403c80f51c1907be708842b00dd07b60ce88191c1503d6205815d079500460ce8e0b01e637e402a824900ea066c2808dff01ea380c2e787a30b7a07b4709847d08021c9c3cc97fb069e0db400882e9109238240fd96d51aa507b60ce8e0b100a009407a8e0303de007c00187a30e4a03240798df9033601d40a380550492039c38f8737029a03e427a870081eb07b470b80f31bf20094001825b250603d4392c1ed1c2e03cc6fc819b00ea0674705805504920fc420584110e4e38347098e0f0f321d422e7c1ed1c2e03cc6fc819b00ea067470580550492380c3d187250e4e1e642e7840b082238347098e0f0ea30bb423e944b0691173e00181ed1c2e380c0f78025003e173a392ce0303de07b470b801f004a000c1f885cfa77a0322128c4f52b2107be3d181ed1c2e14046ff80f31bf2067470582671c0e0a7440285ce83db0674705825103de14046ff80f31bf20964703829d250607b20f7d283033a382c0f782519032380a0f7c0f31bf214046ff81ed1c0a0a741288e0683db0674705840301e637e40cd824900ea015439387990e4a45642808dff0b8a07b40f788190022380c1a5836d00ce6052280c5010e9f00ac0fa4701888a56422ecc26303e1173e0798df900ea015415e8dfc8a0303cc0ce81470a020994a274501adfa176c12bc69901f106760798df9003206746a9820fafde01ba0cec0f32ff903d6bf3980281e70924073802d01e637ec03a85010bb2083c70b825b04ca380c6ff87a300ae03d40ce8e0b2fda384c9808e0d27420ff48af419d8a02083c70b82651bfe06741308e01038a092400c80b304b6380c12b97e903d5095e0fd96f0833b14041078e1704ca37fc02b80f31bf6096c70187a30bb2031c03a824901ce00b43a791750e6e602c39040f58a02083c70b82651bfe098470081c504b6380c3d182671c0e031c0798dfb01ea09242de92231c1638540fe819d0ea207aa107c5010b9e380c12a82571c0237fc107874f0e0216f48b091cd301a354a380c5010b9e380c12b8dff00ae17640798dfb00ea0924107870125061c7a107c0f31bf614042e78e0304aa380412b8dff038a1764063824901ce00b43af8737041e053430998088b9f03d401591a51bfe173c70585d18ba207d22e7d1a51bfe1e8c8db8d53240e03cc6fd80f5049200ac2e781f4a40f080470a51b78a0202cc90551a5a34a07f470a51a5afe2015c3d185d901e637ec03a82490e4a1dc48d28e071bfa5fe442051a58f4609fc70a45d981e6603c6fd45019bfa140470b97f101e637ec0c985d91c1a009400f8003234a0324065944f1bfe) (ReplayFast.packedGroup 6 0x2b3a042c5f50b76166c62b40078d3a14bcb0584630a2e12ac3108085082e001c0b58cd3036606dc96c41b38a5e0acc0b3c1df15e1021631085350a2e1ba43758085083233d40b38ce90b2e18041858fd10fe61fec3ff87b10c2a0f6c31f80870cf62bec144973f1769059e29a8085083233d431095c119da17d40b386a50a2e0acc93040858c4202120b5c6211c05021629a8517010a0f5c1ec830b010e33a40b3c1df15f502163d68833270d001e297960b08c6145c37584ab082e059c30680070c02164c2dd8a76800f105c0b3860d0bea181c310869d010a0f643d487af0ffe1fac3bb86150c32160c1599759049a01dc0d981b9000d02163108073010e02140b592d90eee4a240d98165101258fc30a8547049a192c3be88730e4d05ae039817302d6160cb1f87e70a92151c40586150c320934003c64b102a1df43af8727000e08320b3c6210d3a059c1ec82070d121aec930883902e6541a103c621040e4b640b2962c840f05cc0b585830fca42820b3c6210d3a1eb43d487af106644743f587770d76160c0b3868921410226297960b0a7614d428b89c3131e274c4db8621076638144ec80891392165c103897f082e18041858e00840f14d429d898f0a5e26dc1d989c30a2e1ba437584ab09ae26ac21b85452c4a58cc20e863f0cea275a044c5351c0a276429d898f0a5e26dc1d989c30a2e1bac044897f09ae5c844d589cf086e15142cc847f2c65022670289d90d3a14d429d898f0a5e26dc1d9862110c221944e185170956105cb12892b0c1a15ec2a4854700ce1b04a7f8831106e20e43d5880b0eb61e7c3f683d707b20e6c2c18307061a033c0df8207069e1e4438a8dff0111081e92b85990c2a186432485c50436458c1034e058a76263c29789b7076614d44e185170956139426c897f2c9a26aa701c6010616165c700d3931fa137fe29d898f0a6a14bc4db83b308c6145c375892b06da26dc4e18dff13b24e5426c89cf1afe15944d585f900ce15146f94dff9386105c255869d212e1834a7f8831106e1eac3ad83d9043a1d626fec27104da2a226fdc449088e42d26fcc41d0eda30da537ca6f0bce17c45114a6f944a17f453741e983d252046fc86010bea33ea6fcd4811a0e169ca40911e88ff12dc3538437211215143e988330f9a1aec2df847e9b6f130c9304d7f808601ba6a9c41d0cd1349629d96a8999718cc37a90a2971b187c9904af99b6e15dc6d942038eb6080a575c6f70c6a0a2433f487186225102437c68b2159212637483ee908306d416787870a561b9240cc1b52751205e360813f0e6220e2402c4db2cf11ee61ad93d08f4f1aa45aa47998a521e623d1c4db09411e6607f92728af7146493e857b0d12441a3b8cb1115f21074566474fa8a61d3c26584d118cd1dbe26597808edb151498247518dce0b7a3a7d4531962514c2628c6e8e7b33a43128cf48e4b5f641c38de28e43349469394fc8e3b18942f385950cd24df42d547018a3a18841d98aeb24c5183e245840d244904d66bf81348bb310e4bb845d7856618bcaa345d5864a3f522e8c32b08de1a64a0445cf8c06293a2a9c53d2351140621883110a4e114a215c2af2b410fc6b488ce8857f5e542948525190d09fe018908f063e4ee213ec63b01f909ee6659659190d0976374824b8dce0f92107c6d70d4249d20fcc63b26a9052e1fb80d307a213dc0a5873d0e721e9c38c83b9000a022a0f7c6e9031d07b606d920e83d34bcc91b94711835064e114829081eb15dc2a940f3896e130c5c640d785e20d8a038c50302bd01a601b8387237d002e1bd80688013472c54240038012354c00580032fea37f2004c0f30b7a07a400481931c05002670781e901e616f40388e0b0012385c70a96e100b6000c1fa83790cce03d413280c90816035c70687b705da5e720f4c0b303d245a46ff41e980e2382c70a8e0f06f20fd40718e03019602d405980f30b7a5b846fe9807048607b413e40f380e2382c70a96e11bfa03cc6ff85c303d202cc05a80cb01c6601c7018e0f04fa090c1fa837903db07b4a0e924283d301c47058e1501e637fc2e180091c2e5b846fe805b000607a407a8e0304b6092470780c91c1a0fd41bc841105da384c1a590bd108903d66ff80711c2a5b8402d800303fa07bc06480f51c1d07be70a81fd00e2382c2e180091c2e37f413082671c02381c8b090ef108107a60388e0b1c2a03cc6ff85c303265fdc701419380e2382c0048e171c2a5b846fe805b0006096c1248e0f01923834aec83f506f210441768e13069615dc8b887b7084a4b8c0c8c045219503ce00497551c2d01c60798e150012385c38e8e0300e2383c33380b3008607dc6ff81fd03221ee43b8842b041e37e20c8c0f31c2a002470b871d1c06383c33387a3081e37f40c883650e5a0db4bf788452fe637e20c8c2f105f2382470683851cb903ce0798e010012385c2e996e10016016c02181cd243200c2079c0091c2e1c747018e150bae37fc0fe85bd1c1e199c8b091750ede10ac6fc8043041d01c60048e170e3a380c2078e152dc237f402d8003019208fc132826104ce37fc7008e0703fa071403885bd03d645d43b797f7108101c66fe80091c2e099c703819704c2380403b871d1c0638541328dff03fa015c11f87a31c1e199c420876f0eda45d43f781e907e60fdc14e8e0d1c26))) (q (ReplayFast.packedGroup 6 0x457e29b91c2a2b3148c93651518b3a58728a7c6012a49452e17882fb08e144e62b99008a2571bdc8cd511f809a44e2125c53704961642038c1ab01de060c03842d985b21bb286ec50921b90986130925aa09b06949a247258c9e0d64aa8437f8e4a5f641bf837706e2376a392c725209a0e2c1c18de0a09b41341c88dd68e4b1c948275013a026407a883c1b7037e259a879c5230622130cbbd50ef89a2538c89f50bda9de1b0285dc5232f851e4626c8790a14f1acc26c86caa12f18d490d5065af4e03f27eac11d102d3cf608e8f3c9fa31bdc14683429f43105c7ca4f978a7a4bea7cacfd10616583a796c6b129ee4f4471cc26522d1385e21886a709861484894917d106220bc3df87c92f8204ac2404e158cca3e32709c3af23ca0eb2708c4e5255d383ea4d958d231d141e28384a49aa7189c6a94e0d837e13149ba4e0b8d4249ca704c6f9084535166a286ba9c0f4b7c35e4e058a4e56123ccc6a10f31380e08e84b31d19127e1ad86b50872127a700c0ff2635162e29c858a9bff0acc31487749bf312fc3b34dd985625c4a6aac2b10ee934ee29480ff29565f02633c6f50a6e1632392c72520c9308e21d95ad23cd2fae68a8d1d0c82346a5f0d7a51b85238e7c68f2302623742113c2b3010e14ac853822690e70c9ca044861899631c2427d38f17d62f8425e8c66904f013cbcf481589aa20262ab85888fd7559480547e98b3656f23f2c4a501da48323e6c5f32c891f2e7b18ef7026236c2131c1d1054e0ab413187ad83520b123d5c4e321e51e7e13a8fec8f3b10f4b73421f8766087c30a479188724a1c235804f067a00b4178920c8ebf0fd42134757896e50da33ec4ad0a0119c660f8c03096e2fca325c48f259d186633e86190362192c0c5884f031e03bc03e841102ae15bca4886f90ce6491c35a86710d3612142c8470d8bfa17ec60f467d8c96213c0c7806100b6008c32582670822196493886310c6619f41d5951c8cf7055c2b7467388225b12338d4630b1e010433880e48c9714cc29c94908c3306c486a807d0316446c29991788b2719cc33886ec8b03123c9f3457b8de6209a2a6c2b305622a822a5c6a12541151e6ed83d11bb10f5e7118f2c861b0c341eb8a32883748641b143fd803600ac08a43d7a6160c341848a22873704340839462869f013c8fb430da8e64c2a183c3ef0a620f2c1f3424d87fa4b72005c00b07ea1c3210dc04d00920632103c3112c4106e607895168367474cb6282a682d718ac3108d04811318d46ab408581de057a036ce3b07a63e62009c0470145001e297853b000e0214009816b00da0ecc67084d9195501b629d8007002605ac044846308ca14bc29a81b3199233dc26b8c1f082e33dc0db8c1f037201b41e341b999ee06dc7d0406d818a02d487a83c9005a007474f8f951f36057c051806d06ea35520d9c0850a76001c009816b0c42022429784650a6a139426c8cb317e6105c2558757196606dcb058d3b174505ae63184d9186d004e044853b0a5e14d425580131882312c21b8545036e2cdc88887cd0fd24a72009c5350a5e02140038089002605ac1d981b9036633da0dcc4e5180606ce2a281b7260905ae6118ce0802702143108475011214bcb0584650a6a145c255836d02d613c40098ccd082e06dc666829b054234ec5d440138c420ecc21b81b30a8a15342a58ced0b320d1c355801309fe051c5af811d09061f2c40595890c31046690c836680271aac1a3859911ce238c31087d30faa1e743e688011012120c30a86190232093453680670bf20e641cd85cb060e0c3420d8012836710dc93187d30fa21f343f3912b19da105c0db858082d7021404484630a7614bc29a85170dd21bac31084ab272a05acaa68ce9061606cc1eb83db0832020c0438cf515f62bac33a864f078e5d7c71c41b38b2e1eb43fb8fd10c0a29b20b5c417036e05ac6698597061629840338605073a567ca20416b87661514a759088810b001c04484630a7614bc29a86eb095633c462e8cdd1a36139426c8c190aca330c20b81b70a8a10dc2c087e90f9a44ac68793951a0a0c2c7cb4007811214bc29d85350a2e001c6788c5d19ba06dc04287e9106642cc5b840858956555c94e8c1909ae330a003c0890a5e582c29d8007010a06e425591290a6a14bc29d954d2c1602140db8c410d3a12ac41c88330fda4a7461b84d717b605ac62985970c3e574a0b5c53b0a5e582c28b816b0eea077cb134085876614bc2558a6116aa14bc1d985170c4214d429d954d036e1aa48599649106220e40d987f50fda334c2c185970c0654aa003c5350a5e14ec0448007010a1884b0585170956081c60184d719661a9cb24853505662bec0ef8ce92c7229b2103c52f0112001cb0585350a5e14ec04286210a2e1ba437584ab036e081c10d834f09ae151c1598ae903be2d3c65d8a590d5258e22a3c69d0eee4b64b2488091bf21a1c30a955b198d0d3e2558621069e11fe3548b2c87b328ac3018c0c869f145cb2482b3157e077c60696391455086e5fe84d71955081e0db86210a5e1a9c983820719a658e4530420783664f6a042cc4118962f6c26b8c37036e4c1a003c52f2c1614ec00380850c3e589c0ef8c52810b14d429d8c4b08c612ac0428c530b2e06e4ae940858a76145c375808502d649840dcc6a9166d05ae29d82b303be) (q (ReplayFast.packedGroup 6 0x4c748fc88cd023a3bdc6c381ff1e4147e627084db09560db402f805d00b642548fc93d3023a3bdca54c1ff1b0d4c7614786f9017e02bc2c282e5263a1bb29e9c4ab212a138426d836d00ba47e408e8f20a3f320e439888310f7e017445d94a92a0a47e49e9550582363c7c0cc813ea953017402d80fb1ae547e62b8805d00b64fa420091f8a52f0cac11b81e2a383150c5fc510b88624702857c5ed28413ea625993f89c07017400f8015023a03fc08a8e8c8b170a3c2c5885f00ba007c00a94a91186045407f8e029d6f016c03083ab2316008c00a94bf06865dba47fc2752a0922762979296911742bc75b428f80b602bc05f8875113a0a3c02f888b053225c402e93dd1ae204acaae81fd2e5123a688584e30d2e520a457c05d00b63ea244ec0bf113a02f405792d32b452276457863523be2272457c875111602fc057805f00b60a54aab81df053223a44b888af11fe180cab2d3dd2abb017402d812b026e365a457c0bf015e0a5444e85e3115e018402d84e70759556e9ee816d1ab1227643a889d00be016c47281bf27b9555e44e887504ea017c02d80bf015e0a54445805d053255366b893dcaa8f0fd41a455178bde545a8fcd42b0a9e1f748b891f9069210d422b48bf81fe22faaa1c0a5030d54aea558850a08f170482355259b0204bc6b650478b86411aa71c11129c5545e352861d0c82381aa83c6d72e3153f631c94b0a8ff11f478750f38c5643ca385c4b10e1614a4a7e518b80c2016c1d64ef19de23c72445c88b118a016c02e918b003e222c00a93ed022a03ec05f80bd28fe0b145f0547f856e224435486bf2d2e23628c5d5071211222ea8e9507113a030405e805d00b604d49f693d309ae138408888e5037e3b9c44588cd08fa15b49f4488b80ba23940df8ee700b604d425593d300be1f2c8c5947f225220e43f6888b10a211f489f518b823a0a7442a82b123155446088829aaa131ac43675507913a02fc05e805f00ba016c162951d218a239444881bf0f962f8414e8ee6a95314d4a5454ff8a6a161a334c61d0c8219a2a7ec4b127f153c629a97baa9df10ec84d547f8d4e1aa44454cfda8fe53bc67e8605182153be2fc85ed181551fe5148a750bd629f276bd47f1bda3b5c83354eb95d62bfaa3fd47f24a23792959c32b09ca1b2c37386e925654216bbf81e71b71207e2f690848cd71f3440f866aa9c714f423954df8d2a1a5c2729278a98f02d405254ab8a5203fcbe05491ac5653caa40d49908c2447a568cad115c212c456941d5a5564a9c0ea54778262373a744c6610cce3ffa604c52d0a6a112a57fce8915fe51dc604860d14e53a26a408c1b1d122a1aa40d47528ee17fc51450799f5a15e483c547386e65f22a38d05d20d60dbc83a51a7a34e0672008c57700211e7e304879ea8cf2c4c1368bc8880756442c4434d88060d32a2ac1d1054d3e8e1d9959680db01b47d1545384da09d4588544f8d3e1a84647544b80ee01cc03c8e4ca83b18d48ef424ba1ea092aa09c4e10a6a11ca9dbd08f08e14e8600384709feb11ec23c8ff4a72711dc78c538f847a1b9c2c84f398d36389622484470061385670a8f6a9c47130c52443d79c460f5c71283d51e714e1e25884c3149d4dd654389eb04e2285277dcbb91df62f1a9aac4110add4d16076918302494cce7d78f9f0b8a3da2941c5232b6545ae8b5858c988f4a0c4c58525188d461e34e9186a643102c1e2530b82ba48e622480f8a44f48dc8d3d239244d421e03a908680230fcc06d801122ad035612180d50002469a982c54517e54b4696889290bd2248a968c5ed0c062732868d2d121a141de83b93051f4d4c1e02a80571e054c162b99650a6030c3480d50778aea59420f4c1e920712d3682097391f8d2ce659c84b309962d3259ccb39097e2d027fcd0770cc63fe297fcca1098a33da97ec31922c1392e03b80731c950fae37a85370cfe0fac0709102a4ff531c292927ea5ef149c188953b10e14bceab590a0a2070faca2a83e49a07340c628862f1601340e316862b159912beb378b010c46340a1cbc4af22061e6c1cb50e38d3e438a971c4cf2bc119be20e866ea5bf130ca154d1f802e347a96ed5cb13911e4e0698792a5b31664b1d4d69826635a2968d6c128454ad6489860912d11e4e1e88792a54310e495c479387e61e4a949c5252a854a0e291852b137d49f64cf8525191149de7528d6d04023a6a93acea51f535cac7794f7b9ef63dcc3318fa89ef7199c3308f7aa4e700e40688792a4db187c62e51079d763df40958f14975f441c5d781b51379499629d92048e03151420b87009c0b18ac70252638a365efa003c53d000d495e20097faa4a30de4be6522f8a5e48ba927c51d24c51566296855889f7169c27d40958b4e0252921c52524a1366e0fd92fc87f70fec6cd400f879e003a2c5c6f90b15490637b8088a46f0fd497b52178c76449a89bc22f226d09260408248a41f14ec95a40cd8c66485a019c03301990d7e35a835ea40f102ca4551f389ae4a4a8e9c6f129bd472e29792649c5301cc71451c788725bd25fcc4b317f1470e02d971a8d031b5c34051c18c3e56728dfc61f2a1146de31796a0a3530abc92751a58c5655728c6c6b10bb90af606c82bca2fb18aca8851798a4e4cca13bc62904ed45ae2969598a2c704bcb6351618a625a7a2f2d2770bc9) (ReplayFast.packedGroup 6 0x54a404ead802a4eda747c0151e71389600a94909c2f005488f479d802a1e720dcc0150371380e00a94629bf70054b55439b802a0e6a6e6c01525a9368e00a973c84ff005413f4da1802a5e3a6cec01524d135ee00a93d49aef0054a794af9802a5d42537c0152dd9289600a950092b70054b2b4931802a4802084c0150211242600a96b092030054a3248f5802a4e2a477c01525ad239600a91c491b3005486a48d5802a445a467c01521ad233600a90b4918b005485c40c9802a0322018c0150061230e00a908e917f005484c48b78a021a0c85748b1a8b20252457c27511230ac40da82d290830ac4420486398362f6412f88631801223e498895b05662a72446d0c309f522263fd87c51f51221698986892c9121d6319912690db149c18890f30d0e1a249ad944090c7107482a485f9c0a532a42dc305282d2166354964890ab027ca03818d07625842428c62d0c3e2aea3cac4cb0f311dce3fb868f0b591d5e31297408e6b1aa48c347078c0617a451241d587660752348c08702f9178e2ff8a6e8b971b5460c404781524e1402384708b1700546fd456781f60a6a12fcbe704be302a2a3c1dd062513e643886830a010f0e5378a2686270054a5992810426389214fc637218d0a3e31990c684ef0c7c8a2416988fa489a092c015021a581202fc6f50ce90176076812480b7151c6af4015851e005415085e3116205a414780150de63cbc9bc805f00ba016c43687ca82d3224408e8015051e4de447a887500be0174a08411b8a4a4c42060c2e9062502fe25f8fd4817b1a14346931a815f1a34a4740a38862382a030c63723b9005600a8874804740847e185c52075008637482e4803f1be41724015aa3a02fc030858b11ca1d5c41c87ed0e6220c43df84b708ea008408d801509da007c44688890a6654aa00fc05d023a215478e40158a2e239406080bd015e0174011801f002a14ec29e852f01460f0c0af8859111a06dc89f811d1dde04fc70c8eeb1dc2160c231873502d1046e3ab88390fda20bc3e484b70a8a10dc89f91111c2e214429e8888817f018423a80210b16239406080bd00ba223c25c811d017e23542b385451e8613b42328e8e817f239425c84750a5e14cc46184ed1c06217a030c9090042145c2c588e5015e007c00a88cf1122134435490b3106220e43df87d10fda02fc2a18f352852135c8fc88c5023623642988533014622dc08a806110c5046e26892632816218c182853f116e45f447781df2812221413b8900817f134428b9109227e218c29f853d0a6622dc46288d90866502c1e784f880c306dc07f858326a6000a010c06100be0a3c02d9435002a008405f81e3046e0b6411482a6817f0a3c05f806103be1c1a030c0610236017c02d85cb053255944b840bf8dee4d62030c05b0236017c03083ab06560a7c74b85df018202fc32c45cb851e018402d80150042484494b83aa853f0a3c37b8015004250b40f1411b8b160a7c276858b053e1d3c08d805d00b6007c00a81151b250bbe6d08dcd0aee372214fc11b0b16239400f8015053e045414d82ef0b961a44a28805d00b604ac6c84691803e005408a86910ee6214407f88888ee7017c02d8d9d00ba3604147829d1b460b549ee46918aee3a3a2e5c2ef026e0bbc34885cb05dd1a4602f805d025a3b8a2e5c1ff115d0bbe08d829f003e005408a858b11ca017c02d85cb05de3ac474c85771d59172e6b68d7b0aee35da177c01f002a04540ff8ea502625c9a14fc58b018202f42b5844102362394466848d0d362424431801f002a04542a181b721de17dc30193d7117e166c42d411b9122046c147858b00be016ca1a829f05b208dc07e429f80ba017c02d87cb17c25df414e94a88237162c46684ed08ea12ac472836d00c2017c02e805b231650a44848891118a42543548521106220dc41788390f7e200c3b987ed23f21a4431f97592a4623d40f3829f0b962be47718f670b06367408d82ef025a1e5435f90f895f3017c02d8f0102622be2780c05f00ba3c042bb8efca3f350ec9a64691a12a20bc3b9883710061d6c41885210d5250a4030805f0d22079ca1388f48d231efc030805d053e58ec47a86b5095210bc8fc8454853f017c02d868f0d22115414f812b025a36728fcc05f00ba081409681371dc5462e2c588cd09da030405e856b090a0a3c0ab8ca7055a5a5c0c594b91d6f0b5c3764e7d8c6649c2177d2372a8e0bbc22948cd80ba016c09a858b11ca215426884c51185162e2c588cd15d60a3a466c58b051e1be405e801f002a2334b7c85350a72045475b93ed051e0b5415448cd8b160a3c37c801500424cfa383c0bf015e0a4c38348c9853247b47c9458b8b162242460c4cb01fe4bda45dc4330f311c1e02f805b2869162e2c58543231612ac26d84e112121aa484a882f0f92233c38388c490ab017402d885c8b1747e414786f910aa3cd445d858b119922ee79a805d00b6233c25f885d8532364a42ad1f90956136c2708e7d212a20c43df885d11760a3c37c971d10aa498c464852d0b192176255909510621efc08e885d00be017478182991de65574b93485d89c20a3c37c8609118252ac9ce885c9cfb136c466811d1cf93a0607f8e809cfb1384461828f0df202f4057805d003e0054b8e858d10be0454b7c853701fe028c73e51f980be017402d918b09b6)))) (q (q (ReplayFast.packedGroup 6 0x25fcbc48abe90a3214455c8623180d471e31d92029c4b166c35a843909aa471c95083231c4945ceac8858c8c0f50f430344218b36576220ac583084210548b9543dac560f62a07d447281e50f46eb560dac1a37241c0901eab4703bc95644518dea14d49ac43d9ab460f6422886312dee166cbe3963906c658ecb1b865124b558ee1b19550ac73193cb7155a38dee0f6431896e10cea193c328925b054e0b0c46a96cc930f26bc28e8986a7f30acc5514c3b8a3e30ea6bbc2a312b511462288d772183568c60e4d7788a2181a529c637224d181e303860d1511255654b82b312a922162948527131511461ec81df08a229343068be888a3132c1ec84512cc62214447860d2add22161ec8d772b820c14b3188850c1a4302442ce95225220c43df88850a5224aa442c8850d1a114a442c88527f2278c3118a52ac6f0a9c87e81a92d2958ce15982b113b958b6b3b89ecac4b14a429089c288a31144b128be8ac57077c1ec562587b21144ae083052cc65894860cbf30e1625fa582c0c305864922228d6250dee0f64ae080510d7218c486081db08a22c14b1591dd06760bc427781c8ac571bdc27481c90ba619d2b14c33b05e20722228d17f08a207c2b12c3d91aef570435a80510b365b840ed82f51aed588636a91848bbb380c2ee43618c9e0d842ef561d81da5f82b08c46f1d5a14d4278560f8b6e5572190c3212f355816a4c8114992729142fb8c9294f729ec2fb85ef21195786024804d031d2c162cd93d105e2586253dcb0514f55676ace86090bee2efaab2c63110e60c9c2ce9564abb30cc4bcd55d38b3a10f488246398c72491a582c61d0c522c12ae5c6d51a1d3216ae58c850a4630aaae5c5212d1d56f636a8d18ab6f132c2688c84ab6710fc46655a38c1228aa522ca450bde29222acc4db245215641e24a3f899612fc51f54cb8bee2c1a711d5a31c4617bca658a649c47388c53455a38c1217dc67584c319255676ace8a12ab3f030c0588292ab3b17bc50855998daa2a12a1dc5f71a2543c687886090bee324c2908ceaa1e343c42f78a650a422912878ca690a422922846d08d13d1303e53f85ef151129ee6868623160d17d62fa86b921e2289c2fb8c0e8beb183430385f514f54e1e9c3943aab2f163c2ee558d9cc22862ac2c92b0bee273a9ead6f72dc216ec34c869527a91d0e36a880f2f2e58a212ac21504aa1d0aab7c92b0562285aab5d6e111ea36742dd4c8199da17dc536472d8e5a19d25c7c4cb09a232042fb8a4081e703cc5cd84b1171d55961f383072d9e56da89ec0a122da594a19ac335227a432aaaec45d0d35555eaa2823caa9f042c466552d842a095433f4ebd9b963af409b8f86aa5703b446652b186624ac4bb85523860e55e41f3459f8b3e4e2aa8ec54519d9430686096cca1a316748685505adae58daa80c4bf099631a2a79c2af056224f2a00c5272c910fae37a94010c6654b41f551a98a8a53ca167c4d1225220ec3c388390fda20c43a08833037e1a7429282b1227e160c8cc82cf07ee03740d2824522e646d438f862f010e46a439b950702fe03ac0a652eba5d65b029b1c1b705664d8aa76d6e129d953ce1589362a9db18d4472867ea997130c5224c05805e00740f14a23944630128a7c4d706ae4762602ca770bee33fa511c5e90c0629fa1f8c4d107e11dbe3b785e91d251c1e8a78707229e301451154b3851a19faa54c6f72dc2235422880c8a94314842938a30a66302c4998549191b219e2a47d3a108dd520621d869aa8c70cb4a3183aea8cb0cb41d7804108e5518e020846ea8a30ac4bcb5441aece0eaa0b5c16b18a531fe52686031921173e2e7943b0c065adc63f543b947e12dc52045cfaa9e12c426185cea8535a945815427aade32eaa08c6990b4211b49c5c113271518062b681ab0a250f661ec860d0c0229daa03c125031d500637a97ae82f30ac40da8178a7af471c9eb53eda94211b29ebc33d25414f5670b8470a7a7134c5f94861897e21829dbc4bf09a232ca991d3230bf6180c5444caf89a212fc65742278c5e089a9c5c10b00614d4e2968590a473055491c534da24e334299fc6d51a094c8e684860914ed4c761588f4aa16b06e4ade4e01888637ea5e8c0ef022925d65e890b512e91d5e49882a68e1b132c700447f981a3074386847f106e1d5c60c5311862216ca96bc1572d2e151c96ac1b125594a5e0ee8030a5030c14934c4d52541493e2969246a43b0accad052018a6e16428fcc09f0a7e062a8e2ce912802365a8c5c6f905c5215629f88548e1b30343868c1c88ff11fc35e517d88ca0a6a45ec8bd249d1c860438720a28b1a7c991511f8c5a465a88bcbd503ce2862888d09701f944262929186a1f3014446150f39dc243f2602c5f718091f3e3e784fe8fff1fcc3ff8616a1af10e46fd50d5918611b25e8c51f0a562f4285cc1b5289142d628e896ea1330a447b54e159c2a3e12847c471087e10f4810c1dd202b075c0184fd59a5a37327b3d0251cd640f48198f2102d2406a732c18f009608e2730ce651bcf379c1e883cf1cc1379e80a83d51cc5016e02d8de7079e0f546b14e659cca40a41e990169e73096c171418d8a7a027c0c68153243a07740eb827e9e6b53b485d4f0195fe40e2777d22b03113bae0d481889dc345540af4eb181c2029a40fd49b04da1ff43ae881e802b) (q (ReplayFast.packedGroup 6 0x4abc619449f89ae127a2d4cefb00024a0c21491b50996000463f86a918761b54ba789cb01fe1ae474b83d90b52425493786f9106220e41a087bf0e6206dc960913f08aa04fc65b8543085e045c35a91808b5303fc000909529d220c43df845508b61a34b24861b291216a49a6528380024a0a77dc00120da1ae477d8429236a132c2948c3b0daa0004b249129139620e407f81b514e61cc40a2820123314a0e2148529236b32343018a4893ef1a743ba8833286e592435489f6a25756f4b2443418682339a61dc0011a02180c540427384e646d24e5c0010c06187c5404923939617bc30489228497138419292af04960e9a4c3c9870a5630ea860c4410aae557a636c4bf099631b24e3c5310c760fbc1f2809d012e0efc4988da0885310a44e3502b8c6e4ac22f4cb650bd22daa733c5191309221644289990a4e2622442c5290a5630a20b4c88502d138f6490852b1465288e30e97369397249c2fb89ca93ff288c4ff4c7f96ca180c4ff4c2b897e2d225a5c4bf1695288e2fb8b6a8683180c5344169985614ac4cd4001838e0004511409389ae4a42000c001038e1ae4575883f07b2071c00080930c9e5b8469d81c707b2000431a867f0dd25b8457581dd03ae230c5fa941d0d720a8c04982170536488cbab938b06360eac03590cb26625d7c7c48f851c6a3dfc7c081691dcd024e57586b92dc2075caa8835527164da2000c00107b231fc0e3941706322bac35c96e103ae024a000c1c70002288a06ac2a71ace0b12000c3d90e4a0002049c2a32bb100060e38aeb03be16f463f81610c6a085c32f83d906da1ae4b7092d703ba0f841e380d5068202cc065828b012632640eb928314de0a8c1af84ed205e399c8158feb1f8638f40fe800081ab197cb7081dd1a76075c89580d52d2a4ab41aa85cf82a600c206ad14d03be16f410b836d0d7205448608d670b9e08bc0c38299230613b47e194351b9603547f5512b85520a9c0a89735019143061ad90c0868312ac2e786b506b60d02511c1df1445056e0ad96150a2131fe0e381df225631fa69dc8e50452359a63fd2dd18fe34eca13528383ae07c2895c1c703be288c0e383d90d721ad41ad8aeb05460a6c1fe81dd117e045407780ed02b312a4b0a92ac82431114090815901f1430635a96151ace084c45f84a9035a31d691582a8860f18c41938873297e45b42ce83068e875654613851d18e9071e0e396e92c6d19ce47a940887d719cc33c432f88664cd20e3c3d9038e58dc31897b9065e0fac82686f500be468c20895850b1212ac3a1459f899632420e3c1c707b258dc2cf84ab07b2071c19785d12b6255da640d4f327f2258a2e8c63323fa14ec19296a707de5d8cb00459fadc218c4b9696f70b3e17425c7d0c108e1071e5c781c6930358cc48982af121d1dbe4e78f4b1929071e0e3832f07b2288cac28c810a4a5594abb41c793021bdc19783d90ede18c49ac81c70a8207840ed90fd02ba55aa0e3c6f726b23f4431894bf0a6244ac33a9283160a071a4c0c32f25162604abb55cb82ba576aabbd5850e871d0c15997d28e87589cb2793430e8655dcae5563992220acc4ed5565aaca44f6024913c971f0cbc5c75637865e288ab16d53109414a2e37b83d90c6652fc33a91a30816288c941c32722da0f9a197c3d9065e53c494151278a7a2fd635a835b09ae10e43f28ff6946b044444e432f865e4a0c29c86f526b20cbc9418539146a12ac9454a358d7228d415191272dfe492251ac32f250614e41ec971d17ea150c04a8c7f284e28d45fc96b8ac572d7c2618b42abb3049414d55bb836206b425054a9a2fe177a941c0fd065d252e4a585250a562cc2826c74d133e149c4c7474d8a5214ac617432f865e145c1ec92832e46413431983252d4e0fbc3a683ab21ea10ec44e81130142488cab45283865e145c1ec92832c26260437a9358a5070cbc96e852918fd4136a788c430c06245e9418a310a4a245a1f8c2b120990cbe1f894a907b25704197863103b655ac35c90fd01de4da2a54c3d907e21c9431881db1fa25764a54504d855e2512202c40520992d8e5b18a930c3e2a525b1c6230c5a2d8a924d2490f5a43f21f8c3f10d720a8cadd55ed809a00c2addd50107e256ec14d90fd022651ac15381a92dfe0b12addc3f1224d50a63118d04a24f456c14d804d28d64b6c1534a11ab7657b21f8d2dd2852449c1ec94f1224e575caef8a11146a1aa41f89648a24f449ca14c2b32851576606182152bb1540614d91552fad449e51a86a90dee540430d95df2a26449cb16860301fe1afc6695501942228d41ec869d101e20c4b15950123be1bacb57928aaa031aa41469649095647641ad95010c0612fc52c562b942228d435483d922aa592425585cf0d6a0d6c90686992c435a3445f55dd8d6a0d6ca1185e0abb30b0c153494b9296148c4a749bdabf226f2ad9c311171554be36a8b70aa27577456a86231915541636a89d28f731ad43dc53d5970e14ac4b14341aa5e5a2417a8340946b280c3018b6894231b54a89933e87b30f64a8249e793ce28d453c89fd142218bcb1050c182164f523a1c69d22521d0c41843d9ac560f6255dc0c706c5181e29e81112dca56cc23643d98c0e0f648604aafabb22abc3108abaabb3188c3178bd6a88f25fc2958bdaa87b193c33c52a18a4a25fa55cc5cb1806) (ReplayFast.packedGroup 6 0xc6c9c588c32f61092e74a9186824b1a743ba91870fee1a1c35386a90b562d22057c46b015e11ca07bc35b0d6a10e43f29290815f10f49c540018afa077c00080af049600040578609181d02be1ec857d01ee0004b7080af024a03f4057c91b07b215f4057800112aa17bc61d8a7b13e6132c84a88310f7e247c4a094ab15c9247e00080af123b0acc4eb45ef800202bc48d857d07b2584c4fb895503c203dcb7086b90bde56dc0ed89f3212a248caed883109da051c3df87d1123e1b8c63b845501fe274463989b292370f642be80f700025b8448d891d024b1be4092491d81fa246e30483d90afa02bc00096390d52246c61d8a7b139628fc89488310f7e2474495491b815e0f642be81e101ee5b8435c85ef03b6248c27695db1236247e0ae88f500620d541d3491b939628fcb1c9095106220bc3df87c91236247615994ab13c5246e48f891b2d3224724e5c919056627822f7c1e12dc20cacb9086e70dd6076c756938b05320d540b4d785075503de2be81df000202bc58586b9054615f41ec96e10bde0a6c87e81e112b6041c0ab8d9d01ee5674157816881ef0c8418e80f68bdf1ae41ec8001015e2c2c6238457054615f437196e10bde18244e5829b21fa07844ad810702ae367418e832113ce03de07b8355189e0c0a623c57d03be02bc00080fd161720743049633121e0abc95a4ad99d123fe2565c5391f2603bc0c54a6589c23bec6fc4855860a2152511c9d105662c2a4fbc98b05662b2a4f9c99b05662b622bec0012645151e5dc8c8d027e50ac5028cd0827f06fc09f4429973a5f045c8413f8afa04fc2a1811d0a8e31a4a158ca4868326e41588baa815f0d04a9780af0c1217bc4fe83d9015e18241a08429000217bc5118a651876311cb0989f513e6149c53d89f6988f132c4fa4a65868202bc2f7860913fa2994623834108520f64b0981df2c5602bc2f7860914461a744fc89f32d6606dc07e8910989f0f1ca20840b0bbd311e21483d9065602bc2f7860914460d04b70869d0f3a27e448889fd09a206dcb0995992d6627ca53cc53517e909ae268826a922f16841aa8319088e418a1a0c341085310a4057485989b64302214c6090bf629da1a0c0af0c12566442c83d906825c8437597b50656584c05785ef0c12288c21496e103c21e740ed88c31a1a12ac48b860913ed216642c8a65815e1824acc485987b20d04b0980af0c1210a442c94a11482148c516485987b202bc2f78609144610a442c49238f7259ecb3e48598d3a203c4188859099642cc5204341815e18242f78a790daa0f640008a230852299435496e109a20d04b24832b0a4a1e744914a238c3a29e4b098a228bd348acb16442988520f642f48c3badc20cacbd9934f0216291621e88cc8bd302bc30489cb2b3217a24e5c60900020f6451f8a7b099629122f4c0af0c120f6442c85e92c2629342938a3c8bd318240008c0e868343c47119648849750ec54440af80020f64057824b18aa272c2f4912723660d024e5c6a906833154057824b0a7a00041ec96e102220d04a448829064a423a1a0c3d9000202bc12589cb18aa14f40888ff7195e49bc61d83410daa59249ed8519189e0c9444e8c4698ab5b84057824b07b20cac3cec1110f3a4ee24e5c24b015e0f6435c8456890737e45d0445789c2382441f439b805a049a125c0af00025b8435c824b236a3a5c63f8c3b0d521b54265839b0682148485984832c92186c41489cb013e499c2178431086649bc66896d903ba37ea1cdc0af00021ae474b83d92dc2115c93784db06b620148ec80df0b1e3e4c1cd9532890730ec36a800118fe1aa4a449401189d115e00084cb18fe0f64057909510721cc441787c910621efc35486b90862047424084830a860d14b8e82a3053603ec22b949f0281311e668860314b9092e057824b2cbd29ee26d967d06b6163c8ec4797abc20a5e11a82968497000483683d90496584c2cd96e10d7210a40f095bd0f2e0a8c14d81db216a31b4b248c610a4e327a4ffc4ab08451e5e05786f900025b841ec81250497000464989ff14f6132c35486d50852092c8789648849729ec36a800113fe1aa426580af07b25b8435c84292c92149c12583272f3618dc2ce91dd1aed049629c924703b607840ef85392c2616e4092818901ee2f7c3cb40f781ee2e3c46641258532363c092928504b20a4c071835507551e5e29c8f930312029403580b1016a5c741d5856f0f2e329a5c7c02f05f622fa125ca390bee31520b4d4cb13d102be12580af00020f6419581db03c25b84461934f171e343426b91b3095610a40b496490daa29ea5c7c517188e18dc5c74d0d865611bc93c859d271529ee0008a810bee34320b4c3d906560784b7081db11864d3c21480010b36584c93c8c47095644aa057c24b085200041ec906d015e266c4e8892309961b54b0981692c9102be000906d049610a453d8c930a52132c07f974f015e44a253dc24b085200041ec961314f616a46364a7b800205a4836912a8b531ee471c967c885300041ec842903be29ea214d61303be2b22057c0af1061092e00084290b5246040008c3b0d723a5c1ec869d0a6a2fd4937909d10625e5c1258c4f9472180c627526f94aa180c65b5181800231fc61d86d50d520d0429284d12c92272c6844efb824e5d5c21f948299535d4c1704c339952))) (q (ReplayFast.packedGroup 6 0x2edc2178e8524521ad414d815d2762385a475c4150e86151c09f800111d61aa435d883b0f0e342453b89af84ea22444e4495d92265e5c50347438e8643c44ae841500021aa435d883b0f0e1ae4151829b135e041c0868a7704ea0b3415b82a7039a2814a35474392ba449c20a86a92dc226bcbc5874302ae4b5c87e49af8d720a8c14d80fb224e10542a380010d521aec41887bf0dc63244a1597c119763194669495d882a04fc68448eb941e1ae415188eb173a299408e847f1e42019cbb28dce91d7135481c45478d720004151854718ee2b52434c2b1059d219ebe78f8a8a8f1ae41518001107e30ec07e86b9000204fc41f886721e20a8c20a85470a7e5c2ca0b831903ae57622a3c6b90546521c2a386fd18a6107467445478d521aec41c87ed0e6220c43df8c8511d6339c2a3829a90cf43c409f800101fa1aa435d88390fda560c5398a63037e42ec51981f98a7e027c0ee96df282e07e40eb8a248e8311fc0338d7f1b9d06969d693a3031d04fe35c82a3027e1d040ef81a50ba318c495e8964834b25742e8813f0e82077c00089af034a1aa435d883b0f0e20e439886b9054606d48c78afb157e159c97141a58562197c35486bb10761e1c41c87ed10625f3c9d482d3137a27944338869034926f636a869d0c465e2453649af8e82257435c82a30002270c0df8f8a92bb04fc3a081df12ba1ae4151896492bb000409f87410ba2077c22886b9054630ec35c82a312da1aa435d8831132e20dc3ad86d5135e188c15982cf16fa019c4de895d2d4526f619895c1040a079c5d649af954206dc7c549978daa1a744898a0d170627722e8c6b9054604fc3a081df0c62000481c85d1132e1ae4151975d1f15174635c82a3000204fc81c81df0c6217444cbc6f523be136c8cd915b2db65b3c77797e728ee3e2a2e8c13f0d720a8c3a081df00023e2cbe785d112cb0a6c87e81e117a11746b9185d103c2525405494851cd625945524841a68e13549d18dca8e83598c09f469182a63bac956413f8d720a8c20a813f10822bb464080010d521aec41d878710621d0436a829b199643f402680fb158e051ca3582a7056e1a4439a89bd29ea38f2348cc8112c62a8c9ea8691170d210609f80010d521ae420a86bb10621efc151863522562bb495e869d0536515c66581dd01f614b408a80ef05520adc420942b135e2066158881890831b544cb95a51082309a576c001082a04fc5765181a29a5152895c6350d521aec41887bf12c62bb437a92bd1722498c5d3852d28592bb635c82a315ab26e47c5413f8d72105436a82a321e204fc07e951100021aa435d88310f7e0a6c55a8ccb21fa03ec30d81570e86461456a942b15d904fe20a800121e2449c35c82a303ba0a6c0eb8107140a04fa61dc4f320712816a0b8a2503f104fe35c82a3053603ec31a83e10d521aec41c87ed0e6220c43df813f140a3244a158cd2827f0a6c08380fb0d7213b40938f1d2b0230ecbe0813ea24f1ae441f50f1977a10560008c76859f1494b5141a5848a06d4b888525059e069420a50d181fe27424e2c0010d521aec41d87871a322c3c85c89d2817b03fc29480bd1e9526264c489c49553188c30e8aa8a183147c28e898e9aab18746aa50b58ca640ea2a3c0fb0a8d1d364cf8ccb0e99427639a8809130d425667c8347180d418e08e8ebc9ff34b3cba982a89f570ac415789349ddf31fc7904ebd9e8a399ebab9765123d37e609b8faa995f32bcbb28df89c4f04a496797570162550a657cdf92eae3af25d5c2b1055e24b25c1c6232f112d26abd86d5153e257c5ce8b492f124874bcb8b9b0a3e2e0c27092af1731260e733898297272e4c4074947995e251a4dfc969037e26fa4dcc9b9036a54845d54cfd8b36434223fc6b908fd0636088818c8627389c189486d898621b2446c53f11191c1e3838cfc83db1a140f640f587ee03d2711c0db1c45070606d81c08f3b4d243ce4607a692181a190c59d06413a8634e944e9d131484a8d427b84f63a823c8c6b30f21081e31582068baf14ac2eb4db78a4236da5c6c61d29f12be6b708af8843f188410f400b86f6002a437c6d5171907b636c886e833f06640f640f5833203d20a5c19f0295388e1fa91fa838306640e04da1ac7a5cea6bbc527237d3436b1e8da099a35d5c77749b992c606fc4dc4caf837e253a652d7571e41324e80d902506de40ca646c2b315ad31febab829a98ef1aa4ac14aa7954e12fc5a4454d8a9a25825a4ca9f0566257a09fd6e1195a04fc5a440bf836e02fa553c2af056212fc49b43f187e225b41598aac92cf31dc55382b312cd31de15782b1127d2626000898910be2662636c9c905622ef2635c319218d31a608a802d01de4fc496a8da096a32d441814c5583ba57da623c6b506b610e426b920c987b0f649a74c3bab02149c599811d1861303e8268a0526312e4e665944696172e4cba7896894f70a6475649f7adc20a6c08590d693e704b47a247798ef211046fd49e7992214a44e449e38532573c2d949e199e2148464d4901adc224024e5d7930a32147c4e149bd903224f24d9cb3d0a422d5a4aac73516ad247e76d8fab026e37c23a7c4ab0b221d3a48dc99f21722b722f7c11d18d515f62be89b10a3a26222bec51f0a5630f2092c001060a0c94092894b18861aa497695f9137a14ac62243d9865a) (q (ReplayFast.packedGroup 6 0x134c25f85d10002077c60186a90daa0d0435f91fd2a821cd428b8c432b9a4bea35fc2cd19590d06370927b068117460ef84828b5b218409f4483827e132c35c883f192210a600084158d520b3630f927a84e72e6cbda8b7c82e34a04976413f827e2dc409f80010d521aec41d878704e610a44b38171059a0adc35c82a3090610542e889c4882b09cc09f80010d720a8c20a44838d720a8c14d82a7009a51aa166c00110320b34492826d127d10a60b882730d5204fc35c82a300025b8414d81df03ba03ec214811501de0aa415b88191332262435f8483136110a635c82a3027e09cc0b8829b01f607740eb81df23025b840008429118616b45428c3d0e8116b600086a90d7620ec3c388390e622ebc4338817028a3d8c0fd829d05a1120e2988c68885318d495e8415975e3e2a139c6b9054609cca88841502e2000435486bb10761e1c09f80fd23020a6c87e93ef01f648ac0ab829108520abc2d6848304da50e22d6ca470d7e296a214cad70d7e2bba20ac2730d5204fc35c82a32a2210a420a4483a9ea592c1664429812a0a6c87e80fb02ae1afc6674415812a322a139c1df027e05c435c82a304e610a48938483193610542d686251a0916b609f82731a3110565428d0500021aa404f863b082a1aec41887f50b5a027c31d96e103ae57642d98c6b061e11fa2d6c0010d521aec41d878710621fd44708cef11be09d437e9199059a381c1fc82b9282e3f5c182877d28421932241c0010d521aec41d878710661a74a44848314e23134680950704ea333c2d682cc8907000435486bb1062326c7028c5c84e704fc0b8863528b210a489382731a0a18ac62e809f090633c400093ab1d120adc219969719b909ce8938429027e516431a865f02e200043548273013e120c20a8cf0890704fc64d427380021aa435d88330d3a1d0c1398c4d19ca541c9d585ad199d09ce00086a90d7620ec3c388390fda20c42418e05188a22d445981bf2756383429082d30b060aec15c83f7273609ca3a1c0010d3a30a46419507275631e42d6c2b72d2d120e5238e05146d10a635c82a3027e000435486bb10621fd437086e3224e5b8414d80fb19364b5c21486bf0b5a333a214c8310f7e04fc3478455193510566db868d1d1105c65e2813f827e00040b8879f10061b0441d8787082a280c214826d11222562214c92d115e2a5a20ac00110061b0441d8787027e05c43cf86b90546120c20a842904da463c44885d1128d10a6000813f02e21e7c40186b90546120c20a86c110721cc44188bab0d3a24b40da9797151e259443d853b066207840ed8ead271603ec2ce81452e5a019c54644158c620004360883117561b544ed8623082a4af4214448380021b0441d878716c6120c420826d0e8622444a84841aa922a4a3cfc171027e1ae415180011006280c42082910f3e09b47f6479f8f3e2a5a420c8412cc62d8a420d6e90daa0004a888a9b055e1d0cb5189b3167a149c6658b32900704fc58f47438c465522241d54913f510a64fa931d122110564fc82cf122105c60ef8001027e1b0441887f5284a2da209fc429082a04fc00086b90546120c0b8874312ca0a4435486bb10761e1c35c82a31006210413a88911fd613544a294f5056e460414d975726ed210635486bb10761e1c49581b5289227b2401c6b905460a4430e86d50f3e1aa435d883b0f0e5f3ca24890f10d227920b8c4830852105409f80010d720a8c3a1896505221aa435d88390e6220dc401883110661ae4151869d1082220443587cd11d625b444d86a910fa2a747128067153e04740a0814302de05c4bc5486b8daa21ac48989dd2c6637fc4ae851f0c6e0cc450581db113a45849c5488189c240e2420c2910d521aec418899710823fb47c5826f036e2a82420c89b125d120e21484150d720a8c3a189651082120c214813f0e860a4420a80010d521aec41d8787106e1d6c35c82a311022a2444c9467112122664bd894100ce5b42440c53509c25ed47f58a6512422952420c483085204fc00085470d7220761518f8a8acf166cbe34483885204fc3a1881d082a000435486bb10721cc436a896915520b3c5d88b0b14261ae4151848316fe019c4208ba1023a159c0a044838a6a1384bda8efb0905151e0da89be885304fc35c82a30852151c3a182910f3e04fc3a182910852151c00086b905463fb413889ec8a8f10a48938415027e1ae415187431132151c440859b120a23140f0882d1bf5220614880011fda09b44408b0712b652f4a424547800204fc89384290e86151c29c889905221ae415188a0924309b457248a199a23fb4790826d023a2b9244cc6d5149227a484691850a36493452e44298a8e449c20a813f00021aa435d883710061ae4151874305222f2450b87cd08522264475892104de22845c0895b00ce00740378dba92431ae4151887d12b600b400e8e0091d70a44552889b84de3fb244cc4db0b523fac1378aa488531ae444c889b09de3fac657842891370784b098e271fda3c84137811d153d22665cf889b154a04744ad826f07363c123a1c1df0829151eb2f8414885309bc54f4415827e1ae415185470e86105447580010d521aec41d878710621b542148d090c3a26bc521931d124110a600086a90d7620dc40188310f7e258c5c88bb9141e226407f92630a521f3422a8ba70852) (ReplayFast.packedGroup 6 0x1d0242bcd1b0542215c433c4ab219d215e15086f31e5e215c63f8f1d16e20474661485789ca0a84379829b009a045407794311b1d21565f590b48f332f143cc8d1b0956178a428ce6117ad1e665e283971a350e762948419073917be60b8d170c162a0a1cbcd190542433c60c82a10de61e641cb93790536119423385ef0dda08dc6bf9495286a20ac20f8a668bdf0a841cb86f30f320a6c23384650dda17bc0899379228635fc0f1802f06ce583464945ef8c6e35fc2f7882ba06637241c690168f330e5cb4e47738c4a1a841598dff0ee61e623f8c41f036e019c07f96dd0fe205122f7c41f083231121cbc2a1072e433a2f1c2a1219d0e5e150935f09c60e5c5b78c9713a2330460a90d10a5210c408e84550f8e1ccc0a0806715010e5e150935f09c631fc415839718522cfc5f285ef08323c6a1cbc2a126be5eac41584e3110a178c1cb884183be25921cbccf9189a32d460390950be2106418483968bc7169cac983390bc6406a415c4e30a6e20ac31b924690570a848ce95008f37179c2ca92f6873b0c2407f839d0f36116a1e5c5230a3a14ac4d641d9af6e0cc429d86372dca0fbc0248ead03b2028405a83cb221920664cf851f18f9202625f8cba9007200c295851d1271200e499851f15851e7e21d812505e6144a3a6c51f0a3a26122ebc3050bad1d0e5a1852912b11d060ed8eac8d2301fc03d931e8bb350aca0580fb10a9174629797b48b5b29bc34880308a9b0cc444e44838daa2e0a214d2c102de42ea20ac21306830ab46b38084866b0c844664171a82604fe0eb83d8824b10ecb348f9c81ef0cc43ce40f181e204fc2658c9b01ee04fc26884d301e233c460c9269060a14d48fe8a792f6a317468795351a0903de09f84bf198603c6078813f09962d0c0b8813f09a2134c25f80f1095600040928335068203dc29a97b5165903de2ec86d5129e2c9c4a58b3105620cac31080f7230e1a945ac434189a2134c25f86d5095625345928b4705620cac1f492b9168a1a6428f972d16961874125433596322c5c58d826b8a6a5ed2092c171027e134426984bf01e212ac0008b1f04d604945969269060a1a748fe8a792c9e1af4976883112a2514459941258daa2d5c4a78b27024a187c158851721c6461c18286a501ee2d62135c4d3097e12ac4a68b2504d614ac28f8b2f255e2d12135c2b11856187c36a824a82e304fc265912701e22d0a092cb57168e2c9c30f8bf525f620ac5ac40f181e205c409f8001099609ac092833515ba188c0008fab0daa1aa48c386bd10761e1c3a6891b193d0cd635486bd10761e1c26584d115a626540da918f148109ae09f84cb09a603c45f48001024a04fc0b880f109961aa407e8539090609ac56e86230daa0abc8c384ab0d72303c31b83272e120a8c19a895b04e70d4c1d4426b81e216b2092c13f09962e5c078c1710d521b5409f84ab00021ae425f84d309a2049413582730a6a03c42ec97b5155e20fc447881512ea461a078c13f02e212fc26984d1024a09ac00082730d521af441d878710621ae434e80f115660abc41f8973036a5e5ca248bcf19962fba078c13f02e212fc26984d1024a09ac00082730d521af441d8787106220cc36a84ab0d3a5ecc19592b907d21a64078843d2812449c55383410c46461c20a81b52f2e147ca248c32882b215c46643418daa2b7c49b8ae50a3e3552139c6a900021af441886d509561a7413985d92cca0d0455b8bd3055e03f4bcb897686830cacbda8f970a2e1cd415882af127509ce36a84ab00022b84b1782af0c460cac07e918707d2268c28f8ca284d7049409f84d109a612fc0b886a90daa12ac000826b0a6a09ccbda8b8084e71aa435c869d153e2dec19592b907d21a645cc940917421af4419883f12be147c6ff426b8daa000455082730c46145c29e854d230d049609f84d302e21aa436a84ab00021ae434e86bd10621fd441f812504d649a418292ab19020d044288b9308fd0d0664091fd2bbe20244c3880e84d7049435c813f107e1aa400083410d7a20ec3c38831097e05c455384290d3a2b8c4d281b52f2e51246188ccb196d049635c813f107e1aa400083410d7a20c426884d3097e05c434e812504d6214455c426b8daa00048fe95df04d63204621895484d71aa435e88310daa4bb418292fb0a2e10ac39a82b11275049636a813f09562b84b17826b13462a9c311842b0a3e04941f48ca2868304fc26884d3097e05c435484ab00021ae434e86bd10621fd41a0883f082a49a418292ab177910565a48b7a86832df45cd91fd22662e142a6979712c105c60ef8001027e05c42658415192105c60ef83410a6a04fc26987410d5200040b886bd10621fd41a0869d0ba20ac4bcb874324d247f418292ab18a51d0e09f84bf085232ea2e8c6a900021af441887f5027e0d0425f85d10daa12ac3a1879f24d247f4182953d255642723cfc001059a26923a1c6a900021af441887f5068217443a186e1027e12fc2e886a9000249ec4d2417183be0d0429a813f09a605c43a0d45708fd05c600086a90ba204fc25f834102e21af441887f50d3a1e7cbcb874124d247f418292ab170d1d0609f84bf0d522e7430f87408f3f000435e88310fea1b843a08743a4d20c149558c6c8e83000493d8b9c82e3257c0b88962868304fc1a086bf899659721a0c13f09a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7a2497c3e90bb725dc1cec6711236159483e428189e245f495f4021822e0e7486f8021280a07740eb8081057e0bcc46186f905d64aec11b87511296492c133892e80430e7401082890501008608b81d703ba020415f82f31186261c01042818502437ca8194a8873b2bac4ba81dd03be045c2ed839d0dce18ec3a8833d05e2252c4cb88b50bbe099cbf194fe932f25d42ed839d0dce07740ef863b12960cf41788997286a07245154997af5613c21cec01f022e261c14d898903ba075c0ef8997067a0bc40e4847f0ce20e724cbc469063e4cf49c545db92ea5a1c4cb40b98d2e10f4461892121ce02e432c85da932f25d400f897503ba075c08b8987132e01ec4618021804211aa4cbc23d03a22656a1a882b145526263799508930f2574278497583be045c1448237257625d414d897b846e08a423482d9054d25d608b937909e22bfc8b689751cc22f6c4bbc93f116758bc45949758a760fb24b9c9730b82170c81349739f7a16fc7e44969a066406c1ea8e6a92c7238cb9c87ca92bf3ef41bd8fc0928f251c6f8495d85421bcc17248a1ac2e19d2445d05d20aa0e4c6ee4255809e0cfa08bcd7f022d07c60e68254838f071c0fd888a838f3abc0968efe822f07c437b895d12be0a8427785e5022e0b8cba98d92822f257c15085e509de257408b858927ce364a08bc1f10512257c15085e509de25746c98117024e04a475e802d018a071c1b181c91141258611782ac92bf257463f8d7292bb07c414c940512af2594a804955809a438434d8e170b3a078a2f7c3e70c26379c88b4397a01a3c7c14e8fc483e335fc0f88bed072e178c2f78df120720a644a349518566274a2f7c0010bdd251e4a38eda929f57cc930439783e212ac1cb84ee929b4dcc19f494ba2fe453416f41f19afe07c24a3c12d1d7907c60f886b90bca13bc0008ff92d752506016801d022924fe6f8905d070e41d249dc001207124e6b708e8e926f031c12d9654925f16842ef9503060524b61149674924b078c149802f039e02d42c7965492434864873841a92372ff49828c029227357c6b2836f1ac12416a078ed691c312f452b40d7a51a072420680d691bf1a6434b962082eb4f740ba8d58913707c4161889b0a6a237c6bf88e1120a243c76b49118c7a57941f3490f853211c48a586970d320d9c1b19619018e45a2482d6e115fe076c0f08a7a91c314d437c88e105e20d8c475c40d0b19238637c85350dda16e429a8d7f0df21bb447088eb214a08ec11b8d1f0b1a039417188d9229a177a475c0510a6a1be48eb85df0b1a362479c97e291c335fc37c88e1214a1adc62a48e180a2072422e81e30d6e438246fcd7f11361be442b88df105720ac4708393070a3712470cdcf070e406a46fc2f106c61034a7f88b588ce0a6a44dc89b1167133c25e8cb08c2740d481486131fc9226e2788d7f113622cc815947528d237c2459d08328d237a244dccf313aa2a1c0db80671b55219e56c90811ffa199483a42c38542219c1614759818e226a161c6f305421d6416186cf0d62194c81d8827a8fa3072161c76705424de43298c1d28fa2fcc2bd82a10de631fc791829b05860b0423292bf1166209c44d48b38ada40fc1b488af88fa409a44dc0b526c91d9e27185e28eb30a8486782a10ece4de43ac857a90af58346e7903306f640923acc6f3054231fc14d82c308be119423392bf0eb2209e11b82e48eb335fc32990fd010a1d6442b47678af60a849bc82a10ece0a6c8a68d7f08ca4afc11b943515111d9e150829b21fa2c146bf845f08ca119c042882b24a2404c3acd0df25961432175c5a10b460afe9c5829a83e3335415f81f109de0bac5f8897d17ce03fc3ac889b1656047414c8e8c8eb313bc1cecbf118fe1d9c59542eb857e07c427782eb0eb2328444d8cc9073a0474413489ba7ce1622413ca8b224a4e8c74680ff13b10e76030839c8eb313bca3a88271cce1d62440c11d14ad0e76500860b07391d66a3a8f450eb20474440475992ae1d645b3439d92ae28041ce8b34911f28ec1d98a5e910326a43ac8cb8904f13bc637906316810bae15f81f113aa331464e80ff26de1f1c3998b73150e0474033814083e30a840f8882726f2194ca3e90410536013408a802d06ce409c6bf94951ba20bac7e4482783e20a8463f9379219e194c14d8d7f009a0454016836710ae0cec030882690af407442b864110fb32fc08e8b6c90af3c8478b83731e311fc620c8f94873b019c1ce47598a5203fc3ac41f1983a1be464f81f1134e14a407f8a550fe232dc30287588fe30a844204759861e54ec98141f193ae327c1508c7f0a524dbc3e1875b0af60b9414d825907fa4e8c0f887cb0eb24de432988e315121704033940316d51d6615082e504d21d644208856857f213c44082a1111e228415f889b10fa27643f88a8a9143213c5f8897d17ce300459581b726de03fcab1487d938229ac43e936f01fe019c3e3873302810afe15f899d190e06dc6438c6f1682292c20f8bf6913732c44d487f114ad223e4278a87183633cc4ea8cc5193a019c0db80ff2ace4dba440c881183e223c44084eb109e40bc20f8cf6913333dc0db89d8911f3474440c4eb219d21f608e8b5c90f7105c62f4857949229ccacd8a548f332f1442b879890d70a6c02690c890d34f3cb4c474186560784b9086eb0532) (ReplayFast.packedGroup 6 0x24ec1f54155866e0074a7185e52dc207a414c845d0a7e018419a814f031204a40aa839c88bb007419b829903c2077ca7185e503d203347048e2708a3251c00083eb97e22cac08b8f3c873b159448d8def1e8604b476c4337803a538c19b86f9096a07a406685ee866f0074704801d20ca0074704801d29c61794066828583d211fc43141e9911607a41c283871be107a66f4838d20e9045e60d8bd9083a3002066c01d0dee033408b81e905420a14318951129625a6a142c0cd003a045c0f48a2129460ce20f4c01d09de13c4aeb966328b255b20bac53d0a7e0ce208bc0cd0dee007408b966302ea044419b846c82eb0074b3180cd0dee481419c4117819a007429e853f2cc60ce2066c01d022e05d40f480cd05424de4a8892cb2e3a13aa066d0df003a13bc27893490222452c066908f1f265784a63836283d305d408b801d073a0a849bc951109d6446c00f9285280a0a341428c7f03ee539c46c81b112121024665829b21fa0a940c081e8873b1bdc00e84ef09e2598c9a4811127723e4c84786970d3210f4af092650dda475ca7382392c320fac1714175803a2bac70480fc822f007429e853909d60074b318aeb0bc6007429e8539109e14fc29986eb0dee301445093b30aca213c1ce891b20b637bc8c0830d004307fc7ee401d9afe045c00e86f702ea00842319359022e05d400e86f715d64994ab6402182ea01440108299003a1bdc08b845108da10f49329359067911460108299022e4a6c0ba801d0dee0a8437585350a7611440ed832303be22849c281c911351146575956c82eb0084b7081170532114429a8471211e05d2228c0210532007437b82a1022e13c49e2846f08e61a6437594091142237c4974337887a0144932833c82eb43f458294ee805f2204501401d80420a8400e802b024e00bc0ed829903ae072c0e6847f157a0a9c5148c1b04de0b54aa6402f822e008400e802f03b60a640e781cb066e47a429d817508da1a5cb0c875082eb045c00e81db066e47a429d802105422bfc0eb84ab08ba20ac870861b07c6114435186bb10621fd44f18a770d6e13c40e581cf003624940ba433780420a8400e81db15fe0a6408b833708e624fc29a8670866f045c01082a10f31007601082a1066e0a6400e8aff08fe3fe45958bf1023a471200ec11700425b8400e833700a2230c14c82a10662077c2dc80a91056520c94d889b8ce2251c2b2891b1bde39d444d8a1913be021c48a489b840207fc7fd91891fb90cde08b8021003a5b8419b80510532230c44d846d0a76427c0e4489b822e0084b70801d00a2230c23182a1066e2bfc415861b03c618ec62a86a30956114435d88310fea278c41b875b09e21be48f6823714ee05d40f2820580ce081219bc3370002114219bc01d022e008419183372dc24e2c2dc88c3054220aca418671128d20ae01082a1022e13c423192468f573cfc1c38f328bb714ac90e428f9b2e0a746dc401d80425b841508117053222741478019003a078457f87ab08de11cc60485da8f57008415081172dc20a6414781e109e214d448788b28f3313c429a890f1209184e8b9829288a30b1c44d8798851f230cb0840219afe008206bc08105e60afa05cc95f1b61008608b80b90df2008445a8d2e804302e437c80d7022e14d4010828f07d24d6414fcb0521e50a3e06b80b900421be408b853505360a0408581132dc2138c22f882b08a20b94142925b051e1be44a581e3039e25542c986130d6d035e08b829f2dc224dc010811701720a7c02888b50a6a1be44a5829b03c611840e787ab21c2035c23f86b714522494a1a429f822e02e437c80210536042c140829f257210f4b7088cd25721a5c37c86cf0a6a238214fc117017214d414d845f09c6008437c8281129623840ed829f248e16d4a5a4851a91a214214fc02101721be44b181170a6a238414f859b0d3620ac30985d312ea540c12d826705bd25d6181958d057e4c5ca1a4613a4962144a4686131bce00045ec4963842a02cc06180c715f12386923863d07ce437c459c9050bdf11fc60f43678ca62414413936120810a068b682e4817302e408b86f724ca0084140956d26b211a414d42818172045c37b828109e2008414d88b3022657048eb81e328d6301401381cf2c321a5c23586eb0cfe19d4146864f0ead0b0e028833c8503433c05c93790042045c9b3869518fe525414d846708ca5024602895d26f20d9c482859329ba25cc60941e9920a21449bf89630bde2ca205cc2c3022e0a0405c88b312ea19c40f448b3925e076cae988e08173045c16189890ce202e4459897583b60c8c470d6e1057d22ce4c48f008ce322cc33840b992ea0b0c01081170536044c08588e103b6166c05c910491c3045c14d811307d2262457f91d7073a50d4470903892eb008408b931705d625d40288925126f076c19182be924b078c8eb802f126e24924bac11700424c5c17582c313120fa414d811312ea076c461910492eb2bfc0f191d7073a24140178abb12491d4644181c8858713c4140c6b9022e0b1c161879880432bac08b82810042077c3d592bb046e1d448a49435145623840f48117116a2652470c4d311c10a06a02802103be045c14089870bc624bc3838883039219c43298827210124be2f18707125d0a0608b81df004208dc14085e30e0e24bc44181c90ce2)) (q (ReplayFast.packedGroup 6 0x7427984c103c2076c1ce81550bdd02461f5839505422bfc054809102ea0ce4696801d066e04448f496e108ea063c0c480992456373411d90d7091a3adca4a80dd83d203721f5d56d01210e56054809102ea1bdca16956c812302a4150801d072a0f7c27985390df2462c2c68581090a1234282809115fe0a64309409181520e54150801d07be13cc8c586f90a721634242848d0aba516405496e1003a0b04498930901ca054c0488dfb2b7d0f7e21c9414872b02a4150801d22663824260828515d603f20a5c0eb02950e2617891bb06ca19d4b1840a981520cfe16a82d7925a0a9a147c2b3010e590a0d0c55f0aba235206ecdd51b8235f46f68d97051e37cc12280dd034203a41fb889322cd0756028894c820b0bc487440a981520a64b7082a1003a04140f081db0c6e4a54030839d09e61304a4a96cb123e4a542fa82d726c20e4c0ea42d79af236fc6da81fd149603fc494410581520a64150810505c61be416b943f09e6014418f833f03ae36841c4438b9f4e0dec7cf4389820a0a6415082e30dee2bfc17b433f803a041417186f905420b5c279843901520a64a1f80510dee2bfc0f190e1092a0bdea3c81e983d249d216bc2a1020a0b8c37b8aff0df202a414c801d283e130448f41979bf23b6a082c0a905325b84150801d05ae065c9a3853719964294082915524021634245848d2c0e373448241e9826e04c4748419785ae02a414c96e1054200740cb943f09e6118c028920324ca430c0f183e307be4554b0381cf01ca435cbea8653082624c20cbc2d701520a64150801d283e065c00c802d22aa0cfc31d867f02aa04120cbc2a10152007414c941f0982065a0eaced5026e3e920aac3eb03d20e541c4838f1bb504168c0872881530e2c0ed81df015248acaed40a98716077c00e82a10532041437c82e3229a078405496e103b60e74b66934708ba18640ea8491242a055400082f7151505560aa87ab1b2d075600e81050716077c0f080a92dc2076c1ce82a105321be4171914d2d9a117407290fb268e241488081d5126118662c492eb03910bde30c82f68717041437c82e3229a0a6400e934705420ce43a58aeb15fe1ca41c5890503d2124c309474b8532007408293470df20b8c8a696e105424554aac91770e962bfc309474b8df20b8c33f86eb0cf2039446c858c8c270ce40a78613061905560aa814f2e560e1c6be472981ee11fc4b88be701fe25f230cd55b12e11276bea85e083ab03142ae916a820b0a8408284f309820a640ea849d03c25b342f7962903d117be9b0891e893b1c1c48f41d5adc200740ea847183c211460ed839d8b3607020eac2a1020a13cc2608299050a2bac8aa84c109e61bdc1718197a2ee364a082c01d08720a64b7082a103aa07840ef80a90ace52541ce84510b7216dc191869b119a039c22e810505c61ba494397d5092a065a082c2a103aa077c00e81e10152159ca4a839d087211442db845d2dc20c8c46680e70d3616e42268299058e3adc23181c9093a12646c980cd12e204ec082445d8ca6209c5159361200237dc0fd8fe288a3007414c929108724e821ced6cd03a90bde2fc89cc83ab0a64150801d05ee5254383845103ae077422e83051a5a0cf462a8a2505e211c42f7848d239612540ea97ad0739184e4b88d6f27b917be94d81c903ab209c23f8c0b17f6305c0ea8bd888e31bdc31a867e88bb10e494884710dd61ba433f841709225f5490c85a488a3525421c956d180a57fc94886eb0dd219fc20b84912faa43842d242f7803a5b8435a82f71a5a47a46e642f78532007421c84710d6a001c237869b00a20bda142c339050907064168e010061065ea4a844d05320a8400e8475058e0724246846324e23adc0cb8067052e0e742fa838114d624a40db8f9a832f041414b81971bc210046f5410592e235649ee816d00720414394874b025636540e08d90832f0a5c1ce8da91ba636f46f08db3032e4f3220fced31d9a3b2a20bc707120a11fc07b8b2b022e596c60843eb83d20e2e1f5838b070637b21f5cddf0722415a1cec155052f0a5c20b841f14710a5e5348419146105566f68e8b1f4d053e7cc8ddf02623cca07bc47f1451033626984cf14d500766bf801d019a053c07b82a12a2213ac942801f04b2055411a964082ab0074066814f01ee055437982a12a2213ac63f853f250a163430c9379259a215c41388e282ab007407b82a102aa0a5c00f85390f2e3e4a14bc01d021a03dc0aa82a1250a007c12c85390de6033414b818b0dda08dc0ab861282ab007407b82a1029e544427540f7829e007407b951109dd03de0a7801d09de055407b801d029e13bc0aa84f102224b1429e8f93019a4c9c1f1890f120a11fc27d8c0a82ab00740a784ef022213c47c986f90a7a05543ce81df03c202942dc858d016202d46ab856e82ab00740a784ef022214f42788f930df25b840aa91ed2ad90556088853d113a423caf091730149053e2f1814f18fe04d20a7c01d1c120a64b70801d02aa14fc0668671073a0cd40a781291b250e763388aff128d05561f5801d02aa0cdc30380cd00a217942dc93272c524404093839c87d700740aa83370c0e033402885e50b724c9cb1491010532049c228433782ea0ce468f91e9022243e42364155866e0074a7185e5019a05547048c7f2dc2256c19081e9073b) (q (ReplayFast.packedGroup 6 0x250412a4371822609e216dc0c72a3d09fe13f82db1a0d0d9e3bb854b26261fe4227435d8b422d42066c0cd19d90d3e158894285d70d3cae882eb20ae0ddc828434fa8e251cc82a8379209d0bae1c1837120cd0b6e312862b18bd0a5e14b82db191d0b7639a8b6885b70c241878c50852f0c2c1878c2c822f420c08b42938dd21b3a142c50f0a2a1bacabc97fe85030acc157896a84ff189c3128c5084f3230c61e425d8a4a30e211cc69f04f10756915919f055106e65f5903e8343464c6694197807e062a086c64119fd03de25d850e81bb037458a40eda95a314a06ec9d91132318c1598720819b33642a28cbe815318a43168d06812333dc6708545199101862a28c36806b593c35e401d9ed204ac759400b9afe00d400e80610016007c99382372236007c048928504b2382414980e12e3a3e4c5658485091a2552030c00b00c250140ef800b003a4e0c01a800b2a22065a030c0fd006b00d437c800b05ca00d403080cd003a002c14480a912c903360308289006a007400580a92a01018601a86f9001600749af8061214a077c4a58aff01ba50d407b80cd06724c02066c4d5019a072206ec00b006a01840ee8229046e4aec14d811501de0ab2030c0350df2002c172806100160a6a030d6e1006a002c00e804d2c6202a4a80806108a25c5c06e40a98df202a206ed35f24d20d9c3bd8114819b135493482f127ad02a626a8d2e806b002c00e9383006a037431996cb00160a6c05480dd051200d431986f7019a579c954838907cd02a6005829b01ba002c14496e1003a1ad405480ec81bb033405480350016037414d800b009a4aa408682f121260d9431b81df016a440c3748758821b002c1f3825d05010376b70800b05360074054800b009a11440cb40cd8016033437b82e500160a6c00580a9019a5b8400e86f709e6037417095bb021a2352076d501118a255434d80ed09e633f2066c0a92dc2033400584f3098207240ea419795fe13cc2609038819b0074054800b053601341fe86b5037213cc3f240a9806a002c05496e10536007406692a90a7639f4089810b066a065c1b293c3016a075c88186e70eb1065e29d831f07ca1b9c31d891105c9033617597c68153002c14d80352dc2042c19a800b006a14ec73e80a9292a065c06681c8832f2bfc07b847f18224dec59540cd916a2412054c53b003a10e435a90e10ace0a6cbe3811305d6078c31d933c806b002c00e938300160a6c06681a1006a02a4005804d047204540cb81df005a58c41b2423989e61304b8b837f03ab4d8481c41a180160a6c0668035003a06842cd804d03b6077c98b81c0834302a401a819789e6130414240a980160a6c01a81a1019a002c00e8113021602a40ef93171b3a077c98b8439119a0c8c88297d5032d02a601a8aff019a044cbc6810b0342002c00e80a92552075411481d727864864178835d092215a40aa885083ab58c46028364815300d40d080cd22fe105c4bd80a88343002c14d800b003a044c4fb40cd819a00d400584f30982210414240cd806a002c00e81a10176031417282dd0dd2453414d804d0ea627dca1a81d503be53ac0eb80f7271603341ae96bb08ce105a0eac10b009a02ec21c8955032e1a541ae97d5119a52ea0d0c00b0536042c0898035001600740d081df29d6075c0ea90d727165254a1a80f7052e033483a84672dde105a0eac07f015a5a1caab41a18016042c089801d087200d4b7090d712aa1a540cb83652faa0bc48828c04832f02a4466832306cd02a6a4a956d082d00d601a800b2706007201ac0a9006a0a24005895681bb13cc43584a0815300d400e96e10dee002c05480c5053601343a989f701ba101c206835d23960afc04290fe81bb03740868413094211942c9410d818a1584042943081bb1024250846526b21c1ca6e40a980161bdc1708035051a5b8449840358dee0b94005c0a905420074005853f1cfa00d437c913123ba018408680dd2e3a122c246890507c60d3c9ef410d88fe223460540dd8df214fc2c84035801602a429f82a1003a00d406e833109e6130414c96c90311037631b853f0f3a13cc14c81892456068201ac00b015200d416d9064806b02a4005853f2dc20a8400e8035021a13cc8d8843924d64b148aa91d704fe073cb03848901ba0f8c0c740dd8152002c150853f1cfa2bfc00e84751d6e0372086c035001602a400e913305324b140ea40358542002c054853f1cfa2bfc00e83df09e613046f88299032d002e00e96e10152002c01a81df072a3824b8e8539264e1214246810d04723e4a086c107021a367434d439581fa02a211cd5e10471068667e85ba806b002c054803502ea0ce490881111cc900d600e96e10152002c01a8091264e0b5404c822d054d026631e932681230684b8e4035803a02a41ef800b054213cc2608285051203f2005c0a90122026400585b9264d002e04c809101525b84150801d053207840ed81df0b7216dc0e094952cc6002c27997d5091214f4b7b80312472063c98680b3016a195c9dd803526c20bda01ac2f7000200d430585f91a2100d60008a8314fa223c716400b88ea44ccb1484c106764d8417382f11db641d47fe8df120d63f7c01a81fb001507a676d89f31be1026604880a9003a026499385b51c125c74242848d0d35026614c80a90122598c3ce96e10542) (ReplayFast.packedGroup 6 0xf2c12e40f7887603da12ec93f0a320972290cafb0a422b723a7d16f220501fe3c780c080f701fc03d823c8e9b030c062865c8bb70264078409b8a7e026ca6d44138a7e026ca6c429f835615ba04cc00100161ae405f80990dee0a7c29c879711c23a543a786bb10621fd43df8ccb284a104a14fc099017e250c14f4099817e026497280bf0d72176c04c85a729121e5c3608ecf1062165c3df84139936217c62e40998bb602640ee81d7001602fc14f9511269214f408888c31d5a3fdc1828e9525de1af441887f50826278a14fc6bf0bb61b0441887f5284a0a7a209c62b18c102662ed80bf0b4e026420946898c7a491a343c85d0269176e05f81f9017e104c37c888c882703f405f42cd8cca3d1a14fc86d18b90a263168238817f02fc078411b9c8a171473840bf80020a2400580bf0d121aa474a895923fa1d0c5a1811b2c561b0441887bf2f79046e74a86f922bd02fe35e88310fea509414f8289023618ec00582cd0a760c948fe9709211e03ec67889d316e202fc66142cd8d7a20c414f811b051233c44e98c9b13c2130c5758d190c4a4a64182857d29d2337214fc289233a046e2ed829f059a046a14fc6870d0a1aa454d8b5f12b21d3431685250471046e2ed800b05120a7c8fe93b7082622544e98cf102363462209c29f2bae0a2214fc8950bb60a7c20981ed230e58944cf91091911104e36c86df08250a7e14485a7053d176e00582890df2176c36a861f0dc20b3434486a912b21d343ca8b428dc314dc49745db80160a2437c8537161e274caf9862d056607b4ba7892f1935133626682ce8afb5b84005863b25fa271a23fc78922ad0a7e2c0829e8513169c2ed95c90b4e176c14486e10af90a262d3828908fe169c2ed926c903b243c4c245db80021ae42ed82892ebe2072394cbb50562270a23fd5b108fd176e14485db11fa228434385970d7a346439489d291fb2d7c4a58cf0914318ac2688ece8e531344394489592a22c3a2edcaeb112a0a7c0f68c230d46503435e85971062274c2ed8b0e912b0a24ad8886d123e54649a8874c8afb2cdc35490ad0b2e3172144c289166e28f435492a318b90a26078800105121aa4005862b281a1af42cb88310fea16cc18283110afa11fc44a81d703ba326c47e8278912b002c58290fd1dc25274442cc8d133115f6442949d0af90a26144800b12a6075c0ee889504f222824c3c02d130d254e31e924f053d1d364ac82b315350a26005828903da2c1487e8ee10e9a3a54a0686bd0b2e20c44a985db152924262cf96a288b30c4422c47818d3a1dfc3c08909101d260e0439388927f0f2c4c1479f8a5e1e7a092c52f02491d3637a893e8a3314643a64277887a09da4c8d4df25652626158927e930f00a4700497b816a453a4bbd6e125ad1c36294870c8f9f147c3e7440584a610124bac1fd20c125ae06d91ae92cb5b8469d49638b4650424afc54320ed081e293820692ab136c946494b8b2e570a4a3c26f044d21b6678886d1935247e526886d14d915b6b0a856c85130a24a0e417f836e05fa23fc1ed08fd217e29383112b4e217a053d3852ef2029c44e891e92871bdc888488b86220c2c5f440818a860474218888a80fb01f40408510927f14b49c8493b9b3a520225fc4bf27a524de36a8cc2925f13842c849258a724e5a48fc6f90a6a16342c884d52b2124560d78f9c9223079c64a490f85662b12484c685294d22ce52688b31929238626d8e088e431c8454d48d58dea5ea2460d2f905ab0b5415348b58df21562459cb43193e1c8464d48a192b22d0c46084cb0d0e217a23fc47f230d226e0ff8fb68e971d2c9ba488f85ea1e8a445c6a71a8922062ff942490c718c48ef485780d6473411e485185ea535a420c0b12c6920ae4948a3b010e27aa282cd0d06321412412c2b1252520665438a7d0be228a23a5d453178e514c3a5422184de08822c9c6290b251ffe3ff94248f9b576c10a909a8f570ab46b38ee08f47438490f4799a6920444847832d063640523cbc45700151dee32083b317191d66a9f8c5a8ea30ecc8d2474b84de2aaa39ac735136a14744c647358a56147c61f46818d02264421b89928e5306dc41c87ed21750f8e99583e907c64a6a390ced12ae21f32383c431095a35da367c5ed1aed1a561b6800a8d0310cc21889a08ce7079cb92454d83ae0afa0ecc54d03b1195e57380871869184e0ed86128c334e1c5358a57095a292a309cd9d0ce517be0dd91a88b2709bc70345818a6239f22b4c1e7023a3a02244c489159a189c58844ff876613fa2b3c11321ad0fae31483ea8a0b18ec8b08d0c89e7530430f94d0852f48ec709425f852e097a260c69f224112ee1d9868087fb0ff422e449595b630b4043899c89233a2c9f5448d961a438c58044898c5e18a462f44859ae23a6c6cf812d1dc911fe343823888c7589493e43e7903214a41f3434f883a366206ed5b901b90a06140834f15551176aed821501090d3e140834e88a30c94ba14215818608546b3444f862252dc438441f86a61e8a209c6bd1062104c8c34417a4564ab40d6c1ad0551104ead086251625101e69c880e87d70abc4124071ac2a01c495643e78a3626da02dc41f00b604b41eb43e386364e2a1efc46707050e767648f2b02563e3a1caccc9023a2dda054c0a916221894580438988da4a1c34b96ac8707)))) (q (q (ReplayFast.packedGroup 6 0x1f9224cc499092e4382274c3d5217e0672264c6b30da1112e1f983cf108d108e1b7875e881701dc9b643c3824e04a400c80b121950e267fd83839fea3c4423b8f0880b7030c02d430d9b2639fc186916302723602186ce7f1ad235b20f4c4b909663222084c4c50f35016e05882948043002c151802100b6166c186405b8532002c151805b00420e0c9a586b10712014408481e323ae073c0f44389a7721a6418643838532002c151805b26960084358838909d61b2c374838287131ac429c8383a30207a42d185a10d32002c2d681dd042a4924063841b067b5a5488985de839708dc148405b80160a8c01086b103961b2418686990b36168402d838300a20cf48e391e687070a6400582a30042072c18686990b364e8402d430d8d621a6c0f488df22d2031c20d405b80160a8c01086b125ce072c2758d7f00160a8c36484ab05320084358838321be106c90c9617018e02d4062916902520c3428b85370386551404484c92f5a016c5168a37146628e48858a2e8707008400582a30d620a640e586c90706237c6bf8ff92302177cb869695054e444c114890509910e0e00591810bbe193c32892490c6a259433f430d91d6106a0e5c29900160a8c01086b10d961ba41e183890b3a11b40e5805111be10fc490423ba7ce161a0f4c69b171e58620bacf9107023692038c0710b11022606391bc80435b8400582a3084605d437782990112528c01090970a7a55b423984e322210086044829902ea108c00582a300421b1c0f484ea804305d400582a30112528c21183391afe05547fc817500160a8c04494a308460ce414c8d7f292a1bbc11d86cb061a213c9f1891b21b641f40108dee861b335418641e98a7251640c49155180a055c0f4408980160a8c0ba86ef0846112c363838308160224611440b80161bbc205942d03e21eaa205c6ef0dd6466c33a867f01aa4ef4969438380160a8c22586c7023235fc0ba842309d6332c19c8905084605d4225800b05461b1c7fc8299001613ac665840b067235fc1c144c9af5a28aa1c1cccb292a002c1c18568881744dcaa280b301a90e0e1c180c7016a102c06a92d30cf1112e7fc82991afe002c15181750dde108c1e18d25253621ec441956d285a14d40e48d7f10bd0f0e7fc82991afe002c26443839996555219bcc0d11162f6a186c8b1181908ee50d89f1143a0c3408e84b31e6105d6211800b05460e0c11d96d511060144084894d03c60f0c0e7892f0391042602881d702121b2436397a71fa904260ba833702125e9c36291f68787002c515829900a25254b6a82a3052245544a681e3024e071c0e7892e8477002c1518d7f09d23fe41c1829907861a1c0058a2b292a0a8c22586c90d8e13acbd3823a8d0f14f4847423b801607740eb8d7f296214e411d85ad275e223a225cd7f0b3a112c4278686889735fca588237038d0f0e21182991afe002c1e141e988961e8a0e3c97103d2071c097813b1b0a07f46c141c7838e36d447ec1fd1b7d223e02d8bda83d307a4097813b1b2d13a60aa86c711f90e0e211800b0546243cb6a88830706014427491f70d8e0722274c90f00a2108c1c188832daa002c15184e903ae230c44781c889d3002c151805103c6073c274892f8d8e5572274d6d503910e6e37890a48707243cb6a842300160a8c1cd83832b1600b417a81270d8e13221cdc90f2daa108c00582a30532014447483c303ae230c44784e9073624ba447c6c7111d24be94d885f8aca217a1e1d4950522455409383c2921f108c00582a310f61b1c6bf8119120a0a647fc800b121e002c6bf94950786247e1148915854e096406a490f9afe525414883c3af5a0f0c17b48fd82322412450c9f9023a293a43dc2991afe002c15188a10b3b11bc23986970dd21b2a211c00b05461674211485f92361a1c73f8dac8b3b1bbc0ef800b1229108e0ef859d0846002c15185b9296203f22cec4230b3a002c15186c90d8e583c27581e110f648522cec2990846002c151859d001623f22cec65311065b5494d88e90aca0724413891b1bea3b7409d907e8847002c151829903be16743ce84230d921b1c2758d7f21d652c4a4a81e103b6389c31885b502320a44747890510bd108e2ce800b03be0a8c21186f101f9108e0ef842301f9167614c800b0546243c36486c71afe167248ad55324120d0a2cec119120a076c0f0891509d6077c43d955903b60784a4a800b082e4924063891f0b3a0f142b4491f8d363a3c3e64915800e3ab2487c00b053207840ed889511fb35fc450c41709912256461846e90f718dc85144c99b262de473f84c9036a5492436c9ef023a282242fc539273a150cbd68a1b143e27c45fc8a1c8ad3016c5908a1912de2f345ea8569179d217674f8da9025a3bb20dcc6530aca02440dc44019f7a10047e2474f9ef63e9c7d786651ef115be8ad96cf0add0d5eac8874e860f18c437b832721d655841ab83068bdf1b5c2f747958c524c54a62478f836a268a3c4d6850ace2a0c5258a290c3e165c18784c08d070c142604567942a0ac449445198216159a1b3c69f06cd043e341936e81ef4b3c48a80f6821309dc0848333021e11ca274d1ef067a11ba1f2c33909d20f921b3c3670d161a349ad85b0896b318c1888ca087cb097c25a811720a903de29780f6822f045c679887b18350f2e29d83e484bb) (q (ReplayFast.packedGroup 6 0x25aa025c04b01c23ecc06f80b91f8202b411781cd270a51ac0f88fc7286a199c513831d2bb1067e2de865f285d00360708fb31f820fdc05c89991ec6037c02c8fc107ee02e406587b70f6645c4130819f210e00343e58f4d069211d4967426181c23ecc06f8db11f8202d41238fc904c20f14173883d0b7a06ca130c0e11f6609047d8824704c23f22019cfc5094e00cc7df82f90fc238fc0708fb3048e09047e48fb12642098604b82608fc33f147e083f70fde1c6c3dd854f1f66038c7b187e11b611fbe7e284a700663efc17c80ad0fde36c40718fb31ec6091c1208fc91f624c841e690f5288614c475493f1039a57b23f7cf630fc31c3c09b8ea88e4f05947a6470f9ec6018c05887e080673f041fb80b10e4e1edc3da870f0f4a1c540198fb301c2038c71f8f631b620f44a218ea90fc304f43e58fc309260172019c0b91f82091412382411f723f247d887e11c7e0f440e688a71f7601440198db10fde26147b148a7a8be13dc3ffc2a51e991fbe05a80ad05e20e84018836521d21734a4c40339b3600ca3f0cfb1045e43ea007c00f0ffe0c52393c0b91f82032c21283d11c7e03844cc8fb2894f3f047e283f7094e38fc06f80e11f66153c6d880531ec63f041fb80cb0f66421c09e87cb1e9a4f2c7e1454f817226647e044a79f823f141fb80b9019602d403988a71dee01540d187ef0e4e1ecc3f08425079a0f541e88fbb1f7e129c27a854f08ea11e491e8fc2914f229c7b14999a7b23f1a453c0731f823f141fb88a708ea26640cf8053078636c24ccc0b91f82032c05a87b3084a0f541e88fbb1f7e48f486f8fc3074204f46d848a79f8a06640398fc107ee02e406588a70fde2a443d984f5084a0f341e88998914f02e40298db1114e0e8c455cfc302725da475448a7914e22ac249858881733f0405c8fc3071e3f1a381cea9132e3efa05cc36d1f8202d405c8fc707260e146d88fbb01c6037c178923d295e3ecc71f8f6306ca11d424984871f8a199c2bb81991dee0154381824724463f22381cfc107ee01cc065870315220f341e884f51333129c7df40b986da3f0405c8fbd06de5b547dd499782c205947a680ef2899264e02e8ef6891f1f2c09b848f2c3a3aa24c5c05d1d512616a218ea892eb3d8c6d887cb026e1d4c754496f82be0aa24b2c6ef26d514869c0949a88c7148410b80fd08c5216e32990408a4354a457b84630a42077404f96d903ae118c50285208b57216c2d549538d621ad4277434f8c4e0d3a4a8c62925c24b24854494d8a7a0444847494b82a62584b6f49438d421b9211ec2110479104e31d84131409075614d978503aa537249fc8e1001522be81f88af1e4511de806900508ee402a497c6b10d95249e3568b76924331ec61f830917f5246e61084e7052e474a324c1b70a4a160a1c5c38b0c920e041bc8da88c933e6c1c98da6877719241dd44278cc2109a475cd9d2f35232e27a85648a07140c2b2488fa8522c0a424d44521a643b235fc00b01e100a601481c08bc318a4a624593a26a0084a8842658b361ac4b0c9169018e09941b194f6873b1ac41ce457b8c12164a1cec6ef00421b3210fc51d043d0e2e1c58dae8697370c7dc81ff201d0ba635f92fe84870e0c7f9419d80160a8a0cac6310dde468a067c6e7109103360ce8299033a033415191cd05c61bdc37486e700d607bc121915307de033cbb38fcb1c823ed47e68eab1f9e05b433383d51315033e0ce80cd0546002c12183a3239a0b8c03581ef0dee0db463a839d019e3a1c7108f251e0e199c0fe816d124d033e095819500063b0c7608eb5019e0fd44ba424398ea223a0cec06b1cbe033c12191532012400c01d83d506963aeca2187170e3645c43c687bb1afe0db41d1900f200a0ba40ce434ba01201ac72f915320060f549d1804106da0e8c865900f200a02cc07183f505d23fa433384230f6e45c41a585bd03ee41ca121d00b027204cc75d97691e290336066806b239a010cbb38d7f21960db42bd94d3218a4cc48048fe91cbe3ee4806866700e6090a2bdd00f019b03342de86b100865d9c6bf90cb016602d446588eb12360e8c82293d10bc215ec34c821723cd246e8259689027204cc76493451e55232e35891530742478c46548eb8086432cbb386b111d657042cd959691d735fc10c86b100d623ac8f186cb0de6210414c81ee91d7010c86580b5016235fcbb386b10d920e8c2f085df0d32479ca76858e8487015c121896a90835f3c2a385ff137115ee0358e6f22a641248d39042819b23ac2bd8d7f0746137c363892100de1b2403591cd00865d9c14c90cb1236063c1ce86eb0a6619fc420942f125e411c066492f9d8e04ac794419d833a0c542f38422924301ac7c996bf2745246e755812b1df123ae2bd806b053223aa487c4a50942110487648eb911e48ac0c3457b8af61bc46bf84e70b120a6444791db27cd15ee2bd975e80df0f0c26f91d100de02c400c8122911f223c09581331d89223e74381391e4d151e4df81b70a8e2ec2445cf6d03fa3d9243dcaf303762a8a42fc2af2b51213e2f682388fa7335c5a981e714bd06860d08cba8e5b1cb41d5421b843651aa0bac17506e60e346d3421f8b2e1874850821f0fa61f543fb87af29261984b0f484785661e523afc60b2ee51b4635095728d0f0cac3ce459d89c217522b4c35b0d6a) (ReplayFast.packedGroup 6 0xefc1e090dd013b489415440978a6254dc43a86f7012e1104918850d013a368c00d87790366245433c409d80fa07c204bc8750dde027475086f508c601f407e86f7012e000414084af2d0a1ddc3fc9685095e3a84231830500a251ac15382b701e629d4580885f177503ce9748d1a812f21d437a830500fa03f437b86ef00a251ac15382b71d42118c04b813d03da056c079861913025a8a0f6cad10d8220c43fa81ed190224f4551887b275107b6a128b0e827b07b499f40f382b6118c42f813d01e654e44b390ab1901056e50895130c4618b43858cb4827b461c42f9538812f0a04257848d2d0a025c42f813c813b14c4a9b88750dea4d0419a409797862eec5d990e280fb485c37a82c1013a14c49a08295012e056c03e823511ca52441534235813a0a5411a82f285fb2f2c67b81bb13b10bceada807c85830274117829484c343fc94b409d80fa1424b0a92170dee4ab203ec53100fa0984298850d088e01f414a809d2a6e405214ac6332889098629895370782408212bd0fd01de5f5a128c17103ae0dc20d8c1b10cf5093606280b5018e02eca2d88cf0529092610882c10555091e1f780a12a4e0f2a122c1e7000906b61a191cd0c625024ab082fd0e59069e21985d8833f4b4c48a4191a92a00120b6d3951e5a01448f54165873e3cb20b1c64104ea19aa09eca830daa29ac07e9293125103d614d88cd01de576a06fc95f20f25942065c6a5124d030687684a081733f6483d85c520cd02de7ed85c320d1023e839900e811703c45f5874b1fdd01fe5268911168500de26f86b3006e01fc222869b0b6e0e9a03fc03718421acc26f91db0dce01fc0459423121e06442dd408b80fe010c86580b1024501fe01b84df075901666da88fd1be1012e14c830c806f00dc1a991db0de61acc26f96e1082e128c22288cc806f07848ed86e709be13243598353092e50642dd849909361ba46108299006e533cb38930b006100f64458f8e806f02dc0d58257006100ce38983b8802318042b2400fa46e00ec1ea807e800b3d8c002800f1b62004477b812b10963aa2008cfc70022003c6d8803700663f0201bc00f115636c2019c0db259e11d40d393cb22a6192c7de8fbb1f8a10041b992370aee45c43db93d9108a10947d98661079e3f241248fbe8023003c6d8800500223aa409c8fc32416454c7dd8f4d1d52058c8d08fc500660db41d18fc10802036c2bb800d00d638fa019c00523a100460078db1000a204a007c0630f96003c0d6806312e9003e031922b0f9500361ea966723e100167b180051b62003c09e8fc2800b003c7e1800d01723f0406580b101be38fc7b18579000a3eec1ea801102c205b40b28ea91e9a265c0428fbf09ea0fcc23f945e8023037c71f8fc1000a3eec1ea800f1f863d8c2bc80e31f6602e406591f10e361eec01b842c800b00147de80e31f66003405c8fc1016a0bc41d096c106c6125c7e392230cce023a002c0df1c7e003c7e1800d1f8200447dd8005079a0f44bad8fbe800b3f041fa8f6301be38fc0078fc3001a02e40588e230f6e1ed48b887a50e2a510c7548033000a0d2423a847b132500ce06f8e3f1ec6510c75480cb0162022c025816102ca13d40428f4c80233d8c06f8e3f01723f0406583d50076388c3db87b522e21e3438a93c9018200f40458ef7089a3aa40b0946c801f00347e080cb001e3ef40198e3f0022038c7d98f6300b23eec1ea803b1f8e199c21187b70f6a45c43d28715246e012c23a8250811f19e460e4059a2a60046008800c8097032c058944301160fec3814033801a037c008cf63091e36c2007c00d01723f04a57848b1f763f1c0078e3f01be03846d894351f661d54333871100d2201c7df97630b7a0004308400f816a00347e394af1f76122c05c8fc101960f540078fb301c636c4008804b1f9200ccbb18fbf30023972025c3f9084d00ce7dd8fc107aa003405c80cb24460bfc7df83f3084a15c499840119ec61ed438a870f1309003e0068fc1010602d47e3848b017209a4333800f07460392007d2cb083630742e98678801b3f047e2800d0aee3d8a006cfc500663ef40068e3f1ec601cc02c8fc10172003c4b580111b62038c7d980378cce3f1a007c00f1f820fdc0088db101c63ecc12282411f723ec42a787b50f4a1c5401b8fbf05da0f4412687fe806f3f0406580b3006e496c10b82a50e4e023a01bc3cd07aa4c841798fba8023018c0588974801f01647e083f70172032c7e4800f1f66038c7b18db1006e3efc17683d1084a00443db87b500961e941dd40379f92003c7d980e31b623d8c02c80b91f8202c401b819f108a1ecc3ed80f50f9604dc23a898a833f003c7d98f630332038c6d88fc107ee02e406580b50c8e13a47dd804b0f6e1f742128551079a13d49dd404b817202c48b8834d24ae11d477b8137131500de7b18fc900e63f0405c896b0cc23f1a007c07300b23f0405c82470cca25ac7b1400d80663ef402c8fc501723f040708fb31ec600347df8079001e3f24123866512d5003e7df82ed1ec603847d980df1b6201647e08fc507ee02e4065863f001e3eec02583cd084a00443da824504821e947dc8fb12e061ffa007c3f7006e112c1e793c70f6e1ed400893370f1a1e94120800e80973efc03c8f63033203847d980df1b6201647e080b900963ec41208705033e))) (q (ReplayFast.packedGroup 6 0x5b8426b81d707c610e461e807b06b6127c87691d880f7075c03d831b27160a6c21c832b0f461acc1518aeb03ae01ec18d938b05360cac21c87a30d660a8c26b83e323fa57d4a4a8ff70dd60cb40188c3d1d2e25ec09080930ad609cc11782110192194c06f80e5074233b405c811b1c6e0f4462542739d2e215c156922b05ed024e11482d480f7135c93492fb01260fa437586e909e601ec13984e905461534060c353075246acbb480c084e74bec37584f300f6024c37484d705321534bc2827289e7135c8e683ae89d30a6479744bf9932555a253c6f7212d126ebc880fc893303f44ab44978b2a17b4144448f89e6077cafe448d88e6011486a447f92620aa223dc1f7018e5cca22ccac10d35113e2f69496889748ac28384a08393110484d41558392220c0aa428d816602d414695be885b2da41228a7686670c44a85833285bf452498782de884f4edc2558861084e14d4216860703be076c0f0845d08da4a3c45488c2827f0dc49a4813e885b218425f84ab07d20cac213c5db1011108e4e5960b000257bcb8086232d460acc4e189ab0a8a26da205cf0f025a36fa12ad6bf04a9100e6a090b688032a24be7874e87fb28ac60e826f0cd90feebd5977487b313642728020877f0ac48b28890877b10e43f243bba4ba136401043b98c6218d47704371a69225321b1c53507b202ba1a6c27505c1058e30e85f302c50d262f6826d0a410d0e51e852b1256070e08888e882db26442c94165ab8205940b6417582ea070a179d61305e50cbe28e832e801f0dbc007433fadc21d5a19dc6a90af50cd610c891a8667149c22c431f8a7a1e62160c51d05810c7628d96f2860300044a742ff8a521dca05ec4cb01790bce87a8c4e85c3189c33742c18c42587a15fc5fd0fe10a560f086128507149c227426789ce002a132c4c510e20c44a8a425b843209566108020849f22348758c0c84834dc411ac6e9214d05b631882352b820994191816c847b5b842e795da834f1efc3e881a6846b0c84132420da27608d20f5c62126590716acf812883374e9c99283cf22890536141823c81cf0c948fe934f09c21b84067843b080657c2045d4671511017602e808b02ae002c4bb90fc811701349d1824f0016022c14c841701e21d2c7b58dbb02623c12045c21700ba13d49d1824f2dc20a640ef81d715fe373c0459137046239ac0e2938b006209545e8886b01ce3d64790819b029a1ce438c89691069071602e93a3001625046ab86fb102a099a045c2991fda0a9c7f38241229a0014a1a81c5041a1d848ba81eb0b7a002442d405d85324e8c005808b082e017414a81df07f90176045805d039a01349d196e1057e096c4c3826703be1172133c00b082e098c1278aff286a3c84078802e84b701740e6800b04c60014045820b2746093ca1a845d01e2077c3e9892914ea2a0c5f585670a3e21ba045c05d039a5b8402695d902224e8c0058263082e093c04589870bca13bc9f9408ba86a53742fa881880bb4e8c12796e100160a9c6b383410222096c02e841701aa099c14a88c50fd2022a14acaff29b90176277805d0269096e127800b03be4e3457f8339203603c412f424f8016247c14840978566025a11ac6ef035b0c9cb0981ac8237046c73d41ed8cae26a2006c0d30019070e7cf8f9906ea36ba0d9c8692539056e180969881c7042c0898612813b165c26040538bfe16ca00ac63111aa0052028c0ff036a5d1200ac051002a014c04e863123c6138c0b6405380a2002c0ef805280bf04ac6c64015802a014435f40538c621bd4376805f0cfd0056028966300a6005404e80e30a6a539a071c7352c16002c0ef82812c46162425580e302b631ec49080ff0a95056eb11828102b62e545f38adb149609b40da8067112234848b2415bac460a0445d40e38e6a25f44da898d2b0e267206dc24f0f25017e90481c280a7014431886f52f95014643191cd013a005437a939d0c62162427380e310c6077c758865f06da017c12d805301b601446ae40db813a005443180e30dea4e74a7881df1d62036c71a886b0262387a06dc65f013a00541b688630c62017c12d80e30dea4e742c484e703be0144029c001125a47348198dcf1fce3e2c81e80db108a014c1fb81990f66102c8b4800481c700542c484e705460cfc431405193b22c540438c62802b077c00a40298e9a19da00ac015005215bc431402982b618c437a867f239a00549aa96e12b22236437a81af0052161402582e0805318c492340158c621bd4b7080150aba468a00ac6b52b82166c2af809d0c621bd4467867f01c6201401493472dee0052014c0510b360cec612802882b718c402f409dacc6319c31886f511aa0ef48b6867e812f14ac317877480fb025c03e88750dea03f4298809d0dee59ac05080b32491027604b8531009259aa04bc07d10ea1bd429893410dee025c198831f06660c9409e809d1c06098ca359249054e031c1339654813b21d404b833300fa0cc437b809d23960efc0d9867928d6245204ec09710ea1bd421d86f7013a01f443a86f501fa14c431991030a1a4ef40ad413d8056572a079c973169902761df83c121ba04f404e409780a214c443a86f50c6601f437b809701e6110409e923f02ba1de491880fd0366440c0adc6332ad2212209ec5630782437495640f381fa4cc402880a1288a) (q (ReplayFast.packedGroup 6 0x1bcc1728ca901ba4c3c00281ff1b0e194c6e880e30cc23722071ccbd023a2daa06ed30f000a170432988e280831bcc9b386b319523c841728f8b050e0374865804102563afa06ec6f326ce1acc65494dc81a708c4a3540c199c6298c0f38b5680771d6400a970e800f5b84003810b148a00ea003c32b03c2076c7568007112900ee195934f0d0e077c07d80e30076030404891fd2ef2122406e40c18076150c071832b269e1a1c0ef852f0ba2143407b954f07820be4bbc829901825c84373816905fa1d2c84c40c18ca62fac73688af03d900ee08588cd0216030407181131b3a0cac9a785d10a5e1a1c0ef85a7053200ec069830306a20042069c32b269e174499891ab05f20eaa01dc2e707d212ac297934f06da11346a8850d1a9e40641e082f92c465de48118e6900760c5c3c687170f6e40c43b883f501a60f548f8936308490306195934f0246135c06088cc8247038c0898d9d119a048c195835505e60c0a091c32b269e0a640dc411f8efe5122082c6a123e9032637b8307035902fe157849681370acc24b40798a36254203ac5ff06225c54410834c80e701d403982c701e101de30e968080e701cc03a800100ed01ce47880791206224c00a807300ea42cc47340798cbe01cc03a889310ee3b44481407780f223ea039c89f013601cc03a809911e101ce481807503c2076c0ef807300ee1bdc3188fd1276a0004a968e548137227c03a809911e2077c44388310eca18a443b807300ee088203cd425254e496203ac0bf113e01d403c888680eb21dc04d82b100ea01cc03b826d020a032411186df02f61d143c2918e820b06d404d40c98ed21e0c8c7409b8136219203cc105013602fc03a807900e6236c432889f05620324463843302450326485811f11ce1bc404d8865017e227c158810511b601d403c80730a6a03244688437024706d43e7411f8136219405f811f0562227a08fc525020a242c05f807500f201cc46d889f24a606ec39f87cf223a10bc219843709fa231c46885430d66136420b84a2820b047c08288e6823f026c43280bf113e0ac4485807900ee1bc4296839b27fe22e447888fb0a56530a082c877017e227c04d88650562242c292925303761d1c3a2878527ee240c377863500fa355c47d88b9118e1b54310894281cb1a7ca6a409b9216039404d80fc81d315e4818409b820a47e4082906501d201cc03b809b054a391ca2e86c91c62386c0998e5081375e440a9810504fa026c5024105824604143779097023d048e074853302ae062a074c09f01d21bbc31a90972e8e047e231807500f201cc46d88b9118e49143ea87af02460f6c188811e824718ac08fc1df11e10416481807500f2239c46d88b9020a495489a87a929ca231a074c0e911ce240c04f811f083a22e208fc07500f201dc7ad8f510456481c7a98f5f0cc63d72074c15701d21bbc473809f00ea01e403988b9020a44d448188db118e456492f9244820b01d403c80731206236c468915924be4652074c18523d90396378853901ca47b437897a70a7253f4039807701d238a4a2595311c96041428585092a1e394c9678e1b08fa2342082d44b2a62392c378807300ee2bd4afa8e491c9e161c1b784e7115a228a074c2312961039605f96c301ca03a426e8021053503a629c976a81cb5b0c074811129621bc42dc80e5067103a608894b10c3614e437896c3034a03a40828181023e21dc0a58123052216449ce84dd120a0e74966414b8296019c0398912829701e403980772a6239346b1910f03f6390a091c07900e6395c72d8d5b06ea54c472c411f80e601dc2e5889710fe28ac45288a3055e09b4be286d0820b14e40c585392d8652c4378859109ba008403a8077020a52e47a7410580ea01e47ab40e98de243ac072c88d11e1035e13385e2817f242c37982a12f560b7c47b8893048a21da012c025005a15348aa408d83be33fa042c0fd07e101561398815268e01542af80852559015626a858880270a8c02a801304e601ec05f80d708ce34b4234808d2b8e0394082922901d1041616d8c992b7623bc96d938e81d316242af896e81cb09cc07240d7817e09cc93480e4817f0154009827300f6035c60680bf183d035e03d8e3504e6085c23a8f8501ae3e041bb92271f0e0f7c7bf40d79f0a02347bf83851f15023617895c48067034c1e880330119015623a807b04e64d1c08282a301ca3a740098e3500aa3e0406b8f8305da00e410b8f8501a60f44046871722e2551c6bf869281af01ec1399347020a035c07282a3002601547c08e3508ea1134afa8f7f001e3e1206bc2a3113a47a406b405588ea085c249848b2a623e0c7738f8903463a7407480551c6a00e40a58f8501a61e4c1e8823f011a1c5c395811f02461eb4883412385722e2a082c07b252206bc08282c30941041603d92911a5a09cc94d843900264d1c0d7810502450b0e17882c2820b03149dd810524560394151814b9c563a747c28f891c6a3d240a58f82820b128408284a2835f4d1c1398353035e0a8c0728e9d1f0e04bc773435380f64a6c9488d2d04e6057c956401384e64da40098c99045e0a9a139c11104e614f40c44273822201ec005827285ab124442e427380f614f49b882a32456063c9d68d7282430a8c7c580e585fa02fc4dc40c9a38e01ec9ff8790812733ac0f38b5a80f7) (ReplayFast.packedGroup 6 0x554c2088194840b08343778631043a264415093fb2dc2078414a92bf0d2e00b414d895b17a20824102421d8016083202fc05f1455083610681df02ca4824aa9416582ca478c2cd97d51e59083631886ef0cfd05960b291e284130a14a868514816f02dc2e085bf1fa5081600a8991041a1502034c0691b8507c611481f084071b246f842018de23084010936a80b303dc02c405f85aa0bdc1c5839306f2017c6ba41fb8bb633a20f9cccb10a22f7a039c073080906f603982bc815701cc05541b980e61c7a045c08b235a2ab413a89ec835f22c407e41ad80162e020d2c6250d3e09d41df4185a9c207ca025c04b026905a60e0859b03c5059e5de95b3172d052e16d9224827f32640cf412d97fe19f2064c5f30bc1026624d8a6e80a74df41a6400d8192014c5788b5514c202645d4814b19c204b45fe88dd04321ac40d78ccd19a6003463e914109ca01ec92e86e912c632ac66f8459023a12e42ff8f44819352540298af114c22d5466c81e7032202645d4814b19c204b45fe88dd082e0324669800d18fa0f6403d8cab023a3bfc25c8ccd06c605c409f84148193059c029cb5514c202645d4814b19c204b45fe80530dde032489d8cd91956079c08e834919a6083400a89910c62310498c8ccd18fa5dfc31786a1232e105c699414b8f4e29840a58cd30c0605a20bdc1dd1185052e0a58ccd0d3a04b45fe88dd03be07840ed8af102f6337c14a802d2c16337400086230d7a20c4bc4823d136d05ee0ef8af102963334530812d17fa1824314826f1e6e1074620961319b2545c66e414b94c21e9c0a58cdf02f62ea413a9339106220ec3b28787030a077c57897772592206a0c2c6b9034a334a0bdc09916a9052e530801519a6180c0bd412d835a334c0a58a6119c218340c2812c835b29840a58ce10c1a061436088370eb60db4033800b03be2ea4b688af082970db4005814b035a06be0ef8af10192014a0d6c18506da334c34f81ad19be189434a8ba9001a31f40d7802107b244d461089b713965d7c66682b11a7a53ea0d7ca6100ce334c34a8ba9001a31f40c2836d1afe372c27184d9199a159417741ad86da06e40a5896523c61ac400683bb18f9052e530806714c233640a581ad16aa079c6698cdf0c4a113a0d6c6ef035e298466c85f906da06b20d7ccd90296334c2ca81bd035e2bc20dec1850c6a18ec66f82bf188106be37586e719b2052c669859514c217e40c2949b0ff61e840d78cdf0c6631041858fa1073233341a38cab09ba16420d7d49b0ffa1d74b45414b86da002c0d781df029506e60058ba8835f29840338cd90bf20db43778631035b35fc8428b54830b134c26784bd19c233346108caa801b0694530800d089a169c0c28bfd061e18140d689b717fa1bbc03391ff067235fc6ef4185801a0b1c0c2831118824e7c4968914830b003489d8cab030a06bc8f18cd90b2a17b444485ae835f003489d8cab0862061425584530f861fe49748cdc835b0034530830f035a06bc3e187f9299a33720d7c4ab061e5d220d6c60523c633645aa859503ce16bc3fe875d040904b609686c0834b176c6704185889a0f9c231800d0ab64c620bdc7a702d31af4096c8310fea509466e400d80e6113446b8cdf0c4a04b467085fb14c209d400686e3245a149c3d393391e6e381c418883b07f21fd43c381bd27ee45ec1298fd70f761df4212830f29924e94326400d99be298413a812d19c217ec3128169188200344db82b10f0222420b4ccdf025a33842fd83110f4e4bb466e400d82c2337c5308275025a33842fd862509961b0485e86fd106220dc41d8305061e1d943848787282e23fc57883f915fa00349c4412dac16337c53082750c4a04b40b489b6825b04b4226817b08c61bc4446417b99be29842ff8cdd2a3204b429f8cdd0b2e337c53085ff04ea18941578af103ba252c1cd85ab199a1ff40df878705a20adc24d8a0482d30ac47a5877f112104b6620958f19be18940968bfd0bfa298413a875f10424bd49cd414b80a62bc2096ccdf14c217fc13a8c4106221894a37967f083a333410c8722824718a40dd9789023d014e5d482170522337c0918ccd0c52298413681bf1ed6014c4e58d371a72465a029c2af14c209b40918ccd2afe1dfc3fa862900a631f423186a12c16203a029ca6102220f6429e84730c0e0c140298cd2824729841368123218a3fb43058bfc824729845aa825b19b2058c66e40c9975229844b291e304b60f64b058cdd199a118c63e862311f10266530809919c25eac09181e719b102660058a610132334c0ef81e115e204b40a5949519b217dc0b48cdf019200547e88c41199a575469f80a50c5e42cc26893431c8a20dc10e820282d309bc8c88ed0829704b404c8cd303b6002c4918cab23023fe408e80011e0504b604c8cd303be2bc40ed800b11ba29840f281e719b2584c3dc8c41195604b466684b7236e337c37b86311fa21c94a968756825b002c354809919a629840f38cd92c2607943dc8cab03be2bc40ed81e111ba09e400a8c7d2632337c21884b10af609bc3048ed10c7e4c6c41b882f0bbe1d6c3e48345041204b4a19412385425eac0c840f781ee07ec1008fde81ef226c7fe40e3aeae137c15140dd9a86100a020c6f305ca473437993670d6632a4172804126f22bac06e8a7f15d64de49b386b30082))))) (q (q (q (ReplayFast.packedGroup 6 0x407e82170c6a07ec19480f1058e49c42538533001a2da46828c5319221aa431084c31b6e44a441887bf0fa24b7c1978c7301d615240a482b50e750ca6b3680f0862f176c255842722663a4a05ec317017a15c407e80012b322a144f6892b0c460acc88486a914050c96b0986be864318a40ef89ec8633033c35f40bd81e2176c05e8a6d002a29da05eca6d017a0c5e2ed826b83be29da05ec3170002176c53b86bf151209ac4f68a4d0c52132c360883111c224ac15980bc862f1afc18b84e10632076c43c8362862f28fc00083168633176c53b43178d8220bc3e488310f7e296452686a708624dbc4958a591406047424085432e390c3e44e800c861309d4526430790b20032177c50d00190bb63548a9a85cb1a7440786850d1a54143868bdc85c3004435f42df8c564c4216ccc9503ce293211bc30900e9007e11b801f0df214e446442378a7208dc92342d189ce178a15fc01100bb002c02e9368857b1be400584e126a50a1674285570ab206e6915841e833303fc9b784b32ac50436119818a81b34f8c00640ab88ea000435f8b6911da314c35484d10d7620c441b88390f7e1f4438487ed1aa60b84a5690bb021a190c32285430332036424f81b90156324439b87df0aaa50ac8f08c7284fb002c13e853f1296075c209427da33a0a14005919d0afa0ca413e4285801a2764005801119422a2c0ef8d0b05d2498c3e187f915d60b0a13ec00b0b02347429880110c7622642828eb705b20a6cbeb85312a6e362470a427986fe0ea403a42778022118a123c6870d7d076610c8cbe81cf1a7c88f401180221394192920f022238448a3843d0d2e091c37386ca80230044073832504fa14ec1f7809f01f9039e22b801180220c940ec84e10b3a039c13b863b048d076600891fd03b218dc14285db1d2a109c00081a104f21aea142c1d90c7618dc30d801123fa0034af180911a161a7c15f82bd09560a142ea42bd8dae203c3f38cf7227e2762142c1d90c6e0044192863b0a7611ac3e683410036034a0ecc53b03b200441929709057a423c14287aa857b07640088341050b44dc2284247822614ecb84938b082a091a0ecc00723fa3a542ed8011084e000435d81d9034209e641c87ed084e33a489f89c883b314ec192970923fa584c0ec86b72a9e4ebc1e5401180fa0af495784e10022584c13c8d0b050a5a1441482bf19ee0b4429289d885a31a7c3ba87f715160b0e68e88811a350afe4ec82b316290af60089613050a20a495784e104f212ac00085db267e0afc37182bd13910afe000933f105207ec16789c8857b0b74143c2b316050a160088917064a227499581d7271509e61928a3480234abc27083250a7647f413c806b002109e621d8325113a4cac8fe810b0d6e09e49178e1684f30c9444e81132656042c47591fd0d6e308a008c0110755099e329802f17d63d1a008c43b2ec6472c2068010803b0074781425b8a620032127d64f02d23a52122c0cd1ef9080610c8200847f0444272831f087e0eda115c5f100e908a618594f100e9088620c8074819f18c4b098327064244f4067952281cf039c2ce421daf0a50d2106c3a1110506be1888366835b34143208d08824733e40868cfa817f14cc31d809f07820c641f64075817e01d4100821c80eb002c5c080bf043a1ac40d78123035a303403a91e312ca5d1c25583bb18320034a518be9066e1f6203ac1ad181a048c5158c03017e08743588c1d0c4a08342c981dd17d247dc03a941717b5083651581ad181a307413a869f024608742e58abf055e164c2318950835b048c163821d0b9605942c981df183a118c5f48abf07fa1a8415789508247300c16380bf043a172c4bf81bb035a30340b281df07f6307455f83fd1a6e048a0d6c1bb035a149451585cb0b4e1a7c0728c1d04422afc106919681cb4fdc3c380e4844306ec10e86b1035e1bbc8f1896509560eecaa58be92e92498c19b9217001902fe60980bf044230640d7821d00162e042c9897714562cb45f4800d2962058c2198c03183a13140b286ef23fe30343678bda844325fc11081ad856206b2110cc190b3208842e58229181a187c4278a2a8453077c05fc21d017e059460e81ad157e09c415782c7044216f42e58653104e28ac2f987950522353205fca2b044230340d685cb017e2afa110c5bd14562cb40f38517035e08740c880210dda4a7c3648463180644cc95041af843a1bac1108c1d2d5206bc1148bda835f06bc609822b1456088460e821d02ca303400585cb048a02fc58b422b8442307431a8abe845328ac1148221183a18d4375821d2d520594293852b045608fc0f38245000a2ac43c88020848b28ac10e8221183a0594606881f035908fe0d7821d17c6164c4bc422b843a2c8c2c989488453002c13141af843a088460e8165181a18d400591e3095606bc13186b123c618d437596a9073a0d849ab83c5093a1a642d19309042a0ee4286848b0679088610e82290d62002c5c0826314561b9c30d85cb0442088c3668c0d07b2096c5f484631806069403a897f049e2f6a114ca2b00162e045968c1302c63062111c6cb0da61acc01042218dce24bc358936b0b364f44bea80208337165c0cd421d8d7e307a106cc190c462afa104c79f0aa508162ca85ed09f102e636b908a816f02dc05c4195aa620e9a0b2c165040a) (q (ReplayFast.packedGroup 6 0x65e0008bca832b000468e416f8002318a0b5c001199105260008cf6828b0004650413d80022a62092c00113b1048e0008a1481e3000468d40ed8a4613140d740bfa9e2002a05ec00109f643ac68540ab8bd601d2050c00116ed025e0008b14810306b409140658876003201fc02d052a301201ac031053650d407791832559000603281df00ca00d4123800100ca00d435f86b9007e174409e932b2b5a1adc49d403f80ca00d435f832b03c2076cb7088c308ba523a000c065006a1afc008832b01e200fc00097231d4616a456484270102556404b960b04ba108c17985652d46417c73c903d20e20f4c40e90ef10a61d0204bd7210dce0cac44e829903a902060328247006b01940ef8065006a03c401f8001017a025caf986bd10621efc35f85a9084e076cb7080a101fa020444280ab060a23d4a05813d001902ae87e80fd2c26556451181db03c2109c00086b901fa255c2768bd11182065482e8e771db63ff483783d302ee09bc49940a180ca00d401f80972be61afc2d484272c26000435e883108c6020456480ed0601025e040803f01fa1b5435f80a1012e247458940a1810257ec01f80fd0daa019401a8463000202f4b0985a9084e1b04b51883110721efc3f680a1159e2bec56e894508522ba2050c2b3138646dc4c74097807e118c00080a120da025a050c065006a166c01f86bf10e6589c05096731c721ee2050c4630002092a04bd5fb230d00d603281df007e118c00080bd01fa020401a88311066025c36e80a10156288a050c0fd0dba000401a88310d3a02fc0008035106603f4050409788c61a7404b80ed81fa118c00086d905c902fe4eb8cf509062c4a055cb0f0d3a37fc4e940a1ac9e1a740508b091bfe273a050c1450e41020601f80fd01e2019431886bf063249c42a096e10101025eafd880e810304f414a403f80ca00fc31b8081264e03c2040c097007e019405082e1010102861f886bf03c20282040c065002a025cafd803f000202f404080ab05ca20c2055c001064a00d2040c001010220c435e86a90e85020636d95fb01563d2c56e8c9b0102327a055c6db2bf625144e989d7010309bca8b83250edd00fe01f852d01e21afc040855701564ada040c065007e14b407892470b725b8431c86bf0b1602fcb8e8081194d02fe05e8065002a00fc29680f10c7202fc74a81db03c21afc00084270d7620c409287bf248e16d4b1386b92ab241344a0814905ca24e48c086b701da0d544a285df0c7e0cec4ac414993ae331c9b78c9e824b5b8409e88cc807f01940ef812501e2052437c803f1f260a64bc24149824a019407893270b72382435f84db2e3a0eacac8840d053e2492092c00d2182049403296272c16005400080bd02921a748c386a920da25644a38b3682930bb44019186824b00340328015000202f437186bf03c2076c05f96e1049e576c35e814710621f440a4892302d60acc0928adc82d70034340898f09fe274a0a4c8b3024a0acc4e989cf13ae0516320857a824b53a44a240ed81da05bc0bb8e3a81db000c0b98ea4817f019435f80010a6a5ed4bd984e1084e5b4a050c6f90c6e14dc5298327218e02842c680b122be0d5a04bc1df00c90206a9883ab0a12065a032c5db0102272407680bf00ca176c99f8001012e223c0a28149002204942668074829314bc2ed88f32bfe56b414c851923ae10b467f414580ca176c5818d05017e025c21c8081267e1a7400681452ab2314c602808707661afc1e48e6309ae0a642eb846e828b0b8405f4125902a33a204bc6bf084e03b405f8065010200446028145012e04920a2c5db267e000400895df059e556400683c91a0a2c0c6748c5309c239ca04bc5db267e00042138065017e0044040869d028a06ac7708c230d461aec4198b03012e314a0a2c065010202fc078814523962c14770414581e2019404080bf00223014aef80ed0bb64cfc00083c9057a310c16e40ed80ca02042ed80ec817f019404085db017e03b614389c8817f00042ed80bf01da4cfc2ed890881db02042ed89e681d7470c1d540bf80ca176c4474065810200042ed89c9017e3244032842719761a9c35d88310f7e4dba032c5db017e324405e808100ca272400086bf01e22da437c86a90b3e1aec41887bf24c6003490b8284817f020405e80650bb623cc12886be80cb176c682800100ca176c67489c921de06dc26886c1106220e43f685db19d2272434e86bf00f600440d08c532f2e42ec63692411a1101962ed89c919d2149468280010d3a324426186c1106220e43df880b0fda0194629816b2f2e31b40db80ff2e92192485d8455079e342434794610c29019600085db19d2324435f836d13920f3426186c110721fb439888310f7e14942ed90ef036e498c07f974926de19240a2881708aa0fdc03281a3086a0c542aa87db0f1502ae0dc88b4810303c42ed80eb017a1afc040801f11e634146848ce90c3a2da47688831105e20e43e487ed03ba0c5c0a486e30156003418980bf0a8603b2055c5db16d25a6465d82730156069c64840bf8a66027c05f81d7280d02062ed80010d7203f449f879716d2109c65d971d010232420a4c6bf0bb64cfc00083172d4609dcad740eb81d614e4a2b814903f74934006414981d614e42ed86b90d7e03c45b488e10f2e5c7465d91c1192103ae0b085db267e) (ReplayFast.packedGroup 6 0x4e340ad82d100aa05bc0b58437043e057c088817082b7004ca2c8194813f004c00f883f021a055c0a3801328b2007cb7d81df00020a9c078820b0b2e070404f815b10221f5c850816e838310cc0a2415b83d605ba086c0130a7225840c5401383be0004125801303f205bc0868025093603c42cb815b0552054c0ee82a71c06082c0e081eb071a22f40b5415b821a055c171410d83f2004c104815b05fe0434145833d001a4d5cb41410d82b60bfc12486fb0dda082412b833d001a1024912810d0555095e125832b06160982124c15b05fe08240fc80130496077c124933b04ae09cc03282ad08fe0b741098359117d09ce17f82492676095c19e800d081215b212bc28b04ae00320adc1f902de06540a481df000203c42cb83b30142077c00081a30bfe056c132816b04e60512104c157028e07e40b781df0002082407842d182de0514170836e84130ecc0fd820904e605141748fa2841305241c6816b097258fa009c20900260bfc0ab82f303be00041e682e3032a07ec078827b05a21c741d883a905c10b8e01282a8802703c4009820983f205ba009c14903be00041e683b305a22bac01282e3002614f40b5894b063e0822171c2f3028a10cc1e682e10c3e0aa40d1814725e642ba168c00105e616540ca81fb04f63a5c5c64283a25a0aaa12bc333066e35ea0fdc195083a05220f6c61b2cc20c020c4c0ef1ad5027e04f853f0c76252c0ee81d7006231ac02e416183be3a5c024827b0ca6410414c8ede827b10cc14140bf817e07ec09240bf81e20b3c00580bf065e255205fc0bf0016004409e8543028a05ac88c80a0827b0b3c37c858c817f1b540b0807d059e491c30d8049031204f400580bf062606c40f68199086212cc0b98e0a83630b3c197828b09b60bbc2f4800c831305841679247009255640018257017f002c00380bf0c7904f609e8087037104c604b8629032903867c081311e3101261e2800b05a2051400582d1009203fc09240498df214e42c686f901f63e4c02480e105c602d429c8189127e06c2024c0fb1f26035c00f86f9009202f4052437ba0b20dec82943c5817e0f121e4c22b15fe166c17943c7878e3e6c7d383811b510f1e1e3837b06f236ba1e3cda707163e7a1e2c53501f6002cb7080112f6605c434443c185d60bba1ddc16f024a021c04b43b986e6068a1d4c06506790e6617980010bda048c5758e96872b0194175846c872734241c7cd130bda2a221bfc37f13fa2dac2ff8b6086ff0dfc2f985ed16c90dfe54485e713f508ae115837f15110d8e8198d7f1b9e0d8c1bd9039204a13544418d7f071e373a1c8c37b20650e3e7c5839109de1bc41c7439188ce04dc75f438f89de254c366438d829215140b5436f8866087a03ac36f00e90de61bc807486ef0ddc03a437586ea01d21bdc37b00e90e1e1c3807487170e4c03a4381870201d21c2c38f00e90df61be807480cf019c03a437f8bf201d21b9c60500e90dc61c2807486db0dcc03a4367871a01d21b1c39100e90d1e1a3807486c3182c03a43578bfa01d21a9c4f50a810d4627a856a869b13d41e3434589ea0f22006c50f00190d06288800c867b144c006433b8a2a003219bc56100190cce2b1800c865f155c006415d82ba00320abc15700190cae223800c8617112400642ff8a660032175c52f00190b3e296800c8517110400642778c560cca019c3f30065093e37b94b2845f1d9c3cb40079322001a0d7c07d059d06b62ff82fe8337147425d418d8bce066a03ec1ad031a0044092851f001a01f402e41ad824a14ac0b7418d824a14a40a2417580160bf20afc30b00e905560ba8074829b0e9c17580748123055403a40839ef23ddc7b085c3197d009604181df045e2bac048807d031a359c156815f05460092048c14d0106077c00080f1045e0a2c575863504ee0dc44bb82ad060a0034048814725d21d243f981ad2aea06ba0a6c083045e2bac31a827304ed020e127828b08c608bc575863503be00041958977001a03540a680f10106165c0b782e10ea10cae117824f15d618d413bc915097d093e1178aeb00fa07e41a09368845f093c07886d5054a0a2c15b8aeb03be000434f861f065247e44bb8277045e484a127c0f1054a082c1458aeb0656077c8fc8977000200341278597029205bc1d981eb101a20443e087b10fae42240b58013028a0b84219832f08a615cc160432b85162bac07886d5056e0cac0ef8001057a1a7c194432b83be004457580f10daa0004750861f065305240cb882502490a2ea0e828b15d6067a193c64f0ce90c960cb889102490c662f681a2841303c403a830b0e02003421d815704110c5ea52800c80030004685427d800209f2133c00104cd0b0e00082c2862b000444c403b800200ea003c001000d0c4e00084948603000424741ed800207b217ec00105f90bce0008d1485db000441542e580022152170c00109690b7600083e4859f00043c442bd80021d62140c0010501045e000811684bf000412f40918002024213fc00104fd02a600080a8856b00041ca429f800212ba017c001005d0a1e000874a850b0004681427b80022faa13bc00104f509760009684849f0004af4424b80022432123c001120d07560008bc68373000459a41af800230d20d6c001189106ae0008928834f000453541a380022a2a0d0c0011621))) (q (ReplayFast.packedGroup 6 0x33e0b78087032e09b40a280b100020b844c196930ed61a2c08240a5814a07b402a86e726b102c605880010c3e03c204dc0cb013502c60788623016102f62e386688173556405e40a985fa3e1a039d51d197d00e601c838106f2372201cc3911b9d00ce19e96830019009606580a90172077c00080f10b2e187c12e80252c7a1a7c009807d042e04940cb80cf02920bf403986e500ca1d1c15382a903ba082c109814702ba00c4944898924860b9c1d8803900665e0c1e040b9859e515a039c1450026033c1238197024a077c00080f10b2e187c12e80cb004a197c34f807d042e052417e87770dca1fe43c3874701420a9c15483290346082c0a382b9057621bc944898924860b4c1ff81030f26034491a857f215e01ca054c0f5028e03c4065802503be0004153820b015202e40b7861f033502e600980ce8153004c06780cb1996077c000869f01ea051c009807d01e2187c01282a70416165c94480a9076a097443783cd042e052403e80b90dca1d1c2a48125032e091c17e832924862624b01825324e502a621b8433015205aa07ac2e30197077c009807d0002065c09280cb0329033e09282b1032d032e12e81a5034503260bc936e8037006c04fc055013e18c405fc02f00b900ee145832f02ae003200dc07b0076006c179819504f6032c03e8145024a025c0d180a10d4203242f981e71046211c400868b0b91026e01d81950076006c143829101521a8405f8131013502fe17981a30be6352a054c07b0289026e143807d0502203c3bf8324803700ec00d859b105a1fa4145810d221e1ee402e401b807601f403d80011d4202a4078825d00360a043bb880f01361fe43bf8097110206ac85c81228037033c05f801b012d033e22280eb051502fe35a91e6803701ec01d800100160d6c35a825d0036576c22584db028a065409281a305d206b204dca89034231640ea403f904a56ac4c4403b80f600fc00a8ccb007602fc067809b05e502fe000807d0016097c140809c807f03c4b70803f08e200042cb829f00f64d5c35a80bf050201f48aa81712a320c14075828b238603d41ad83aa81eb0dcc0d740eba1fa044c10a8d6a807f02fcb70807b05e6026c075803f03b60a8c07a40eb81e2068c0758623012d03ae140825d02ea05140928097032e3d2c263409b84ba026c00040bf84ba5b8400586f7017e0004075809b05e503ae00586f7017e01ec35a811710a2002c1ad93570d6a237c8aa80ea822f1bdc31994bf064e093c496833e819f1ad403d81f2817f01ec00a9359019e0d4c87e815d05290276078825d013901ee03d80bf022e00041dc807b017e0484934800b05460d8a090c0bf022e01ec005819d2a2204820a8cf7d1b862f8409b87531d75045e05f807b033a0a6c03d80bf022e598c00a815108ce0a6400582fd1f163e1c1c281a682a30054b31800b05460bf47bf8f8b06e2069a08bc0bf02a201ec08b863706621084b83817f033a409480d8075206505fe08b833100f65e6c05f83c8822f044405f807b0872045c1918467053207040f5817f070a1fa417241ebadc254aa08bc0bf00f649a408b800b034d070614c8363022e40ca0d3c2a305fa3e120bfcf1b205e04cc7c2415182a201ec005841682a301ec23282991afe04d2089c02b21fe07346b38d6a80f7001c089807b22aa311a089c0bf00f6000426b82f32266044c36e809a822702fc26b913300fa00041798595002201ec142811302a249a4ba5832f060a1b5c26041718b621ff43c381a3012e065c17e918e82a302fc12e84d7226601f400082f30b2a004403d82850d0602fc26b913300fa000417985950d3e004403d8285087211ac94882eb01f61b5c37282390e8e17b496882ed02fe069a089c11309ae10e42b4815082bf54640784151822602fc03d801109ae0bcc00380011d2e44ccbbc8151013701f40d18097013604920a8c3bb1a55044e26b928705d610e41db929123e601ec196915528d604366b38d6b055902fe08686b30872090408980bf00f6479a05fc15109b21acc12083bd0872057c17880bf237105460a8815f846a586a0a8c6b3048210e408581131201043612089910d66136421c811302160ef48a8869a817f03143a99704817b021c14882871a52089a058c1df012d0296375809e805f01540f08013013e02f407e86310dce00bc49f80bf2e3a05c405a9631014a363c7c9402f80aa0784009809f017a02c4318828705224ab413185b90b6a49240ed81570166031c11e834d0dfe04a415191ab1e0a50d4017409f83da065400980fd264e065c04f810d028a146c35086d70382054437281eb02bd054600980fd264e05440af41ed80262ad2086c53d0026043402a81e10f3a001c088832303b6002c2d641eb84e21e1c3b581ec82a30abc0cb407985fe07aa02ac07900a902c60588151273101e603c86e70002004c4ff809480f308240b783e1032a057c993819704e20abc04f86d700021a7c15f80790289082604f851d07c206540af9327032e09c415786d700021a7c4a841edad6a206a0f5c15704360ab20e0c01303da0a7a05ec6e7002602f20b8d6152441057e009809682b709c415682a904160adcb04409f82ae027a086d6fb264e03f204fc01321f9015600980fc803f08cc994401381e20434009801f013e0a940ab8151028e5bec0ef800125b6) (q (ReplayFast.packedGroup 6 0x11c01a86b300ba37946ef8ded06ee080c02a405d800201941be83790026164c6bf80451842011c01a86b31bb601746f440658002004c2c98d7f008a308402380350d66375c6f083851bc601763648055a0ca012619c81e1242900d6024803506e20db46f04035806a3792024c367070e0dd483340479afe002c20b801329ba011ca0d836d06ce371a023c001008a1acc2c996e105ea256c9734045800200ac6bf800b082e164c0098021026a53742758201032201146c38dc70b8632fc08e89fc808b0e04070403580ea37b2015c00b0056245402381f1052100ae6bf800b04c650d414c84172f59009625084a52c2a009200cc5a525f2173411686748027000400596e1006a008435992190532006481080130056488c2438d7f082e0c32015c29900164924059819f0089004e000803500421acc90c96e100320a648108d7f0016105c131836527825b3c0094019800200d414c8021184235fc005841704c6111407c8153003202d4207819f0cf25f442004019800200d401086b300564864b708019053211141b2922302d20114023c00b123d011600584171afe098c009c679002500d6000800b04c65b8414d804d008a1acc61084c924321b34bea84871c2e1bbc0e7810701de4ab4062805b06ca00d49118400808b000414d804d0016098cb7080450d620da444180b523a2067c4ca4045a432046420d9617018a568c2ee40338d32117cb02402583924ab200ec00109be577200ac0032eae2b04236400380021ba436586b100f6000c00a83af1c2611a406281290619000e00086e90d961a5c369853d003a000c29a85e300f61ac414880211322518c00d90cb285e1004baf874f1ef200cc684401d80021ba411180010dd61ba433f86cb0d2e518c87b80010dd21b2c358807b0dd619d41d6840f1c25006e00085e30115000e0ef800100360094374807b000624bc00e804502520314709404580f60f0a00ec0010dd224bc29a85e300f60bac46586d708d214ec28b8305061a48cc865820d21ee02cca1781f70802522400e803313721d3c68440338bfe0e3a00ec01d01be030467689bb21ca046c0b99332800711a403d96d500060c32017c92f00010096000846b0dd21b4c14c846e8037518c00d804d08dd006e9f680450dd201ec00ac0010d961ac404840038a7634b409340018002009400a809f0036001c001807b054619c4017402580360004003805c8003015400180250066011c04b800300021a7c09280b902dd011e019828500060a0403e8001013a049404b816f010e000c0cb80010d3e006c11482fd008e089c13681a2808f006c36b82eb00ca011c69340338066025c01980f104ba00042cb80030502006c008807d03460dcc144403380060092017c003003601ec27880a8805b01941e040038036002c003800100220b1c001802d005e2bac1cc827f003601ec09382f300661f8c078827b04ce4b64050402f8016006c03d80030d6e00bc0038c0521fa2c14a7787a280671fcc18c92c2805b006c0058007000610fc016807b0d6e1e8a009c2f705aa1214bd686671511000e00d800b000e000c8aa802f01d6002c017800300360044003800101e2165c12e82bd0066032c04b807d0d3e006c15987771086004c3b4874501f605f40a39589044900ce0058003005e049400d800b0022025c043816e80271a0c18740038016000c57581d70036004400380012dc2004c0bd81dd00920bac019831b015e12ac0d1816f062a05240ca8f35058500ce018815d0065012600d81d72dc205ec078801100f60e344658ff923020124016834502de0ecc15a8f3a8093006c0ee80132dc24054701810d06360d5418192070bbd000e00d807b0df2002c27085350476092c15a8251003608bc092800b002205bc02480a7012e021c00182991c3d006e04d80a50162002c0648097028a068c13780d10be617fc17980012c2605bc00d80490b5205ac99787c30ed20a3c065401b8136002c01781250162006c0a28315017d03460a281a30162025c04d800b014a034406e816b0bc220843df936f01950376058801a81a3026c00580d101ba16a40d180a50162025c137865f056a040c07a82991949040e0a2809b0016034406e85a902d612cc15a961303c202c402480ff09da04947138f4481eb3ae40e28e9081bb029432f827a81a302c400080970192026c005802f024a0acc0af40cf818644ba064c09b001600bc03e40b183460514064816f014a077c00085ff0cbe02c4293831105be1fec3e280d103f6004c1ee8125013a05dc06740d18136002c052865f0092058413b843308620c1c0b540c984fa026a052c145032a032405281490136012407880d119960374375816f002a0004188816b023a12cc88a91c881bb0054000809b0092491c16782e100022e9418e40d1813603c400a800100922ce48bc8ccb037103260ca80c90136002c065c02f0249032604d8aeb036e006c05fc0a1033205aa052c09b15d6006a04dc0a5032a051405f8125032e1a8405f807d014a02c415880ff0196026c14882870192068c6ec80dd053234c2064c2b70552051c05f807d019205aa05fc0bf014b009405240cf85d2116a052c0a51996025c12e819708c602c40a281a311f20522052c0a50502068c058816f032e025c0a28125010e5564067801505fa463c3bf8d271e95) (ReplayFast.packedGroup 6 0x5944978a7f0092264401b8a4d14b2194c00481df09660102024c001004228f40b28a890de201344978a7f044208ac0248a4d00f629643558347009d015600080210685013e5448a850012166405e404980460004378804d125e29fc0b2822b1512008451e8221142e1a842938a852b3200242cc83eb0ef60122026c00109ba29642718a4d0862139c2558021147a2a140268a771aee02ac1ab8a7f073a2a22026c0230002008451e8a8509c6293429384dd14b2139c11b8fa90f861ebc3e286a10de2285c0b28a8904424b1c160804993da0b3c9ff404181160a447ff4021806614dc0008005004213740154011800a01ec008802080675af400040318c3e2a1200fc02300f6055c18b80cf003e0a0a012c02316862e5c0148c890376009423a811d04c63fe45268ee31de607f40ff8ee5239a3602014c0231686009423a8b97036a04740118001000a008410c807f04c63fe47714025804a118c28f803118e100960128c91000231c401b800a804b29340118b97004a00a46448c7100621b5c0d240318002137437882cf065e161a014c02500462e5c0dd82b1149a2f740724025800231c464f913b0015008e00082a10009003632c85df016e2db465f811d1e7e3c3477e91d51e810016000800b006200144b2884d09ca010400696e1051a24c2006c001000a25940b286ef0062012464c82c5053603540cf804d01a600a2002c0010062002c011804900660014027914d0caa3264162912d035203548d5813527d2137c0128a7f0d621b34374800d06821a64903918c809f0004bd58a7e800b0004018804922d20014bd58054800b000402f86f32f0a00c4005804f09be5d4c272804922d20014019829b009a019449682ad17a2055c465805d27d1019600086f30439017e02491690062015664c813f235650d2027c001009200c42f18655193246ac09a403180aa00c414d804f2eae3c52027c04f004621f402ac04f0016008c0198ced0002137c01887ea809f0a6c000800b006201248b4800500aa534cbd580332eae3c54450886d037e3df2011c00b0002534c00085bd009200c4027805f0bc62134011865b05b6104420784768047000402f85e3009216f40fb8005006200cc011814b00e1008e00085bd009e017c01197630bc601240188065259e19547aa9007201a13dc19d83410d2e0a4a032c04f00be008c02485bd03ee001401880650b8201a48058f1508f24032034c001009207dc00297630bc600cc16d82c506d606a417d833b207a017602e804480cb3c8c81f84792075008e00085e3009216f40fb8005006200ccb9786550296008a02fc0490b7a07dc0328c7f00be03ca032c04f009216f40fb803100ca01a432d80c50822103c0949731201901a600285bd00d101962de807c809f01242de81f7009e019403a806500fb000402484e50cba0106000803305b6010424c4075800a16f4018807500d3197c04780552ec60e7c1d19007200601a480440758b7a00c432d840f011d01960008049006200cc2f1884d0cb632cc16d841100e9013e63f80490b7a07dc0188033009e019403e90110c1e03ca03ec0050b8203cc01880330c1e403a032c001006200cc2f1814b0fd632ca027c0490b7a07dc019804f00be32cc032807d01d240da03ec5750aee40ba032cf8d009216f40fb8065000901d680691392015017e00283a300bd01c680885c1201d01962e08f8a80bf53742e088e2809f01242de81f701e5008e002802327ca11e49c940498002012412c895d0002002c061804f01660a6c956841702ba46ac0268157022a139409a40498186012202ad00f03ca07f41a591cd1fd1013e061804f00be0122027c0550066013c012405f816645348d582592869017601281e700e5015606180c700660d440008031201a0964059895d082e46ac9f4404f80024ff4059800b2356137c20b8134809300c412281508063000401886f326b90116af58b5e806b315c0f38b368063000415b803305520a9c14d96e1001603bc0e881cd009a00c401a841709be1394beb81570302060c465965f05ae448c06982172f321bb436192191b9a4ebc1ae804506fe3d9a022c03311965df40228025072d00d6000829b009a0adc15381cd055203bc00596e1006a23d46ce96470da500d600082b7006a0a9c16b884d03a20aa426490cd259e194c024977d260e3fb4820902d07fe06f47c5404980020adc15484c9259e433415382d7109a0744019837f1de201145448a770bce011e65f84b919d9011600281fd26ed00d614d82a7039a002cb7082a901de01340188a2505f20e9a019c035006500e60048a7e806b035c00040338536000400584e70de201c42c8402baed60002012ca590a8a29b2005c00b0027008414d93a30072002e00080350056004c0058c21082e35fcbe7815500be013c00086b3082e009403d803317a2056201cc0210026011401c9024808b008402280390042004c6e340458042004c1c0838b203d00d601a8001008a30840fc80fc806b000402a800b002600ac20b8d7f008a308402380350d66098c02482790d92597c02e835f088612a4b0a92ad02ae0d44208824d0cf20dec0a78a8906ae020202ec0450016105cb70805d03ba019480a84452dd5019614c804680bb00043b180448093000402286b30b26012202ac0010026164c6bf80451842)))) (q (q (ReplayFast.packedGroup 6 0x160018463003633a45818b69098a06fc31482af000a051405e8cba80370024009c5ff00590046009801b1afe022c00480550021006e001808b002600dc00d809d013e12cc0048055024a022408e80270062008c0024031800202fc03b85f31ff9009e001809d006e145c2318527016e00cc00080bf012e08ec04d85f31e89006e00d80130116015400180371ff2007cabe802718e200c408f89ab0d4225440ad851b02ad00c60108d30804f000c3148009006e3fe400f811d1686009c5b685f3005b008475c4027800612cc068846316be049c051401f80423a0a00dc003006e022c37182af00122b7402a957d15d212cc99791811ff21f1c77a8f130e6607fc0a04005823a10c42598e0b1a9234d40028d308027004c544808b2cbe03bc010813480272dd402080130006010405f808b151246047fc8017023a00542598c9e802f010466340159e8a3c3c0fe8efe8023019c1b08dc0800f055c17f818a8007001c001807b0182004a001c015002e35fc05480030022009a00bc07b0026005c008807b0152000c23593ed08da0c6c70980bb018a03cc04c818901e60aa200bc07b002e00b4bb1803101520eb200bc0170036103400f80e5078d007e03d80a9052d006e03d856c802f001c90d801f01f900460038697002202e200ac0070a6a01a42c8400780e2005c0a6807b00e202dc018801700ba02c41968007002a042c230801b0d35017699891d88037380c05691d8802b029c0428007021600c419680b108c201c4088831b00f6005400b80b700ba006a003c031065a029c042807100f6005400b80070dd202dc1ca846d1196475c46f80fd0037022c00d814b01c2020a042c0310dd2029c373807101ea0214196802103ae4352042c6e900e20462041c0831ee1005e01886e900e2005c0429465016a432c1d780e3004f008423640178062001c05386e70292009c00b80f503c5052637480b100e2258c34d80e302330084239406d91963eb4036814881c701ec038801500620e84230830c819f1bac0674019a302029c08c85df0b46168433c8019020501961788064800b038c0024115822a0012059c0b3000902c6058800480e301c40024025804a24d20a5c24307120e0ca3f414980c2312a06fc0df287905166a38d492c0504fe04e8dfd2ed904d675292771d365d9c0fe8e98826302fc0548c88823f18a40da931d023d049e0df8d38805300a44cf40e1813e03843c741258c3a01f2089c2ff01d1016e02d8112824702ac9e84121804a267a042c00300f60dac8f2843d08d5008e011808480030804000411b82ca000208cd18d0001045e011816681c7008c071411584aa0002089c02325b500de01b8000821b0cd400040d580460352037c06f0001041e01181ca820b0e6c000405b8046016a081c023122903e6011872881eb008c34840f380460b6a078c023082d03be011854681d7008ca3d40e9af320002072c0232ebd0386011976081bf008cb6740dd8046456a06bc0231931034ea58800081a3086400040cfa2ba0002065d13b00010326a518000818f4e7c00040c3a3b60002060d141000102fe2738000817b137c00040b98d96000205bc6f1000102ce363800081631b1400040af8d660002055c6b1000102a62728000814f1bbc00040a580462e2a050c02312d9027e0118ba2813b008c5cb409b8046281a04bc023171102460118bbe811f008c58e408b80460a42044c023163d021e0118bc88103008c5de407d80462f1203bc023178101d60118bb480e31b24000406989c60002032c0010046436406380b50112103cbd0405f8002476c14b405d83a6061202ac0230115013e0118840809b000461081d8809300944cd403f804a2462006c001000a1b2426f83a32356473405980b524b608c433f800c8073008c0c9403180f6004a008c00100f613940094009802200c452686a1001100c6000800507b2000a004c023000200e4018800b001224ac50b8a6d037e280c262819901fe296401f84df1a7900c6024803114ed0126000816506422a2201cc0230002004417f800914da14fc51e86e9142e06fc0058a8507661db48ed8a588023008c0008a17001229b40df801114ee0594544803913da0abca24877f009205b452684630d4201dc54240498002008c50b800914da06fc0088a7702ca2a2401c89ed28921dfc31482af0522022c49585251a6e101a01cc26b002300e451e804903f2008c0008049007228f431d800914da004452684c5142e06fc49580ff009a013c9528a88809f1a7c312803e809b00040028d3d0d92430a024c0010046002401c8a3d0022118c50b8a6d037e27b4b548a8901160a44a24877f1a7210aa01cc0230d3e285c0048a6d037e280c1e685230c56098c20b9599007202144f680fd212224acaac80871c5e0a7470c403980460004acc8a85142e002453685230d3e06fc315800b2f322a2420e8039047e2934262858319b61f9a01cc0010046285c0048a6d2f322a2420b8879125600fc1a780fb01fe12ac0eb830d091a2932004d5990011008614c80048013002c0008023150a008451e800914ee18ac34f821914fe01245268055038653c4ab78a8900720632024c0011406086453f86ad0042002453b804d147a149c188804114b210c4259811d1f521ef43e48b3b09010106610800080130004011804d0de2) (q (ReplayFast.packedGroup 6 0x33fc03b804b00ba344c0658047019232fc62b8431023a1abc28087bd0f8e1f243c38481116233b403981bf0226463c584404b801600a403b8b6d139e06d40cc8037197d011e00584ab0196015c023401181e20044255804a800715c400184c5002d015e005802f00ae162202cc04d096632ca008c00b001e004400080bf017a016400dc081003a004c67481bf16d2006c0cc81b301f603644e440598016004400080bf017a016404f807500bf017c072803101920294096807c80bf022408e80310332050c050872f0f7e140406480a480b301640058011026206fc05e8017004e047402f40598016003c00880bf017a02cc02c8cb3037e019461b8311008a3692032c00b0022000406382690c6602fc05e8cb3037e1a7c0248d23198600e430f83bf135501660058011017e0124004800100b20034188850100a21f1c3df87870fce01945af8959037e463c94e811315350196005800f002202f4059811d1ff201146c5400d966e312c0df8199036600344c740598016004400080c704d218cc05f80490d3e0164032952f077e00e44ac4065801600440008633017e019401c80e480cb002c08e8011017a017e7fc8d8080b3002c0088001017e187c5b88cf1037e066406489d28023002c01780010196002402f847b00b200441d7405f875a002a02ec65f0001016e36b800c802300440324003800607a202bc01100bd0156008832680a7000c03f404f8006045a017c011005d01360018c888093000c231404580062142021c00317b901060089560807f0044bbf403d8022552a01cc011216100de00880c28063000c04e402d80062b72014c0031929009e0018b42804b000c64d401d8006324200bc00318e100560018c9e8027032c65d4011814e0002007c11b0001003608980948003000407d800d00b600248c080f100225eb2006c0130002003c07f80a10012004c043800101f6005c005918101e20094153965f226e005401391ab016a522c0098005003a219c3a7800d0256199c1664027800203ec00b80f123025eb200ac1ef0185004e004801304ea005400ec0170002003c08080fb0016460407880d9004a5eb403591ab008607bc9ef818f030e02d406b80c30a06009c24d8ff12cbe078c10b858f069a1d3c0958ef51c3a3c34785805701b500560098017000203ec005918101e25eb48d580150b1e1d3a00ac01304ea005c000812b037e04e478980150be602fc1d18ced0246013a009c00101f60074005918101e2005c012934b01b25eb403591ab008607bc9ef8187016a035c06181532cbe0d342c78027002602cc1d285dd00520e4c0364029825606fc16580931de9004e8c0800101f6005c07897ad2356035c013801302560b2c09c8f0e8027002c00080fb003a460407880172f5a009403581ef005e46ac06b8027030e597c9ef9489028e030c06c800f00260b2410780451a2634242f693e0804f033401e4025817e071c0358f92803b000400780ff13ad003e0078003013a0c2464f400f8006003c0ef809d003a32240108c9f149a32442ff81f9193630bc02994248043000c090401d8006003c0008041022a02cc010802901f6034c29c97db020e46ac00e400f8006000407d808b027e002c0078041017e008400e806b1f26000c0144021800602dc11d85390241007607d8020801f000c09f808b013a000464481bf001e02bc059801300390086205813b27e9007600080fb01e20c32009c3c31eea04bc772400f8006007404e8c89037e022c09f800b000203ec009806b03de030c05c83c3074a0e8c0c781871c663dcc7b78f710a063ddc007401d8006027464481bf08c604fc0458025007e012469c8d370c52465a009c003027e022c00080fb01e21212002c003013a12cc04f4001802600040ef808100120014000801d002602340ef8b69003f058c682401380120074002801f0042004c03b4021a302007c0048005000200840fc80130006027408480a4804315c42ff80e51ed2004c0f38088803f0024002801d0002007c0208ced16be01d40b18cf0803f03c48c0800b001217fc00f80bf020a008404f804d169e058c6614021800600242ff802116da2d0c59b84b30f350086001811d1e8a3c0c25982d8803f33b45af8673196500760018001000a002c06884632302077c078801d0012006c31285ff003e32246598cf1096610c436a8e0b040e03e40fc8c4a803f000c0008005001603440ef918101e20074004801b0bfe004c04f808900fa047477980e503f2027438380a4802717fc009401b8006118c5b48cbb19d20204648811d09664bc49974013837e0084752400595120004043918101e2001415b82a70422004c0758021026a0b2c00f91cf1d4d004e00282b7054e46045448039002500168c08a89000a004c00bc0390205004e0108970800b4604002801181ae46aa002c001054e033410880eb0079000602a808b005a00140088d09000a2a24000808b06e617b48c080f1003e004c0478091023a007404f40138006118c544808b19ea06fc5898d3901cd00060208005002200041bf8027002d0016008800b0116001402080bf01a20154009837f0036009e08e808b00423fe4741401b808201342f385f314a1004e75c8ffd2eae3c4c0998f78800b0044002808b0012020402a8012800b022c005801100aa000c002801b1921) (ReplayFast.packedGroup 5 0x12ac0df8021004e005c00cc1b3000d00560058031037e00a40048021004e00947078015005a032c08980030366005a003c00500d6001a008c063000b002c0028001006e034400880310112027c03e8075006a0294319803901ca066405040118016003c0198005000200bc255803701a200ec0088cb319e2006431f865101aa082c30b880d0f8214049b78c4b0192270a008c00b0076001400480330d3e00040688049005e12ac01b80112a5e2dc45a780e70c3e2a6c0748035166e032412d85ef12b100d609680328023002c0028009006600040688049006e00440df803d11a624dc0738ae90c6a460402a8034807b002c0df803b000a0024019800101a2012401784ab023a06640d9803d0086039c02d9504808700cc002802f095602544a2403d801e00cc0028001015603a4089825b131e03c418880451dd100ee0058005001200cc00080d1009200bc2558037002e00840138043009a039c0df802d0366044a01acd3b277d00ce002801b8016003c0688001005e12ac01b801a800b002c0078011008e00240028b6903ce007c4e480010196004c01a803b292a00ca01dc00b001e004c0409459022633a40df81b28067002c0078b69023a02040048033017e33a40df81b300f100ce07b8eff01ba04a200fc00b001e00245b4801d010206d40cc8013003e3422002c00b008e00242ca85ed0066008402e803b010e022400280a1019603fc04f92f70332029408680e48077002c02e80470066008401d81d703ea014c5ba8959019618d415881b5169e00f49b74053801600242f681e700a6275c01a8f691fbe02fc0724053836a3da201dc00b0042002401d881f128a2c4c0da80cb03322ba201dc00b004200245ba89591536032ca4d810f169d00ce02e8032804b0024018802702c60092019c00b008e00242f68595002200cc0028035002a2dd440f84c5027612cc5898cf5198e07e40d8813d18c100d600584ab0196015c0018058800b002c04380cb000900ce0058047001217b42ca80330062021c06580c9013e13e405240338016011c00485ed0b2a0044029803b026e00cc03280c9001217b42ca92f700c200d41a440338016005467a92f70066318201dc04700a6002c00485ed0b2a383c01d80c900c2019609880570099018600580cb00ca516465984f9189500ee00a8b1319ea07e429c8c611a3213e46bb8cc7086600ea029c0090bda16540df8e0f00a6005458981f918c24bdc13280fb01b1014e00580090196032401f801700a6009c08e91811ff23c0a01fc00b019615c40328635022600fc465826500c200d47f0406595d213e45674047801e002c0048b6d0052))) (q (ReplayFast.packedGroup 3 0x1400580cb002600542b88049002e2db45a78b37005e10c43158311074a0e8ca97801d2625001e002800b002a001c01783a50746005c00e80192c4e03b400580cb002a15c40068c3680330064005401d801615c401180198c6a0102003c00b0196004c65f81bf0366001c0254013801e002c00880150ae201242de800900320004065801700262d3c04f8c370b2a17b4262881f062200fc02889aa803300040078015095a002400b8019014a013c040862b116d00660078015095a007400f8b69037e00644e4401d802e005425680090ae216542f684f90019005e00291cd018d0056007801d001600c400a802f006e) (q (ReplayFast.packedGroup 2 0x440658017001a33a465982051895004600780110006001c004801319d22d7c39e81e7089d004e000800b019e477c8e68004801b000c00580050196016406791cd23bd001e001800b19da02fc02585390055000e000800b002215c4065800d0006001c02f809e800f001c006c00f0026006c67f4007800e) (ReplayFast.packedGroup 1 0xb000a000c003802f00d6000406883a3074a00dc0558cb3002e01bc5af8c4b0032047406f955507ad001e001800f0016001c009804d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38263 : (runProg 6 (evenMask 217) (s38263,get4 s38263 0) p38263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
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
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h76 h80 h82 h84 h90 h91 h93 h94 h104 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3787,(R Z7732 u116 116),(R u1 Z3 1)⟩,⟨Z989,(R (R Z5100 u84 84) u91 91),Z989,Z989⟩,⟨(R u7 Z1995 7),Z5691,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2680,Z6889,Z2680,Z2680⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4244,(R Z7851 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1210,(R (R Z5187 u84 84) u117 117),Z1210,Z1210⟩,⟨Z2212,Z5769,Z2212,Z2212⟩,⟨(R u57 Z2935 57),Z7040,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u12 Z455 12),(R (R Z4726 u63 63) u127 127),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u65 Z1704 65),Z5301,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2323,(R Z5857 u117 117),Z2323,Z2323⟩,⟨Z3322,Z7224,Z3322,Z3322⟩⟩,⟨⟨Z683,Z5002,Z683,Z683⟩,⟨Z1828,(R (R Z5597 u63 63) u127 127),Z1828,Z1828⟩,⟨(R Z2479 u64 64),(R Z6749 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3616,(R (R Z7446 u28 28) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3827,(R Z7750 u28 28),(R u65 Z26 65)⟩,⟨(R Z1099 u18 18),(R Z5131 u84 84),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z2048,Z5708,Z2048,Z2048⟩,⟨(R u62 Z2780 62),Z6908,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z294,(R (R Z4468 u63 63) u127 127),Z294,Z294⟩,⟨(R u90 Z1433 90),Z5240,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2237,(R (R Z5788 u63 63) u127 127),Z2237,Z2237⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7078 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z532,(R Z4915 u84 84),Z532,Z532⟩,⟨Z1744,(R Z5443 u91 91),Z1744,Z1744⟩,⟨(R u62 Z2360 62),(R Z5969 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,(R (R Z7255 u28 28) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z722 7),Z5021,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1848,Z5622,Z1848,Z1848⟩,⟨(R u121 Z2547 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3658,(R (R Z7474 u80 80) u104 104),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R (R Z7768 u28 28) u116 116),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),(R Z5150 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2121 121),(R (R Z5731 u63 63) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2826,Z6962,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z329 71),Z4578,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u93 Z1581 93),Z5258,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2253,(R Z5811 u117 117),Z2253,Z2253⟩,⟨(R (R Z3097 u28 28) u64 64),Z7138,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4934,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1763,(R Z5471 u91 91),Z1763,Z1763⟩,⟨Z2396,(R Z6493 u28 28),Z2396,Z2396⟩,⟨Z3452,(R Z7286 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z782,Z5040,Z782,Z782⟩,⟨Z1902,(R (R Z5646 u63 63) u127 127),Z1902,Z1902⟩,⟨Z2620,(R Z6837 u116 116),Z2620,Z2620⟩,⟨Z3710,(R (R Z7592 u28 28) u104 104),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4117 u63 63) u127 127),(R Z7821 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R (R Z5751 u63 63) u127 127),Z2171,Z2171⟩,⟨Z2884,(R Z6993 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u71 Z363 71),(R Z4659 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5278,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2279,(R (R Z5837 u63 63) u127 127),Z2279,Z2279⟩,⟨(R u62 Z3192 62),(R Z7173 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z652,Z4984,Z652,Z652⟩,⟨Z1808,(R Z5494 u91 91),Z1808,Z1808⟩,⟨Z2438,Z6724,Z2438,Z2438⟩,⟨Z3521,(R Z7412 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5063 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1960,Z5665,Z1960,Z1960⟩,⟨(R Z2663 u116 116),(R Z6864 u104 104),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3756,(R Z7630 u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R (R Z7736 u28 28) u104 104),(R u1 Z12 1)⟩,⟨(R (R Z996 u18 18) u28 28),(R Z5118 u84 84),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u71 Z2018 71),Z5695,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2684,Z6893,Z2684,Z2684⟩⟩,⟨⟨Z268,(R Z4330 u91 91),Z268,Z268⟩,⟨Z1223,(R (R (R Z5191 u63 63) u84 84) u127 127),Z1223,Z1223⟩,⟨Z2219,(R (R Z5773 u63 63) u127 127),Z2219,Z2219⟩,⟨(R u57 Z2940 57),Z7046,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z473,(R (R Z4730 u63 63) u127 127),Z473,Z473⟩,⟨Z1723,(R (R Z5306 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2336,(R (R Z5861 u63 63) u127 127),Z2336,Z2336⟩,⟨Z3335,Z7241,Z3335,Z3335⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5008 u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1832,Z5603,Z1832,Z1832⟩,⟨(R (R Z2502 u80 80) u104 104),Z6755,(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3620,(R (R Z7450 u28 28) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R (R Z7754 u28 28) u104 104),(R u65 Z30 65)⟩,⟨(R u82 Z1103 82),(R Z5136 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2054,(R Z5713 u117 117),Z2054,Z2054⟩,⟨(R u62 Z2787 62),Z6920,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z298,Z4480,Z298,Z298⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),Z5244,(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2241,Z5793,Z2241,Z2241⟩,⟨(R u57 Z3022 57),(R Z7097 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),(R Z4919 u84 84),(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1751,(R Z5449 u91 91),Z1751,Z1751⟩,⟨(R u62 Z2367 62),Z6059,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3415,Z7262,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),Z5027,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1866 u104 104),(R (R Z5631 u63 63) u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2572,(R (R Z6788 u80 80) u104 104),Z2572,Z2572⟩,⟨Z3671,(R (R Z7482 u80 80) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3877,(R (R Z7789 u104 104) u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1141 7),(R Z5154 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2128 121),Z5736,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2838,Z6974,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z333 71),Z4590,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1608,(R Z5264 u117 117),Z1608,Z1608⟩,⟨(R u12 Z2257 12),(R (R Z5816 u63 63) u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3116,(R Z7143 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R Z620 u29 29),(R Z4954 u91 91),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1787,(R Z5475 u91 91),Z1787,Z1787⟩,⟨Z2405,Z6519,Z2405,Z2405⟩,⟨Z3470,(R (R Z7297 u28 28) u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5046 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1922 u117 117),(R (R Z5651 u63 63) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2635,(R (R Z6843 u28 28) u104 104),Z2635,Z2635⟩,⟨Z3716,(R Z7596 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z164,(R Z4123 u84 84),(R Z7826 u104 104),Z164⟩,⟨Z1182,(R Z5175 u84 84),Z1182,Z1182⟩,⟨Z2180,Z5755,Z2180,Z2180⟩,⟨(R Z2899 u64 64),(R Z6998 u28 28),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4682,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u1 Z1663 1),(R (R Z5284 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2289,(R (R Z5842 u63 63) u127 127),Z2289,Z2289⟩,⟨(R u126 Z3202 126),(R Z7194 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z657,Z4988,Z657,Z657⟩,⟨Z1816,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1816,Z1816⟩,⟨(R Z2450 u127 127),Z6731,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3531,(R (R Z7421 u80 80) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z938,(R Z5070 u84 84),Z938,Z938⟩,⟨(R Z1973 u104 104),(R (R Z5671 u63 63) u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2668,(R Z6874 u104 104),Z2668,Z2668⟩,⟨Z3760,(R Z7688 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3808,(R Z7740 u28 28),(R u1 Z17 1)⟩,⟨(R u93 Z1051 93),(R Z5122 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2023 71),Z5700,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2691,Z6897,Z2691,Z2691⟩⟩,⟨⟨Z284,(R (R (R Z4366 u63 63) u91 91) u127 127),Z284,Z284⟩,⟨(R Z1230 u84 84),(R Z5215 u91 91),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2223,(R (R Z5778 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u57 Z2946 57),(R Z7051 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4906 u84 84) u91 91),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1729,Z5310,Z1729,Z1729⟩,⟨(R Z2345 u125 125),Z5866,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3357,Z7245,Z3357,Z3357⟩⟩,⟨⟨Z705,Z5012,Z705,Z705⟩,⟨Z1836,Z5611,Z1836,Z1836⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z6759 u104 104),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3644,(R Z7461 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,(R (R Z7760 u28 28) u104 104),(R u65 Z34 65)⟩,⟨(R u82 Z1109 82),(R Z5141 u84 84),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u57 Z2086 57),Z5719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2809 126),(R Z6934 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4510 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 Z1516 62),Z5248,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2245,Z5800,Z2245,Z2245⟩,⟨(R u121 Z3046 121),Z7104,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4925,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1755,(R Z5457 u91 91),Z1755,Z1755⟩,⟨(R u126 Z2382 126),Z6127,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3437,Z7268,Z3437,Z3437⟩⟩,⟨⟨(R u71 Z751 71),(R Z5032 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,Z5635,Z1871,Z1871⟩,⟨(R Z2585 u18 18),(R Z6808 u28 28),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3677,(R Z7568 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4062 u91 91),(R Z7801 u116 116),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1148 7),(R Z5159 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z5741,Z2151,Z2151⟩,⟨Z2858,Z6978,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4619 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5268,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u12 Z2261 12),Z5825,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7156 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4960 u91 91),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1792,(R (R Z5484 u91 91) u117 117),Z1792,Z1792⟩,⟨(R Z2425 u63 63),(R Z6559 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3501,(R Z7338 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z849 65),(R Z5051 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z5655,Z1928,Z1928⟩,⟨Z2655,(R Z6847 u28 28),Z2655,Z2655⟩,⟨Z3735,Z7612,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4179 u84 84),(R Z7840 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1197,(R (R Z5179 u84 84) u117 117),Z1197,Z1197⟩,⟨(R Z2187 u122 122),(R (R Z5760 u63 63) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2908,(R Z7020 u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4691 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1689 65),(R (R Z5291 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2293 u76 76),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u126 Z3302 126),(R Z7199 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z665,Z4992,Z665,Z665⟩,⟨Z1820,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1820,Z1820⟩,⟨Z2454,Z6737,Z2454,Z2454⟩,⟨Z3550,(R Z7437 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R (R Z5090 u84 84) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1977,Z5678,Z1977,Z1977⟩,⟨Z2672,(R Z6879 u116 116),Z2672,Z2672⟩,⟨Z3764,Z7702,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7745 u28 28),(R u65 Z21 65)⟩,⟨Z1078,(R Z5127 u84 84),Z1078,Z1078⟩,⟨Z2042,(R (R (R Z5704 u63 63) u117 117) u127 127),Z2042,Z2042⟩,⟨Z2744,(R Z6902 u80 80),Z2744,Z2744⟩⟩,⟨⟨Z290,Z4448,Z290,Z290⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5220 u91 91),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2232,(R Z5784 u117 117),Z2232,Z2232⟩,⟨(R u121 Z2961 121),(R Z7069 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4911 u84 84),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1739,(R Z5434 u91 91),Z1739,Z1739⟩,⟨(R u62 Z2351 62),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,(R Z7250 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z714 7),(R Z5017 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1842,Z5617,Z1842,Z1842⟩,⟨(R u57 Z2518 57),Z6763,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R (R Z7466 u80 80) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3863,(R (R Z7764 u28 28) u116 116),(R u1 Z40 1)⟩,⟨Z1118,(R Z5145 u84 84),Z1118,Z1118⟩,⟨(R u121 Z2112 121),Z5725,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2816 126),(R Z6940 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4551 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1558,Z5252,Z1558,Z1558⟩,⟨(R u12 Z2249 12),Z5805,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3071,(R Z7126 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z559 12),Z4929,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1759,(R Z5464 u91 91),Z1759,Z1759⟩,⟨(R u126 Z2390 126),(R Z6307 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,(R Z7278 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z773,Z5036,Z773,Z773⟩,⟨Z1893,Z5640,Z1893,Z1893⟩,⟨(R u82 Z2605 82),(R Z6816 u116 116),(R u82 Z2605 82),(R u82 Z2605 82)⟩,⟨Z3694,(R Z7588 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4090,(R Z7811 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5164 u63 63) u84 84) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2161,(R Z5747 u117 117),Z2161,Z2161⟩,⟨(R (R Z2875 u117 117) u127 127),Z6985,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4646 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1641,Z5274,Z1641,Z1641⟩,⟨Z2271,(R (R Z5831 u63 63) u127 127),Z2271,Z2271⟩,⟨(R u62 Z3181 62),Z7167,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u93 Z637 93),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1797,(R Z5489 u91 91),Z1797,Z1797⟩,⟨Z2429,Z6718,Z2429,Z2429⟩,⟨Z3510,(R (R Z7360 u28 28) u116 116),Z3510,Z3510⟩⟩,⟨⟨(R u82 Z897 82),(R (R Z5056 u63 63) u127 127),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1948,Z5661,Z1948,Z1948⟩,⟨Z2659,Z6857,Z2659,Z2659⟩,⟨Z3741,(R (R Z7625 u104 104) u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4188 u63 63) u84 84) u127 127),(R (R Z7846 u104 104) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1202,(R (R Z5183 u84 84) u117 117),Z1202,Z1202⟩,⟨Z2196,(R Z5764 u117 117),Z2196,Z2196⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7034 u116 116),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R Z436 u89 89),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u65 Z1698 65),Z5296,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2316,(R Z5853 u117 117),Z2316,Z2316⟩,⟨(R u126 Z3306 126),Z7218,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z675,Z4997,Z675,Z675⟩,⟨Z1824,Z5588,Z1824,Z1824⟩,⟨Z2472,Z6744,Z2472,Z2472⟩,⟨Z3609,(R (R Z7442 u80 80) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R Z969 u91 91),(R (R Z5095 u84 84) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1987 7),Z5684,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2676,Z6884,Z2676,Z2676⟩,⟨Z3780,(R Z7723 u104 104),Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3789,(R Z7733 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z992 u18 18) u28 28),(R (R (R (R Z5101 u63 63) u84 84) u91 91) u127 127),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u7 Z1996 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2681,Z6890,Z2681,Z2681⟩⟩,⟨⟨Z247,(R (R Z4249 u63 63) u127 127),Z247,Z247⟩,⟨Z1212,(R (R Z5188 u84 84) u117 117),Z1212,Z1212⟩,⟨Z2213,(R Z5770 u117 117),Z2213,Z2213⟩,⟨(R u57 Z2936 57),Z7042,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z458,(R (R Z4727 u63 63) u127 127),Z458,Z458⟩,⟨Z1706,(R (R Z5302 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2325,(R Z5858 u117 117),Z2325,Z2325⟩,⟨Z3326,(R Z7225 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z685,Z5004,Z685,Z685⟩,⟨Z1829,Z5599,Z1829,Z1829⟩,⟨(R Z2480 u64 64),Z6751,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3617,(R (R Z7447 u28 28) u80 80),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,(R Z7751 u28 28),(R u65 Z27 65)⟩,⟨Z1100,(R Z5132 u84 84),Z1100,Z1100⟩,⟨Z2050,Z5709,Z2050,Z2050⟩,⟨(R u62 Z2781 62),Z6909,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z295,Z4471,Z295,Z295⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z5241,(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2238,Z5789,Z2238,Z2238⟩,⟨Z3018,(R Z7079 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4916 u84 84),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1746,(R Z5444 u91 91),Z1746,Z1746⟩,⟨(R u62 Z2362 62),(R Z5971 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,(R Z7256 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z723 7),Z5022,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1853,(R (R Z5624 u63 63) u127 127),Z1853,Z1853⟩,⟨(R u121 Z2548 121),(R Z6784 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R (R Z7477 u80 80) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3874,(R Z7774 u116 116),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1135 7),(R Z5151 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2123 121),Z5732,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2828,Z6965,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z330 71),Z4582,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1582 93),Z5260,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2254,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2254,Z2254⟩,⟨Z3103,(R Z7140 u104 104),Z3103,Z3103⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4935,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1764,(R (R (R Z5472 u63 63) u91 91) u127 127),Z1764,Z1764⟩,⟨Z2401,(R Z6495 u28 28),Z2401,Z2401⟩,⟨Z3454,Z7287,Z3454,Z3454⟩⟩,⟨⟨Z811,(R (R Z5041 u63 63) u127 127),Z811,Z811⟩,⟨Z1919,(R Z5648 u117 117),Z1919,Z1919⟩,⟨Z2623,(R Z6839 u28 28),Z2623,Z2623⟩,⟨Z3712,(R Z7593 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4118 u63 63) u127 127),Z7822,Z141⟩,⟨(R u71 Z1172 71),(R Z5172 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2173,(R (R Z5752 u63 63) u127 127),Z2173,Z2173⟩,⟨Z2885,(R Z6995 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4669 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5279,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2280,Z5838,Z2280,Z2280⟩,⟨(R u62 Z3193 62),(R Z7189 u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z653,Z4985,Z653,Z653⟩,⟨Z1813,(R (R Z5495 u91 91) u117 117),Z1813,Z1813⟩,⟨Z2440,Z6725,Z2440,Z2440⟩,⟨Z3527,(R (R Z7413 u28 28) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R (R u82 Z913 82) u84 84),(R Z5064 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1969,Z5667,Z1969,Z1969⟩,⟨(R Z2664 u116 116),Z6865,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3757,(R Z7632 u116 116),Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R Z7737 u28 28),(R u1 Z13 1)⟩,⟨Z1023,(R Z5119 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z5696,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2685,Z6894,Z2685,Z2685⟩⟩,⟨⟨Z269,(R Z4334 u91 91),Z269,Z269⟩,⟨Z1224,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1224,Z1224⟩,⟨Z2220,(R Z5775 u117 117),Z2220,Z2220⟩,⟨(R u57 Z2942 57),(R Z7048 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4731 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1724,(R Z5307 u117 117),Z1724,Z1724⟩,⟨Z2339,(R (R Z5862 u63 63) u127 127),Z2339,Z2339⟩,⟨Z3337,Z7242,Z3337,Z3337⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5009,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1833,(R (R Z5607 u63 63) u127 127),Z1833,Z1833⟩,⟨(R Z2503 u80 80),Z6756,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3632,(R (R (R Z7451 u28 28) u80 80) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3833,(R Z7755 u28 28),(R u65 Z31 65)⟩,⟨Z1105,(R (R (R Z5137 u63 63) u84 84) u127 127),Z1105,Z1105⟩,⟨Z2055,Z5714,Z2055,Z2055⟩,⟨(R u62 Z2789 62),(R Z6922 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4485,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5245,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2242,(R (R Z5795 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u57 Z3032 57),Z7098,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1752,(R Z5452 u91 91),Z1752,Z1752⟩,⟨(R u62 Z2368 62),(R Z6095 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3425,(R Z7263 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5028 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5632,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2581,(R Z6789 u80 80),Z2581,Z2581⟩,⟨Z3672,(R (R Z7484 u80 80) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R Z7792 u116 116),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R Z5155 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2131,(R (R Z5737 u63 63) u127 127),Z2131,Z2131⟩,⟨(R Z2850 u63 63),Z6975,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z334,Z4602,Z334,Z334⟩,⟨Z1614,Z5265,Z1614,Z1614⟩,⟨(R u12 Z2258 12),Z5821,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R (R Z3118 u116 116) u122 122),Z7146,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z621,(R Z4955 u91 91),Z621,Z621⟩,⟨Z1788,(R Z5478 u91 91),Z1788,Z1788⟩,⟨Z2412,(R Z6527 u116 116),Z2412,Z2412⟩,⟨Z3471,(R Z7299 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5048,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1923 u117 117),(R (R Z5652 u63 63) u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2637,(R Z6844 u28 28),Z2637,Z2637⟩,⟨Z3718,Z7597,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4140 u84 84),(R Z7828 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1189,(R Z5176 u84 84),Z1189,Z1189⟩,⟨(R Z2183 u122 122),(R Z5757 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z2900 u64 64),(R (R Z6999 u28 28) u116 116),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4684,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1666 1),Z5285,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2290 u76 76),Z5844,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u126 Z3207 126),(R Z7196 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z660,Z4989,Z660,Z660⟩,⟨Z1817,(R Z5500 u91 91),Z1817,Z1817⟩,⟨(R Z2451 u127 127),Z6732,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3534,(R (R Z7434 u28 28) u80 80),Z3534,Z3534⟩⟩,⟨⟨Z940,(R Z5071 u84 84),Z940,Z940⟩,⟨(R Z1974 u104 104),Z5673,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2669,(R Z6875 u104 104),Z2669,Z2669⟩,⟨Z3761,(R Z7693 u28 28),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3818,(R Z7741 u28 28),(R u1 Z18 1)⟩,⟨(R u93 Z1054 93),(R Z5124 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2024 u104 104),(R (R Z5701 u63 63) u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2735,Z6898,Z2735,Z2735⟩⟩,⟨⟨Z287,(R (R (R Z4367 u63 63) u91 91) u127 127),Z287,Z287⟩,⟨(R Z1231 u84 84),(R Z5216 u91 91),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2224,Z5780,Z2224,Z2224⟩,⟨(R u57 Z2948 57),(R Z7058 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4908 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1734,(R (R Z5311 u63 63) u127 127),Z1734,Z1734⟩,⟨(R Z2346 u125 125),(R (R Z5867 u63 63) u127 127),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3372,(R Z7246 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z707 7),Z5013,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1837,Z5614,Z1837,Z1837⟩,⟨Z2507,Z6760,Z2507,Z2507⟩,⟨Z3645,(R Z7462 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u1 Z36 1)⟩,⟨Z1112,(R Z5142 u84 84),Z1112,Z1112⟩,⟨(R u57 Z2089 57),Z5722,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2812 126),(R Z6935 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4537 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 Z1520 62),Z5249,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u12 Z2246 12),(R (R Z5801 u63 63) u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u121 Z3047 121),(R Z7105 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u12 Z553 12),Z4926,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1756,(R Z5458 u91 91),Z1756,Z1756⟩,⟨(R u126 Z2384 126),Z6183,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3439,(R Z7270 u116 116),Z3439,Z3439⟩⟩,⟨⟨Z762,Z5033,Z762,Z762⟩,⟨Z1879,Z5636,Z1879,Z1879⟩,⟨(R Z2586 u18 18),(R Z6813 u104 104),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3689,(R Z7578 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4080,Z7802,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5161 u84 84) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2157,(R (R Z5742 u63 63) u127 127),Z2157,Z2157⟩,⟨(R (R Z2872 u117 117) u127 127),Z6979,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4620 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5270,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u12 Z2262 12),(R (R Z5827 u63 63) u127 127),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7158 u104 104),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4962 u91 91) u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1793,(R Z5486 u91 91),Z1793,Z1793⟩,⟨(R Z2426 u63 63),Z6713,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3503,(R Z7348 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,Z5656,Z1931,Z1931⟩,⟨Z2656,(R Z6851 u104 104),Z2656,Z2656⟩,⟨Z3737,(R Z7613 u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4185 u63 63) u84 84) u127 127),(R Z7842 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1199,(R Z5180 u84 84),Z1199,Z1199⟩,⟨(R Z2188 u122 122),Z5761,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2913,Z7023,Z2913,Z2913⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4692 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1692 65),Z5292,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2294 u76 76),Z5850,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 Z3303 126),(R (R Z7200 u80 80) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z666,Z4993,Z666,Z666⟩,⟨Z1821,(R Z5506 u91 91),Z1821,Z1821⟩,⟨Z2459,(R Z6738 u28 28),Z2459,Z2459⟩,⟨Z3572,(R (R Z7439 u80 80) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5091 u84 84) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1981 7),(R (R Z5679 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2673,(R Z6881 u116 116),Z2673,Z2673⟩,⟨Z3775,Z7714,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R (R Z7746 u28 28) u116 116),(R u65 Z22 65)⟩,⟨Z1084,(R Z5128 u84 84),Z1084,Z1084⟩,⟨Z2043,Z5705,Z2043,Z2043⟩,⟨Z2772,Z6905,Z2772,Z2772⟩⟩,⟨⟨Z291,Z4452,Z291,Z291⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R Z5221 u63 63) u91 91) u127 127),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2233,(R (R (R Z5785 u63 63) u117 117) u127 127),Z2233,Z2233⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z7071 u80 80),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4912 u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1740,(R Z5436 u91 91),Z1740,Z1740⟩,⟨(R u62 Z2354 62),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,(R (R Z7252 u28 28) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z716 7),Z5018,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1843,Z5618,Z1843,Z1843⟩,⟨(R u121 Z2535 121),(R Z6764 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3653,(R (R Z7469 u80 80) u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R Z7765 u28 28),(R u1 Z42 1)⟩,⟨(R u82 Z1121 82),(R Z5146 u84 84),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u121 Z2115 121),Z5726,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2818 126),(R (R Z6944 u80 80) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4554,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1559,(R Z5254 u117 117),Z1559,Z1559⟩,⟨Z2250,(R (R Z5806 u63 63) u127 127),Z2250,Z2250⟩,⟨(R Z3092 u64 64),(R Z7128 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u12 Z561 12),Z4930,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1760,(R Z5465 u91 91),Z1760,Z1760⟩,⟨(R u126 Z2391 126),(R (R Z6329 u80 80) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,Z7280,Z3447,Z3447⟩⟩,⟨⟨Z774,Z5037,Z774,Z774⟩,⟨Z1894,Z5641,Z1894,Z1894⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6829 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3696,(R Z7589 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4098,Z7812,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5168 u84 84) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2162,(R Z5748 u117 117),Z2162,Z2162⟩,⟨(R Z2876 u127 127),Z6986,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4647 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1650,Z5275,Z1650,Z1650⟩,⟨Z2273,(R Z5833 u117 117),Z2273,Z2273⟩,⟨(R u62 Z3182 62),(R Z7168 u116 116),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u93 Z641 93),Z4979,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1799,(R Z5491 u91 91),Z1799,Z1799⟩,⟨Z2431,Z6720,Z2431,Z2431⟩,⟨Z3512,(R Z7383 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R Z5058 u84 84) u91 91),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1949,(R (R Z5662 u63 63) u127 127),Z1949,Z1949⟩,⟨(R Z2660 u116 116),(R Z6858 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3750,(R Z7626 u104 104),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4196 u91 91),(R (R Z7848 u104 104) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1205,(R Z5184 u84 84),Z1205,Z1205⟩,⟨Z2198,Z5766,Z2198,Z2198⟩,⟨(R Z2928 u104 104),(R Z7036 u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z440,(R (R (R Z4719 u63 63) u117 117) u127 127),Z440,Z440⟩,⟨(R u65 Z1700 65),(R (R Z5297 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2318,Z5854,Z2318,Z2318⟩,⟨(R Z3315 u127 127),Z7220,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z676,Z4999,Z676,Z676⟩,⟨Z1825,Z5589,Z1825,Z1825⟩,⟨(R Z2475 u64 64),Z6745,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3611,(R Z7443 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z976,(R (R Z5096 u84 84) u91 91),Z976,Z976⟩,⟨(R u7 Z1990 7),Z5685,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2677,Z6885,Z2677,Z2677⟩,⟨Z3782,Z7727,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3795,(R Z7734 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z5115 u84 84),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u7 Z1997 7),Z5693,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2682,(R Z6891 u28 28),Z2682,Z2682⟩⟩,⟨⟨Z262,(R (R Z4250 u63 63) u127 127),Z262,Z262⟩,⟨Z1217,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1217,Z1217⟩,⟨Z2216,Z5771,Z2216,Z2216⟩,⟨(R u57 Z2938 57),(R Z7043 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4728 u63 63) u127 127),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1712,(R Z5303 u117 117),Z1712,Z1712⟩,⟨Z2332,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2332,Z2332⟩,⟨Z3328,(R Z7238 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z687,Z5005,Z687,Z687⟩,⟨Z1830,Z5601,Z1830,Z1830⟩,⟨Z2481,Z6753,Z2481,Z2481⟩,⟨Z3618,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R (R Z7752 u28 28) u116 116),(R u65 Z28 65)⟩,⟨(R Z1101 u18 18),(R Z5133 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2052,Z5710,Z2052,Z2052⟩,⟨(R u62 Z2783 62),Z6911,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z296,Z4475,Z296,Z296⟩,⟨(R u93 Z1487 93),Z5242,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2239,Z5790,Z2239,Z2239⟩,⟨(R u57 Z3020 57),(R (R Z7080 u80 80) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4917 u84 84) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1749,(R Z5445 u91 91),Z1749,Z1749⟩,⟨(R u62 Z2364 62),(R Z6041 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3388,(R Z7260 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z725 7),Z5023,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1859,Z5625,Z1859,Z1859⟩,⟨(R Z2556 u117 117),(R Z6785 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3663,(R (R Z7479 u80 80) u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R Z7780 u116 116),(R u65 Z65 65)⟩,⟨(R u7 Z1137 7),(R Z5152 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2125 121),(R Z5734 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2829,(R Z6969 u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4586 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5261,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u12 Z2255 12),Z5814,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3104,Z7141,Z3104,Z3104⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4936 u63 63) u127 127),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1765,(R Z5473 u91 91),Z1765,Z1765⟩,⟨Z2402,(R Z6513 u104 104),Z2402,Z2402⟩,⟨Z3456,(R Z7288 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z823 1),(R Z5043 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1920 u117 117),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2632,(R Z6840 u28 28),Z2632,Z2632⟩,⟨Z3713,(R Z7594 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4119 u63 63) u127 127),(R Z7823 u104 104),(R u12 Z155 12)⟩,⟨(R u71 Z1174 71),(R Z5173 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2175,Z5753,Z2175,Z2175⟩,⟨Z2888,(R (R Z6996 u28 28) u104 104),Z2888,Z2888⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4670 u63 63) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5282,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2282,(R Z5839 u117 117),Z2282,Z2282⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7191 u80 80),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z654,Z4986,Z654,Z654⟩,⟨Z1814,(R Z5496 u91 91),Z1814,Z1814⟩,⟨(R Z2448 u127 127),(R Z6726 u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3528,(R Z7414 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z917,(R Z5066 u84 84),Z917,Z917⟩,⟨(R Z1971 u104 104),(R Z5668 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2665,(R Z6867 u116 116),Z2665,Z2665⟩,⟨Z3758,(R (R Z7647 u28 28) u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3805,(R Z7738 u28 28),(R u1 Z14 1)⟩,⟨(R Z1044 u29 29),(R Z5120 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2021 71),(R (R Z5697 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2686,Z6895,Z2686,Z2686⟩⟩,⟨⟨Z270,(R Z4338 u91 91),Z270,Z270⟩,⟨Z1228,(R Z5210 u91 91),Z1228,Z1228⟩,⟨Z2221,Z5776,Z2221,Z2221⟩,⟨(R u57 Z2943 57),Z7049,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4732 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1725,(R Z5308 u117 117),Z1725,Z1725⟩,⟨(R Z2342 u125 125),(R Z5863 u117 117),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3351,(R Z7243 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R Z703 u94 94),Z5010,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1834,Z5608,Z1834,Z1834⟩,⟨(R (R Z2504 u80 80) u104 104),Z6757,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3635,(R (R Z7452 u28 28) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R (R Z7757 u28 28) u116 116),(R u65 Z32 65)⟩,⟨Z1106,(R Z5138 u84 84),Z1106,Z1106⟩,⟨Z2056,Z5715,Z2056,Z2056⟩,⟨(R u62 Z2790 62),Z6924,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4491,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z5246 u63 63) u127 127),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2243,Z5796,Z2243,Z2243⟩,⟨(R u57 Z3033 57),(R Z7102 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z548 12),(R Z4922 u91 91),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1753,(R (R (R Z5453 u63 63) u91 91) u127 127),Z1753,Z1753⟩,⟨(R u126 Z2377 126),Z6103,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3427,Z7266,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z748 71),Z5029,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5633,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2582 u18 18),(R Z6790 u80 80),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3674,(R (R Z7486 u80 80) u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3879,(R Z7798 u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u7 Z1145 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z5739 u117 117),Z2136,Z2136⟩,⟨(R Z2851 u63 63),Z6976,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),Z4614,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5266,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2259,(R (R Z5822 u63 63) u127 127),Z2259,Z2259⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7147 u104 104),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4957 u91 91),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1790,(R Z5479 u91 91),Z1790,Z1790⟩,⟨Z2414,Z6529,Z2414,Z2414⟩,⟨Z3498,(R Z7322 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5049,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1924,Z5653,Z1924,Z1924⟩,⟨Z2651,(R Z6845 u28 28),Z2651,Z2651⟩,⟨Z3719,(R Z7600 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4154 u84 84),(R Z7833 u104 104),(R Z190 u84 84)⟩,⟨Z1193,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1193,Z1193⟩,⟨(R Z2185 u122 122),Z5758,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2902 u64 64),(R Z7000 u28 28),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4689 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1672 1),Z5286,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2291 u76 76),(R (R Z5846 u63 63) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z7197 u80 80) u104 104),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z663,(R (R Z4990 u63 63) u127 127),Z663,Z663⟩,⟨Z1818,(R (R (R Z5502 u63 63) u91 91) u127 127),Z1818,Z1818⟩,⟨(R Z2452 u127 127),(R Z6733 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3545,(R Z7435 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z942,(R (R (R Z5072 u63 63) u84 84) u127 127),Z942,Z942⟩,⟨Z1975,(R Z5676 u117 117),Z1975,Z1975⟩,⟨Z2670,(R (R Z6876 u104 104) u116 116),Z2670,Z2670⟩,⟨Z3762,(R (R Z7695 u28 28) u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3820,(R Z7742 u28 28),(R u65 Z19 65)⟩,⟨(R Z1072 u117 117),(R Z5125 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2035,(R Z5702 u117 117),Z2035,Z2035⟩,⟨Z2740,(R Z6899 u116 116),Z2740,Z2740⟩⟩,⟨⟨Z288,(R (R (R Z4368 u63 63) u91 91) u127 127),Z288,Z288⟩,⟨(R Z1233 u84 84),(R (R Z5218 u91 91) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2225,(R (R Z5782 u63 63) u127 127),Z2225,Z2225⟩,⟨(R u121 Z2955 121),Z7061,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4909 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1735,(R (R Z5312 u63 63) u127 127),Z1735,Z1735⟩,⟨(R Z2347 u125 125),(R (R Z5868 u63 63) u127 127),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3373,(R Z7248 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z710 7),Z5014,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1838,Z5615,Z1838,Z1838⟩,⟨(R u57 Z2509 57),Z6761,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3647,(R (R Z7463 u80 80) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R (R Z7762 u28 28) u104 104),(R u1 Z37 1)⟩,⟨(R u82 Z1114 82),(R Z5143 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u57 Z2091 57),Z5723,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z2813 126),(R (R Z6936 u28 28) u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4539 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1521 u26 26) u29 29),Z5250,(R (R Z1521 u26 26) u29 29),(R (R Z1521 u26 26) u29 29)⟩,⟨Z2247,(R Z5803 u117 117),Z2247,Z2247⟩,⟨(R u121 Z3058 121),Z7119,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u12 Z555 12),Z4927,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1757,(R Z5462 u91 91),Z1757,Z1757⟩,⟨(R u126 Z2386 126),Z6191,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,(R Z7276 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z770 12),Z5034,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1885,(R (R Z5637 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u82 Z2593 82),Z6814,(R u82 Z2593 82),(R u82 Z2593 82)⟩,⟨Z3690,Z7579,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4086,(R Z7808 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5162 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2159,Z5744,Z2159,Z2159⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6980 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4642,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1637,Z5271,Z1637,Z1637⟩,⟨Z2269,Z5829,Z2269,Z2269⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7163 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z632,(R Z4963 u91 91),Z632,Z632⟩,⟨Z1794,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1794,Z1794⟩,⟨(R Z2427 u63 63),Z6715,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3505,(R Z7353 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z856 65),Z5054,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z5658,Z1937,Z1937⟩,⟨Z2657,(R Z6854 u116 116),Z2657,Z2657⟩,⟨Z3738,(R Z7621 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7844 u104 104) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1200,(R Z5181 u84 84),Z1200,Z1200⟩,⟨Z2189,Z5762,Z2189,Z2189⟩,⟨(R (R Z2925 u104 104) u116 116),Z7031,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4706 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u65 Z1694 65),(R Z5294 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2295,(R (R Z5851 u63 63) u127 127),Z2295,Z2295⟩,⟨(R u126 Z3304 126),Z7216,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z667,Z4994,Z667,Z667⟩,⟨Z1822,(R (R (R Z5507 u63 63) u91 91) u127 127),Z1822,Z1822⟩,⟨Z2461,Z6741,Z2461,Z2461⟩,⟨Z3599,(R Z7440 u80 80),Z3599,Z3599⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z5092 u84 84) u91 91),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1984 7),Z5680,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2674,Z6882,Z2674,Z2674⟩,⟨Z3776,Z7715,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R Z7747 u28 28),(R u65 Z23 65)⟩,⟨Z1090,(R Z5129 u84 84),Z1090,Z1090⟩,⟨Z2044,(R (R Z5706 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u62 Z2774 62),Z6906,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z292,(R (R Z4466 u63 63) u127 127),Z292,Z292⟩,⟨Z1358,Z5235,Z1358,Z1358⟩,⟨Z2235,Z5786,Z2235,Z2235⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7072 u28 28) u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4913 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1741,(R Z5440 u91 91),Z1741,Z1741⟩,⟨(R u62 Z2356 62),(R (R Z5872 u63 63) u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,(R Z7253 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z719 7),Z5019,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1844,Z5619,Z1844,Z1844⟩,⟨(R u121 Z2541 121),(R Z6780 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3654,(R Z7470 u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R (R Z7766 u28 28) u116 116),(R u1 Z44 1)⟩,⟨(R Z1126 u94 94),(R (R (R Z5147 u63 63) u84 84) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2117 121),(R Z5728 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2821 u117 117),Z6960,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4566,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1574 u29 29),Z5256,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u12 Z2251 12),Z5808,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7133 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z564 12),Z4931,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1761,(R Z5467 u91 91),Z1761,Z1761⟩,⟨(R u126 Z2393 126),(R Z6335 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3449,(R Z7283 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u12 Z775 12),(R Z5038 u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1898,(R (R Z5642 u63 63) u127 127),Z1898,Z1898⟩,⟨Z2613,(R Z6834 u104 104),Z2613,Z2613⟩,⟨Z3707,(R Z7590 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4110,(R Z7813 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5169 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2164,(R (R (R Z5749 u63 63) u117 117) u127 127),Z2164,Z2164⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6990 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4648 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5276 u63 63) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2274,(R (R (R Z5834 u63 63) u117 117) u127 127),Z2274,Z2274⟩,⟨(R u62 Z3183 62),Z7171,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u93 Z644 93),Z4980,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1802,(R Z5492 u91 91),Z1802,Z1802⟩,⟨Z2432,(R Z6721 u28 28),Z2432,Z2432⟩,⟨Z3515,(R (R Z7390 u104 104) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z5060 u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1950,Z5663,Z1950,Z1950⟩,⟨(R Z2661 u116 116),Z6859,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3753,Z7627,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4204,(R Z7849 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1206,(R Z5185 u84 84),Z1206,Z1206⟩,⟨Z2207,(R (R Z5767 u63 63) u127 127),Z2207,Z2207⟩,⟨(R (R Z2929 u104 104) u116 116),Z7037,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u12 Z444 12),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R u65 Z1701 65),(R Z5299 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2319,Z5855,Z2319,Z2319⟩,⟨Z3318,(R Z7222 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z677,Z5000,Z677,Z677⟩,⟨Z1826,Z5591,Z1826,Z1826⟩,⟨(R Z2477 u64 64),(R Z6746 u116 116),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3613,(R (R Z7444 u28 28) u80 80),Z3613,Z3613⟩⟩,⟨⟨Z977,(R (R Z5097 u84 84) u91 91),Z977,Z977⟩,⟨(R u7 Z1992 7),(R (R Z5686 u63 63) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2678,(R Z6886 u80 80),Z2678,Z2678⟩,⟨Z3783,(R Z7728 u116 116),Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3799,(R Z7735 u28 28),(R u1 Z10 1)⟩,⟨(R Z995 u28 28),(R Z5116 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u71 Z2016 71),(R Z5694 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2683,Z6892,Z2683,Z2683⟩⟩,⟨⟨Z267,(R (R Z4251 u63 63) u127 127),Z267,Z267⟩,⟨Z1222,(R Z5190 u84 84),Z1222,Z1222⟩,⟨Z2217,Z5772,Z2217,Z2217⟩,⟨(R u57 Z2939 57),Z7044,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4729 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1713,Z5304,Z1713,Z1713⟩,⟨Z2334,Z5860,Z2334,Z2334⟩,⟨Z3333,Z7239,Z3333,Z3333⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5006,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1831,Z5602,Z1831,Z1831⟩,⟨(R Z2501 u104 104),(R Z6754 u28 28),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3619,(R (R Z7449 u28 28) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R Z7753 u28 28),(R u65 Z29 65)⟩,⟨(R Z1102 u18 18),(R Z5135 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2053,Z5711,Z2053,Z2053⟩,⟨(R u62 Z2786 62),(R Z6912 u104 104),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z297,Z4477,Z297,Z297⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5243 u117 117),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2240,(R Z5792 u117 117),Z2240,Z2240⟩,⟨(R u57 Z3021 57),Z7096,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z4918 u84 84),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨Z1750,(R Z5447 u91 91),Z1750,Z1750⟩,⟨(R u62 Z2365 62),(R Z6043 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3390,Z7261,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),Z5026,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5626,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2560,(R Z6786 u80 80),Z2560,Z2560⟩,⟨Z3670,(R (R (R Z7481 u80 80) u104 104) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,Z7781,(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R (R Z5153 u84 84) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2126 121),Z5735,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2832,(R Z6972 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4587 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1606,Z5262,Z1606,Z1606⟩,⟨Z2256,(R (R Z5815 u63 63) u127 127),Z2256,Z2256⟩,⟨Z3107,Z7142,Z3107,Z3107⟩⟩,⟨⟨Z599,(R Z4953 u91 91),Z599,Z599⟩,⟨Z1773,(R Z5474 u91 91),Z1773,Z1773⟩,⟨Z2403,Z6517,Z2403,Z2403⟩,⟨Z3458,(R Z7292 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u1 Z825 1),Z5044,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1921 u117 117),Z5650,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2634,(R Z6841 u28 28),Z2634,Z2634⟩,⟨Z3715,(R (R Z7595 u28 28) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4121 u84 84),(R (R Z7825 u104 104) u116 116),(R u12 Z161 12)⟩,⟨(R u71 Z1175 71),(R (R Z5174 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,Z5754,Z2177,Z2177⟩,⟨Z2897,(R Z6997 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z387,(R (R Z4671 u63 63) u127 127),Z387,Z387⟩,⟨Z1659,Z5283,Z1659,Z1659⟩,⟨Z2285,Z5840,Z2285,Z2285⟩,⟨(R u126 Z3201 126),(R (R Z7192 u28 28) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z655,(R Z4987 u117 117),Z655,Z655⟩,⟨Z1815,(R Z5497 u91 91),Z1815,Z1815⟩,⟨Z2449,(R Z6729 u116 116),Z2449,Z2449⟩,⟨Z3530,(R Z7420 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z926,(R Z5068 u84 84),Z926,Z926⟩,⟨(R Z1972 u104 104),Z5670,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2667,(R Z6869 u104 104),Z2667,Z2667⟩,⟨Z3759,(R (R Z7650 u28 28) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3806,(R (R Z7739 u28 28) u116 116),(R u1 Z15 1)⟩,⟨(R Z1049 u29 29),(R Z5121 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2022 71),Z5699,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2689,(R Z6896 u104 104),Z2689,Z2689⟩⟩,⟨⟨Z271,(R Z4362 u91 91),Z271,Z271⟩,⟨(R Z1229 u84 84),(R Z5211 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2222,Z5777,Z2222,Z2222⟩,⟨(R u57 Z2945 57),Z7050,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z484,(R Z4904 u84 84),Z484,Z484⟩,⟨Z1726,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1726,Z1726⟩,⟨(R Z2344 u125 125),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3353,Z7244,Z3353,Z3353⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5011 u63 63) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1835,Z5610,Z1835,Z1835⟩,⟨(R (R Z2505 u80 80) u104 104),Z6758,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3642,(R (R Z7459 u80 80) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,(R (R Z7759 u28 28) u104 104),(R u65 Z33 65)⟩,⟨(R u82 Z1108 82),(R Z5139 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2083,(R (R Z5716 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u62 Z2792 62),(R Z6933 u80 80),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4502,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 Z1515 62),Z5247,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2244,Z5799,Z2244,Z2244⟩,⟨(R u57 Z3034 57),Z7103,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4924,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1754,(R Z5455 u91 91),Z1754,Z1754⟩,⟨(R u126 Z2380 126),Z6107,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3433,(R Z7267 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z749 71),Z5030,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5634 u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2584 u18 18),(R (R Z6791 u80 80) u116 116),(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3675,(R (R Z7488 u80 80) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,Z7799,(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R Z5158 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z5740,Z2145,Z2145⟩,⟨Z2857,(R Z6977 u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4618 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5267 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u12 Z2260 12),(R Z5824 u117 117),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3120 u122 122),(R Z7153 u104 104),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z626,(R Z4959 u91 91),Z626,Z626⟩,⟨Z1791,(R (R (R Z5480 u63 63) u91 91) u127 127),Z1791,Z1791⟩,⟨Z2423,(R Z6557 u28 28),Z2423,Z2423⟩,⟨Z3500,(R Z7333 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5050 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1925,Z5654,Z1925,Z1925⟩,⟨Z2652,(R (R Z6846 u28 28) u116 116),Z2652,Z2652⟩,⟨Z3733,(R Z7603 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4177 u84 84),(R Z7838 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1195,(R Z5178 u84 84),Z1195,Z1195⟩,⟨(R Z2186 u122 122),Z5759,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2904 u64 64),(R Z7007 u116 116),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4690 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1674 1),(R Z5288 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2292 u76 76),(R Z5847 u117 117),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨(R u126 Z3301 126),(R Z7198 u80 80),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z664,Z4991,Z664,Z664⟩,⟨Z1819,(R (R Z5503 u91 91) u117 117),Z1819,Z1819⟩,⟨(R Z2453 u127 127),Z6735,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3547,(R Z7436 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z943,(R (R Z5089 u84 84) u91 91),Z943,Z943⟩,⟨(R Z1976 u104 104),Z5677,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2671,Z6878,Z2671,Z2671⟩,⟨Z3763,(R Z7696 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3821,(R (R Z7743 u28 28) u104 104),(R u65 Z20 65)⟩,⟨Z1076,(R (R (R Z5126 u63 63) u84 84) u127 127),Z1076,Z1076⟩,⟨Z2041,(R Z5703 u117 117),Z2041,Z2041⟩,⟨Z2741,Z6900,Z2741,Z2741⟩⟩,⟨⟨Z289,Z4423,Z289,Z289⟩,⟨(R Z1234 u84 84),(R Z5219 u91 91),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2226,(R Z5783 u117 117),Z2226,Z2226⟩,⟨(R u121 Z2956 121),(R Z7063 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,(R Z4910 u84 84),Z493,Z493⟩,⟨Z1736,(R Z5431 u91 91),Z1736,Z1736⟩,⟨Z2348,(R Z5869 u117 117),Z2348,Z2348⟩,⟨Z3375,(R Z7249 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z713 7),Z5015,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1839,(R (R Z5616 u63 63) u127 127),Z1839,Z1839⟩,⟨(R u57 Z2512 57),(R Z6762 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3649,(R Z7465 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R Z7763 u28 28),(R u1 Z39 1)⟩,⟨(R u82 Z1115 82),(R (R Z5144 u84 84) u117 117),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u57 Z2095 57),(R (R Z5724 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2815 126),(R Z6938 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4550 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1553,Z5251,Z1553,Z1553⟩,⟨Z2248,Z5804,Z2248,Z2248⟩,⟨(R (R Z3069 u91 91) u127 127),Z7124,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u12 Z557 12),Z4928,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1758,(R (R (R Z5463 u63 63) u91 91) u127 127),Z1758,Z1758⟩,⟨(R u126 Z2388 126),(R Z6305 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,Z7277,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5035 u63 63) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1888,Z5638,Z1888,Z1888⟩,⟨(R u82 Z2596 82),Z6815,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3691,Z7584,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4088,(R (R Z7810 u104 104) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5163 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2160,(R (R Z5746 u63 63) u127 127),Z2160,Z2160⟩,⟨(R Z2874 u117 117),Z6984,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4645 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1639,(R Z5273 u117 117),Z1639,Z1639⟩,⟨Z2270,Z5830,Z2270,Z2270⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7165 u104 104) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4964 u91 91),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1796,(R Z5488 u91 91),Z1796,Z1796⟩,⟨Z2428,(R Z6716 u80 80),Z2428,Z2428⟩,⟨Z3509,(R Z7356 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R Z5055 u63 63) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1945,(R Z5659 u117 117),Z1945,Z1945⟩,⟨Z2658,Z6856,Z2658,Z2658⟩,⟨Z3739,Z7622,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R Z7845 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1201,(R (R (R Z5182 u63 63) u84 84) u127 127),Z1201,Z1201⟩,⟨Z2194,Z5763,Z2194,Z2194⟩,⟨(R Z2926 u116 116),(R Z7032 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4707 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u65 Z1695 65),Z5295,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2310,(R (R Z5852 u63 63) u127 127),Z2310,Z2310⟩,⟨(R u126 Z3305 126),(R Z7217 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z669,Z4995,Z669,Z669⟩,⟨Z1823,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1823,Z1823⟩,⟨Z2463,(R Z6743 u104 104),Z2463,Z2463⟩,⟨Z3603,(R Z7441 u80 80),Z3603,Z3603⟩⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R (R Z5093 u84 84) u91 91),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1986 7),(R Z5683 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2675,(R Z6883 u116 116),Z2675,Z2675⟩,⟨Z3778,Z7719,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R (R Z7749 u28 28) u104 104),(R u65 Z25 65)⟩,⟨(R Z1098 u18 18),(R Z5130 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2047,(R (R Z5707 u63 63) u127 127),Z2047,Z2047⟩,⟨(R u62 Z2777 62),(R Z6907 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z293,(R (R Z4467 u63 63) u127 127),Z293,Z293⟩,⟨(R Z1365 u28 28),Z5238,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2236,(R (R Z5787 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7077 u80 80) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z519,(R Z4914 u84 84),Z519,Z519⟩,⟨Z1743,(R (R (R Z5442 u63 63) u91 91) u127 127),Z1743,Z1743⟩,⟨(R u62 Z2358 62),Z5959,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,(R Z7254 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5020 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1846,Z5620,Z1846,Z1846⟩,⟨(R u121 Z2542 121),(R Z6782 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3656,(R (R Z7472 u80 80) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R Z7767 u28 28),(R u65 Z62 65)⟩,⟨Z1129,(R Z5148 u84 84),Z1129,Z1129⟩,⟨(R u121 Z2119 121),Z5730,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2825,(R Z6961 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z328 71),Z4570,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5257 u63 63) u127 127),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u12 Z2252 12),(R (R Z5810 u63 63) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7135 u28 28) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4933 u117 117),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1762,(R (R Z5469 u91 91) u117 117),Z1762,Z1762⟩,⟨(R u126 Z2394 126),(R Z6443 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3451,(R (R Z7285 u104 104) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u12 Z777 12),Z5039,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1899,Z5644,Z1899,Z1899⟩,⟨Z2619,Z6835,Z2619,Z2619⟩,⟨Z3708,(R Z7591 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,(R Z7815 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5170 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,Z5750,Z2166,Z2166⟩,⟨Z2878,(R Z6992 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z361 71),(R Z4657 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1654 u94 94),Z5277,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2276,(R (R Z5836 u63 63) u127 127),Z2276,Z2276⟩,⟨(R u62 Z3191 62),(R Z7172 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z647,Z4982,Z647,Z647⟩,⟨Z1805,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1805,Z1805⟩,⟨Z2434,Z6723,Z2434,Z2434⟩,⟨Z3519,(R Z7391 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R Z5061 u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1956,Z5664,Z1956,Z1956⟩,⟨(R Z2662 u116 116),(R Z6861 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3754,(R Z7628 u116 116),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4207,Z7850,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1207,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1207,Z1207⟩,⟨Z2210,Z5768,Z2210,Z2210⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7038 u80 80),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u12 Z453 12),Z4722,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u65 Z1703 65),Z5300,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2320,(R (R Z5856 u63 63) u127 127),Z2320,Z2320⟩,⟨Z3319,Z7223,Z3319,Z3319⟩⟩,⟨⟨Z678,(R (R Z5001 u63 63) u127 127),Z678,Z678⟩,⟨Z1827,Z5595,Z1827,Z1827⟩,⟨(R Z2478 u64 64),Z6748,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3615,(R (R Z7445 u28 28) u80 80),Z3615,Z3615⟩⟩,⟨⟨Z980,(R (R Z5099 u84 84) u91 91),Z980,Z980⟩,⟨(R u7 Z1993 7),Z5690,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2679,Z6888,Z2679,Z2679⟩,⟨Z3784,Z7729,Z3784,Z3784⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38263 ok38263)
