import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s22909 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 918844284206678088) (lf 155653) (lf 155653)) (node (lf 12819226795) (lf 1026943867054456872) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353741) (lf 7674737322161552801800) (lf 132506252353741) (lf 132506252353741)) (lf 1818814)) (node (node (lf 1695883) (lf 918834384642424856) (lf 1695883) (lf 1695883)) (node (lf 16711622839) (lf 8486367065097252634678) (lf 16711622839) (lf 16711622839)) (node (lf 1843421) (lf 828752501456273430) (lf 1843421) (lf 1843421)) (lf 3293511)) (node (node (lf 6375596055) (lf 864785690750451740) (lf 6375596055) (lf 6375596055)) (node (lf 11953832472922519257092) (lf 8412724206189379584058) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61029808136231) (lf 7453367399271520305184) (lf 61029808136231) (lf 61029808136231)) (lf 3383707)) (node (node (lf 819750800901554310) (lf 1026940568519524380) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 8486511197877514797142) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503521126143398363182) (lf 15570698288) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 119856096297000))) (node (node (node (lf 2483134469) (lf 1008923973335646294) (lf 2483134469) (lf 2483134469)) (node (lf 132503030849709) (lf 8264961094718503436332) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151123) (lf 6051225687487578062860) (lf 5839151123) (lf 5839151123)) (lf 3195149)) (node (node (lf 3288604689) (lf 900825483422728216) (lf 3288604689) (lf 3288604689)) (node (lf 102816283967642) (lf 8855401025763917086774) (lf 102816283967642) (lf 102816283967642)) (node (lf 1843297) (lf 104463671476246) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 53330676293661) (lf 1008906378532012060) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 8265042170506912530496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071984270166769830) (lf 1044928583044513828) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 112159246352408)) (node (node (lf 90068884478223274941366282) (lf 1117021358502264860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301381) (lf 9150621011627589025888) (lf 121510062301381) (lf 121510062301381)) (node (lf 1974385) (lf 130857454469230) (lf 1974385) (lf 1974385)) (lf 900814492802809900))) (node (node (node (lf 79791760533807327459983364) (lf 1080990363466727526) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1499315) (lf 8633941012189639344172) (lf 1499315) (lf 1499315)) (node (lf 65426780905495) (lf 1044926382410612748) (lf 65426780905495) (lf 65426780905495)) (lf 3490073)) (node (node (lf 30238650343447) (lf 1026932871938015256) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325087) (lf 7896071256936496496698) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 828752501724708890) (lf 7181475939) (lf 7181475939)) (lf 3457383)) (node (node (lf 2617548835) (lf 1116994970222805020) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 8486484164185122619456) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465800) (lf 7305703377987562766374) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 94567328481308)) (node (node (lf 26941055131661) (lf 1116992771199516712) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 5903651732698609958920) (lf 7449747535) (lf 7449747535)) (node (lf 1085498367919390896) (lf 122059750096976) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1053942377691824182))) (node (node (node (lf 81000833945388945089052676) (lf 131948911755288) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578662) (lf 9150638997438796218412) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275482) (lf 111060070252556) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3522857)) (node (node (lf 1269787) (lf 94560953106460) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 8043699252721969889338) (lf 4765294659) (lf 4765294659)) (node (lf 1603336999258325028) (lf 7674593220167616217120) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539313)) (node (node (lf 55528088969221) (lf 1035937872303685660) (lf 55528088969221) (lf 55528088969221)) (node (lf 1044945627757707400) (lf 8265060189303468556360) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175177963) (lf 828759099868315690) (lf 16175177963) (lf 16175177963)) (lf 128652189450268)) (node (node (lf 1062946280693907596) (lf 1053947873035026472) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040845519) (lf 7674593206973476683784) (lf 16040845519) (lf 16040845519)) (lf 7986798647) (lf 1116994970222804999)))) (node (node (node (node (lf 548899) (lf 1008916276754251848) (lf 548899) (lf 548899)) (node (lf 16040583343) (lf 1035953265466703912) (lf 16040583343) (lf 16040583343)) (node (lf 123709085524113) (lf 114358336749576) (lf 123709085524113) (lf 123709085524113)) (lf 3187075)) (node (node (lf 1433759) (lf 1053942375476805656) (lf 1433759) (lf 1433759)) (node (lf 1531963) (lf 7527172402059630149686) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 7674593214670058078230) (lf 53332690034775) (lf 53332690034775)) (lf 3342667)) (node (node (lf 12819112095) (lf 1008900880973791260) (lf 12819112095) (lf 12819112095)) (node (lf 13758931139) (lf 9150593969139103825978) (lf 13758931139) (lf 13758931139)) (node (lf 131407277777123) (lf 111061412429856) (lf 131407277777123) (lf 131407277777123)) (lf 123154362793995)) (node (node (lf 8486322024707295297670) (lf 1026943867054456860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 9150611998930776129622) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192090831) (lf 909834889216999492) (lf 132507192090831) (lf 132507192090831)) (lf 126452897726504))) (node (node (node (lf 73735) (lf 1117010364392734806) (lf 73735) (lf 73735)) (node (lf 132503030833297) (lf 8043618180232095678508) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698602707) (lf 7010456379322219577356) (lf 14698602707) (lf 14698602707)) (lf 3326221)) (node (node (lf 10805715085) (lf 1035933474257109016) (lf 10805715085) (lf 10805715085)) (node (lf 532525) (lf 8634058111277509328950) (lf 532525) (lf 532525)) (node (lf 193520556703776) (lf 108861718052886) (lf 193520556703776) (lf 193520556703776)) (lf 3473761)) (node (node (lf 87046200935750735069642768) (lf 1080963973643681820) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 118211393167559) (lf 8855337980866691924032) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108608659657) (lf 909828290805055524) (lf 128108608659657) (lf 128108608659657)) (lf 123154362794008)) (node (node (lf 102815948431523) (lf 864785690750451752) (lf 102815948431523) (lf 102815948431523)) (node (lf 130306155323533) (lf 9150639028225121796196) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317723467824) (lf 15570812990) (lf 202317723467824) (lf 202317723467824)) (lf 837769595309211702))) (node (node (node (lf 13422895238) (lf 2684583960) (lf 13422895238) (lf 13422895238)) (node (lf 12282388643) (lf 8265042159511796252716) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631495) (lf 828759097855049740) (lf 122609976631495) (lf 122609976631495)) (lf 3211553)) (node (node (lf 84022336846697872777953286) (lf 1008923970718318616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581121) (lf 8486367067296275890234) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 1044928582373425178) (lf 15772459235) (lf 15772459235)) (lf 3441003)) (node (node (lf 11476967587) (lf 981890277923356700) (lf 11476967587) (lf 11476967587)) (node (lf 1477224663142137864) (lf 8855446067257749012544) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1630363545429098538) (lf 909828290939273254) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 105562176487452)) (node (node (lf 3288703013) (lf 981886979388424232) (lf 3288703013) (lf 3288703013)) (node (lf 6375989319) (lf 6493974564656153624584) (lf 6375989319) (lf 6375989319)) (lf 974899) (lf 1116992772475125814))) (node (node (node (lf 112159850864778) (lf 105557411561496) (lf 112159850864778) (lf 112159850864778)) (node (lf 101717107957911) (lf 7896044233139708969014) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 15570403340) (lf 122610245066955) (lf 122610245066955)) (lf 3211569)) (node (node (lf 119857371897994) (lf 109955994943516) (lf 119857371897994) (lf 119857371897994)) (node (lf 13356277955) (lf 9150503897146556252218) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425509) (lf 96767761055776) (lf 128108474425509) (lf 128108474425509)) (lf 3506547)) (node (node (lf 125905692565667) (lf 963882476215304220) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829174317131) (lf 8486484168583169130568) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177957) (lf 107763548586026) (lf 16175177957) (lf 16175177957)) (lf 94567060045864)) (node (node (lf 3288719399) (lf 1117002666804314152) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192781) (lf 6494019600652427411464) (lf 62128917192781) (lf 62128917192781)) (lf 25233924214) (lf 900825487919087680)))) (node (node (node (node (lf 1597575) (lf 1035937874518523976) (lf 1597575) (lf 1597575)) (node (lf 35737416605737) (lf 1117019159478976552) (lf 35737416605737) (lf 35737416605737)) (node (lf 8265082710607389065360) (lf 130851011411976) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3514795)) (node (node (lf 1187857) (lf 900822184887795736) (lf 1187857) (lf 1187857)) (node (lf 34638576050203) (lf 9150485880549023481910) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321375) (lf 828755799991205910) (lf 15101321375) (lf 15101321375)) (lf 3408215)) (node (node (lf 14966579355) (lf 1080958476085461020) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 8855473085556978401338) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407277777063) (lf 15570567200) (lf 131407277777063) (lf 131407277777063)) (lf 9060024344)) (node (node (lf 26940786647049) (lf 1117015860944044060) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 8486511200076538052698) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194319) (lf 13289062470) (lf 16175194319) (lf 16175194319)) (lf 131950455947304))) (node (node (node (lf 1122439) (lf 1117012563684425818) (lf 1122439) (lf 1122439)) (node (lf 1080961229026328720) (lf 8633913990591875072044) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1810643) (lf 87970325725196) (lf 1810643) (lf 1810643)) (lf 3293455)) (node (node (lf 11879456905) (lf 918844280247222296) (lf 11879456905) (lf 11879456905)) (node (lf 35738356244535) (lf 8486529194683838267446) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709890896033) (lf 114359276273686) (lf 123709890896033) (lf 123709890896033)) (lf 3375461)) (node (node (lf 123708011454609) (lf 918836583665713180) (lf 123708011454609) (lf 123708011454609)) (node (lf 127008023044291) (lf 8486421113790339317824) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803301) (lf 111061680865316) (lf 136905372803301) (lf 136905372803301)) (lf 126452897726488)) (node (node (lf 129205167022243) (lf 981879282806915112) (lf 129205167022243) (lf 129205167022243)) (node (lf 8117504253868195217548) (lf 9150666053121420951658) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192074417) (lf 122058944790596) (lf 132507192074417) (lf 132507192074417)) (lf 900819990360948790))) (node (node (node (lf 352267) (lf 105557411463192) (lf 352267) (lf 352267)) (node (lf 1466533) (lf 8855337969871575646252) (lf 1466533) (lf 1466533)) (node (lf 122060220809366) (lf 909828289194442764) (lf 122060220809366) (lf 122060220809366)) (lf 3227941)) (node (node (lf 100066162565254) (lf 1053965465221333016) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115691389089) (lf 7527172404258653405242) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 1044949473094664218) (lf 15504007363) (lf 15504007363)) (lf 3285391)) (node (node (lf 12013854883) (lf 1053947873035026460) (lf 12013854883) (lf 12013854883)) (node (lf 128106595147913) (lf 8855464081656258527296) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411962059) (lf 107763280150566) (lf 131407411962059) (lf 131407411962059)) (lf 112159514787868)) (node (node (lf 130304007577771) (lf 1053944574500093992) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 6272631650169745866760) (lf 14027448519) (lf 14027448519)) (lf 1859795) (lf 963872583899070522))) (node (node (node (lf 81605370723245044590002182) (lf 837764092583575576) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642841239) (lf 8486340043499488362550) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253867210) (lf 6051252714582900473878) (lf 999920078253867210) (lf 999920078253867210)) (lf 3408193)) (node (node (lf 2214830107) (lf 123151745089564) (lf 2214830107) (lf 2214830107)) (node (lf 13624729795) (lf 8855401027962940342330) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132901) (lf 891813892027105312) (lf 130307766132901) (lf 130307766132901)) (lf 3424633)) (node (node (lf 30239321546787) (lf 1117004865827602460) (lf 30239321546787) (lf 30239321546787)) (node (lf 113813212455107) (lf 9150611991234194735176) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676909) (lf 12349472816) (lf 15906676909) (lf 15906676909)) (lf 105562176487464)) (node (node (lf 4228243495) (lf 1080976068271767592) (lf 4228243495) (lf 4228243495)) (node (lf 114912858317001) (lf 96766150443016) (lf 114912858317001) (lf 114912858317001)) (lf 16712007864) (lf 1008911878707740736)))) (node (node (node (node (lf 106663500660870) (lf 1117002667811340360) (lf 106663500660870) (lf 106663500660870)) (node (lf 62126769446953) (lf 7084369473998944649260) (lf 62126769446953) (lf 62126769446953)) (node (lf 8855446076609772716176) (lf 7453160222693544607756) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3227913)) (node (node (lf 5435957261) (lf 1026922976333217816) (lf 5435957261) (lf 5435957261)) (node (lf 102816351084699) (lf 8265105215404137693238) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967070879) (lf 855785094336987158) (lf 14967070879) (lf 14967070879)) (lf 3391835)) (node (node (lf 1318945) (lf 900819985864507420) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 9150666026733141884986) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 7305658340891777351716) (lf 127008828350631) (lf 127008828350631)) (lf 102263909990424)) (node (node (lf 1333091880732491784) (lf 1117018059967332380) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 114912724082829) (lf 9150621008329054142554) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943791) (lf 13960151120) (lf 16040943791) (lf 16040943791)) (lf 819749699241558060))) (node (node (node (lf 40134925950981) (lf 1080987064931844192) (lf 40134925950981) (lf 40134925950981)) (node (lf 1466419) (lf 7896071249239915102252) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 1044925282898968588) (lf 1761367) (lf 1761367)) (lf 3375385)) (node (node (lf 14027202705) (lf 1026930672914726936) (lf 14027202705) (lf 14027202705)) (node (lf 12953575599) (lf 9150639002936354357302) (lf 12953575599) (lf 12953575599)) (node (lf 123709957996704) (lf 87971265249306) (lf 123709957996704) (lf 123709957996704)) (lf 3539301)) (node (node (lf 1008911880453079184) (lf 1026922976333217820) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486466157489772093574) (lf 8486466149786613104704) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150666052579048063176) (lf 130852890460196) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 136348770959384)) (node (node (lf 8633913991695749628042) (lf 1116987273641295912) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854109071898083468) (lf 6124994647185017716744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057660081) (lf 122059079008326) (lf 132507057660081) (lf 132507057660081)) (lf 1026920779659116598))) (node (node (node (lf 1400971) (lf 123151744991256) (lf 1400971) (lf 1400971)) (node (lf 30239992635415) (lf 8412679162496524402732) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 7453340366678639755276) (lf 1794139) (lf 1794139)) (lf 3227943)) (node (node (lf 18143619768329) (lf 1117018059967332376) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115624272048) (lf 8412616119798322495546) (lf 106115624272048) (lf 106115624272048)) (node (lf 8634112179769926238370) (lf 90170691190816) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3441009)) (node (node (lf 8338730055520019054755) (lf 963880277192015900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107132035209) (lf 8855491103254022799424) (lf 128107132035209) (lf 128107132035209)) (node (lf 1071986469458690218) (lf 114360350015526) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 123154362794012)) (node (node (lf 130304007577765) (lf 963875879145439272) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 1044925282630533128) (lf 14966972619) (lf 14966972619)) (lf 8121147495) (lf 1026922978950807610))) (node (node (node (lf 1433745) (lf 1008900880973791256) (lf 1433745) (lf 1433745)) (node (lf 828762948696850582) (lf 7379562420672666271798) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 999919527894007962) (lf 87970996813846) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227973)) (node (node (lf 4228128799) (lf 131948911853596) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 8486484160886587736122) (lf 15235375299) (lf 15235375299)) (node (lf 1044961022799544484) (lf 999900283084193824) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3539321)) (node (node (lf 88859811084653856798556166) (lf 1035945568885194780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206375243971) (lf 8043744298613848326220) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929895) (lf 111062486171696) (lf 62129856929895) (lf 62129856929895)) (lf 112159246352424)) (node (node (lf 11879702695) (lf 1117010363385823272) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353743) (lf 12349145096) (lf 132506252353743) (lf 132506252353743)) (lf 1933532) (lf 1053947875249963072))))) (node (node (node (node (node (lf 286725) (lf 918844284475113544) (lf 286725) (lf 286725)) (node (lf 16040452267) (lf 1035951066443415592) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556881) (lf 108860778528776) (lf 123709085556881) (lf 123709085556881)) (lf 15973728446)) (node (node (lf 1302663) (lf 963870381587218456) (lf 1302663) (lf 1302663)) (node (lf 136902151184567) (lf 8633941017687197483062) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305037) (lf 7453223278585886048278) (lf 15101305037) (lf 15101305037)) (lf 3457353)) (node (node (lf 6375858207) (lf 900814488306286620) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 8486511182484352008250) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13208400242012121219142) (lf 107762877497376) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 102263909990407)) (node (node (lf 1035923583015338118) (lf 1035947767908483100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 8634085150467459645526) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503516619794991923246) (lf 130853695766576) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 123154362794024))) (node (node (node (lf 4630618117) (lf 1026938371845161046) (lf 4630618117) (lf 4630618117)) (node (lf 132504104607919) (lf 7084387488397454164012) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761491) (lf 6125012663782550487052) (lf 1761491) (lf 1761491)) (lf 3244301)) (node (node (lf 5436088337) (lf 918839882200645656) (lf 5436088337) (lf 5436088337)) (node (lf 532539) (lf 9150548930943806783542) (lf 532539) (lf 532539)) (node (lf 53332689952801) (lf 7453367393773962166294) (lf 53332689952801) (lf 53332689952801)) (lf 3375457)) (node (node (lf 53328528744465) (lf 1026920777309929500) (lf 53328528744465) (lf 53328528744465)) (node (lf 98531217821735768226848774) (lf 8412616123096857378880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071983720075411622) (lf 828759099465662500) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 117656804573208)) (node (node (lf 96218878664867) (lf 1117024657037197340) (lf 96218878664867) (lf 96218878664867)) (node (lf 130306155323589) (lf 9150639026026098540640) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856716849) (lf 107764890763326) (lf 62129856716849) (lf 62129856716849)) (lf 963864887317676076))) (node (node (node (lf 79791760605864921497911300) (lf 1080990363735162982) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1532083) (lf 8855301941074556616748) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248672326) (lf 7453250294686092181516) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3522841)) (node (node (lf 47830836387863) (lf 1035940071326973976) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819292335) (lf 8043645209526441345082) (lf 12819292335) (lf 12819292335)) (node (lf 6778806339) (lf 90170288537626) (lf 6778806339) (lf 6778806339)) (lf 3539303)) (node (node (lf 2885984291) (lf 900825483422728220) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 8412724209487914467392) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664621449416) (lf 96768163708966) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 100064618266652)) (node (node (lf 3020251173) (lf 864793387331960872) (lf 3020251173) (lf 3020251173)) (node (lf 5302214727) (lf 84671522357256) (lf 5302214727) (lf 5302214727)) (node (lf 1085498367650955440) (lf 15570960464) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 1080963975187660854))) (node (node (node (lf 81000834017446539126980612) (lf 136347495137304) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578646) (lf 7084387493895012302902) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 1044946173620207628) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162411)) (node (node (lf 50031738724379) (lf 100059182333980) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 8265060181606887161914) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 91270202834976) (lf 195719848296484) (lf 195719848296484)) (lf 3359091)) (node (node (lf 10773096719422698307588) (lf 1053952271081603100) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1044949476249747592) (lf 8412634141893413404744) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726117) (lf 96768432144426) (lf 15906726117) (lf 15906726117)) (lf 131950724382748)) (node (node (lf 1062944631225090188) (lf 1080969471201902632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 91268592222216) (lf 1712209) (lf 1712209)) (lf 7986667575) (lf 1116994970222805003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008916277022687304) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 1053967664244621352) (lf 1450033) (lf 1450033)) (node (lf 132505178546321) (lf 1044949471886704648) (lf 132505178546321) (lf 132505178546321)) (lf 3195139)) (node (node (lf 1695903) (lf 1080963973643681816) (lf 1695903) (lf 1695903)) (node (lf 4228341803) (lf 8412616117599299239990) (lf 4228341803) (lf 4228341803)) (node (lf 15101321435) (lf 91269531746326) (lf 15101321435) (lf 15101321435)) (lf 3391821)) (node (node (lf 14966595743) (lf 1026915279751708700) (lf 14966595743) (lf 14966595743)) (node (lf 125907840311491) (lf 8634103149472806371386) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608643271) (lf 1044946174962384928) (lf 128108608643271) (lf 128108608643271)) (lf 9059926040)) (node (node (lf 26940786663461) (lf 1035951066443415580) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 9150621006130030886998) (lf 1679437) (lf 1679437)) (node (lf 132507192090799) (lf 936856486981271620) (lf 132507192090799) (lf 132507192090799)) (lf 126453166161960))) (node (node (node (lf 188423) (lf 1117010364661170262) (lf 188423) (lf 188423)) (node (lf 132504104607889) (lf 8264979109117012951084) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430134467) (lf 7453178237092054122508) (lf 14430134467) (lf 14430134467)) (lf 3162383)) (node (node (lf 11879456909) (lf 1053947873035026456) (lf 11879456909) (lf 11879456909)) (node (lf 532509) (lf 9150566945342316298294) (lf 532509) (lf 532509)) (node (lf 123710025212113) (lf 1044943975268007958) (lf 123710025212113) (lf 123710025212113)) (lf 3490145)) (node (node (lf 87046201075363972919820304) (lf 1116992771199516700) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127007486189767) (lf 9150485886046581620800) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803303) (lf 127555698196516) (lf 136905372803303) (lf 136905372803303)) (lf 123151744958475)) (node (node (lf 129204227498147) (lf 900814488306286632) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793800333) (lf 9150666049822886068324) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192107241) (lf 108864805060676) (lf 132507192107241) (lf 132507192107241)) (lf 837769595577647158))) (node (node (node (lf 1138699) (lf 94560953008152) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 8412616112101741101100) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 96766418878476) (lf 122609976631447) (lf 122609976631447)) (lf 3244321)) (node (node (lf 84023517438318590189256710) (lf 1008926169741606936) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356162593) (lf 8633941019886220738618) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 96767358402586) (lf 15369789635) (lf 15369789635)) (lf 3457387)) (node (node (lf 12013838499) (lf 1008911876090232860) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 9150593972437638709312) (lf 114912455614661) (lf 114912455614661)) (node (lf 1630361895557480490) (lf 936849888703545382) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 105562444922908)) (node (node (lf 26941055082509) (lf 1008908577555300392) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 7674566185375712411656) (lf 7449731143) (lf 7449731143)) (lf 811091) (lf 864793392096739386))) (node (node (node (lf 918828891648401546) (lf 123151745089560) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015777091751) (lf 8043618185729653817398) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 828747003898052630) (lf 122610245066907) (lf 122610245066907)) (lf 3359031)) (node (node (lf 119859250946186) (lf 112155286634524) (lf 119859250946186) (lf 119859250946186)) (node (lf 13624713411) (lf 8265105217603160948794) (lf 13624713411) (lf 13624713411)) (node (lf 130307497681093) (lf 1044931881311010848) (lf 130307497681093) (lf 130307497681093)) (lf 3252619)) (node (node (lf 15369281699) (lf 981896874993221660) (lf 15369281699) (lf 15369281699)) (node (lf 58829040083011) (lf 8855446071655795523656) (lf 58829040083011) (lf 58829040083011)) (node (lf 16175177933) (lf 108863060230186) (lf 16175177933) (lf 16175177933)) (lf 94567328481320)) (node (node (lf 7449485359) (lf 963882476215304232) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 93467615510536) (lf 62128917192777) (lf 62128917192777)) (lf 25233924214) (lf 918839886160166976)))) (node (node (node (node (lf 1335435) (lf 1053952273028038728) (lf 1335435) (lf 1335435)) (node (lf 62125695672361) (lf 1117021358502264872) (lf 62125695672361) (lf 62125695672361)) (node (lf 8855378520966094717072) (lf 5682272791614206427148) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3547567)) (node (node (lf 1140957193) (lf 963872580610506776) (lf 1140957193) (lf 1140957193)) (node (lf 105015911276715) (lf 8265060179407863906358) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245099727) (lf 93468555034646) (lf 122610245099727) (lf 122610245099727)) (lf 3424599)) (node (node (lf 12819095703) (lf 1116987273641295900) (lf 12819095703) (lf 12819095703)) (node (lf 15369576645) (lf 9150620990736868098106) (lf 15369576645) (lf 15369576645)) (node (lf 128108608413863) (lf 130852622024736) (lf 128108608413863) (lf 128108608413863)) (lf 94567060045848)) (node (node (lf 1333091880732508196) (lf 1035953265466703900) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388872717) (lf 9150593986731289870426) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194287) (lf 127556637884486) (lf 16175194287) (lf 16175194287)) (lf 131950724382760))) (node (node (node (lf 1237127) (lf 1026943869403299936) (lf 1237127) (lf 1237127)) (node (lf 8855301943827497320592) (lf 8855274919476792344620) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1728709) (lf 1044923083875680268) (lf 1728709) (lf 1728709)) (lf 3162391)) (node (node (lf 14026940553) (lf 963880277192015896) (lf 14026940553) (lf 14026940553)) (node (lf 12953575611) (lf 8634103147273783115830) (lf 12953575611) (lf 12953575611)) (node (lf 123709958095056) (lf 122055857782806) (lf 123709958095056) (lf 123709958095056)) (lf 3391845)) (node (node (lf 105563922088080) (lf 963872580610506780) (lf 105563922088080) (lf 105563922088080)) (node (lf 7896134315035445444742) (lf 8633995066380284166208) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789388489) (lf 114360215797796) (lf 132506789388489) (lf 132506789388489)) (lf 128651921014808)) (node (node (lf 6862972516324592599178) (lf 1035922479140667432) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707800064226900869260) (lf 76974940848136) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507191877809) (lf 15570862148) (lf 132507191877809) (lf 132507191877809)) (lf 918834388602028086))) (node (node (node (lf 614411) (lf 109955994845208) (lf 614411) (lf 614411)) (node (lf 1515685) (lf 9150485875051465343020) (lf 1515685) (lf 1515685)) (node (lf 118211594469526) (lf 936849886958714892) (lf 118211594469526) (lf 118211594469526)) (lf 3309861)) (node (node (lf 117658348609670) (lf 1080987063388209176) (lf 117658348609670) (lf 117658348609670)) (node (lf 106115691323553) (lf 7896107285733515526202) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 15570518042) (lf 15504007331) (lf 15504007331)) (lf 3309935)) (node (node (lf 15235080355) (lf 1080969471201902620) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035269) (lf 9150611986836148224064) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407411962027) (lf 108862791794726) (lf 131407411962027) (lf 131407411962027)) (lf 117656804573212)) (node (node (lf 95119232770189) (lf 1080966172666970152) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 828752500516749320) (lf 14966989007) (lf 14966989007)) (lf 1859763) (lf 981886982677020730))) (node (node (node (lf 1187979) (lf 864785690750451736) (lf 1187979) (lf 1187979)) (node (lf 105015642742935) (lf 8633913996089433210934) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867162) (lf 6125039690877872898070) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522881)) (node (node (lf 1302559) (lf 125351036780572) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 9150548933142830039098) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 909828290536620064) (lf 128108474179749) (lf 128108474179749)) (lf 3449251)) (node (node (lf 30239724216359) (lf 981902372551442460) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 9150620998433449492552) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 127555698294832) (lf 15906480301) (lf 15906480301)) (lf 105562444922920)) (node (node (lf 7449468967) (lf 1117004865827602472) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573325) (lf 1044931879700398088) (lf 123709085573325) (lf 123709085573325)) (lf 2039992) (lf 1026926277217255488)))) (node (node (node (node (lf 872488965) (lf 1117002668079775816) (lf 872488965) (lf 872488965)) (node (lf 62125695639569) (lf 7379517379178834346028) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728595) (lf 7674521151578461880332) (lf 1728595) (lf 1728595)) (lf 3260681)) (node (node (lf 2214731785) (lf 1035930175722176536) (lf 2214731785) (lf 2214731785)) (node (lf 104466155454634) (lf 8412679167994082541622) (lf 104466155454634) (lf 104466155454634)) (node (lf 14967038159) (lf 909828289865531414) (lf 14967038159) (lf 14967038159)) (lf 3440987)) (node (node (lf 53328528793625) (lf 918834384642424860) (lf 53328528793625) (lf 53328528793625)) (node (lf 56630151028807) (lf 7527172407557188288576) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071984270166999238) (lf 91270471270436) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 105562176487448)) (node (node (lf 1400875) (lf 1053968763756265500) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 9150639022727563657306) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040911055) (lf 127557308973136) (lf 16040911055) (lf 16040911055)) (lf 837764098019508268))) (node (node (node (lf 22541666230281) (lf 1117015861950873696) (lf 22541666230281) (lf 22541666230281)) (node (lf 3959873587) (lf 8265006130714777223212) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470487) (lf 828753600296828940) (lf 52232641470487) (lf 52232641470487)) (lf 3408153)) (node (node (lf 1812127763) (lf 1080973869248479256) (lf 1812127763) (lf 1812127763)) (node (lf 12953575583) (lf 9150666024534118629430) (lf 12953575583) (lf 12953575583)) (node (lf 123709823778976) (lf 1044923084815204378) (lf 123709823778976) (lf 123709823778976)) (lf 3359079)) (node (node (lf 1008911880453079184) (lf 1035930175722176540) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8486466157489704943750) (lf 8634040102376557953088) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 828755801064947750) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 9060024348)) (node (node (lf 1417261) (lf 837769590141796392) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 7674521149379438624776) (lf 5436465227) (lf 5436465227)) (node (lf 132506789224625) (lf 15570878534) (lf 132506789224625) (lf 132506789224625)) (lf 1026920779927552054))) (node (node (node (lf 1663115) (lf 125351036682264) (lf 1663115) (lf 1663115)) (node (lf 34638307581975) (lf 8412697176895033917484) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 104463000387596) (lf 52232909905947) (lf 52232909905947)) (lf 3309863)) (node (node (lf 153933775577110) (lf 1117019159478976536) (lf 153933775577110) (lf 153933775577110)) (node (lf 106115624272032) (lf 8855337977568157040698) (lf 106115624272032) (lf 106115624272032)) (node (lf 1876069) (lf 1044925284241145888) (lf 1876069) (lf 1876069)) (lf 3457393)) (node (node (lf 1351717) (lf 981894675969933340) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747652) (lf 9150639008433912496192) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1071986469458493610) (lf 1044949473899970598) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 125353386082332)) (node (node (lf 130304007577741) (lf 981890277923356712) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 6272640657369000624136) (lf 16040714443) (lf 16040714443)) (lf 8121147479) (lf 1035930178205564986))) (node (node (node (lf 1695889) (lf 1053936877918584856) (lf 1695889) (lf 1695889)) (node (lf 855785096552431766) (lf 7527136373262611120182) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 15101305051) (lf 8191075027137100775446) (lf 15101305051) (lf 15101305051)) (lf 3162439)) (node (node (lf 6375612447) (lf 136347495235612) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 8634058113476532584506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062975421309026468) (lf 127555698163744) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3187075)) (node (node (lf 127005338427555) (lf 1080981565829988380) (lf 127005338427555) (lf 127005338427555)) (node (lf 129207314784459) (lf 9150548943038434689100) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929871) (lf 114361021104176) (lf 62129856929871) (lf 62129856929871)) (lf 112159514787880)) (node (node (lf 12819243183) (lf 1008926169741606952) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556937) (lf 127555697967112) (lf 123709085556937) (lf 123709085556937)) (lf 16040845503) (lf 1080969472745799744))))) (node (node (node (node (node (lf 548869) (lf 963880280748900424) (lf 548869) (lf 548869)) (node (lf 12819226791) (lf 1080987063388209192) (lf 12819226791) (lf 12819226791)) (node (lf 132505178579089) (lf 1044943974328483848) (lf 132505178579089) (lf 132505178579089)) (lf 15973728446)) (node (node (lf 1433735) (lf 1008906378532012056) (lf 1433735) (lf 1433735)) (node (lf 16711688377) (lf 8855301946572114755638) (lf 16711688377) (lf 16711688377)) (node (lf 1810637) (lf 90170020102166) (lf 1810637) (lf 1810637)) (lf 3195211)) (node (node (lf 10805829787) (lf 963864884028997660) (lf 10805829787) (lf 10805829787)) (node (lf 13490495683) (lf 8634085135074296856634) (lf 13490495683) (lf 13490495683)) (node (lf 13208400242012121219110) (lf 1044942876427452448) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 109960223064075)) (node (node (lf 1035927981061849222) (lf 1080983764853276700) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478226456714) (lf 8855446079352376918102) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192090855) (lf 909831590682116158) (lf 132507192090855) (lf 132507192090855)) (lf 125353386082344))) (node (node (node (lf 4630814725) (lf 1053959969609433174) (lf 4630814725) (lf 4630814725)) (node (lf 106114751766673) (lf 7379535393577343860780) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794259) (lf 6272586616372495335436) (lf 1794259) (lf 1794259)) (lf 3260685)) (node (node (lf 5436219409) (lf 1008911876090232856) (lf 5436219409) (lf 5436219409)) (node (lf 483373) (lf 8265123229802647207990) (lf 483373) (lf 483373)) (node (lf 193520556818512) (lf 7674728322658879438870) (lf 193520556818512) (lf 193520556818512)) (lf 3408225)) (node (node (lf 53330676293657) (lf 1035927976698888220) (lf 53330676293657) (lf 53330676293657)) (node (lf 118210990497987) (lf 8486403099391829803072) (lf 118210990497987) (lf 118210990497987)) (node (lf 132506789404901) (lf 96768029491236) (lf 132506789404901) (lf 132506789404901)) (lf 119855827861528)) (node (node (lf 102816082665643) (lf 819749693805658152) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724033677) (lf 9150666047623862812768) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317723713616) (lf 108864402407486) (lf 202317723713616) (lf 202317723713616)) (lf 981879286095626284))) (node (node (node (lf 9664798854) (lf 1117019160754192486) (lf 9664798854) (lf 9664798854)) (node (lf 1466531) (lf 7896107278036934131756) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672278) (lf 93467883945996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3277083)) (node (node (lf 47832447000599) (lf 1053954470104891416) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 8265006138411358617658) (lf 12819292319) (lf 12819292319)) (node (lf 7181492323) (lf 91269800181786) (lf 7181492323) (lf 7181492323)) (lf 3359083)) (node (node (lf 2886000675) (lf 918839882200645660) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 8486511185782886891584) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076604459) (lf 1044931881713664038) (lf 61030076604459) (lf 61030076604459)) (lf 100064886702108)) (node (node (lf 24741897609229) (lf 918836583665713192) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 6051252706886319079432) (lf 6375989323) (lf 6375989323)) (node (lf 1085497268139327664) (lf 15571075166) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1080963975456096310))) (node (node (node (lf 112711552868493) (lf 94560953106456) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512780695877238806) (lf 7379535399074901999670) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610379350227) (lf 114358605185036) (lf 122610379350227) (lf 122610379350227)) (lf 3195179)) (node (node (lf 85232590831888008332066826) (lf 102258474024988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570601027) (lf 8486421110491804434490) (lf 5570601027) (lf 5570601027)) (node (lf 130307766132963) (lf 1044926383752790048) (lf 130307766132963) (lf 130307766132963)) (lf 3391859)) (node (node (lf 88255274378863047984037892) (lf 1080973869248479260) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476249731208) (lf 9150503904843137646664) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726093) (lf 1044931881982099498) (lf 15906726093) (lf 15906726093)) (lf 136348502523932)) (node (node (lf 1062946280693858444) (lf 918844280247222312) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395977) (lf 8191102041038283653128) (lf 53331750395977) (lf 53331750395977)) (lf 2039929) (lf 1116994971498381370)))) (node (node (node (node (lf 1138823) (lf 1026930675263766600) (lf 1138823) (lf 1138823)) (node (lf 35737416622121) (lf 1080989262411497512) (lf 35737416622121) (lf 35737416622121)) (node (lf 132506252353681) (lf 122054918258696) (lf 132506252353681) (lf 132506252353681)) (lf 3318163)) (node (node (lf 1695919) (lf 1116992771199516696) (lf 1695919) (lf 1695919)) (node (lf 4228341787) (lf 8486403093894271664182) (lf 4228341787) (lf 4228341787)) (node (lf 15101321431) (lf 8191102048734865047574) (lf 15101321431) (lf 15101321431)) (lf 3244369)) (node (node (lf 10671579287) (lf 1035922479140667420) (lf 10671579287) (lf 10671579287)) (node (lf 15369543875) (lf 9150611983537613340730) (lf 15369543875) (lf 15369543875)) (node (lf 128108608643239) (lf 114359947362336) (lf 128108608643239) (lf 128108608643239)) (lf 1879244811)) (node (node (lf 22542605918217) (lf 1053965465221333020) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921925) (lf 9150639020528540401750) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194343) (lf 13154844740) (lf 16175194343) (lf 16175194343)) (lf 128651921014824))) (node (node (node (lf 319495) (lf 1008926172358901850) (lf 319495) (lf 319495)) (node (lf 864788446912544912) (lf 8412553061706957799468) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569923) (lf 828750301761896460) (lf 14698569923) (lf 14698569923)) (lf 3211535)) (node (node (lf 14026940557) (lf 1080969471201902616) (lf 14026940557) (lf 14026940557)) (node (lf 368669) (lf 8634085132875273601078) (lf 368669) (lf 368669)) (node (lf 123710025212065) (lf 7674755344256643710998) (lf 123710025212065) (lf 123710025212065)) (lf 3514795)) (node (node (lf 87046201075363972919787536) (lf 864793387331960860) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127008023060679) (lf 8265060184905422045248) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 1071957877390688292) (lf 132506789404873) (lf 132506789404873)) (lf 123154631229464)) (node (node (lf 129205167038635) (lf 918828887084204072) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886822541) (lf 9150639029324633423974) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192107185) (lf 111063828348996) (lf 132507192107185) (lf 132507192107185)) (lf 864791193073483830))) (node (node (node (lf 106507) (lf 100059182235672) (lf 106507) (lf 106507)) (node (lf 12416606373) (lf 8486403088396713525292) (lf 12416606373) (lf 12416606373)) (node (lf 122609976533143) (lf 1044931879968833548) (lf 122609976533143) (lf 122609976533143)) (lf 3277089)) (node (node (lf 84023517546408279848181766) (lf 1026943867054456856) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1441187619047604256) (lf 8855301948771138011194) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789603) (lf 12349292570) (lf 15369789603) (lf 15369789603)) (lf 3506539)) (node (node (lf 15235063971) (lf 1026926274868150300) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147973) (lf 8486529200181396406336) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407546245347) (lf 12349390886) (lf 131407546245347) (lf 131407546245347)) (lf 109960223064092)) (node (node (lf 97318390292645) (lf 1026922976333217832) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 87970057289736) (lf 7449862223) (lf 7449862223)) (lf 811059) (lf 900822189384204346))) (node (node (node (lf 112161729912970) (lf 125351036780568) (lf 112161729912970) (lf 112161729912970)) (node (lf 105015777091735) (lf 8264979114614571089974) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 84672461881366) (lf 122610245001371) (lf 122610245001371)) (lf 3522871)) (node (node (lf 981886983952621706) (lf 117653515862044) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 14161584323) (lf 8412679170193105797178) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 855785095008075808) (lf 125909316706469) (lf 125909316706469)) (lf 3375481)) (node (node (lf 15369347237) (lf 1026932871938015260) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 9150593976835685220424) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175177901) (lf 891813893100847152) (lf 16175177901) (lf 16175177901)) (lf 100064618266664)) (node (node (lf 3154468903) (lf 1008918473160097832) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192721) (lf 1044928581165465608) (lf 62128917192721) (lf 62128917192721)) (lf 3080313) (lf 963875882433953856)))) (node (node (node (node (lf 1597579) (lf 1053952273296474184) (lf 1597579) (lf 1597579)) (node (lf 62126769446957) (lf 1117024657037197352) (lf 62126769446957) (lf 62126769446957)) (node (lf 8855446076609906966672) (lf 828744804203675660) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3178761)) (node (node (lf 2214731789) (lf 981886979388424216) (lf 2214731789) (lf 2214731789)) (node (lf 105015911276699) (lf 8412634131997808754742) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070935) (lf 1044928582104989718) (lf 14967070935) (lf 14967070935)) (lf 3490135)) (node (node (lf 14966579351) (lf 837769590141796380) (lf 14966579351) (lf 14966579351)) (node (lf 15369609413) (lf 8855491099955487916090) (lf 15369609413) (lf 15369609413)) (node (lf 131407143526599) (lf 1071984265401319456) (lf 131407143526599) (lf 131407143526599)) (lf 100064618266648)) (node (node (lf 1333088032240467976) (lf 1053967664244621340) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1495239061920055308) (lf 8855464095949909688410) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040943847) (lf 936859785516154954) (lf 16040943847) (lf 16040943847)) (lf 136348502523944))) (node (node (node (lf 1368199) (lf 1035951068658057312) (lf 1368199) (lf 1368199)) (node (lf 1080969475564880016) (lf 9150422824656682041388) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1810629) (lf 828752500785184780) (lf 1810629) (lf 1810629)) (lf 3227927)) (node (node (lf 11879587985) (lf 981894675969933336) (lf 11879587985) (lf 11879587985)) (node (lf 106115691372703) (lf 9150611981338590085174) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709958095008) (lf 15570485270) (lf 123709958095008) (lf 123709958095008)) (lf 3424613)) (node (node (lf 123156108132496) (lf 981886979388424220) (lf 123156108132496) (lf 123156108132496)) (node (lf 8486430125394151096454) (lf 8265105220901695832128) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 1044949473765752868) (lf 136904835899593) (lf 136904835899593)) (lf 131950455947288)) (node (node (lf 8633859947400709554314) (lf 1053936877918584872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132620) (lf 5682272789415183171592) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057856721) (lf 111063962566726) (lf 132507057856721) (lf 132507057856721)) (lf 963870384875814966))) (node (node (node (lf 1155211) (lf 112155286536216) (lf 1155211) (lf 1155211)) (node (lf 12349489316) (lf 8412634126500250615852) (lf 12349489316) (lf 12349489316)) (node (lf 122060220711062) (lf 12349177868) (lf 122060220711062) (lf 122060220711062)) (lf 3162407)) (node (node (lf 117659959222406) (lf 1117015860944044056) (lf 117659959222406) (lf 117659959222406)) (node (lf 106115288670369) (lf 8043681238323460374586) (lf 106115288670369) (lf 106115288670369)) (node (lf 15772442819) (lf 6125057710773940551712) (lf 15772442819) (lf 15772442819)) (lf 3375473)) (node (node (lf 12013887651) (lf 1116998268757737500) (lf 12013887651) (lf 12013887651)) (node (lf 114912455598217) (lf 8634112159970596012096) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411765419) (lf 111061815083046) (lf 131407411765419) (lf 131407411765419)) (lf 117657073008668)) (node (node (lf 130303739125925) (lf 1116994970222805032) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730831) (lf 7231862342004387381256) (lf 16040730831) (lf 16040730831)) (lf 1728691) (lf 1008908580172857402))) (node (node (node (lf 1187975) (lf 900814488306286616) (lf 1187975) (lf 1187975)) (node (lf 855785096552530086) (lf 8855274924974350483510) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 999920078253801626) (lf 828750302432985110) (lf 999920078253801626) (lf 999920078253801626)) (lf 3547567)) (node (node (lf 2214846491) (lf 126450682626076) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 8265123232001670463546) (lf 15235342531) (lf 15235342531)) (node (lf 1062977070778040516) (lf 936849888300892192) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3473785)) (node (node (lf 56628540153895) (lf 1008923970718318620) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509478091) (lf 9150639012831959007304) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855504637150434525356) (lf 107763951239216) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 109960223064104)) (node (node (lf 7449600047) (lf 1008923970718318632) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 855785093397463048) (lf 123709085573321) (lf 123709085573321)) (lf 16712007864) (lf 1035933476472012864)))) (node (node (node (node (lf 2483101701) (lf 1008918475777507404) (lf 2483101701) (lf 2483101701)) (node (lf 91880723694654925561987088) (lf 7527091331768779194412) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107619411) (lf 82472767504396) (lf 6107619411) (lf 6107619411)) (lf 3293449)) (node (node (lf 3288473609) (lf 1053944574500093976) (lf 3288473609) (lf 3288473609)) (node (lf 104466155454618) (lf 8486466144289054965814) (lf 104466155454618) (lf 104466155454618)) (node (lf 14967038111) (lf 12349259798) (lf 14967038111) (lf 14967038111)) (lf 3473755)) (node (node (lf 35736342732825) (lf 963870381587218460) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687899719) (lf 7896107289032050409536) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071984270166999206) (lf 1044926384021225508) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 109960223064088)) (node (node (lf 58827831877675) (lf 1080990361923141660) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 9150666044325327929434) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911023) (lf 1900728) (lf 16040911023) (lf 16040911023)) (lf 864785695515344940))) (node (node (node (lf 40134926082057) (lf 1035953267949748324) (lf 40134926082057) (lf 40134926082057)) (node (lf 3691405347) (lf 8412580083304722071596) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 7453232280287582666764) (lf 47834326425623) (lf 47834326425623)) (lf 3424537)) (node (node (lf 5570224147) (lf 1117002666804314136) (lf 5570224147) (lf 5570224147)) (node (lf 12819325111) (lf 7379562422871689527354) (lf 12819325111) (lf 12819325111)) (node (lf 1859683) (lf 6272631660065350516762) (lf 1859683) (lf 1859683)) (lf 3408231)) (node (node (lf 123158188531856) (lf 1053944574500093980) (lf 123158188531856) (lf 123158188531856)) (node (lf 1646665) (lf 8855401031261475225664) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 1044928583178731558) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 9328459804)) (node (node (lf 26941055131685) (lf 1008906378532012072) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 82472499068936) (lf 5436465223) (lf 5436465223)) (node (lf 1085498367919587536) (lf 130855172161606) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1035927979182309430))) (node (node (node (lf 42334217805837) (lf 126450682527768) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 8634103141776224976940) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909840411) (lf 107761535320076) (lf 52232909840411) (lf 52232909840411)) (lf 3408169)) (node (node (lf 153933305790472) (lf 1117021358502264856) (lf 153933305790472) (lf 153933305790472)) (node (lf 106115624206496) (lf 9150485882748046737466) (lf 106115624206496) (lf 106115624206496)) (node (lf 195719848542276) (lf 6494001599448057430048) (lf 195719848542276) (lf 195719848542276)) (lf 3482023)) (node (node (lf 55528088969251) (lf 1008916274136809500) (lf 55528088969251) (lf 55528088969251)) (node (lf 936859236700815496) (lf 7896125307828606435400) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1062978719843958954) (lf 122056931524646) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 125353654517788)) (node (node (lf 792728653582860428) (lf 1008911876090232872) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 828753600028393480) (lf 14966972615) (lf 14966972615)) (lf 8121147447) (lf 1053944576715079738))) (node (node (node (lf 1302667) (lf 837769590141796376) (lf 1302667) (lf 1302667)) (node (lf 855784546461073558) (lf 8265006136212335362102) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810651) (lf 1044923084546768918) (lf 1810651) (lf 1810651)) (lf 3211591)) (node (node (lf 2080595991) (lf 819749693805658140) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 8855419042361449857082) (lf 1613893) (lf 1613893)) (node (lf 1062977070777794724) (lf 104464342564896) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3219847)) (node (node (lf 127005875298467) (lf 1117010363385823260) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416439491) (lf 9150611993433217990732) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856929839) (lf 1044949474571059248) (lf 62129856929839) (lf 62129856929839)) (lf 117656804573224)) (node (node (lf 16040468655) (lf 1026940568519524392) (lf 16040468655) (lf 16040468655)) (node (lf 132505178579145) (lf 104462731952136) (lf 132505178579145) (lf 132505178579145)) (lf 1949918) (lf 1116998269764829248))))) (node (node (node (node (node (lf 286739) (lf 981894679258415176) (lf 286739) (lf 286739)) (node (lf 16040452263) (lf 1117015860944044072) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353737) (lf 111059801817096) (lf 132506252353737) (lf 132506252353737)) (lf 3162371)) (node (node (lf 1695879) (lf 1026920777309929496) (lf 1695879) (lf 1695879)) (node (lf 136352328261814) (lf 9150449851752004452406) (lf 136352328261814) (lf 136352328261814)) (node (lf 1826911) (lf 7453232285785140805654) (lf 1826911) (lf 1826911)) (lf 3244363)) (node (node (lf 10805829783) (lf 981879282806915100) (lf 10805829783) (lf 10805829783)) (node (lf 125907571876035) (lf 8855446063959214129210) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400238163494748198) (lf 108862389141536) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 117656804573195)) (node (node (lf 1035927981531652230) (lf 1117012562409111580) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634058123378647646346) (lf 9150593984532266614870) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194347) (lf 12752191550) (lf 16175194347) (lf 16175194347)) (lf 125353654517800))) (node (node (node (lf 1105927) (lf 1080981567373705302) (lf 1105927) (lf 1105927)) (node (lf 132504104607917) (lf 7896044227642150830124) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728707) (lf 6493947545257412608012) (lf 1728707) (lf 1728707)) (lf 3293453)) (node (node (lf 9731940489) (lf 1026926274868150296) (lf 9731940489) (lf 9731940489)) (node (lf 483357) (lf 8412697182392592056374) (lf 483357) (lf 483357)) (node (lf 193520556818464) (lf 107762206408726) (lf 193520556818464) (lf 193520556818464)) (lf 3440993)) (node (node (lf 87045020344130017658339344) (lf 1053942375476805660) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 127007083520195) (lf 8633977051981774651456) (lf 127007083520195) (lf 127007083520195)) (node (lf 136904835916005) (lf 1044931881579446308) (lf 136904835916005) (lf 136904835916005)) (lf 123151744958471)) (node (node (lf 129204361732267) (lf 837764092583575592) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510062301325) (lf 9150621013826612281444) (lf 121510062301325) (lf 121510062301325)) (node (lf 202317723713584) (lf 114361960628286) (lf 202317723713584) (lf 202317723713584)) (lf 1008900883591462956))) (node (node (node (lf 109960827576454) (lf 1117021359777448042) (lf 109960827576454) (lf 109960827576454)) (node (lf 12550856883) (lf 8043681230626878980140) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248573974) (lf 1044928581433901068) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3178785)) (node (node (lf 47832447049751) (lf 1117004865827602456) (lf 47832447049751) (lf 47832447049751)) (node (lf 7084410014100092207262) (lf 8412580091001303466042) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504023779) (lf 1044926383350136858) (lf 15504023779) (lf 15504023779)) (lf 3391851)) (node (node (lf 11208532131) (lf 963875879145439260) (lf 11208532131) (lf 11208532131)) (node (lf 1477224663142154248) (lf 8634085138372831739968) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1630363545429098570) (lf 882806693175001126) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 102263909990428)) (node (node (lf 3020251149) (lf 963872580610506792) (lf 3020251149) (lf 3020251149)) (node (lf 7449731147) (lf 6125039683181291503624) (lf 7449731147) (lf 7449731147)) (lf 974947) (lf 1116992772206690358))) (node (node (node (lf 94567664820362) (lf 102258474024984) (lf 94567664820362) (lf 94567664820362)) (node (lf 11437512784544503480342) (lf 7527109351664846848054) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610379350171) (lf 122055186694156) (lf 122610379350171) (lf 122610379350171)) (lf 3309867)) (node (node (lf 102265185853578) (lf 105557411561500) (lf 102265185853578) (lf 102265185853578)) (node (lf 5033746499) (lf 8855355991966666555450) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 1044928582776078368) (lf 128108474425541) (lf 128108474425541)) (lf 3424627)) (node (node (lf 11611185315) (lf 1117002666804314140) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 8412679177889687191624) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 127555698245674) (lf 15906726061) (lf 15906726061)) (lf 136348770959388)) (node (node (lf 3288719403) (lf 981894675969933352) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 1044926382142177288) (lf 62127843418185) (lf 62127843418185)) (lf 25233924214) (lf 900825487650652224)))) (node (node (node (node (lf 1335431) (lf 1026930675532202056) (lf 1335431) (lf 1335431)) (node (lf 62125695688745) (lf 1053968763756265512) (lf 62125695688745) (lf 62125695688745)) (node (lf 8855446076609906966728) (lf 15570370568) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3482023)) (node (node (lf 7600842271574581133446) (lf 864793387331960856) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959775259) (lf 8633977046484216512566) (lf 3959775259) (lf 3959775259)) (node (lf 15101321423) (lf 1044926383081701398) (lf 15101321423) (lf 15101321423)) (lf 3359063)) (node (node (lf 12819095707) (lf 1053936877918584860) (lf 12819095707) (lf 12819095707)) (node (lf 13758963909) (lf 8634112156672061128762) (lf 13758963909) (lf 13758963909)) (node (lf 131407277777095) (lf 122056528871456) (lf 131407277777095) (lf 131407277777095)) (lf 9328361496)) (node (node (lf 26940786663433) (lf 1080987063388209180) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921869) (lf 9150666042126304673878) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192058063) (lf 127556503666756) (lf 132507192058063) (lf 132507192058063)) (lf 128652189450280))) (node (node (node (lf 581639) (lf 1117012563415990362) (lf 581639) (lf 581639)) (node (lf 1080969475564880044) (lf 8486340038001930223660) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14832787653) (lf 7453205258689818394636) (lf 14832787653) (lf 14832787653)) (lf 3244303)) (node (node (lf 10805715081) (lf 1116998268757737496) (lf 10805715081) (lf 10805715081)) (node (lf 1564735) (lf 9150593966940080570422) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 111060741341206) (lf 123710025113761) (lf 123710025113761)) (lf 3539297)) (node (node (lf 87046201075363972785569808) (lf 900822184887795740) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 118211393151171) (lf 8412634137495366893632) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835915977) (lf 108862657576996) (lf 136904835915977) (lf 136904835915977)) (lf 125353386082328)) (node (node (lf 102816082649251) (lf 963864884028997672) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854109071898132676) (lf 9150666050922397696102) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507192074449) (lf 114362363281476) (lf 132507192074449) (lf 132507192074449)) (lf 900819990092513334))) (node (node (node (lf 221195) (lf 102258473926680) (lf 221195) (lf 221195)) (node (lf 1515699) (lf 8633977040986658373676) (lf 1515699) (lf 1515699)) (node (lf 122060220809414) (lf 882806691430170636) (lf 122060220809414) (lf 122060220809414)) (lf 3195173)) (node (node (lf 118209782210711) (lf 1035951066443415576) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115691389105) (lf 9150449853951027707962) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772475619) (lf 108861986488346) (lf 15772475619) (lf 15772475619)) (lf 3162479)) (node (node (lf 11476983971) (lf 1035933474257109020) (lf 11476983971) (lf 11476983971)) (node (lf 128107132035271) (lf 8634103152771341254720) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407546245323) (lf 127555698212902) (lf 131407546245323) (lf 131407546245323)) (lf 109960491499548)) (node (node (lf 97318390292621) (lf 1035930175722176552) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 1044923083607244808) (lf 14027448523) (lf 14027448523)) (lf 1666396739890462770) (lf 918836587893719098))) (node (node (node (lf 385055) (lf 136347495235608) (lf 385055) (lf 385055)) (node (lf 105015642841255) (lf 8412553067204515938358) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410684874907) (lf 1044919786011836438) (lf 120410684874907) (lf 120410684874907)) (lf 3350935)) (node (node (lf 18143888236557) (lf 119852807553052) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 8634040099078023069754) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132933) (lf 882806692772347936) (lf 130307766132933) (lf 130307766132933)) (lf 3408249)) (node (node (lf 125355869642914) (lf 1035940071326973980) (lf 125355869642914) (lf 125355869642914)) (node (lf 99739700883462732043010058) (lf 8634103157169387765832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 909828291610361904) (lf 15906676941) (lf 15906676941)) (lf 102263909990440)) (node (node (lf 4228243499) (lf 1053954470104891432) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 828759097586614280) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2040040) (lf 981890280943468608)))) (node (node (node (node (lf 1597603) (lf 1080973870792310856) (lf 1597603) (lf 1597603)) (node (lf 35737416572945) (lf 6863008545114027376684) (lf 35737416572945) (lf 35737416572945)) (node (lf 8855446076609906933904) (lf 7231799293808627335180) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3211529)) (node (node (lf 3288473613) (lf 1008908577555300376) (lf 3288473613) (lf 3288473613)) (node (lf 105015911211163) (lf 9150503894947532996662) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070927) (lf 96767089967126) (lf 14967070927) (lf 14967070927)) (lf 3359067)) (node (node (lf 14966841503) (lf 864791188308672540) (lf 14966841503) (lf 14966841503)) (node (lf 1026932878649893058) (lf 9150639005135377612858) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407143526567) (lf 828753601907441700) (lf 131407143526567) (lf 131407143526567)) (lf 102263641554968)) (node (node (lf 1333091880732508168) (lf 1080989262411497500) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 130306155323595) (lf 9150612001129799385178) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943823) (lf 127556906319946) (lf 16040943823) (lf 16040943823)) (lf 136348770959400))) (node (node (node (lf 1630343) (lf 1053965467167572064) (lf 1630343) (lf 1630343)) (node (lf 1080969475564863632) (lf 7379562415175108132908) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14765670596) (lf 90169349013516) (lf 14765670596) (lf 14765670596)) (lf 3293463)) (node (node (lf 14027071633) (lf 1008916274136809496) (lf 14027071633) (lf 14027071633)) (node (lf 12953575607) (lf 9150620988537844842550) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976714698912) (lf 130851950936086) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3457381)) (node (node (lf 123158188531870) (lf 1008908577555300380) (lf 123158188531870) (lf 123158188531870)) (node (lf 8486466154191170060422) (lf 8412679173491640680512) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803273) (lf 15570599972) (lf 136905372803273) (lf 136905372803273)) (lf 136348502523928)) (node (node (lf 8633913991695816810634) (lf 1080958476085461032) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8707854107422429315212) (lf 5903633718300100444168) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057856689) (lf 114362497499206) (lf 132507057856689) (lf 132507057856689)) (lf 1008906381149601846))) (node (node (node (lf 1269899) (lf 119852807454744) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 8633995055385167888428) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 127555697999884) (lf 999917328870719638) (lf 999917328870719638)) (lf 3211559)) (node (node (lf 963870386419851398) (lf 1035953265466703896) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 869299194036617376) (lf 8265042167208377647162) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15772442787) (lf 6493992592248802672672) (lf 15772442787) (lf 15772442787)) (lf 3408241)) (node (node (lf 15235113123) (lf 918844280247222300) (lf 15235113123) (lf 15235113123)) (node (lf 128106595131529) (lf 9150620994035402981440) (lf 128106595131529) (lf 128106595131529)) (node (lf 1071986469458690250) (lf 1044946175365038118) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 119855827861532)) (node (node (lf 97318390243469) (lf 900825483422728232) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 90169080578056) (lf 13893198023) (lf 13893198023)) (lf 15168323762) (lf 1008908580441292858))) (node (node (node (lf 1302673) (lf 918828887084204056) (lf 1302673) (lf 1302673)) (node (lf 855785096552530070) (lf 9150422830154240180278) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 990912328639266970) (lf 7305631311597431685142) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178821)) (node (node (lf 2214846487) (lf 128649974317084) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 8412697184591615311930) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070778040484) (lf 12349341728) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3506553)) (node (node (lf 88858040197222780681601030) (lf 1026938369496236060) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410282221763) (lf 9150666034429723279432) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 108863462883376) (lf 1957999) (lf 1957999)) (lf 109960491499560)) (node (node (lf 11879702699) (lf 1026938369496236072) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595529) (lf 909828288926007304) (lf 132505178595529) (lf 132505178595529)) (lf 1941725) (lf 1053947874981527616)))) (node (node (node (node (lf 4630585349) (lf 1080976069815566412) (lf 4630585349) (lf 4630585349)) (node (lf 106114751783085) (lf 7896026213243641315372) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151171) (lf 1044917586317459468) (lf 5839151171) (lf 5839151171)) (lf 3178765)) (node (node (lf 5435957257) (lf 1116994970222805016) (lf 5435957257) (lf 5435957257)) (node (lf 104466155389082) (lf 8634040096878999814198) (lf 104466155389082) (lf 104466155389082)) (node (lf 8265145767599913156766) (lf 127555698081814) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3490139)) (node (node (lf 53328528777241) (lf 981884780365135900) (lf 53328528777241) (lf 53328528777241)) (node (lf 98530627489893313900199942) (lf 8043681241621995257920) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1044962122311188646) (lf 93469494558756) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 109960491499544)) (node (node (lf 90067113590792198824411146) (lf 1117019159478976540) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 9150612004428334268512) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855513644349823500462) (lf 15973417070) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 900814492534374444))) (node (node (node (lf 79790579942186610048679940) (lf 1053968765970890854) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3691405331) (lf 8486367059599694495788) (lf 3691405331) (lf 3691405331)) (node (lf 52232641372183) (lf 91268860657676) (lf 52232641372183) (lf 52232641372183)) (lf 3473689)) (node (node (lf 30238247673875) (lf 1008918473160097816) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819325103) (lf 7527136375461634375738) (lf 12819325103) (lf 12819325103)) (node (lf 6913040483) (lf 6493992588950267789338) (lf 6913040483) (lf 6913040483)) (lf 3424615)) (node (node (lf 1335331) (lf 1080966172666970140) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 8265123235300205346880) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425608) (lf 828759099599880230) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 94567060045852)) (node (node (lf 3288703019) (lf 1026920777309929512) (lf 3288703019) (lf 3288703019)) (node (lf 6376005711) (lf 1044917586049024008) (lf 6376005711) (lf 6376005711)) (node (lf 1085498367919587504) (lf 15570911306) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 1053942377423388726))) (node (node (node (lf 80999653353768227677749252) (lf 128649974218776) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11437260579116744491030) (lf 8634112148975479734316) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558297154224275530) (lf 108861046964236) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3457321)) (node (node (lf 153933775577096) (lf 1117024657037197336) (lf 153933775577096) (lf 153933775577096)) (node (lf 106115221553312) (lf 7896125300132025040954) (lf 106115221553312) (lf 106115221553312)) (node (lf 195719848542244) (lf 828753601639006240) (lf 195719848542244) (lf 195719848542244)) (lf 3506545)) (node (node (lf 55528357437477) (lf 1026930672914726940) (lf 55528357437477) (lf 55528357437477)) (node (lf 8560226109437932765320) (lf 8043699260418551283784) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1071985919098699946) (lf 15570616358) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 128651921014812)) (node (node (lf 1062946280693907620) (lf 1026926274868150312) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714439) (lf 7305658325498614562824) (lf 16040714439) (lf 16040714439)) (lf 7986798679) (lf 1080966174479351866))) (node (node (node (lf 1433739) (lf 864791188308672536) (lf 1433739) (lf 1433739)) (node (lf 12953526455) (lf 8412580088802280210486) (lf 12953526455) (lf 12953526455)) (node (lf 14832853197) (lf 8781370837496880168982) (lf 14832853197) (lf 14832853197)) (lf 3227975)) (node (node (lf 6375596059) (lf 837764092583575580) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 9150566947541339553850) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1044939577892519968) (lf 1892455) (lf 1892455)) (lf 3416479)) (node (node (lf 127005875364007) (lf 1008926169741606940) (lf 127005875364007) (lf 127005875364007)) (node (lf 129207314768067) (lf 8265123247394833252438) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856897103) (lf 122057602613296) (lf 62129856897103) (lf 62129856897103)) (lf 119855827861544)) (node (node (lf 11745452199) (lf 1117012562409111592) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 107761266884616) (lf 114912724066449) (lf 114912724066449)) (lf 1949886) (lf 1116998270033264704))))))
set_option maxRecDepth 524288 in
private def p22909 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x171237ec5650bf1173e34a85ce8df70ba418b42ef816e04d2176c2ef05da175a379c48d0bf91bae0578e54843b025c01081cb04391ba605b84108dcb105c7448412843b013410e4609809a1822371c02d0dc900be01b8e02800b00bc00246dd81ee39220cfc051033d1b4e04f8e6a8da300c473b40c981ee0322367c04d1ca5010e0148042807f00a401f4041805201020bbc02d02ed018e0268062834301440d040e5809e0392190c02f0641017e026805e863f00bc18f4323805e0c8a0bcc02d02f1032e01580ca819b00ac066436f80a60dba030c04d00c11afe5218dcc8d6b1bcc35f46938de61a4a31ec6f30c791ab637986b48d171bfc34546518dd61942315c6fb0c55181e37d86068ceb1bec36746738cea19ca330c6750cc1190e33a86428d571ab4355469f8d5a1a7a34ac6ad0d291b2e36e86ca8d831b7436046838dba1a0a35bc6dd0d6d182e380860a8d8b1c0436246bb8e021aea350c6a10da5194e35086528c9b1b44326400b8dfa002a327c6fd0c9d173e37485ce8c171b8c2e7400b8c16002a303c6070015049e04d8029024d3a4e1008587056606e2725c02d1c953a460538e549cc700d47314e2180b2388270ec0591c3937b605b8dec8703016c1c0406d80aa01b20c0c03503010e0e02d8382870f016c1c34185806a06120c1c0350305061e01a8186837301640dc41b380b206ca0dac059036906de02c81b69bbb01646ee4335806e0cd206bc03301ad01a602a806880d7015403540d580660352069c03301a5011e018804681d3015c07440e780ae039a075c05701d50cde01b8336867300dc19c4333806e0cca6fcc2f11bf137c60598df0831300d40c44e8f841219fa093c127007d3a3608380d180660342745c4d500313a261d48de49d0f17e42b7816e80cf02a402a806900ce376409a4e858ae6077a19dc03706753a0e2b381e09d03161c3014d6f9ade063c5fb46899a92096c64d466f8cde1a2273fc04d012e072c010805e9cfb051c0b74e7b865a114a6efc0591bbd39e61ee85229cef14b40234e75817239ce1e9808e96f310fc5bc46098c12018a738c67b0c29392e0f68e4a8d0b19f437e86849cdf01640fb808e870b016c1c24e6d8452023a31ac0b5026901c6038863501950e2602d83889cd70d141f7400784b6001a734c07b0469394e00d80629c9f1864346462b8c5601c2372ce4f02f1196e37f86e50b9d18ce2dd82348c3b00a40c6801d007d032606c809b031e07a4003c02901921a8432d8177000e000c31940c98052187431b80c88cf3002c0388e530c1518b637586788c13182403842918c5a01c2093c655024d067e148819e9ccf107424484608db700d436d4e6580a2067a333c25303c5189e33386a10c4d075e02a80ab03ae019a731c1f90301197e36e865e808b01dc04180448db707e436d4e618832129a34cc6ff0d311bc637986f08c6318c40384e5f85be1a060548e5a8cff0f5404746658066044c13680d08cc71bec33146598dd6196232ac64b0c331bac30c46218dfa1882306c6570dfa1992304c62b0df6187a002c6550cb6182430686150d020012317c62f00e1001600280428cd31bac33f40c9807e0004064421d80be087431086fd0cd1397603886358c6a1bac3174005800a0c8272dc05500cd3926015801d0136036401f80711c921852322c6d10c89396613582549caf1bec32a4e558062011233dc6fb0cf5394e37e862c8c8f028409380711c92191a319c0c9007e18cc37d86149c9b01647264df780b637da728c60d0cb51b1e37f86c69c9f196c038860d0c61393610081b69c9705140bb4e498df618aa723c035040a1b6e0a38180809300c4024460f8c1e1b6a076c05701d939162c685fe9c870c3c336c485086d184e309866c9c8305440a985d69c7f03140ba8c8a9c7b14bc2f74e3b823e129a71cc5d90bcd38de14085f285070a0c2f94e3582960062719c14902dd19ae380866a9c6311fc2fc4e2f818a098a716c4050b81190605b82de8c2318443204e2b807a2ef234bc7010d2d38a629585ee9c4f14dc2f746e788c2173c34d86f30dcd1a3e380868e9c4b0a7414f824b0369088e1158223011d388e2d585f89c43055c10181b49c3f178c06284449c3b08040d94e1b8bce386625284198de21bcc353440f881e01ec20c4e1789ea38562fb84369c270a741508059029208040da4e1185660a72707c031016201126f3c2f11bcd383602d83d705e20e22705c07700f6114c24f4e0987ba0454226849e9c0f01ec04581349c0b114c1dc4e03866a380628585d69bff090c12a4dfd8102021c00c414b829637ee0a685d69bf300dc1eb83329bef0f641c44df589060ed26f9c5d108a10ee6085849e827b120c1dc4137827a01dc09b4df180620d640234def8ae617e26f6c4af1bd70f4c20b4de9816a0b5411a4de780b60f5c1c04de5896217e26f1c4ab0bf112b60858135095a17e21a5c3d1006e0d2c174833486ab00c40598355008d37860b580189bbf080c0db4ddd829e06ca2f4c5e909be376e37786b38dfe1aca6ecc5731baf120c2fc4dd586da118a6e9c3f50812023a2f5c5db0bd537462e8851f0a36081c0c04dcf8bba17aa566cacd05460aac49f4acd92a60a9c5664a4385560ab45214dcd92a60aa44884dcb884e00620c4c14f03fe06226e4c489083a117a6e3c1750325) (ReplayFast.packedGroup 6 0x38bc3e94369993635245fb86891ade0364679404b8e321c0c3d581c70cce3dec03f807300b6015402580590026015c0f185f70ae6159c0c0876f1caa1f3c3ee836904aa175423b87d306da35240c68bf686d334a468b8c3519022f4c1b5836902e605c406080bf0126006c33c43c78be61f920e3c6a1078e199c3ef879b00fe01cc02a80590ede08c41098c49038e35821e3c6670d421e6c1e3805500b2359c0e38c56878f199c350879b0f563dec03f807300aa004c0c0876f187605cc0ba87db0da214943ec816f02be2f4c61a80931902015c660805b1a521f6c2d08703009603f42c683c71a5930ee3cd805b00aa01640098d3b187635240e081c51a7e345c2db85bb02de13cc1d98d4b1a8e0e343e74c598a5213d2617c4f70ba60952613c15f09c5306e2cf85fc982f309c60d838d182d309e1c783911949049e07a8126982708c416f47a588463cb23b1c5611d5d1d862b485f88d430a94350475d8dde17b23a3c2af0bfd1a863338e2f0f4a015c3a080e31999199e7bd8285197a1a843a38667054e1d02333c6671ecd1d462bb85fe8ccf309c3b1807f00260604167820b1852199c2b98567054e177402d805500ae1d743a887610bce130437786f50d66183c26e85a9072631641468c128ccf015402c86669853015402c85711ed91d8e3eb82a70ec5309e02a805904a607723ebc05500b2089c7ba47479ef60a1465e87ab0d421e6c3a385dd00fe016c02a80590026015c71787d30302309c3eb84810bf215cc2b385710ada1f3c3ee87d904a61f7c1b684c103ba179c10582cf05aa1bbc37a86b30c1e13742d482fd185e0e4c0788c12984f1d1c02a80591b9e1bdc35582530e3207740f1811f044e15cc25487df07d21f3a611c5f703c11a8615282ad0e8d160623d8c26878f0f1c2c086a10c61304e6098c2304b630a23dec5dd0bb21ef25f4c18d03162fa2613c05b00ae122c23a4c2180aa016402b80e300ba308461381bd18493dc60718f709f03121c3004f7f86da117a7bec489196538be02d805708fa3dfa65fc5e31c5d32f67be87e49843015402c8057184232f40e08cbe9eff109423b4f7d854e1d9a7bdc07d01a13de629885ee8a1314242eb4f778ace17e27bac56d03c13dce0af8f249ee305d46634f6f80aa078403982349edb05b40f14f6b9e6e179a757c05b00b23aba7b4c4c109bd098e2ee82630bce184c37c4f67854e1d127b2c48d09693d8e20b83b49ec301fc03982309ebf07fc0a78182885f02d47af81471cc607e40b782310ad2149426384f5048217e421785d69ebf07e47ac415582aa055c2eb4f5d8bae055c1504f5b8d321a942534f59828e060a7abc0b908293afe1748ebe9eab06340a0816298b30e341c98c589ea704240474f5189060e742fc4f4f816a042c0474f4d9b1a0d146cc4f4b87be0ce27a4c1f7039a3d1e0a481b29e8b372c72e4f43898217a27a0c4e31e7f376c2f34f3d88560bd42eb4f3b864a00622e4c0330b913ce6797808f00ae0a8279bc5a71e6b183c37a4f33897e131455946458abe15941c045c9806e1152133c3df0bf9097e12f85c904cd0186322862500c13cc60fd82c69e5f0164100808e9e5b12342284f2b8016185a038c02b00e13ca60a181c51cc9397626885d687af13ec2b7857100d90bc61ee8338846f0f5c17840cd81ee3974066422f846e01e41174f2780d20782792c4bf09bd3c8e35d86b09e4312042fc4f1f890210da78ec42908e53c6e2e884f49e3310947214f17884a10da78ac5610bf10bc617883348d931ab43644f138ba613ea788c53309e93c3e20384ba9e1b0c5427d4f0b8992155a1bdc47f06f611c2784c4cd00313c1e37b85e69e0b1bbc2f34f03899a132c00c4f018aee17f277fc47b0bf13bf624186fc9cdb08847364efb8b26023a77cc2090b3d3bde2cf82090c013bd611382dc9de706b42ac4ef184860a6a777c2270b813bb602980511dc13bae12182b30c0217fc14d820307c2167a774c5e70de31bc43644ee79cce1a6c772c6f10bcd3b8e1e9840d011d3b86260854a9dbf014c1e3862a9dbb0154054808e9db70e141c482eb027919f6310867c9ce30c8473880429ce7042c05b8e729db3133c2ab4ed7812e0e4401186089dab35dc680c3411ae930be61783931a013b4e0fd82cf0c653b4624580e88927124c21484709d9f04340734ecd8ae60eda235c46b01d13b2e04c80230726018a351c5630d453b26118808d08253a2e12782ec9b0b135c74545158a2a175a329c4d90bad09a613482f385ea0bcc2eb46378ca618da344c6891b093b1e1e883349d8b16442fe4ec384820952319c0b90c653b061ee833a99e70b4c6794ebf869a0cd275ec4af02753aee24686009d7304540684eb78aca157275ac5970bf90a461e082909d67132427a4eb18ac23abe2c3855a9d5b07f42d882308b7316e42fc4eab811a1042754c0b50822104c2dc8de49d4f045c1634ea5890a17e2751c56b0bf139d60fd81171ce93a86267855c9d3f108c7214e9d85c20c7a747c11300663a3a093c01b01de049a351c4c90ab91a5e34b86a309493a6e1e883328dcb3a5c3724e9987a21042372c0a90dc93a5e2da85f89d2b005c18b4e89829605ba73bc2e9067539ae12182a09ca70b1c10485fc9c930b841904e0387a20cea6e6c56703bd290e08980d08e03101c2e246ff87fa)) (q (ReplayFast.packedGroup 6 0x3a5c20b4dc1818237146e04e03897e13726e0cdc101820cf43ef808700ea00d470184171ab2094c699818d0f293abe0198cb1010601d406c81351a19380e7018dc101821f7c01a82530f2a3a86750818d032235642dd8d429d43346c699818f0b763492738c33d010e01d46e18c35082d380e7018e65806e36ea701c3411b660cf404380750182380c6e14e19992217e2701c4111922302a6e2ce190bd93706060833d010e01d401b8d911b320d042088c91181636326a0cccd1051207e64e80d919ed030640f80c11a823586041807502693526260878b0bd903061f2872101823a92066c25b03e2033240fc81f19fb00c401b8c02903f35243ef83eb19fa0f9440f833f06860cf40188d6117fd35be168813a9ac30c542a14d498686351e0188c0e99fb0d0c0188cfd181d34d62fc8d2d802215ac2b4831699fb0cfc1a1803119fa2ffa1b7c2e706dd33f619e8cfd010e020c6a38ccd093e34a623e85f899fb00442b584ef062d00267958040800700240018e70996717ec13e4c81844e0b7a060c7291a6a0f942b58720817f030405f867898b30a142f84c578ae217e23efcceb0fbd21060c6818f1a520b5469247df98ae32cc1f18085010601d401b8033006204ec68c87df0e221db43ba8cff18b20d8c29b8c791a1e08d43c8825b19d2168c67e85fb1a251f7e68c808300ea04ec4208c570be617bc640871d19fe094c3ef4c81810a01d401985370a5e08d46408cff031e325c06c8ce8990301d40428235006a1c6c60a8d2d0e69210662b8085010601d401a803117c617cc2f7828502762f3462485370a5e08d45f88281182a32044208c5898af32cc2f982850502020c03a813b006a00cc0188d4b177a2f8c5e68d4918ae031466687530fda04844104d4b806e00d41a18d411aa6352669a8e291829351e01b8031181a0d0c6dc4d41806e00cc1a18ca901b2341a69ac72907d61cd2696c2191a851f7e0428075031a063c69287df0469346614087d897bf00dc01a803117be34640c88d408fbf38a471387de9083210410c87f49983062c0c68bf0996733ac65985f31a5a00d41408d35198235646af80350e2202143198d43032234ee1298d1a99831c440428075182a063c71482351b0233046bd4d358e2a00dc01a803300622ef46048be304b630545fe8cc10bf61482696c08319d601d409d85f3006600c41408cff1a5a2ef46048bcd18b2315c12d825317fa34a40c58bf11da6303a696c08300ea04ec67f8d2d18b206341298d289a5b33fc0198c7904a634a40c68ccd108534a601980311a4732145eb80d919b133fe01a803300622f8c679cc8b01b2338a675c2850be5333601b80330846114a660c08700ea38a42978416996717cc14280331966370464d808300ea04ec68780d9006a35740428711031e37143198d7e997b1edc41a81750f0530563888c150e29329624286fc993700c46064c91810e01d420b856b0821320662b817518b31e0c092877097e7062c5f94c578f6e04943d64c4990121c7409287e69877096c67f4c35806e00d42c68520982b05d43984c0b874217e23e0c7c1179d2fde01a8033057a091c13e4845806a00c46058d5b031a34d2421c7110efa03143b6483f806a00c45ee8d3f0322345a41ec18f031a348a3efc7af02ea20423edc57102da3c4c12a47d9806a00cc12082788dc700dc01a8687898e147a337c03500660adc13d462d83d21b8a002c00502f118a62e885d502b10b8e04983c508ba0b8c1c8836f0d0e19bc30c862d0c52010c181815f00c51f4e6fe83348f9f0f7c19a47c5899e157a3e0cceb031e33923dece41030118c601581010c611eee21587ab85f2175a3d2c363062d124e23f837309251e6e25985c91ba512de0988403096d1e5e05b84b48aa30f6c2a882f9070509c624686f31d763d943d284b31d1a09c4211844f086e14541a547938d961a723c7c0350306004c047478b8dde1acc26e46e78476038c37347878bfe16ac2f747198b1a17f2381c4230bad1b461b08e0306c91b3e26084dc8d5b0adc30046a1898e3162344c579098a151a183c30700310f1e02d80591d410dae61481c68097199c2f9804a86d31ae433081928097071c3eb804b185214ea025c07f002606040e387d70cce012c3e2879304ba210a025c1c70fae199c02d805500b20da402583c70d46159c2ae878703c2078c2ad84bd0416056c2bb85a706d6137a1e3c78b010201fc3c7859f0af23682025c7bd038e1f5c333808100fe016c02c804b1ace365c2f386ef0d660f1c2cf883f0a8a36821e3c05b00aa016435185670aba20f40f184bd02b6137a025c07f002606040e387d70cce020412e804b078e167a025c07f0026060412e804b1b410f1e025805b00aa016435185670f7607840f1820b02b6169c792836b8d5a1b62025c05b00b215dc2bc804b0f810da603f80130302199c42287c90f2e09760ba8d4e8097159c2ad403b8ede012c0ad81c70f56016c02c8c290fb200ec3ee85670ab615742bb84bd099e137c3ed86b10bc205d435d85048077071c61487d90ede012c0ad87190f5606ec3338f7b00aa016426084df0d721adc33086f506d20e2c2b981e10416064c0cc817302e200ec12e8c91182a399431386ce84bb1eac333825d0bce0f1a1b4c05b1ef6199c3d5871900fe004c0c0876f00e639541b487cf06da) (q (ReplayFast.packedGroup 6 0x176c22186951e0d002e0288145001504a637a85e68203165429140cd89e2150a04dc25b0191018e0e5806280e31bd42f64025828205da003c0370066174422b400180021204000833d000e021c03a84850821001e0008025006e04a42408d61000e33f47c38db71a0e128c7c140078902358424385c9006a00cc06683431ab232c4129843f1a6606343be4001804a121c2e48035006600c404d80070252000467e83c917e230245de8be3014a07a421f870704a618c45eb8e510282062c0bb825b17fa12cc04180751ade0332000c129000200dc7c38487006636dc6bb8ca9077e063c0f482531a5e12cc6b08d0709461c2436e4001890e172401a8033068635646588d7b000212cc75740078136009419e808700ea00cc01381e7069201c400383410202085464b8ca7196a02740c78f6d04a63a5c6f28c85082631e400e838b074a03ec18d8c1c842b0094003833d0136079c1a08101087e0cf424385c91f0a08cc6804101806a3e146a84007806e00d46a98037006632a404d81e7067a00dc0038f851da9001e01281010136079c038833d010e021403a8037004e003c0f4800701b2341c6f28f6d1b7636ac74b86e5072e104c7668c5f1b6a15941e281b51dae07046b5400783d2079c0c7809d004a040404d834900e2121c003833d006e369425a85f905a21c6c10a85b51b7508560438075082615cc10a873480e30cf46e282ca80030f240138101087e1c1c04e818f03d218ac0388615000200fa165c4870b9200d40198e651b02357c1658cb48693079c01b809b004a121c2e480350066364464e8d4d1ae20b2e21f8233831e1df20f3c09b004a121c2e4833d010e021403a8037006600c40078bf118062ef421f8d471d2e104c2fc85730aca0ea43d181b517663a1c5e8409b804a00c404d8bf902520cf40438075006e36742dd84171b2204a424385c9067a00cc1a08c9d1b1a10fc7b68de5103e1c8a094c0371ece36441a18d988137026c01240c1868236ca04dc487067a00dc2fc80c1096a324404d84410b6e36ec06180cc81370cf464882cf0252026c066c4870b9200cc0188bcd18122ef4251843f1041026e1e484870b9200d40198027068634346ac8cb11b4e026c06c843f0e0e0332094c33d192200dc67e8dbb1e260a0c6a58db681870d0c6e140c18bf2021c042808300ea0b5409d84b31d5216e42b98232804b0cf40428349004a03041a183410252030c0f38daf1b3212ec69a8de883cf0cf41a1834102523e14043808500ea36cc2dd8e71082504a621a8db1095636ba061c02501820d240618341067a021c0428075006a00cc013800f0bf23db46d88ca71b66354468084af1d2e0e5c04e81e91a06104c6d680f7071615cc2b283a9078606d462e8de31ad1030e1a08343067a00d401980270022370c6ac8daf1b3232c46bd85f904a602740c784ef1a660c5c666801d071615cc1d68c650396030c18d40c1869200940608f87006e36ec19e80850066009c0088d91195236dc1a2809f1b5610d412984bb1a5e00742fc8d2d09de37a418b8ccd1aee0e2c7a88573075a07a46da8c5f07762f6a060c0371b760094019803719520d2464d84af1a0e036404d80351aa6364406081290c3a079a094c033006e32a42578d0701ee036404d80351aa6021c0428083004e004430a861b0c9a04a409682c90c6635dc0f482cb1b4a17ec2458ed11b7a333c76f80ef1b6a317c1cc83809f0b17e47b6c08700ea0e8c69684129ce337bc1184de3803639c26dcc3a30bf1085610a8712993700dc6dc41e784a634ba012c349006e00c401281e718052f6e0e580c30c11079e7b38031067a021401a8033004e00445de8be31812303c19f8bff086a094c5eb8141097617e469684ef1bd20c5c6668bf107160eb42b980a503d2062c5d980210396079c061c71301861e8a012c03117f20d2464d802500ea0cf40438413095600c474b8c0e8cb315b42fc40258692326c6f18024863707a40a081cb03cf1824031831b0c4619640bc402584a610041c584af09560cf40428075006e00cc0188027001e300c5de8bcd17ae2ffc07b8025181e17e41cb85730aca0ea46038231036a2ecc1e18bf103ce02545e886088c5b062c31641e7806a00c40f481e717b5378e1d183491bc6326a5e8c1c103962f42796c5950bfd39c60e086088883021403a8234872f021c03a85b5072e104a1a4cf8901821f7c41d8037006a0d241a18f851f1620d47388ccd1042176c2f386ef0dea1acc3078f6d0a4615dc2c685a510710d260188c0f1f1203043ef883b006600c45de8f2d08663e2c41a8ccd104210f422085e705fa00dc01a86ef0dea1acc3418f6d0692148c2eb858d0b2a08e441c88370cb60f9c260881d062a20ca7c5c31d199a2082796c33d010e01d40188f2d17fe121419f841118113e161a08343067a021c03a80351b6636bc6a884170b763e146804f8981823e1c01b8031180636447c1c2531f0634ba7c3c037006a354a7c2c18f0f053e0e0c687829eeb179c305c60b0dd93db617e84bd09ce137441940c1894203027b3c03117f1386626384f69b8317442294bf397e62f9a060cdc11c320302796c087010600c421b8423084a127c6064e19867a021c03a8411090a3862060c0c100623022795c5430a82131c27d4f13810a01d42db85430ae208c26e2c08700ea) (ReplayFast.packedGroup 6 0x17f2832c1e503c6087c0dc50638ab2326c2915051a0a208c2830c05500b60eda82fc0c1181d4176265830d09e905a6266816909ed416e03a80870821416669b8c0f031a357a82bc1e303ca08840dc4e5d848239722c5c58b20a21702825c5850ab1358e02d904a9a3f045c14e4c45988a358c62581c51a49311668f81bd0396311268fcc370382347a82ac07300fe08b2829c1f7036d413e046904ea0a307dc0fe85589fa701dc7e9410d821a034a827c07b0459413608680d0a0970bac00c5049844e0792823c20103710bde17b8380a07f09e413a811301a53f367e6903ea08b2fe46b8818f1a99410e1028182a0830f7419a40c99a22303c6c08cb50192357a81fc2410bad40ee6b483849a2f171481d85be849309242eb4bdda07a175a5e9c2e9207920f65ee8bd3107a345a81ec24500310926124801897df022c19a4bdd97ba2fba81dc3d5082140e61e98410980b2efc21f8c048eeb00043ba5037840e060a81ac3e509512f760c8818b17b940ce5fd8d73031e353a818c16d03c92fbe69f883d17dd40be3c187b704ba20d2816c1fd04693b6e0fb82309beb0f741b143719bea3b6c1b88df6a057114c75c844ea0532c7453c80c511412cee54188ab018a2cea813c5431b391e7e000879e9a731bac1ae4d319a3e34c42a28d38a04b0ba419b50238982151a810c2b30535407e2038362a03b031464e501b891a1c626a5c5791a95406615f90178b2617fa80ac48f0c050fce20183f3011d1e4e3c98dd49c1b3f1c70650138bae1876268861ca0233e2c00c500f8426325a806c5dd2009402e2438602a0130c5c803c01702dd40162608f1c9ea314b47a850038aee1482800c42b1cb93ffe2c687190b7e39d42de4ffd8bda1bdc30880da80e31adc03841c3893617f20dfc1bf0dae1acc3638f6903863fb27fdc15f1fef3fdc2f64ff98aee15227fbcddb1ed13e3620e8f8d08c13fd635c86611b8d3d46196852088c73d442314fe78c023f9c24f4ff3855221e27f8c4bf0cb53d6e7ad8dc89fdf08642d346c982b609520dfc4c10b4e06fc0e486c91fdb13042a44f5d9eba3e120f3c6df024a079a7f5c4c50bc215e47f4c1750a093f9e2ff8fe587c2180260dc49f18350dce24b837308e93e367c684449fc7126c19484549fc30f6424f4fdf8f26151a7eec2bf0bfe080c7784fdb85da0c5a7ecc489094d1a6e20e84890d36399a7ebc2f306753f5610387bc9dcf176c7734fd3811610427e8c5771f693f3e1f38fc29f9b10ac6f04fcb84321c1a7e4c0b70276022c20a45358a6a17ba79acf350b513f1e1ec83849f8b10ac2eb4fc384261c1a7e0c6ab0dbd3efe20e84891c3d1b5635d86d49c4b0acc7124fb7898e3eda788c5691e213ef62c883f70b793eee10381809f73131c27c4fb7865a146a7dac4870bf913f62b484fc9f673ea422f4fb1898e175a7b1c05500b601cc0408f628e3b000438e4faf9f460a6a7d6c38507b70f641ed4fab898a15e42a44fa9890e36b27d3c05700b20a7a7d2c07b093d3e8e12580189c4b0a7c02c8e249ccb023403d82309c1b38341c28e6508ad3e8615982da9f3f0fa41b68696950f08645434e258566389414f8f9d840617fa7cdc5db0bba2a622a9c29b0aa6175a34bc4890d2e37227ccc4cd098e1f4a7cbc423086d3e5628f851d1f270f7c1994f91848e0af414e4f8f848e0af414d4d619ac2179a34dc69b0d26387a7c6c6930d353e2e26985d69f1302ac72d4f87807a037a7bac5d11ee93e16150829d040206d27c1c56b1d493dd60be85229ecf15a4263852509e93bbe2b68eee9e7f3cfc3674f5582b617a27a8c0e11e9b066c1504f1d82be17a276fc4831dbd0f6e1ed85fc9e270b043004f0b8d761bb2783c4bf0bb217a2774cf0909ed11be23785d69dcb02240994edf880212ca3d5c2f70f553b5e0568068814f029c0f24d69879e35a2768c2bd0c013abe00088089d53048408e88cc9a6b34d44a64e878242217a40cc00110311f9e00087e69ce300044094e6581160342728c42b003138861f185a49bc713142ec8f749bbb131c2914dc58bb23ba43444dbb8ba2113a6dac10d01d136c605b84169b5b0acc30047bb8f760e226d3c6c70dae16926cbc0b9046935be0628e2a9ad73d345fc4d6987b617026b3c00f010a06e220cc4190bd9358620c84a89a970c742814d4787fa14cc188835e8d931b2426f4d35823e229a699c0010e9934be2ed8ee49a5b053c0ff81b89a030d3c291853a85c700741714cfd82223b421ccc5670731018e0108062801700b400540c1818236ea37fc01d1ea907be2b586fe833f07bc0cf4105820a03a210ac1110429333e2b18f0a88d7044423545538aa6388264dc1ff1bb9000e280800298cb0f84101808e98bf0fa42524c5d828e06025edc2b30bfd2f4615b85fe903f07e40c347cf828e06123c5c4c90ac613da322c6450ab11c1e2d48f350bd91b962ea82788dbb0b541d4400584860a72001c00300091a5624a8f1c8ca30a8c15389468c63365c6d085451acd030e60780c31b7511362268278814f029c034462d884a11ca315c11101cd188e2eb82ed0c3b134c00c461b8a1e1f3a1e2c22d0ada08d21d4c0b502650e660d681de872f176425f83498f16179a18dc41506b90596311865102c90b2e2b78dd684670504316421588da03a20f3c6ab095105de0198c9c80a3)))) (q (q (ReplayFast.packedGroup 6 0x32f4106833d07a6321416e403f9786332c6618191007d32162fc83a31ad1083665e80ef06aa04641648481094212d41e98f211a8e0b6c16e827f0b7202e46428eb90419321608880e7190a3bc404281d10461351e24083551a8d35a62dc80b90825351e08c84b501de0b242508d471ad208326c1ce8b062d35a625a81170819351e08b82b301cd10367b280d28083006c020420d812a2f0c636801b01ee0364106812c87f316e41fc840d20f1346603b808b082532f608c907a990b39bc7784c5d822a035a5bdcb7b018a2a5a1aac11909020d5425d4be993162174092894e97bf24844788175131507fe0a781ff030120ee62e80791ca920e6057813a906f0f341e084a48e8f158c3a34835805600b413248338ada077a239c47b091611ca416c207030d208608980d6903b082c2d448098902101c25947f18bfa12543eac3d907011b2e1c685a48b1335a42c485568d6f09fc761454989821adc365854909bd1ede6d385468f4f14046c947838ad615cc117476b889205523acce4103090c7e02c805503ba1daa173c3c305ce0c7a0dbc1b70366055c2ab474789921562394c5870b7d1c262c385588c5b11f4316465581b23212270c09d0085130e3558487094d118601b803318f210fc68343fd899e02f2131c235107908f60718e66842f08ec130420d8caa0102005c037006610a424a845680131e0c00580091076000471388088013098c41a85d90bca0ff43f885e70dea1bb432f866b0012082c23087b7197a371c371815b0faa07be1438dfe801300245fb83fd20fd0026261874704c620d42ec83fd0fe217942f386ed0cd61edc65e86f50d820004404800b03de14cc41984bf0a0e14141e586ef0cbe1acc38480350062009c130825f047e08f4004815b003f0a1c41e400989c206540c982e1003e083410b80bf00111b8e11d82b104c1130e0008809001607bc29988330986098c41a85d90bce1bbc2bb856d0d1a161c41b43fd801607bc1fe85770986089c2b68263106a00044048533106612fc2ec808300ea161c41b868d0d7a141465e82b7026a0b72346c6b30d8e3c942a4c5491fd90ff6261800b0002202477783fd0002202400581ef0a6620cc261856d04c620d425f85d900ea17a40ad8069209115260ad819b03bd130e13188350002202400581ef0a6620cc25f85d91e3a1e9a0f7c263106a176478280011012098c41a800b00ea1b1c261868d0ada089c1f781ef0aee161c41b84c50a92066c793468d8986002c35980011012098c41a8075006e00d401887a71ee620cc6a3881d00d619bc65e8c4100ba1d62261c2630bca1fc401a8461050e40ba230cbf705461f521f7c56d044e16fa190c06903c90a460628c8e84c7002c0008809041f14b461a400b84c6002c2f7883a80170c843db80011012098c41c82911066002c2bb8037006217742f386f50c1e169c2d283e306be0bf43948f41041e086a190c839001615dc01a80331a32090441d83ef04f1098e131800b0aee20e400088090a5e20ec1908f450f6d0fbe13f8f370fe10c8641c826300022024297883b052220cc00585770bba179c37786f50d66183c2d38729041e118410dc20b02b6062c5ef420f9072002c2bb85dd0bce1bd430785a50b4e086c37786c70002098c27f8709077a083c17083210cd21a342ca83ef106e0e34811420f841e086c2ee85e70dda19ac37786b31e8213740ae81610316173426180bf04c911867b48595106d0a4613182910a523aba148c6e304c7098c41d800110120a4429a8832852320d4131883b0016021c0428d190f6e178465e87df090e1804157859f0aee01d425f85050d7a1b0c35986131e4a3dcc130815b0f4e08e411d82550faa0a1411a839884c720e441a800b0aee17642f386f50c1e098c7f787f084c7002c41a85d90bce1bd436085770dde19bc65e85050dda19ac3db85cd04c209942e586990e520abc3db80c5104218042438495105a11840708005051a1f52005cfb51b06002c41a85d90bce1bb43358bd10f6e32f43a3826104762f6c3ea40bd8ace3bca005c8390002202401a80370a4214a44198d830e1200c4013852317a212f42e984cf0f6e17fc41b85dd055e0acc2f385e91e7e1f546b386ef0dea1bb40ad81610476183c335825504c2196c13182d1059e062c0b9818d17d20b9405e8bc90e0e169c00580f701460a426c1c035006e360c6ee88330a4220e400088090a5e20ec840904b0f6d3ed641d8fb50fbd360e41c87f1106a01d40428235043200d46a18219006e35dc2808d82a10320e43f8821900ea021411a84db0bca00d412b9081106e420c65e853b1a89420e01b8035099e148a840c5dd0fe200044048fcb07c600dc0188f3f05fa0d72825d04b17ee2f4483fc7d505461fc2825c5771e8b3cdc3f8866f84fe19ba79bc5ed04323cda350c3130d413c362b0904a86e711fc1b940978ade3c32031c09700c505a62b881689e2f11f478b4271890209c21d9c0171e8902fe01580be87630ecc2fb83b0a0fb0d1400f8040a0f7120425d5079a0d60b7283bce970bdd16762ce85fe9e6b3cd42f350758e32163472285251cea16fa839cfff1c8941c61c68d0c8cff042410484b3016e19fa837c2ab124d3bee098906a8b23164477d506da0d617fc30082db05b23d3e0fe8f4ea0d70aec15c808ea0d304c416e506787aa) (q (ReplayFast.packedGroup 6 0x9fc46a88a51fee0bfc4698219068e233427f807109c7138c26f85c70bce1bd432f860f0332064c2d385a9013e41f40f983c10c2a19d42c14151840a391c0c0815104a91d763ae85f311a91dae10287bc8ebb10143ae88d10b2a133c2ac8bcb114a17fc159876a97970a8c44b81ad1fe5295e13a827902261c0c069475d8eba1dae44b82a710b11d761a388cd0d3f13043ae86b30d3e137a366c2b305b11a7e0ad8dfe880b10142b98879055a21622f8c50f0bf909be2eb85231c8209ba202c405084a232c21185d50ba2106c45f82ff068e233439680091b9621642f888d10aea0db43b5857720461b3434f8dd501c2038c44b81a905411dae1a388cd0ba217c446884c110b2232c46485d5083617fc2fe8117090e11ac24f83dd1eea148c442814f0bc61b9c15088968be316542ff85fd022e127c1ee83d90a46053c2af44058e5a002470a8405060a40f4311440585fe0d1c20285430be1198e2bb85a48be322fc17f88d3116e0f9c2078dc28b97165428d4405868e385471e831705da093c2f9426f840a09bc0c042ff8e5a002430e82ff1c52235217fc347119a172c2b58561117e234417f85cb0ac2234420288790b1a0d1c466852d0a360cb446485db200a21aa2e5c347119a1634202887900121cb4839852d10d63fec468828906ce1c240af8719090e17c444281ff0bba148c2f385e91bf21bbc2e584950d32117c46545f19c8a1c24100828900121cb4839852d080a163438c82bd20c606cc3b58df8880b1c641a388cd0e5a00242b690730a5614b446a8405117e17c433182ff11a117c6004872d0ada41cc2968347119a10142958e450e32045c2c68e6d0b8240e437480ad0be2234438481ad112e295c15188a494af15b46408253209117c645f88d505ff22dc17f8d48880b0024396856d20e621ac29588d50a5a391438c81170b1a0d1c46685f111a2130452b8e6d0b821014047804720d608141618885050e17747aa883c94af163438c83d31dde229415588588be315b42ca82890e121c647228375022e3cbc7368e2c868f0d1c232c56f1d490d1e1a3846510f217c415488a48be3295c1a3846510f217c446a80090e5a2efc4698bcb098e09fc4428dcf0dea183c2d385770a3a17fc0ff82cf05661d1c6b28897033a234252bc34708ca17c446a80090e5a2efc4698bcb098e35cc1178a57110a373c37a860f0b4e15dc28e8bf39cc61b6c5f3c24504a917c629a88bf00121cb45df88d3116e0f9c5e585f10e0e23522f8cbcb117e00243968bbf11a622dc1f3840f068e35f42f8828508ca08ba5e5c0090e5a2efc469834710d6084c43c84658ae205b470c434780121cb45df88d30a52149c45b886b11aa2f2c2f686ef0dea1a64307834708363a9445f85f907ce16942bb85fd090e1194465845f06ce0db476c88d0868f149c46a886b00121cb45df88d30a522f2c1a386839d4a22fa1a3c4c70bae08e429388d510d600243968bbf11a614a42f686ed0cd61bd43078683116e0f9c3838fcb0b4a22942bb8bd10bfe221415782b90bba1ef41308ddd031e0c641a34bd9890a0c5421b4bcb916e15c42b788791f9e22fa5dfc58d0a4a15a483a85bc94af0adc3568bd105b60b643cbc3e11e9d1d062ca85fc8dc71274300466387c20f6476c46558222347a326c5950a39085e0ba821681ff03fc5f98bd881ff03fc0c7818d1a4d03fe68e81911a8903d607e80f501fe31ea04ec09d014202945e5464b81fa03d45db464983162f9a312c2ff184d187e2ed84891c35128623d80e888df0e440e28a56879707441174355883a3dfa14fc46f054108562b381ad053e0a6c2e982150ab90a5e2678f0c8513161476c40038796000a10ecfe50b3d080e10181b8841b17840ba86e282cb0f4419c412b9a5635cc0c58d4e81e741ac300406f8f2e12ca031c021039605940314041831e322a01fc355041a0104315803f0592128410e81bb18da0254010805f0c3e1894331864d025603cc03780f901ea03dc6b480e705123ca46498297194108761aa820d008218ac10e8c6c8c572fe406c8c9c843b08742408119096a12ec325835309420b241aa803f0232120425d84b5041a010410e80210c56071405c8f0f196a036476d8bea8c57025439f874100be39d4312864d025603e407b8ca0843b18ac020820d0232120425d803f06aa0b24250840d0c92195430c81cb043a240c0c88353177d195608c825305bd192604a8355041a010401f82c9094203dc06c812b0c922fe2315c11906aa08340208481097612d401f86550c55192632482530c4239fc30c4c6d84a6186232ac33d0c970f4c642462b881a046404a82c909420b7c12986191cfe0874312864d025603dc71546198caa2f5a10ec0951cfe0874312806f0c9a04aa206cc9701b22fc2097ce41030501067908041023204ba1fcc015062d04be24084b509760f4c64282df1eda0e8c219812f0ad20c5c00a83f8825f3db41d183d3082601cc12782ed0bae3c2418b40cb8176032a020c2c9094200fc04a812f0c96186408c848109760d5419e83530082303a106c481023212d408a840c807f351c159803e825b055470e403f8902046425a862b197a083419e809506aa03bc6a383d3190a0b2425082df0cca35a463680f7025a192c30c8bc30036094c01f4d69978603646364d478232120425a81190902) (ReplayFast.packedGroup 6 0x234276dc8d3115a04844304ebd90a6250c092895c9b6f15442384d1d8baa33b2133c49b04cd326e2ca864488ef3c2423b469787d21a5a317c4cf19350f2605b862e86470f24191451b8a4a146a63dc5d918f519260c8864890d7042c75e45898ac216221e1cdb71c890dbe1e1836e877b0ef468e427384e63b6a255c4ab10d51936267864c9067089c41947098ac21c22759c56d209112de24184b6868f158c75942898ac20a22056c0ad068d0ece00a83b29a0334042a14f13806238d273fc56d20ad36de61a8ffe9b570ae47ce458b8ac2162a24cc4cb1f3111b624c8f1281fb11b473f40cb81fa032a233c483097504460888466993332646db8daa9ff312042594e879d0e047c09289509d0f3a1c4554419883238ea7fbc4851bdd3fce0628ffc9fdf178410b4e619cc217aa733ce6701e303c47ec4fe982ea065a73bc3651cee0d8a7f2c17d02b13f8611d8cbe9fbf150c061481d903a0b7a735c4bf032518be1ea862e9b6f39ac6db4e89884a3a227e7c48b0bf92fd60378413096519ee33d8bf49937165476c855f0ace326a14cc2990b893f2e05a813a9f6b05d47d9c0c504c93dfe13b8279025f08140974f758a22061c7b6c2050bfd3d962de8ceb146d3d6e21885f89a8b158c2138de1086635123c9c36d0f26151a7aac15b1e0d3d4e15b842e9e9f1e5c3004d839b063e5a7a2c5631a893d0611d865a9e771b6435a81929e6f03645d945ad8b5a17e2794d06b0dc61642288c5111059166e247859b0bf93c7679d844e8f2f0b6c16c87970bfd3c367868901054623fa786c2a9054a24b251ac2ad054e28d25e9c03717a53c2607380eb022211c2651cc1719452f5600d802100462f52782c2f306653bce1028ea69dcb01e4772406b815201aa774c58717a1394e7298600879f379c1e7835c9db7044c10282c69d73035433286e301a10f3e1e78380827301cc03e81389cbb090472e90109aaf15b46944d059e0605b46d34c3398660e446824cdd815201a266bc489023e3d6a66ac2f3066d2f260ba8d56978f10b46f04bc5826e33da072c08d03fa07dc3224095812a03945e4818d19b903960c8818b178d025666b8bc5031e3352030c023012a03bc03080e49d5f3c0c27c4e9d8ace06b40f14dd787d21692250c4a10bf10be617c838697cb15ac6eb4be197ca128c5f04e838b0e17fa626c56d044e1712623c32d0d0d30e601e8bfa885f090435b827f05b20b6c217827483830aac1518934837b07046268c39037a311a73fc1111fc139be11382d89cd732641a28c029cc7133c26485389c9315b42b984129c5b18ac67b4e1588462f626d7c5790b49369e2b884fa9b27357c12d8cb49acb174c13a4d27890a01a2317c2091ea50286050862e96f311745bc41c1838235940e28d268383072c0e08d2088cf119c0744d7d882634ac6f74d6983fe1b6c0f14d498b6240b2317c1eb0c5d351e1de833f1c91351626484fa9a57104c24184168a2f145c2eb434f869e3a6a68fc1fd0b22023c11a83e10d5913860c784e09a3b0cfc74e4ced82aa06e22aac4cf0aaa1472191c43f06450f7e1ef833a822b045406940a5814a07cc0c78343000532f629485711e55328604785911d8a0f4c2e04c9999322ffc1a18dae99330cfc1a08c08992738e47858c7a98fb064469b4c7b897e141a1cdc39b0bf131b603481dc9887148c29f4c3b891e3b12612cd2b1a9e06345fd4bcb8542043c14d48cb89621ba2464c11108ce03b2435c0ad074e40e23eec86b0fb922fe63e8c3b19c921ae4358125023e239a435c9dd023a23c23eec86b10d2048442447c585560a8c49745bd85520aac481451b8ad2131c2c685bd0a351d761f484a8833b15bc3ae4057833a015a3dec5691e41015e02d805500b2015c02e8c43184a0db407187dc8ebb121418a90608e570c4c7cb472784fe0adc13b46cb80aa0164741445f86da3f7c22f45bd810200542c686f30b7a101c19946a38ace0f1a344c05b00b21f12341c5d30a3519ee67680d9193119d6312804a8cbb01fc03e81c7058d189602c80571cd5172e26785ca8c2715bc77444f58ade13d22e3c01903523eba2c1c05900b61a8a2a9c1ad0732138e0f180ab815601a2223c1991bfd110e70782de883f1f5c0e3440584be184c36143c18cf619da1a3c3a500d1027e04f907c85ff126c76242998f2e16f210ac51d0a460cb42a14199835a06c40b741938bc23fa20b9c10b1b5905c614c846b0aa501c62bc86cb0d1100e6038888510d61d7417f88d3068e233427f80390846160c46a82870bba373c27186ef10f21b1c42c82a7112e090c1598ef1035a175c2ff819b11a2031e25e8ff8807301c444282ff11a60d1c466886b09fe1c9c39588c90bc6085443c815f0426138c46a8e3d116e101432e86910dae06640c9803902e605c42f185a70b52027c1a18577078217f42438443088e108420f80c70cf1101627f8347119a0bfc469886b00e222142f1821510f2138c46a8e3d116e101435986250d05138e109815f1b9e401437786b309c5085603888850eba10142c188d5050e373c2fc86ef1a52121434c88cb10b222fc20e82a7112e0acc6d68fb3042a0db4468458390b2160c15588a48b070a143ae4071868e2334435872d001201c40ad815f10f209041d9801910b23e2c0be862903520a9c44b4071868e2334435875d0502))) (q (ReplayFast.packedGroup 6 0x5dc39a8dcf0dea183c1078007090212ec1f1881c841f001c01a80330062411464e82d3041d05de116808500ea00dc01a803102ee12042fc8ccd1b9e1bbc37a86b30c1e1014189857106c208c4278883c880b209c01b80350062208c1d482fd1e3e0d741b085d107c6198c68043a98d9e309c41285670f4508b639b8d4102ef03140bb421b8cde001a09dc2432041001e10d82530ee2086c041803102762f5c33d800717e104ee09d87710436020c0c78701000f1b74003413b880a1dc4041803519fe346c1d4867b1a85001e003822d1a8e1102003c007080a0024092808300ea04ec3b880310a3d08b620287710002020c03a8031045a04ec624851f979a33fc28f818d19b108b6116808501061d3431983a920f51d3601887a7080a0004003808300ea04cc3a6811d17991e9e10d87a704a61c023d3c771043600d433d818f1a75010601a80330082325a380c771006a34940c68d428c2b13c42fc422d8ee2086c0428075006a00c430a822d0f591856380877101060ea430a851f006a00c466d8bcf031a339230ac007080a0494004811d0c2a1d2469947018c2a15b420287710002001c01a80310f4e1c042e28de50f8204743a647ad84a603fa3d3c4050ee2001c0418075006a00c4004813b024a1f0230ac03500621dc40428075046a147c07f4405880a001a270ce570c2a13823cec0c518f11dc600382ab0e751d2601b8031203d1c6e24385c88d0f00dc01a80331952322a33dc035006206440c58be28a3f094c10d450182ea338a10dc00704361016155870a86930e5c39881011e7e1cca158c2b10cf5086e0418075026600cc0188e2c841f361c01a825b1a99001e3f3821b0fea10143fe85d9041e0d2429d87fb0ee2021403a8235000e00dc01a8031107a05b43ce82131ada34fc2808f6a880b001c2f9421b84360d261078007010a01d401a80310ee208d4819421b8436001c29785290ffa1fcc3ec87ad0bba17a426081010fed098e01a80311079086e1078007010a01d401a803102b6098c3b8420f84361fd410787e684370d2410d8007010a020c6ff8ec3058e17fa1a4c15b0fce101429987f31e0e0d22202c007043600dc01a87a68437101410d87ac880b161c3fb84c50aee1f9c0038075006a003c3b8825d02ea064c2998d490b5620fc35e87f30d1a05ba1a4c4050fcd001e3f380070ff60d24202ce270ff90d263b8834900121f9c00387fb041e1fd4043808300ea38e437786b3080a14cc3f98f730f3a15b46668ea51a521fb424f87eb0fde01a430f8489072e0e4c63344058fce001c3fd820f0fea00dc018836105fa0e5c18987f286931f9c00387fb041e1fd40188407202214cc3f984bf1af21ff42ec803706ba0bf41a440078ee2001c143821b97ee1f2c1538748800f001c3ef821b0fda0dee24685c884371f9c71e87f5006a00cc14087ad1c7e1c6a003c7e7000e1ff43b8821b0a6a1fca10dc21b0fea12fc24380070ffa17243f685fd0aee180415782810f5a1c6c062819302ea101210dc7e7000e38f43fe4007890e0dec3fa81010fee3c040034101806e00d42678100800f0dec3fa87e7000e14a43f98771090e130465b8035006600c42ed85e91ed606440c5821b087e2ee2003c37b0fea121c01b8035006600c429086870a3e15dc3f984bd000e1fb42ed8c050bd23dac0c8877099531404654437b9fa2121c1bd8cb78b921fb21bdc4ff196e17642f386f50c1e121c1bd8dbd00110dee2d08085010e167c2438dd709121fac3f7842506f532de2438037006611543f68037006632da6dec5d90bce1bd430785a507c63fe265bcdbd087e32da6bfc19117c535e63f38407006214dc8084d4789023c3a69cc42501d1244e15282a712251a0e2e985d50a3e3f543414ccb854a0a9c4814cad84023472651cca315a20fa456d4ca387ca0fac5734c33942e0ab448a46d59fd61b542d34c2b8af237042d24c1984ce114a5e0c2c50dc52de6794906b0bfd2af655e82a712850f061559022867f0aac786430396f2325a029c2ad146d008e1c98023067e0b846a383c1060501360268053185511a623483d905ed2de66bb8d751afe35e46bd8ccb071a2de2567cc331a15028e4aa82a7159d026604c80a3186110b62168018976b305c6518bc1183120ee41d8e5500f23d64018824107662ed25e0c39319592ed672a8073028e41ca33fcd97011a0dba325c4bb021612ca22fc4c50af2117a1d5cf0f080e34e20f6c6010cfe12d20d0c3ab00d105160a281ed034103de3258bc101ee2ed233ec56709ae06ac2ac43bd877a19f47654c6580b2319214ac10f052a039a049c093000541d603b808b082d37061c685468de338e43788faa805b37046f9402b805600b46475073806200626d0c42908a1307e29c8d9c8f4f36843d38d4e8d0b017460f436f8172105a173c36f0d0a0b9a82bc2d91df60b7a3cbc6ad056e09fc3cb4793883a038c3c9504b8356056204bcbd90ba2025a188c78b06221502133c2e904ce0cd2824c3e90b5140d62ca8ed8a05f0424371502d92b640d44b5502391f608644d14dc1a0823702808c03706c61f9a7ffcde705ee114a285c4230e06142c2294609871e18227cec4231e3d18261dd86089f3301bc09984b4992717646494f09846a0772743c125023a24da34ac429092a1a547678450931b3a1c5a3898d023a) (q (ReplayFast.packedGroup 6 0x3442180db023e1cea006c00b00021c443ca821b0eda373c37b86ab001217242438e3b0e75002e00580010e221e540068007006a00cc008811905aa0b4c13d876d199a3fcc3be4011800212043ca800d0416351c25d879107c61c1a007c16d0ae230ba006c0010eea00340008795001e00440438075006e00c41b082fd06260c3c3c28415072e30d43c4401187c60d4c00880270e22002401980310c563582008c009000e09fc00885e70dee1aac78b877f0c3e129438d877c801b00043ca8007001e0f8c020800b080e0d4c3c88711001a09fc00885e70dea183c2d28577000200dc01a8f1f199a174442185230d0e1e22006c007010a020c01a80330062003416f862b096212bc3cd8f1f0efa1b947f9876c80831dd4020837b0ef901061fd877907c600dc01885eb0dde1acc345836105fa1cec1ca805d062612042fc87690f0a159c367878c804f1f64008400f8002002c007803700620d7417e83130f0a33343be85db0bd63cfc377878d0d66380c0808788802317743b6400f80021e52005c7750003002c40c800b00021e7c1568d3280030044000800b04361ebc00780090e0a021c03a804101e20c6c40b841703b6373c37b86ab0dea183c0008037006600c40138c5f1bae0fa43ae8487079a1c1c08d82170142063c0ba866917760c8c600431b800e01d4752806902da3aca078c00f0082001c005807501e2089c7528d1720b614fc2c68eee81e3002c000880d001e010410d87af0012373c37a86c10dde1acc0438075102e105c2a180f110260c6c0ad8f250202204218dc84507d2076e752880081e317740008037006a00c47a18feb0c9220448018f6a80830024000800b04361ebc2ee8c910ace15cc2b8856d1ce220044068543102e3d0c1f4815b1089003e000800b04361ebc2ee808700ea00d401884810bf2003c32c8c570ace15cc2028e49101a150c73888011e7e13042f4815b01fe21140ed838d0726318a007c0010016086c3d785dd006e00d43cf8041102e373c10986f51ed61b042bb800f0ac639c47f58ddd1021003e04280750462002c01a8031001e05bc2a180fe808300042b48561101a403473840118e3a002e02080090022002c18d85eb0dee1aac1a4847d0e161c940788ee686930c6c00580410012086c2f586f70d5600441a48009010601d423e81350eae047c2308e3a869317ac37b86ab0dda1a3c244841d1c76387c3a1431b801610e410d801100820024043808300661cdc3e380c508fa20bc24f8f7c8017002c66687228017010400380870106002c666849f0ea636b415387d084c71bdc35586f50c1e08b662f8fd11bad002e10d8041010601d400587b504c604d41164263810601d401980310751004600880410012020c03a82631f2e04d418d42638022098c3ec8041010601d4019803105fa0d241d4c1351c590d2639787370e2a17741a442638ec2004418987db010a01d401a80310462098c30a9032863700dc01980311c5a3c5c1ae87370e461c941f1861e802301040438075006e00c4129851f00220c4c04b831a86c703145da401186c6147c29d8ccd000e094c0208009010e020c03a8011026a04041d4849f1e3210941c1824f08ee14245ed43a9800e09fc03a8dad0c02359c16783a91d0a31b21d4c035006202541d4811f055a1c4a28fc3630082004400785330a5a17e478a85ab09b2333404380830bfa127c212824f0bad0d8e020808700ea00dc01a803106c20d8c189830f082a147c2dc80fe8a3f003c250c65902dd101604380110ace15cc1c1422d845a101210bc0350062085c06c8be0842f00d40198c8d09463222020c041042e11062b68f20842f120410b43a98eca1cfc3ad8743201a1d7a10bc041080e00dc0188011001e17e478a876102de1d2429685b709b2098c1ae820f849e05de21985d68083001c020827f0fb20106020874302ee010400382a70f52090c6d68cfd1c2105de0bb8217041e00d401884810bf20764822421780823b0c6ff82a70f51083e1078041000e1adc1d4420f841e021403a82310082001c007816f0bf2085c13f83a9855a1e6210bc007006e00d4018903305be13cc258835c841f021403a8231042e001c13f808500ea08c472d80410f861f1c3cc8213041e1ecc02e8c4a842f00d4018800f107a40cc278816e841f1e642b2856f0f7e3fec3dc417784fe001a020c1770082085c1bd87350e6e1c8c6e785dd0dde1bd4376860f0cd60ea42458725083a11042bb84a10e6217fc00382af0566083a250c007006e00d429185ff097a0acc7a087168883373c376866b0dea1b0437786990bba0dec391844102021ccc1aa8f6b0e42084c2418def0e25110612b8083006a1cc460a8feb03261ccc2e684bf04c21cbc157856309420014662870b01c61c5a1d4c7350bfa15dc003860105a2388425c4217800e121c385860105660a9c38b420f842e1c5a020c20f008205dc03a8037006208b420284af095a0d8c1ae82fd09de0dec41488231b9e376c1d44405806a00cc0188253012a103433d8618845b001c019803105aa0b3c67f825310822ef412d8bfc841f05dc0038035006600c4116404182ee001c2e4820f1052031424084b505aa00cc01880411779083e2e48007006a00cc018820f045b03145de8c8b04a62102107c8271ff2373c37a860f07c63c042d24177845a) (ReplayFast.packedGroup 6 0x228405082d305562caa169c75b01420b4c09b804105ee2c8408f837b00a6355c58f824305fe014c2b68ea51636105c59387bb06da34221bdcb21163a39841918487163e3b4423683a885ef0aac050c2d30082259c4af8943026e3af44ae80a11232373c15486f712061aac3e2856d094e12a47528d290486121c4ab902d0e323f644b08959072e108c2eb838d0bfa154468440a18bda1f1437b84c31da100d6050803485a70104240828b8cb2014a131c5e30912107470f86910d323d046e48ccb098212fc1b389630e6a2582063c0e30d3501060208ceb018d08760ba8cc71d9e323a063c0c712ca22ec5bb8041055a0a9c5288adb020a0acc5b58f810831031e06382a7055a01041318add1036294c121813b023206a42a18a9108ea1c0410e4263818e0ab4020826305663e9c121813b000a0a2c30085ff08d605c42eb84d10b8d0a2e02082b31f4e046409d85390516087609d82b31f4e04640c48005209a364c6d441d1843a17fa082c2b3000a04ec24085f90e52074408282dc8517066c5468a1b0de206b45474263818e0a9c1568041112228943e6811914ca17742f386f70d56150c1318ad7023e12a47fb8ca284c701043e6811914ca22441388ad3018a035465a41018d621b147f640c7818e1d3c4b38041023224642ee85e70dde1acc3638101056604ec0cd82630bfe15dc2ca8fed12c5098e0cd89611f56258c0d6872511d1040606389670e9e010408c89190bba214c2f3892f199604044ae82631fee255a080c74f02322464497823b199617742f386ed0cd61bbc363848104e217e46f789590ace255c65f896305161304770865b06ce0db420d847712b5031e5b8895f101e010408086ef0d8e0a9c1568ad914960acc121813b033606b40d48b6f08ea17fc06385d680831d6c16982f70bde14f402988a11c6e0f3412185ef128601041bd81371642047c1d480d10a150ea681480d718f10dee5938e370fd21204138808303da37bc81480d3163e3f1c1bd8b1a85ef0b4c5918b2b12861d6c45082f7026e2c8408f875e85ef090c24082710eda17e458e8b1f0bd6107437780530d321b1c6f7856716362c9c6ea836d098203847a6854a85a70ea416982ab1d7a10144ae42d385a60aac13884810e9e07b424880d3010625642fc88531c6e2464062895b00a60bdc2b389571f5a258c1bdc36d195d0b4e16982ab06f50b4e3ad824305a60aac231476d88da122c7cc4463890217e4138896712b217ac37786990d8e014c17b856712ae020c4b1895b06da3b8420e84628ed3108c38047658baa3c7a34ac47d0d291d7e2a18d10880b23a42028957090a0bda3adc7c515791d5e2ca86048ea701ec04581328e9b00042ff449b8936023a3a4c74901b22ffc604838d180d1d2668190711a110e466588ca7071a32ba1c7c3910e920e3c1c68c4e8e9336241c98c508723314c6ca83911b15197615b865d0c651d0e24887308e7f1244300473b948a21d45238a490d36286a39bcc2b0d9d10362068ce88e6b159c81a473397de0342398c59f0c0907b60f685fc8e5f022c2cf459189221cbc83485908e5f08ac397468b85fe1a2a397c2230b224052394c48b1b591c8e2bb8192817b40642c38763017a3a0c2fe82c10e451c964b08f7312051c8e24f807b209e19ea000c00118c91c86000906c885b000421641ed800207b238ec0011c691c6e00090568e2f00046a243c980020f2238ac0011e9d0a6600082988e270004757471180022f1a385c0011a091c160008e508c3b000430e47018002404a372c0011e391b7e0008bdc8dbb000472e468b80022de2343c0011a3d19ee0008ca08b8f00042e3424980020922337c0011e0503ce00080f28cd300045df466380023eba319c00120d518ae0008efa8b2300042c846278002358a311c0011f991866000903c87e700041f9461580023e8a309c0010c2517a60008622860f000418343b380020eca2e6c0011e5d172e0008f388b93000473645bd80023b722d2c0011dc516060008e728a3f000473a42238002088a257c0011bc1023e000808e894b00046e940198002006223ac0011b9503f60008dd0817b161c05e81ad0ba63ac415080fd0bf9118635e8192882f161c0d680350bf910161f482190b521b7c355875c87fb086482443cd84860ef616086550c010ea61558964872b13547e2437b8a8604dc75e8d1086930484191cfd91a5e1a9a18dc2d316450bde6f780538b7a014c4a142d38556257a144c2011d0509ee6fc852284db09b4410426f81ce11d2080c80f0232040210dc0010b3603ca10bc56b1c61080e2e982451d06387438441db854e259a0e2c2a712bd06de0dc8203040217fa096c4cf20c5028610081b7014204b201aceb1006a1c2209ece450b1a133c09e8288833f056c41940338a7e00ca0a1c1751abd04f66f380a104dd046e05085d6823300043cb41019b9e2a2a078c5cb0c9a379c31740a185ee11a475a409381c6031463540878bae02160008d84810711f4000848b0b0207b47e74075892a3682020c59507f900de2cc85fe806b13543ea40338ac21ca2018c5651c61009e7e08dd680432ca458d856b02790046184866c801b00840e2814300be189c0cf4007887e0ef2000c00700020a142f98000801713146a5400983e6024a000c0010f2a1c44005800904361db46e786f70c22))))) (q (q (q (ReplayFast.packedGroup 6 0x1cda3e0c475035218a23dfc6cd19ed1eee2bb82af20151ee64a98125131d1e7e614857120ba05a400c46cd8f3e3aa469a8b42880f101c3664405898e101232ec2b30cb9099e13390248c27013c30944fd8a6613f23dac529188d146e28d86688e4f0904393430b816e21aa027c4cb06150136027804c85270a4c65645539ece32f20f9c5670aa5000e0f980028e2f160c38b470b98521c2a331cfa70cc5002e2ef800a8f3f253442d81251311194632882ad054a24f2328ca31054e243a13dc65104f61e7a3d9c7a705560a8c7438937122a17b42ee86f71e7e184435584a9068a037a3d3c7a705560a8c42747af90a20ab443947ad922e0ab450c47a994c60a9c48b47a790a20a9c44747a392960a9c562479f8ca22b023cdc2ab05462454499884f1d0e3fca3ccc79914820ab44a8479985520aac487438387062afc15389448f2f11cc56582a712a111ce15582a312790e0e15582a312610c6e17b83830116039c18d42958baa0a542394795860a3c7a3c8c2ab132d1e3630e82988f13189412187688f0b2f4c380477f883a3d022e5cef1000a18040b8c1710bfd0afe16082bf0b950c1618280188b8f171c47282ad134d1df606a901c8ef31de449c82ad14591de615282a712151dc63b8893905562b1a3bac775127e0a944884775854e0ab4519477185460a9c4a6475f988e3eec7db459d8262167404744578ade115a196c3f5065a1d7a10dc3f5081218cc10d84910b3a12923b6c3d320cd1d7e75d8ef90de50cb6204832d1d7612343798e8f08a91d6e2ed85dd15411b362488ff889fb0c4c27e400799f233d46168cef19e2001c63a46359702031446741739f421b340b986348e7f23dc4da805d13dd1b8e16086e28b2317ec2c846918bb21a42316c3071e210ea61d4862d12991cee39d890d054e28ba39dc2ad054a24ea2f5c5eb11ce1cd615488e08e4b0ab451f410f821e039a378c3050c311b9e19686c5884640aa2e1c5d52055028615c82470b860b3c111815101411a462ed85dd153913d623d84f48cab0c3400c429589160a543004641861a1862316c2ad1479188e5e986828bd70ab415589a88b8f0a9c15288e08aa309040b585508b8b1d4c25c44f58ba2122c6db8fce87bf0f7c76085fc86170c2c27a406b857a3e3c7af806a8b5b239c4e180e313b5081e0e885ff040e09f22d0c2c3202d164e23a84368b1f132c2138e168a3f0b6c25a851f0975130e2b890308227174c2e88f7f01a6022408984c28b0301e404684148aa311d47d8454b871e279229ccf570c821052285c4c50f25134603d8e76898713340c18d6489132fa408e8121119d11b625786b688c7250c154890288af0c5478d8bd8882f12bc265862287930fbc62683c91cdd1016265802c87ef0b1439f43a985520aac485437b8b92171219fcf0d067e0a9c1568a2286c7108c22b431b8c5a0f6417bc42508fa11da169ce7d04f3034c13c429988ea175a145cf5b0bad09ee155893284c710942eb424988ea0922123c3f70816023a0c4c7a506bd04f60618020817b17dc2df40a18b1e0cac290406b848e0a74086827c808310ac3804033823e1d72017c27b1db100860108ceb006500860198e370082008423e828a80431d6c01980410312008417f85ef0846090c1e680e91eba0e54017902a804306243ad80330082090c1e68f8301ae008407482a1063607fc0358fad1c263e147ae8e951eb63d940368e290bde16d409e82ab13ae40a414c8b1a80d7158405e40218eb600cc1e680d700823e0c3128243031240642d084810142169478a84bb1f5a03a40358e131f0a3a547b282630552275c81480210533057c60b8c8284c72a2c45c8b6706c62d8a0c4c75b006601040c481db85fe17bc211824320560bcc01741898eb60f3401980410eb6406471481870cb2121420b8fad01ae04f41558b1f164a275c53c8b2720522c6c0ba836d190d04f6131895a806b161c2b080351d05038624f8e52814317bc2fe85af1ff100ce07080a1027a010415982991d0638940198a531f062d944b3805d16da39145b98f53027622f48268a91031227a429f811f02ea22fc0358c40827b0104050813d01c1067e244841d0dcd038601981db15b900ce1698041014200cc0cf82b31c8a03841bd82f71e2e0bf4156839714990bde5b48a4705ee279a1bdc90312c223a417bc15f1e0d03860508041033e3d4c019829905660014070813b03fe41341218f831c8a1164074808b0dc6195439d8e81070a0ab413142d3833e292c156895e853312043948f151c4a03a4159849102e6180c2d682dc84c7255c4b0891912c6256442988e9038b0db40628175190d067e02080a1006604f62b68f2105663bd432c8e451f06381c29f88cb189900ce019819f038a0a9c09e41c58082355c1538ad4833f00cc020892f12b6355c6654033814201040198f5317a2164c15b8e450d5a15b43eb8ef50a7e160414c403385ee332c02080a1083e0bdc1bd82a70bba0104050856d1d4a089c16982f708b207144ae885304c62564345842300f200cc4b18ced033e3d0a1bdc2a712310bde05087cd023229941698ad7125e02840208891023e373c37b82ad0d56289471d84a90ada089c24383e30b8a1c6429f42d385a60104240865919950b4e49780410902196409ec2ad144900ce09e8032838b071456c40a185ee) (q (ReplayFast.packedGroup 6 0x3f8c315410399d6040a0fac59b043612ec32582d10b39041667581f5142623745c6884702322ae406289a1176208fc06a8067020a2eb40ba8c8b196a207c29d8c9701ba084c5304105908e046479084811572178c34f80830aea07b45cd8105090e3e340718b16847f33ac33b81f483fb07f42cf41f591ba2e3442381190efa2ae20b0c59b04361c540aec62b0975040e4d081730c8d036e06d84bf02ea047c31d863f0c72190c35986c10cd61abc7928e030326141c132825f1c7612a40b0815d05c207d42bf823f02060fb433c467799d609fc33b8ab88d3f0c4c29482531f7119de46e89a11746047c5c680c501b6190c15386af162e3ea471d465f9b1a35ac6f8816517f20d046c8463d89e61f622bec48319d623744d08b750c7a09fc509803d0afa0124607457d9572284c5ba88dd1762150c2be8ba31e4213bc7ce80d5009235bc5c6463d9b3a18f424085f90a8613c4277865b8eca095231ecb75134223745d88ba307d6047c6cc863d19ed191e1538b168c7b381c6d8461391ee0a9c4e8457d87d6047c2be448389062d6a2d4cf3b1bad120e2418b590b522d1c4c6813719ee0a0454189e10c262ccc1f48d0d0b0234442978b55030e1402309ce9f01aa2cec63c45a9890638f471b85a9090217bc2118f97069a40aa2d4cb55150627840ba8b3b01aa322c7ba8cb4890716a45938b5909062ccc1f38e3704e227844558b3b01aa32d47158df11961120e2d487f90906025c18a816b08ea3c7a241c48316b21fe471b8613167603546f78a41045e403c4f046138be617bc12787690a7916a65938b59168e0fac4f08b47131a22ac2bec4a90d4e18f47c342e79b8a30ac2bc82e68803342c2a28d1486e310041b88ede8af7265c0718b9488e70e341c98c6088c71a0472d8403097507ae3e887a881f70fa46eb875d18be16a441b81eb01f6191a1fdc5290ebd0ea67f58b4485cb19bc2eb42958632092a12dc2950bad096626086b30cb63da411c86c8849705d46494195849606a4091c2a1179603a2027c04f095e184a033c4811e32390c18783fb084e3fe432584bb00ce37dc1d840dd86261c2a05fc0bf01ba41bc54140dd817e037445582ab10bd037605f8799017e065423985e5050e02fc0ca8dff02ce05b43ea862501ba11d412c825b0f2a1794091425b855623da12cc5dd0bce1be433986f70c22263409b81c91ffa037c66f818f04b60b320cac0bf0f2e02fc2ee85e70dde17941438dff02da2d3c0b3815b04861fe43598f250f1a2d5206ec56d1e4226345e240bf817e03743e580bf0f5a03762f282870fbe179414380bf01ba0aac3e8869f1245037605f85e5050e17b437786b301ba37fc3d440dd82b605b47b48a7e817f02fc2bd87af0556197a05fc1950afa02fc2bd85e5050e08bc17282a90556238205fc57d017e06542bd822f0bba179c37b86110bca0a1c23182590fd20ea451b8271007a28e406280dc84b312042ee85e70dea1b04189872b1b3a035478f877d0a52327420d82591671118e11785dd0bce1bd436081370fd23fac33b846307521faa231c4631202252c1f58fc28cef19dc39285291ae633ec109811f147519de480894f042614a46b94607898e1c0a2bec1950d7e15ee05f85e5050e1f7a299c11d0f71108646783e911850ea61098d70860303144d742e5843235c2114c331205502fe05f819506020b9418085dd0bce1bd436085e5050e1e441d48feb0556264c114877d12ed0ea615588f2860317742f386f50d820c045a889df1fd62d3205fc0bf0bba179c37785e5050e1f1a05fc0bf0bba179c37786b30d9e0bf47ce8f6902b617941438dff0efa09ea180c8a70bca0a1c114877d166d08a63739026817f17742f386ef0d66179414380bf04521f0c7b482e58556216a114c7c5114d02fe2f28287032a04dc05f87bf0bca0a1c2ee85e70dde1acc7b4815b1bfe072437a86c1159a3fac15582a30f3624ec3d986e7004102fe2f28287026e1efc2f28287032a07242ee85e70dde1acc7b4815b1bfe2b340b0815d0d8e3bb436784c1017e048e0108543009230e205fc33d02b637fc2ee85e70dee1aac30886ed0cd61bd430786ef0f46095411c88350cb60b9405f838306023a7c33b827b0842181a05fcdd707d21d742be857b0b52048c05f819101b9072609b87dd19ed06562f2828704520ea40ca81c905560aa42ee85e70fbe1cd437a86c11206146c4868533098a1c8c37941c9832a0aac09b81950bca0a1c11487df0fce072432fc2a9109507260928cf6832b1794143822907521f7c3de85dd0bce1bd432f85e5050e04dc3f48d9d19ee14940ca87af023e2c8401e804917f10656480894310a2253c01e81751fd207240ca47eb9476047c67b47e991ce0ab44d447e7855224223efcc2902da1f6e3ed87d98c820952299c90d120a13140ba831d0a0d0ea62f28287045214cc6ce422984520ea42b68f210452179414381370f7d1f5672381ff1de108a611485dd0bce1bbc3598f690bca0a1c0ad8dff067d08a62ee85e5050e179c37786b31ed2056c12a8dff048a39fc1148069090a1962114c56d00f208a468e81de80e301c479f45059dae170224ec5c3064a186224dc49d093509662ee84c50af2378c12c850485cf0b9c28147d185560a8c48a47cb85560aa447e47c78d661f167b487c382b637fc3d34737898a) (ReplayFast.packedGroup 6 0x92205bc2410a86150438b8fb080af030435b80b7019a09540fc864119d6015c24085f9048a0064184857505d2174c2ea819d1b3a16ac62141f980ae030432d419d97e61dac16c40c1816e067406680c100ae0b4c25184812012118c0fc42d380ae067439a80c109023c7c2e884270be63c843b082d31f2a1caa169c7610b5614fc74b8523096612ea0fcc56b1a520dc20cec0c100ae12043b080b705a610ba060c0b70182067406684a3016e03040b78251086637ea060c057016e3c7c2138f53019a12bc06040cd8c4a071a060cf1f084e17442f984810bf23d4c06687351f2a0cdc0608020833b02dc7a94057816e015c35b82551bfe03542ea8245038e00640ce8f8307260bac1748641086a0bdc01085f90772030c2dc81f905bd0ee62d585b705be381c70285fc8727367402b8255033a174c2ea84370bee13ec0108f8305c235aa0cec05704aa091405b86b71bfe071c00c819d05d219041848ceb0042103c7ef419d80ae09542ea866d081e10dc2fb85d309f61ea207ecf2b01ef36cc60783451b85015e0ce8f83016e015c80480bb886a1d8202bc057033a02dc0898f6701f9015e0ce8f83016e0b841dc85690a4a13cc69480bb066e12bc64c805681770ee427484f3033a1d842188f83016e15a4694852505c23d4c06a84410672381c716865f0ef901865e18bbd180e2ecc5ff8c0d072603dc5e6845d01760182220cc9905f60e147038e2d0ef90ee60ce8f83016e401c18b85f30a7e02dc0ce8f1702de110416f8e0707721c62220c5b70bf210c40a542e18b6a16ec7e9879705bd07e670386e8833b33ac0ce80b70a82044c8128c1f02d6115c186840f0032030c0ecce2f00af189402b41138e5609440b581130b1e0762089c1131c2e11d452b807f1eb1076633a8018833b02dc0ce844102d613cc186831505c200640408e2f0c4a0ccc0618056833b07e405b844102d6131c0ce8e1705b2109c23a8dfd00e619720cec0b703f211040b5825109e207640ce8679193241143bb878c833b131c78b85131932175c23a8625033a015a220c5f3204d07e62f980b71ec207e422084a382d619520fcc0b71ec218742f981f9088205ac23a8e1683f302dc2f9844102d6131c12881f90cf2148c2eb8ead00e611d20fcc6db03f208c403985508883150c07ece7d0d5d02de05b879b01fa0f242408c570a7a316460f429385b20a4c16f43c984aa091435b8dff009600646758541001e1cac01090250612103c06140fd816e09543cd80fd0902376462b82d681fb02dc3cd825501fa17dc2b8857305ad0a4e66e829303b90b5e2ea86b719d610dc2a183f90c4503f612a82450baa37fc83280fd03be0a4c67686c905ad03f611280ab1a4e37ba05bc0b7088203f40b6853d0bea307a05bc1670792089c2b68c811cde04243648e07026a16f405b81e11d2617021e4c0fd02ce05b429e872b204a0084061840f0ae60eda07ec0fd02ce016c0ebc2510f1903f60b381d701fa1f5c2b68c811cde11d41e48f21021215b43648e07026a16f405b81e10b820a4c28440fd82ce05b407e84a30ae60fe423a82510bd118c62a1813c89473c840b685f30a860b840b3816d0f8a0ede21a87c281fb075c0b3816d076e17dc16c82df0212128c12885f31e3e150c33c82b701f9164e31888148947059c09a80730b250ede790816703b205b42f983b58a860e862ce802083b3103c24290610b25075e0b3816d044e07640eb84a31e420edc1d081d902da10d41da87c5862e0ba409e43a1881e0e843e1c3091ec600621dbc1d7076e103c01080c304a219e21dbc485076d128e113816d0f5910fe6718c8b1aa635546ae8cc5094610fc22e8b7e87272ffc5d98393181100266a68c551b2200246cf4023989635d40118d768f7f0a5c3a3853e8f7b2ffc6048c0300462eca3d9cdf90a1e333a3d7c0b520a11eb62f985428603269418088648f5335ac01047a18f4233045eb818f1a491e866a18d7f1a350f761ee8ec48f3720cc737829304a91e6682f802089670ccc2598e068f2f379417744ad895a180a3bec853055a21d23b6c4c10f2511e61be84788e571cac01043c98fae0f223b2c14b0bae1c74265816e80af205440187cd0f421d3c02b88068df31be45f1475f92c60ab452747358db6391c16c472b9b66303c82f834502ca370a392c3451d36370a2e5c2b30b951c8e15382ad10e11be66a883411aa51b2603c808902691afe2bc85a68d5f05bc00b814d1f290ad61998c9884f3090413a82b5048209e234fc135011208c233cc2f31bfa3c122a2cbeb182215146034639809218e233bc2d5190a0f4c25a44ef89de150a060c0c117f5191e13f86250ccd0c7643789f913820c740628caa863b27e418e8a108c8738946ef463f81723b2231dc5751f120ec231ccc990c5712041278f0509670f7425944ef89de17e22cecd9b17f60d146c7457f8bfa17fc15d82b31bf20f7417b849e8afb023403d8e0718250b4e35b8241056a0b4a0dfcaed037e289a283ca6f037e285a254c2f11e9617f2241c0c513f111ae62e860087db0a9c4ea410b82161802196c8d5018a2aba170c76d020b0dbc6d882de8207120c2be8ceb020609fc0828eb913420a9c58b82431b5a3844775846b1cf5040e67588470232040a132c0b70829040e6758847020a040c2468ebb065a08fe15d84b901a2))) (q (ReplayFast.packedGroup 6 0x2c05b82cf000a02e43cc8ebb1d31002e3238005001609340b481f8801707e43238285000a093c005400d97862ff46048bb317d62f5c5e6809901de0032005c607001507e605b82cf050a14fc722854283ef348c0c68cf28323380481541738802339a0b4c4e9029f3f1425740b784a602da020c041003104be2678702816f02dc05dc271000902de05d8097016d044e2e884cb080a1ccc81540b782260a1412780bb0c8e001418480b71c0e3a947c187690746150c093c335027902de05d8113061200142118285049e191c16482dd0cca3e0c2a18ea50ed20eb41d1812f01fe008406183350116124c07480b6822702ec00284230cd902f605e83e507d627c205eca0507ce27b205dc0bb1c0e1ba413f8e8d049e191c002842305ca02f2078c4370bee13ea05ec0050846093c32382850ed214fc60c80568177001421182dd0cca093c32382850e02002c05d84050bad02ee21180bb081e008405e80c30df610da05ec43501ed02ee16e84230cca02ec60c84368177108c05e85fb08a102de6078cb51a2231a466980d9024d002e2a0853f0ec210d40054023983a3cdc618400985a217fa002c049016e002413f80d501e2008c00286471f0602ec08987610cb2006403682e9027a16e40ce4113886a03c600482530012044c00286470016008c21b8021084e03c2089c0090c8e001400580230bee0f0c39540238012094c01140fd8ca23d0c3bc402381fa0014004864700460c3405d801881fb002432380050016008e0118020801703040054003831a000a011c023000a03f405dcf8301763a5207ec0090c8e008c7458018807b21bc24189c080470014011803d018315a426684fa807b008c0028009002e0914142803d08623a5c64c83dd066500f67c5853e804700241428647000a002c060853e801715a427d84cb00310016005803d01fa008c002803d001209fc005802101aa05a418a806d181e32d40ce82d51a2203643be4023800a002c1228009050a044c2a04005807a002c002802301fb05ac01040238012191c3898020800b002c00482850a8613340b58017012e3d1478b838704fe00f42a085530ebe0f5c122800507c60d3c68c863f01d2008c0a785111a6231142a289ab14a629440c88706804705643218522800b002c00b8009050a150c0b580971e8a3c5c1c3803d099a13ec2fb843704fe15042a9875f07ae136c06a80fd0efa05cc01182d5059e001477882790e920e42002d05303ee001411880771a71008e27f87a1029e144c2888d310a8a06440118d7a82e726ac15688e881fb00241428543099a05ac27d85f70a82091413f862b1ff212ec32582d10262000428885fe800305640008522807b00240058017050a00f40b5814d028e150c07e8e95090a3e548128db9018503f60048285001600f40b58543002e03c201ec00b007a10d40b980fd1b723a5207ec03d02e602b407e8009001609fc06a8169062a18fc0cecc691b0234dc6078cb5039631f418041738016091401e80fd01864094089c4331f1503f6004803d086a0a14277403d8016005c01e80f19b66417c3928c0e807b002c122801700120a1413f85430a82154c04b8f4500da3c5c1c380f1029e144c2888c991a3218fc07482a10b8e311401e8bff17d615146038bb308de2f5a01eced5007a0644698887a81e300241428f2b0016005c2a180971e8a3c5c2a0855309ca09140ac80f11d363e4c31c857e81e332642918d1901d2190a01fc0c513d5002e078800b0012191c32a80208017002412980090c8e006400480f101fa00fc81280c304fe061406a828502260bf4184840f1a32120433b85f9049e03fc0058e110e5203a201fc0090c8e11d407880fd022609fc31380190c3a0ba41848683018602b420784350cee17e401f81ff0a2e07742af8574807f030c207852107aa2fd46348ded007e3442005c31d00161a442f3400b8016159c2e3400b8dea1b0437786b30016380c3678a0e8017282450689f70016282a089c0f100120c34323801881fb191c14286550a8503c60048647016e03c438980210012191c23a866d001202dc3238475086e17dc00482851e3e103c07e40f18012191c14285410183093c3c640b784a6002202bc0f700410026024805700121adc12a85d50ba602dc78a819d086a33ac7a280c10a7e1caa060c5610b0a00ba05bc00904aa1adc02b80b718b21e2c06080f1019a2f4c3418c1e81e310d412a82450ace3c841e483b705ad03060048dff00ae02dc3c582550baa3c5c33680f10e5502de67585430b0618f47a2400980ae002478a84350012015c05b83470226161414b83ef1c6502de00480570ac23c847c182e10be602dc77480cd010a162c060816b0e1205cc0d940c18a7e38cc14b40b79f06158479082e10b0e3bba004cd9d001213cc3d64009816e035402b80c1019a17cc2a18e630a821c5c2b1816b0f66006417d837906fe0d9c03682831e42150c2a087b309fe158c38b84db1cc6103c64c87bd03f2094471685090f5e4114004428383fe14443a3427995122d84568895716ba031c5af41f9917622c445b88b30d2e22d2060c0b700ae159c0b6853d099e1cd42ca802e816f015c14180b7018207e413c8583061a11b213cce7d04f107e62b3816d02ce3c841db840f0f89030602b8283016e3d4c120805702ce044c26786a30766) (q (ReplayFast.packedGroup 6 0x121c7e38ea103ee0b5c239887686071e843758df11caa0d441ab804500f60e1424f8303031610fc6ac41b38ac2161c78a80850aae156421a8dab0366005c1c083cf1c1e16221c7c32f094e0dfe1978355023e241c47e83799f7e24121aac72310950d3e0048213067e094c0c3853b0b8e08166af8d3720b2062c7078d80830f207c0c38205069d06765cf899902422d4a004c19d067e191c00588091a8e164400442d78d661a6416b86cf1c06297a16bca5d14aa296c1aa8a58833b0cfc005806704260cfc323825301aa01b429d800b0902046400b81510da20b5c0ce803d13e626e434288fa85af0bf43bc83970e75067682c881f0339054637581511ca9084e129833f00160b5c23284fd06263d14109804e86e715e42d442138d221dd439d86510b8e179c2bc86f504261b043078feb1b5e28741f48a2085af0cfc005864704a63c8408c866f0ac60b5c0ac8371830e20b47b6436f91c20a94472436b8cde18b2137c3ed11f5084e1098f6a81e73d1c7a482b9069d039e2458eff04de022c2ba80e706e612dc079426f84de153c7e7426f88f6122c13782bb0c010d9e46388df10de236c44688d506c715e426285a8869f1b2416e434597460d1446e434782b600d419b408b8112022c15d8742866f0cdc0274345962e2e3455c89a1018e2e6a19bc69101f90ba64108c5d05d103b607688c90112022c15d8730804f009c3ae432f94560a9c484432d8bfe3bcc28e431d884a38bc7c58018862b09e4326430d865a2e1a051c2d101450c064cf8b8b173208f45d0428985ae0a2413f40679dfa019a17dcdf51ced09fe2c3827f1d050bae18d87ab05ed09de13b8115822a1802174c0d70c06022439742e1985219ba16fccdd1dae12ea16bcddf1c9a17fa169c2c703a10b4615582a312810ab65cf8b971712236434d8ab4806f06cc70e803681b309b423540cb992a348469e8bed19ce332406c80cb0c6e1bfa150c56702690a4e2ff827f9d4e17f204dcc3118962ecc61f8c1d0136316a052cd0d1a0e338c67480a5179903de07b801884f316543a08ef30bfd09364918aa7047a2a6a11bc4230453093c04340358b0e00d42fe41f9847612fc30541df824a04744c84127824e0764092899082af048c0ab81b59f0a06d407441d9915e049c4aa41b5811206d45e541cb95920a9c4a741138226237a0e1c0231a46072c20641a197aa30dc00e8bb282d3340c68683451799054620484ba829f192c09984ba820b04146d1413d897e140c79184de826b138c0ef4127823e04745a5411988ea1e52089cabb018a2e3a087d04d14860a72082cbfd0682369207cc7150e42043c24b847881ef0dfc17b40cd8b2e070a05dc3791d6d02e619584cf0c8902664d18b8f11be2aec58c8ba5018e2e7204bc5d30b2e17f41ec855e80eb095435b849d00170124005405b85e6114a007c5670525002e05d800b0be6003a020c8e3054e26ea014c3c70081003e0148ff7001d00a67a98028809f244c51a89408053003c0058005090a3a8c05c802900b6150411b8097000a016c11b84851d46013c03a83350fa6059c2be4075890a0c24803832f00ea3b340328d7c812f1214014800504aa025c5e98619065e041403ac3af076215cc2b2863b1cbd016e198805a8053189401481c680b7187430c8702805315cc7b1400f801617cc002800f0d6e00a4207800b00ea090417984230e06052c38e84990fa6016402d83f90a8604bc28a80f70b2501d6014840f001e1adc00280750a82030c010841702da160c0ec4075800a003c0148241081e181c318400f801617cc01480990a8201d40058005019a003c7b0866f01f20944320871281f315040078f61029e0952066c02901321504005840f000a033412182450096008400c86c505d21672066c02900ea02640058255019a03e40b382f30fa503e673290070669033601480990a8202ae207813c8133002c03a80050052103c3c4809904a21da430383f907690266055800b17e6103c0028255048a03342a18099184a006418b877b00b60e3a066c255048a001405c833106d6006205cc6c5000902de2fd8a4306c50266198868280eb002c04c807504a20914014840f0016001400c80b70a821b141748713074102de211822880eb00a4207800b000a095403a816d0a8602643b487cf2066008405e8dc2813301cc03e813505bd01d60058255000a108c0668764805300a41138f53005208ac0028227019a1a2a014c00b05b20b7c084813500e6046400582d905be042409a8073000a3a34014842320561e1460c4029800a002c16c82df02121b247468e070dd216f40a8904500ea3ffc6b5854a803712ec25a80b90b720f4c209400b84fe00140058169003615bc1298112803702dc0b481f904f2093400582cf05aa09fc09381bb0ae608946f781a11ad2370c6888da9181e31a46af8dbf013203e4014801b03e21822093c0b702d207e4126800b0c8e049c0024279873a0e6a093c24f1f060c243b48e65024d09361d18c0a83f305a40058647009e002c02b80b700161e641e882cf000a07e42dc8ebb06dd07e61e880b70172191c002868b1a5505a6323800502d207e412681f902d2002c13f8005022613ac1278702849b0934276814e822713dc70c811283f3002c002827f02d2094c27c8fb9022505a60028169086a360a0b4c00b00ae) (ReplayFast.packedGroup 6 0x37e06f85e70dea152430940ed80e2039c0768a6d14d2245443e803314d503b60768dcf0dea1bb42a4868f15f62bbc7df889c81e315b40058eef01ee102c2568ef481db2bd4582889716062bac0e28ae281af208406b81071de9039e4e589c711ca219c01989c880e32c04576893911322bdc019c11f064500ae004800d017e0014025808b0a761a447fb803301ce00ac2f382a70dde1bd4493891b1252249435986c70c1e1cda015c691017e3fdc01980e700e2061c174802b00160cf4164823b0bce1bd437686f70c1e19ac35580ed08b211f40788259054e25bc07d899d12f2317c65f87bb1bad03c607882a7131503c62f386f50c1e1b0437786c70d6612fc0ba8e031e8231ec647843d17060b9c5c240ed817e0ba40c382c901d603b2038c5e70dea183c37786c7054e184c47a88f900e223aa076c02b0d22083407840e78d22179c37a82a70d82265449188f313263fac4cb4033817e0ba47fb81870d2203b42fb819f006629cc536891514e229d4533821f10f900ce7fb822301ce179c37b86ab1fee0964588889b127600cc5724259884a3fdc12e84770636093c3d54223939627444e788e513a6219c10f89c4833f067c11180e7139503b605f8ff705d2061c2fc8d2901da067c078421f8af2047c013408b9fee002c79084810ada0b7c045853b0232054400b824502ce036c10f81dd0346129417d8ff8843f087c16a8255894a12ea002cc2901ba05b400282870fb503de07b800a84a315dc33e81851abd08e60b683111e8906ae614816d1e8a1e2c150854103560c1a10ec2a7133d084e4c989771f6a216a106c20d0bce1bd437686f70c1e19ac34786ab0425067e34882390bce1bbc37686f70d321a3c35581f881e3063411181c101ce03c4071885917be0a444ba40f1998e31bc0ba863481cf2c0c575889702ea0a4204bc097138203c44ff400d8012159c694800c81b709540b38018801b002400685671e42039c04b81b30146002c025812b030e14ec04c80db033e0874126c2a712550876101823b054e25f44cf8863083a12fc2e78fbe84070a9c4c3419f9726281c4c88aaf17420c34071821c81b7025c58989d514ee250457987e30fc22c2444f811f018a036a078ca1113f223ec25f819e81cf002400685671e42039c07882c90016012c0958ff7030e14ec101823d844608e411e82a712522474118891a847b0a9c48f423994d629d45348a6704630fa430f422394da085e153892084073fdc3488f21040608342f386ef0dea1bb437b86990c1e19ac34786ab03f208ec41a821384260a9c07d8fbf12f625e44b48dd71fde1eec62f40fb90c21c3407d8854842708ec153885713063ed44b941f9842607e4733889315be00cc5784213912a2b8449a803315f908362f386ed0d1e083410982a710923efc4764213854e23ba106c9c9138e3efc4334203831a1a442f386ed0cd6080c11d82a710b22f7c7d989748407050c58141c192fe0a9c57a418d93960a9c47840f18ace3c840f5869101e21a442f386ef031a08ec0e082a3054e251c4a7841d1fe1070615182a712910636348818d0bce1bdc35586ef0d320704101892d1cce2b02101c6910bce1bb434782ab03f324cc7df884e83830704561418d8d22179c37786ed0cd606340fc82a3168a2cd425f877e83f32cfc1068b90831b2b14098c2ab126d03c607881311392270c4e3834911c904c609882a3031316b477389d882630a8c4ed40f193f6272c4fa8a031c7210740fc40e78d22002400685671e42039c2f386ef0d3203c41268a6e82573a0c2c380f785720aec1238eee81e317b437786ed0d321a3c07380f101ee04ac153897682573efc11e885a81ef0a9c4c040f195ee2bb47df889881cf26241538b0081bf27f447989cd13ee26fc50080c710d902c61438d9c801b03740b68005050e003412a4097812e2a8c2ef8ab6812f17842f18b8a8013013c004833f012e071c00586f11e2d025e07380f7012e0cfc2e3800904721a443bc80b101e2071c38a82af066e179c37786ed0dee19ac34786110d560dfc1c7865106aa3ff406f8259087606341308a1e81631a441674097867e00241228037012e039c101853b038e17543ac85c701e21c841288c25016204aa07bc33f038e002c00482450baa1e52079c24501ed03c6127800881cf039c128800881cf002419f800b048a071c18385d30baa03c2006c5830c823d12004c1311f06002419f82550016071c09880e7200e0034079816f029a1c2418d83468263002419f8255038e002c006857d042e04c4232830f200e14ec109833b07fe0d7a098c009067e095410b800d0afa002c29c8131200e14ec19d8188842f1bac22142138afa18cc16c869f05b504c619f800904aa071c0b5866f0531039e0b5836a81cb04dc3ee803d18e90036006833f0016071c072848b1012039a072c009067e071c00580e51012101c24782230e350396006853b00120cfc12a816f029a401c39a81c7001612040338f2102a215d407290330b8d039628f80e5026208c2006c009067e002c0e3825502d60462004c21300120d3c0068217055a0baa167c15f01f90ab62b08d28801b3e0c00641b3855a2e5c58680e313310036027833f04a6061c005864703661a442e3806d01d6035410283370bce1bbc3bc815f06060b541678e0f0b76414c2d88603001a)))) (q (q (ReplayFast.packedGroup 6 0x14ec0a14075962629dc4a08b0915d22c3444f8175023e0fa40948d5b19ca0334132404181d6275447d89f3140e27fc437811f07d2038c65d8cd1205e0bba015c0090072026429d802a806f002c3798ebb091a082415d84a5047d00ae21186950056010401b8a75054e24a201bce0d01d600dc3ac8075014e0a9c4ce40a78eb205d412e8cc71d7215ec2298319192501d658a8b1115ce2bf41b68bc8806f274c15388f880571a542118271008200dc015807514e20a9c49240759e66029c10b82a7123e249c03a891a814f29cc5358a6d14ce01d62bc836d07d21eda015ce0d01d600ac05082a7133625bc03a898281432c3c57c8ae500eb0db46df402b9b9e1bb4335875902ea09740158eb908a60c640508c9316150106138804b019a010411b800b084614e4815843506ca01d41928f12814305d47f7828d198d01062fc8567014100de02080eb0bba063401b82a711ea23cc47788eb097e373c1f48e1b19a61bbc22d8f40806f23944e2803710ce121c08f85fd0aee009a050c00b08463e5c11b86f10eca01d204cc0390016002404c83fb0096011a04cc013008d022e07b8c32808f002c211849d05c900e6051808b001202fc267859504f2148c10a87b50e8e333c04c8039014208041638077046a029c7a380470f41029e0b68da7073e130a050c3310b2a1a24267875708921b7a04cc3310b2a1fc2045c08b0145024e06e85410f3d022e56680bf067e00e4049808b047214ec0f580bf1b9e072c37a81750ee21b041288e6a8117024c01c808b017e0cfc00480990a7602fc2b384230eb20e0c3b887a303d60fa42ee8f350396082c783815b014e1922049c039011602fc19f8009012608e429d84231d3e0a1c09b8759009233ec61286cd1eaa122204cc1ab067d024e01c808b03d608642ee8f3505560e0c15183e9126d022e13880088073003c00fc9c3054e239a007c2a305562392004c009003e003c38c8e450b1a196408b802f058e107c078402f8ada01e411082011e4e07841d385c0801f022c01c801f001200bc051800f0015022e0458039003e002401782d11fee040c04c8093054e080c4c8897d1f3e25c2049c94115e62c2457f889f15d20db466b408b8072002424080a30016022c3f280b88117002400f8dd9011603ac240800b0172035441587c90ece199c41880930e71022e21284f504b501c62ca808b0506377201cc01f0012001401780bf001600e4007c00f02ce00ee71783051e2d003e6948e2f084a3fdc175831b049e003c11280f8807300bc7fb803b00721d6c2f386ef0dda1bdc34c868f0d5608f403881f9054e21844c28fbf12f501c658382a7131d00e60508071047a373c01c86ef0dea1bb437b86990c1e1a3c35580df03f20a9c116896881bf2bac15389748073176c2f386f70d561bb4347866b0dea183c3778699017e0b2401c81f9054e08ec41a80fb1f7e3f844b582af0ea2375a01cc5db0bce1bb4347866b0dea183c01c81c1018a107422284870bfa18042bb82af0b4e3f8412f8b0503163d0a038c071054e26244b68981046225da050c0e7054e23ac47888ed11f208c4477402f899e159c35185950ab219f40ff802f0a460c9c00c403b89023c842b380bf0016035405c866700760a9c3a2870f203a1d5204bc747199e14a40ff855481171ecc2a1401f809e002400f80bf0016071c0458e450b1a14b415d80a08117002404b801f017e002c0e3808b0b8e037c07685770bfa121c07e80f30bb63e6c4418419123903f62ee80f38bce1bb437b868f0d561de407e815f071d03b607680f301ef0a9c15288fc81e729d42838a7281db17743bc85e70dda1a3c07680f3054e0a944258379120d03ce152832e81db177407e86510eea057c0df8871065e3efc51440df9a520bdc2ba83770c320c72045c52906263ee40b581d6803f002404b84cf0b2a1a2400f800b0bfa17fc15d808b093e0cac1ec862f0a45022e0798262806f272c472841910cd007e004801f05120a5a00fc0090b2a133c13c8523062a022c04b822f0a860c9c1a6832b06a23c5c64d80370292007c14381c8812f120404b80bf0016071c05cc1f502c1025e26785950e8217fc248808b01720cb416380970a5a08043df40b98b2a1a242ff84810b36002c10d815c812f1d0424885951f9e17fc267832d04f20b1c2a1852304020c9c05c408b8ac6333c09686a11bf100ae6e78f0b1fd5003605f80a28013003400480050056022c32c856d1f063c8423e80df0096089c07881b30aee025c07680f715462adc4958ab9152e2aac799879281ef03b41a2819f0a921a7418040ed962629dc0cf8b16812f281c04b89d4811700340158009000a14ec04580a305923fdc0c382e904de03dc076812902060d9c10e84bf02ea323c18681130af216a45bd412996262c5c5848b1915d212fc1b940f797522eac5cf8ba7156a0d8c5be40ed849a29da045c009000a003406f804b0115037e01580a281af06143e78be6806705d44cf82ab16ad00ae0048005001a02fc348804b1fee022c0c3802b0ada355c113903b01ae03c42bb80ed01be03dc0e2820d00661524094403391122aa44938033153d08365528aad153224843b68a92838b179c37a86c10a9239ac153899a833f1304346846081ef1a4407b8ab3154e2a544918ab10a162a6a07bc23b0bce1bb433582a70425) (q (ReplayFast.packedGroup 6 0x282019c13703760774748806901fe01e403d87dd0066167c0b94051800a1adc037804f1d8608dc00440419d2237c41d8403980921e62006c073046a1b2a004c00500121894120806b07660af47c8810d04fa05f400c4009800a002400682530b4209047c1903f04ee01347ac8147058a0bac38c83b31bfa127c240851b094100360048f83000a002401c8e45048201340064039800a0904004804d05d61adc2d080610306004c00b8e41086210cc06080411cb218042ff803d1d82395471180388083168412083f7187601447cc8fd70b4a0eac0204061800a0024120804d00e2003600686590ada04d42188155208d012e02585d680a31bac6a38048809b1d8c2b080850515011e002800d8d6e0cfa004c06f1fee0014120800d076601bc004825302ce40fc00c883b00e601f40698727026638b43d34009800a090400683b300de00ec35b804f0dba18741248425086605f47f280eb2096068c1c38009008e073c7078035046a01dc03d803d01a6010419e813700c201343ee81f70f4d01366848cb91862340c66c82e31a1d011e00286b70012090400683b300de013c36e84250c3a09240be904b070e00ec7f2819b01d63b0c038826d00a23a440248e5501660134048803d0bfa15dc07584ff026e01d43ee86cd131a0814181804680eb32e46718cd919d2343c68680f5077e08ca038c11504f901463d0826f001e06340c489da80130014120800d076601bc35b804f0dba1874124817d0862106c1fb8f990012121c29183190146014413d404f80b20154039807f1e1100360378ff700de00ec0028241001a022c002824100de00ec00685d700e214ec12b86b71d8604dc0478037026a17dc027843701a63f6c10382c304d601d406483c51b2e1342047c567010a016409a408b84a640fc7bf8f590112034a03ace911c1e0772038c06f007614ec002824107ee120479080d30ace1c9c10382c3001a3e6416f80711e3e3dfc01b848f1fb6094c73b8d9703b900ee002824105c205dc385400d8a760014120842708660034024803a801b0034368407182a2012201cc361007101be0028f53067d01760de80ff063d015e009801509b1013e04482c503a1012e0ac847480830ad4010403d80ee3e9201ac5811b2d00ce09b87dd19ca339c725860d028900c628b9036801b395403d80b3001900be82185fe801b3f5c1ad400987ee07b40698cb2800b0024002800d092a10a412185d7021e37ca006c0090486048c0048035035206b400282430c4a043c00686e30ada03a470882870e0a37fc0b6802f03220f0a017c05b005d00360048035035206b40068031050e02fc6ff816d039a012c09b853b1ae600cc67d403b8a8200e6010905f1d8e015a01ac0090486189401a813b050e37fc09184250ec900d60028009048600d41438e11056605c46d64035848618946ff81490e0a1d92006c271000b00241218005204200340d4800b007600c61218e11077a03a2006c0090b960016027803d000a00241218625001a094c06d83091e2d0036027800508fa196401a803d02ce00c405f80390012010402581370a7633ec093800c8083094c01e403580121894027803d000a059c216824309163bfc23d847103aa00641be8034806300e40028009009e159c018804103e5013e00280391d1200f2020c009048618940cc8085053e157201cc00904861894002803d0e220b9201ac29b00de0afa003c22f0f4100160038f83000900ce1e081d8800b0024019804f000a00241218123006a00e40a481ee806b00241438446800b010400280348083001c00480930486048c0f78149194a06d2003c009000e0104027c1950097090c312878c808f04047b44041800e00241218123006a38cc01ec1ef001100d600486250cd200d40f74039848606d201ac0090faa090c0b581b50b2a193404b8070800f02c40048243050e048c0198035035a02fc6ff81cd03aa06940e9816d0cb206ec0a480d50c4a14fc06d8435023211d4179813701ca00e416082470cf617047058577000e26340ec819d03be12240cf888c80730a740888600806b002412182871bfe048c0a481b51c6613242c3811b199d00ce004828701aa090c09180d71bfe00d40b681ad039a14ec05f8d73193e353c01e811300662a1a01ac009050e37fc1218123029238cc0da84c90e2e175a017c14b0ca500ae2cc8597011d00361b388dc801300ac0048271005e1a54006402f80e601f403f8f7b0ec6107c09c8e55017e0a1c16387ff0fca1f241588738801b00ac0048423001a39142c6876b0c3a1c0c291824506620062006c02b0012108c3ac800d0016011c74f802f006e00e48158319009e108c1388035054e0dbc045877904961cea01cc68b0456002c211865901e220cc611849d02ce02a42eb801905ba0bd405b4035806a24ec49c88e5127a23fc2ec9004806b383401a80390832121c04587790b8e1cec14a844e807321c444c886710fa403444e40359606272c5718af514da28ac582805d06da05d40368c3c805f04ac01a400d80563e0c015802f001900de0aa81b6805f00d413f8e830b0e00bc32c402b801200e40058e9f001200e401586e7001500ae01580990a76002421186950eb203ac01b8baf173a2aec58c89a31ee2285201bc03900121a5401584230eb2026402580370a76010403a824d043a) (ReplayFast.packedGroup 6 0x33ac50a4041807a0102017c5d1005d016e215805a80a70aac47c400b8016014a012c01d09c20092048c5fb022e3cc42df408f8956078201dc2430c4a00ec23a408d800a04c46758ac4805721cc1cc802b04164124451408b9cd63c8c70140859ef20012040cec706960bd427d407f8bde001203ecff51e4901d6713800a80e315e410c86d480df00ac0f94013813e393c009406d86d23dca00dc01b1db501a62e6874c802b12e471b85ef0be6000400a8e8d08a901966ac8d7b031e302200ac0150c3617cc2158451020e09a4068405f910a22041f4888a80b3341c5e683431a19015e027805585020002027c5f3000900960f4818b004900f61ab804880672fa4018811f1689006e3dc811f0a662d2200ac50f1e95004e1dd838d0da50036084810a80130bcc1ef40018092094c004800b050e0004009807f030201cc02c8e29046a0032000c00b050e17bc0058287001238a40248253049e149c30e85d704c611d421984271eb600840008137002a006c091819503fe06c42ba80331d361e843ee8028806732646fc833300660ec200dc00b1c52187413180650c3a01242eb8433084e3264289850f0666013c2fe40158cfe0f2c64c85130c51000600582870012093c12980d50a4e18742eb826308ea00847ad8431086638a4024801b0002048c0ca81af036215d400a83cd07e5000630e85d7084e10c421984750092002c01e84b509763a6c02a840309220fcc0bd800080ab175c213843109763a6c25a83d304c603ac23a813f0866012427f800b05be104c68c807901220b1c2ff8f2d020a14442ba81bb03421e8437c809b005207c40bc86570c42193c02f816301de330a01ec7530666015464c401b80161e0c00d8ee51bd1008e0468e68802b32640118df90761002612980090016189403e807f058e01cc01e8235002a14f42c181d0807b002400582870c4a01f403f82c700ae3de401e40578f0e3c8201ec0090c4a01247c18e2f010201cc20880570f621c7c40288070f9a202c063874e8053340c683834117990026024800900160a1c0348029086a41da014c00900d23e0c037816500da3c5c014803c801301b4034800900af093c02b8f831fb501be0348075001201b4005806f00e2120474b905e80eb002c034806f00da002464c8071849e0bb45f28316807b17f401e903880df0bc419c81650b8901867e5808900c101b6004802080d726f406289f480d3002429e800b0bde0a1a030c0b50469017603c8eaa80af335464c40238d02119c036400980ba094c7a2824f00160a1c2f785310046002420790750ade13ec2fc83a708fe3f9c76981e502ae0182004c0490bde14c41b884a919320022029c8e90556275a004c00b026e0124385822f00121e843ee4009845e0022011c05d04a6002c14380d90596014c02a8ed70bde14c47a28083059601241b8800b09021c2c78f81ed0036106c24380230f42015a011c7a10046070c4d6873f136e26c422f89b28013025400440538016017402484a919321c2c0294065a0ea0186729803d1bd5017600582870bde139c107405790ca0aa44344055861612c40f6405188660d72027c3e11cf1013677b85fc808f120412a403380f6396a015c565035a3a74032803300aa18543318bcb057e00ac1ba855a807706c40914039863204f201ac2410b8500ce26a80ba8023109c008403185921222017c5fb08d2155a016c5e50009005603e805900e601fc040878f1caa0052014d05f0b5e3262006c0550f4200b2004c9d7055226aa002c00d000a189400482410ed23e3c7c882bd04823d7c13e8db5092a3b42006c009000a0904006802f006600a47228273006201bc32c8703084610d428c850d1cf600e2019c24117a21ab4393844b0a2d00a6017800504820024006817d00de00d40148d2d107600c40be817f048240043818271003214642868dfd00e63dbc2b984150f4a0d7c019403580de0014004800d005e05f412090010d6e013c00c40318482181a014c567005100be004800504820034800802f00de059c0b6803120361c642c686591ea201240108253089a00647c1843500e640e464c403180120034017806f02ce0014120900104a6006413a8073056e3954039807f046a41143b982ab0e7900be00286b7001a00241208703025e134c023878d00aa39fc027402d988a0c7a00ac05500b900360068009000a0904381842302a600c4017400d80120014120800d1782168417f801504a609d415b87030d2a108c1388f83029a01341c281b9005a15b40b684d900ae0bcc2e48dbb03c217ec282402d826e0534129876502de01b4039905509da13a472a90330fba2b3c3bd4015802a00340048423006e011c2b68ff7026900560028009001a09041ca876304821c0c26b8018801b0024002824100de00b4129816702da09d429d82b705861c0c138800d09b2005417982ed006a3fdc019403588461b941b0835b0166126a019c049015500360068084805b0144002806f1d861adc027800904821c0c211803b0a7600dc0198e9f0ae600443368e85009200840f1802d00ca02b406786650d0e030c820860480670014120800908460144037803b0a7600dc13886b7026e1a5407587031d8606ec21c825705f204d42fb84371b060bf417680331c1e00d43d2832903fa17f470480cb01461dc41cb8cd3051e))) (q (ReplayFast.packedGroup 6 0xa1453e82ab1241002e00285f3050a005400580091599002e00680050be60a140058009003d002e006800f001300142f982530022090c3128fdd079a000c78b8009000a38dc2f780070a5e0dc42f98285002a1f040ca84370bae00642fb82f5001601ec0118320801b004400480050bde001c29785351c6e004c006801b024a08644618881118201c4462805b00de056c03e401b801a004c00480051c6e006c155891a8037003410c80130012001471b85ef000e14bc1b885f3050a005400d817519c601846a1401b855625ba006c0130012001471b85ef000e14bc29a85f3050a2cbc5988a7b02ea178400d80090006001471b85ef000e14bc1b885f3050a0054671800d00c220e47e48d430f4201941ae85a302b600e200dc0050be60a140098009114602444a24013802600142f7801b003a38dc003852f06e214d42f98285026e008453f86cd0a01008600285f3050a004409b80130bde006c00e80091c6e001c2978371097e008408f89170e9616a42bb85790bfe17f44c68567005e08a2010c5ef0eba0fa435286a90d66183c792904902b6062c105809506b2338200ec0110012000c00285ef000e14bc29a85f3050a38dc5408f170066253c5a0875d0d4e0a9c3498ac91f7e090c59c87030846094c0f9902b032a3cf426c401b87d2079c1fe40138022002400285ef000e14bc2f98285002a004c0ad801b115208641fe86e100b619cc7ee806f03a20abc01882cc8037001471b85f3050a006c37086730db21ad400e805b043200547ee806f03a20abc166812110be01c4426401d90fe3fac45581f300b5006e1f481bb07fa41246eb8daf041615dc4558dcd0bfe17f401581a71d4d004e1f481bb000a17bc29785350be60a1471b801b00263c9412986b30dae0ff46d788ab0056016a00dc8a905562172009c887114e08640094011800a17cc12980108027371c82486610dc1004600a80050be60a1471b85ef000e14bc1b8822f00221e842f54011800a001c2f783511caa0114039807900f6002e00285f3049e000c2f780070a5e38dc00a8f1700161b1460d803b010d002e0028285002a0b4c11b80e08013001400485ef0082000c1ed8f170022121437e8388801300142f980030bde001c2978015049e3c5c74f8ca500120d741f8804d093e022408b81d08007001c18780051c6e17cc75c824f04a6001c2f78353069a00f417e852f06e214d419e8285002a10cc21a81372056175c2fc84bd0016004c00d80210416027404a800300d6348c0528bcd19c6009c01f802480072edc6398c7118ee007402180030282185c63f864f0a9a058c0dd8574804333a400285f3050a38dc00a822f0046159c0fe85ff055e008426e8d13005226541558b4e805315e44c982ab1699008635886b90d661aec33986d7059a008482485a7166215e45994021968e29f41d489dc80371f7436680330f421374105822f0d66159c36b86bf1319004e00580050be6001c29a824f086a17e421985d7097a17bc71b8253007a0bf42978371050a0054049801b0d9a13743d086b3041608bc36b85670026412445182ab10a9006e049800b000a17cc0038535049e10d42fc84330bae12f42f78e37050a04dc1298353007a0bf42978371002a008404a84dd041608bc35886b30ace1aec36b80131a1a412402f84211fd62312005c0050be6001c29a824f086a17e421985d7097a17bc1a68e3720560a1409b8eb904a600f417e852f06e2005400d800b041608bc011856703fa17fc157802910c20aac456402980520b3433886b309ba1e42014cb3d0f3a2a12010c8d70a02221a005c137005a006c04a40078016008400a80050bde14f471b83710be60a1402480290e16094c0034029802a00142f7853d1c6e17cc000826709ce00d43814021800a17bc2f98e370002093c02b8190801700142f98285026e38dc00085ef0fba002c0108527049e01240368191005211242f84021800a17cc12980050be60a1409b8015005a1f7400580210bde14f426d8e3706e2014c207867f1be215bc0408cd919c633a4014814100c60e946184053800a17cc1428137002a1f7400585ef0a7a38dc0008e15017a3432010c01507160f9c0294015800a01d40278281010a01fc29b852b0002008417f8015026e022c3ee805d0092016475f816880bb0014027807500fe0a0429b8001002a16bc04782931f060172047c005009e0a0403f853703b6000200ac537091a1bcc2d7801481170214002807f0a6e00840278281000201d404c80970b76022c121808f00da326204bc005009e0a0403f852b06e2025c3d08099800a01fc29b8048812f094c02740138026233a048c11d023e2cb2047c005009e0a0400082ff05e638a419a408b8b6217fc0fd829280db093c1768281062e3e0c02b81910a79016e0028ceb0f4d004e452888502ea02fc46a88d10e5a23340368879002601c4469401382ea13fc1b8804f098a15b402d85770116064c0cf86bd0d86082c2d885b30d8e19840cb8d5b0026151a02dc6590ada17fc2fe811700b60a4c79880910402170429b808e80b7016c32c406d8422057c036405b8bee3f7412185ff0bfa045c04b800105fe3ae42e485c100b612ac00c816703c9025e2fb8537048e3ef41bd40578846015a049c00510920aac675886880a7103c686402d805a014c4f1402d805a) (q (ReplayFast.packedGroup 3 0x240a78df1000e1e840058625063e1cf43c0876f18421dea005c04f000a000c13880550bde0a142408009029e0d4c78f85d1049e0fd400081ed009612440344009800a0054001804f050a17bc000827100aa01cc03b8079008e02bc6f487a10bd6000c1388005009e17bc02a852f00e6046400b83df00ee01e402380af015200546f484090902020c7bb81dd032a014401b4007800a013c2f782851da635242ff4001800a013c140800306e2144471e86f30001000e0058009011a0a8c0058009011a00140018f1701d617cc142800d1c6e17bc003852f06e227745a2894b167e05d40718cc4801b001471b800b0be6) (ReplayFast.packedGroup 0 0x9e094c0028003009e17bc000828501061204138805500ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22909 : (runProg 6 (evenMask 217) (s22909,get4 s22909 0) p22909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h52 h54 h64 h74 h84 h90 h94 h106 h108 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u90 (R u74 Z476 74) 90) 106)
  have u76 := (R u106 (R u90 (R u74 Z482 74) 90) 106)
  have u78 := (R u106 (R u90 (R u74 Z485 74) 90) 106)
  have u66 := (R u106 (R u90 (R u74 Z486 74) 90) 106)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s22909 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4470,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1169 71),(R Z5172 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2070,Z6864,Z2070,Z2070⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z326 71),(R Z4802 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u90 Z1424 90),Z5438,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z7205 u28 28),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,Z3649⟩,⟨⟨(R u7 Z723 7),(R Z4924 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u42 42),Z5566,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2632,Z7462,Z2632,Z2632⟩,Z3881⟩,⟨⟨(R Z964 u84 84),(R Z5030 u78 78),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,Z5797,Z1919,Z1919⟩,⟨(R Z2850 u63 63),(R (R (R Z7728 u44 44) u52 52) u108 108),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4160 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4594,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1212,Z5215,Z1212,Z1212⟩,⟨(R u57 Z2099 57),Z6918,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3373⟩,⟨⟨(R u7 Z342 7),(R Z4826 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5478,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2454,(R (R Z7261 u44 44) u108 108),Z2454,Z2454⟩,Z3756⟩,⟨⟨Z774,(R Z4959 u78 78),Z774,Z774⟩,⟨Z1788,Z5591,Z1788,Z1788⟩,⟨(R Z2664 u123 123),(R Z7510 u52 52),(R Z2664 u123 123),(R Z2664 u123 123)⟩,(R Z4006 u76 76)⟩,⟨⟨Z1046,(R Z5052 u78 78),Z1046,Z1046⟩,⟨Z1961,Z5845,Z1961,Z1961⟩,⟨Z2878,(R (R Z7768 u28 28) u52 52),Z2878,Z2878⟩,Z4208⟩⟩,⟨⟨⟨Z163,Z4698,Z163,Z163⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5243,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2209,(R Z6969 u52 52),Z2209,Z2209⟩,Z3437⟩,⟨⟨Z499,(R Z4853 u76 76),Z499,Z499⟩,⟨(R u127 Z1595 127),Z5512,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2512 57),(R Z7310 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3789⟩,⟨⟨(R u1 Z814 1),(R Z4977 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,Z5627,Z1822,Z1822⟩,⟨(R Z2717 u84 84),Z7581,(R Z2717 u84 84),(R Z2717 u84 84)⟩,(R Z4056 u78 78)⟩,⟨⟨Z1079,(R Z5100 u84 84),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z6764,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2928 u128 128),(R (R Z7843 u44 44) u108 108),(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4356⟩⟩,⟨⟨⟨Z269,(R (R Z4748 u76 76) u78 78),Z269,Z269⟩,⟨(R Z1363 u28 28),Z5308,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7023 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3515⟩,⟨⟨Z599,(R (R Z4904 u78 78) u84 84),Z599,Z599⟩,⟨(R u1 Z1663 1),Z5534,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7418,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3832⟩,⟨⟨Z880,(R Z4997 u78 78),Z880,Z880⟩,⟨(R Z1868 u108 108),Z5656,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u126 Z2800 126),(R Z7633 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4108 u78 78)⟩,⟨⟨(R Z1126 u94 94),(R Z5123 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2023 71),Z6813,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3033 57),Z4413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4486,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1175 71),(R Z5178 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2074,(R (R Z6874 u44 44) u108 108),Z2074,Z2074⟩,Z3318⟩,⟨⟨(R u71 Z330 71),(R Z4809 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1447,Z5443,Z1447,Z1447⟩,⟨Z2402,Z7222,Z2402,Z2402⟩,Z3670⟩,⟨⟨(R u71 Z739 71),(R Z4930 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u106 Z1743 106),Z5570,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2640,(R (R Z7475 u44 44) u108 108),Z2640,Z2640⟩,Z3947⟩,⟨⟨Z969,(R Z5036 u78 78),Z969,Z969⟩,⟨Z1923,Z5805,Z1923,Z1923⟩,⟨Z2854,(R Z7742 u28 28),Z2854,Z2854⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4614,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1224,Z5227,Z1224,Z1224⟩,⟨(R u121 Z2121 121),Z6923,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3380⟩,⟨⟨(R u71 Z362 71),(R Z4833 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5484,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z7274 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3761⟩,⟨⟨Z780,(R Z4963 u78 78),Z780,Z780⟩,⟨Z1796,Z5595,Z1796,Z1796⟩,⟨Z2695,(R Z7525 u28 28),Z2695,Z2695⟩,(R Z4022 u76 76)⟩,⟨⟨Z1054,(R Z5060 u84 84),Z1054,Z1054⟩,⟨Z1966,Z5858,Z1966,Z1966⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z7792 u44 44) u52 52) u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4314⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z4733 u76 76) u78 78) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R u121 Z1276 121),Z5251,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2226,(R Z6982 u28 28),Z2226,Z2226⟩,Z3470⟩,⟨⟨Z514,(R Z4869 u76 76),Z514,Z514⟩,⟨Z1606,Z5516,Z1606,Z1606⟩,⟨(R u121 Z2538 121),(R Z7341 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3805⟩,⟨⟨(R u65 Z843 65),(R Z4983 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5635,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7591 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4070 u78 78)⟩,⟨⟨(R u30 Z1087 30),(R Z5107 u84 84),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1995 7),Z6782,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2941 57),Z4364⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u78 78),(R (R Z4755 u76 76) u84 84),(R (R Z295 u66 66) u78 78),(R (R Z295 u66 66) u78 78)⟩,⟨Z1370,Z5422,Z1370,Z1370⟩,⟨Z2332,(R (R (R Z7032 u44 44) u52 52) u108 108),Z2332,Z2332⟩,Z3546⟩,⟨⟨(R (R Z647 u73 73) u78 78),(R (R Z4909 u78 78) u84 84),(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,⟨(R u65 Z1689 65),Z5540,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2590,(R (R Z7440 u44 44) u108 108),Z2590,Z2590⟩,Z3840⟩,⟨⟨Z897,(R Z5003 u78 78),Z897,Z897⟩,⟨Z1874,Z5682,Z1874,Z1874⟩,⟨(R u126 Z2809 126),(R (R Z7663 u44 44) u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z5136 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2044,Z6818,Z2044,Z2044⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4494,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1193,(R Z5185 u84 84),Z1193,Z1193⟩,⟨Z2078,(R (R Z6880 u44 44) u108 108),Z2078,Z2078⟩,Z3337⟩,⟨⟨Z334,(R Z4814 u76 76),Z334,Z334⟩,⟨Z1461,Z5452,Z1461,Z1461⟩,⟨(R u127 Z2437 127),(R Z7228 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3718⟩,⟨⟨(R u71 Z746 71),(R Z4934 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,Z5578,Z1750,Z1750⟩,⟨Z2646,(R (R (R Z7484 u44 44) u52 52) u108 108),Z2646,Z2646⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z982,(R Z5040 u78 78),Z982,Z982⟩,⟨Z1931,Z5818,Z1931,Z1931⟩,⟨(R u127 Z2859 127),(R (R (R Z7750 u28 28) u44 44) u108 108),(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1231 u84 84),Z5231,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u106 (R u74 Z2169 74) 106),(R (R Z6942 u44 44) u108 108),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,Z3388⟩,⟨⟨(R u71 Z366 71),(R Z4838 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1554,Z5494,Z1554,Z1554⟩,⟨Z2495,(R (R Z7283 u44 44) u108 108),Z2495,Z2495⟩,Z3775⟩,⟨⟨Z804,(R Z4968 u78 78),Z804,Z804⟩,⟨Z1805,Z5603,Z1805,Z1805⟩,⟨Z2703,(R (R Z7553 u44 44) u108 108),Z2703,Z2703⟩,(R Z4030 u76 76)⟩,⟨⟨Z1067,(R Z5065 u84 84),Z1067,Z1067⟩,⟨Z1972,Z5869,Z1972,Z1972⟩,⟨Z2911,(R (R Z7812 u44 44) u108 108),Z2911,Z2911⟩,Z4324⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4738 u76 76) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z5255,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R (R Z2238 u108 108) u123 123),(R Z6995 u28 28),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3491⟩,⟨⟨(R (R Z540 u73 73) u76 76),(R Z4885 u76 76),(R (R Z540 u73 73) u76 76),(R (R Z540 u73 73) u76 76)⟩,⟨Z1638,Z5521,Z1638,Z1638⟩,⟨(R u121 Z2547 121),(R Z7390 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩,⟨⟨(R u65 Z851 65),(R Z4987 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1854,Z5640,Z1854,Z1854⟩,⟨Z2757,(R (R Z7608 u44 44) u108 108),Z2757,Z2757⟩,(R Z4080 u78 78)⟩,⟨⟨Z1106,(R Z5111 u84 84),Z1106,Z1106⟩,⟨(R u71 Z2010 71),Z6794,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2961 121),Z4386⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4770 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1379,Z5426,Z1379,Z1379⟩,⟨(R Z2342 u125 125),Z7188,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3615⟩,⟨⟨(R u30 Z655 30),(R (R Z4914 u78 78) u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1698 65),Z5556,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2599,(R Z7446 u28 28),Z2599,Z2599⟩,Z3860⟩,⟨⟨Z919,(R Z5010 u78 78),Z919,Z919⟩,⟨Z1898,Z5696,Z1898,Z1898⟩,⟨(R u126 Z2816 126),(R (R (R Z7693 u28 28) u44 44) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4138 u84 84)⟩,⟨⟨(R u7 Z1146 7),(R Z5145 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2057,(R (R Z6835 u44 44) u108 108),Z2057,Z2057⟩,(R (R (R Z3119 u122 122) u123 123) u128 128),Z4442⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4506,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨Z1200,Z5209,Z1200,Z1200⟩,⟨Z2082,Z6911,Z2082,Z2082⟩,Z3353⟩,⟨⟨(R u7 Z338 7),(R Z4820 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1490,Z5474,Z1490,Z1490⟩,⟨(R u127 Z2443 127),(R Z7248 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3735⟩,⟨⟨Z758,(R Z4954 u78 78),Z758,Z758⟩,⟨Z1765,Z5584,Z1765,Z1765⟩,⟨Z2655,Z7494,Z2655,Z2655⟩,(R Z3996 u76 76)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5045 u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1954,Z5830,Z1954,Z1954⟩,⟨(R u127 Z2866 127),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z4194⟩⟩,⟨⟨⟨Z157,Z4662,Z157,Z157⟩,⟨Z1235,Z5238,Z1235,Z1235⟩,⟨Z2189,(R Z6957 u52 52),Z2189,Z2189⟩,Z3432⟩,⟨⟨(R u71 Z370 71),(R Z4843 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u127 Z1588 127),Z5504,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z7303 u44 44) u108 108),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3783⟩,⟨⟨(R Z808 u78 78),(R Z4973 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1816,Z5620,Z1816,Z1816⟩,⟨Z2713,(R (R Z7563 u44 44) u108 108),Z2713,Z2713⟩,(R Z4044 u76 76)⟩,⟨⟨Z1075,(R Z5071 u84 84),Z1075,Z1075⟩,⟨Z1976,Z6751,Z1976,Z1976⟩,⟨Z2920,(R (R Z7827 u44 44) u108 108),Z2920,Z2920⟩,Z4346⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4744 u76 76) u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1355,Z5279,Z1355,Z1355⟩,⟨Z2295,Z7003,Z2295,Z2295⟩,Z3501⟩,⟨⟨Z551,(R Z4892 u76 76),Z551,Z551⟩,⟨(R (R Z1654 u94 94) u128 128),Z5526,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2556,(R (R Z7407 u44 44) u108 108),Z2556,Z2556⟩,Z3828⟩,⟨⟨Z859,(R Z4993 u78 78),Z859,Z859⟩,⟨Z1863,Z5647,Z1863,Z1863⟩,⟨(R Z2767 u125 125),(R (R Z7623 u44 44) u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4094 u78 78)⟩,⟨⟨Z1115,(R Z5118 u84 84),Z1115,Z1115⟩,⟨(R u71 Z2018 71),(R Z6804 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3020 57),Z4400⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4777 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1391 u123 123),Z5431,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2347 u125 125),(R (R Z7198 u44 44) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3635⟩,⟨⟨(R u7 Z713 7),(R (R Z4918 u78 78) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z5561,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2610 u122 122),(R Z7450 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3864⟩,⟨⟨Z940,(R Z5024 u78 78),Z940,Z940⟩,⟨Z1903,Z5717,Z1903,Z1903⟩,⟨Z2826,(R (R Z7719 u44 44) u108 108),Z2826,Z2826⟩,(R Z4146 u84 84)⟩,⟨⟨(R u71 Z1161 71),(R Z5163 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2064,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2064,Z2064⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z4456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4472,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1171 71),(R Z5173 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2071,(R (R Z6865 u44 44) u108 108),Z2071,Z2071⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z327 71),(R Z4804 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1427,Z5439,Z1427,Z1427⟩,⟨(R u126 Z2388 126),Z7209,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3656⟩,⟨⟨(R u7 Z725 7),(R Z4925 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,Z5567,Z1735,Z1735⟩,⟨(R Z2634 u52 52),(R (R Z7464 u44 44) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3918⟩,⟨⟨(R Z966 u84 84),(R Z5031 u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1920,Z5798,Z1920,Z1920⟩,⟨(R Z2851 u63 63),(R (R Z7729 u44 44) u108 108),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4598,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1217,Z5222,Z1217,Z1217⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6919,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3375⟩,⟨⟨(R u7 Z343 7),(R Z4827 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5479,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2463,Z7266,Z2463,Z2463⟩,Z3758⟩,⟨⟨Z776,(R Z4960 u78 78),Z776,Z776⟩,⟨Z1790,Z5592,Z1790,Z1790⟩,⟨(R Z2665 u123 123),(R Z7512 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩,(R Z4014 u76 76)⟩,⟨⟨Z1050,(R Z5054 u78 78),Z1050,Z1050⟩,⟨Z1962,Z5848,Z1962,Z1962⟩,⟨Z2888,(R (R Z7772 u44 44) u108 108),Z2888,Z2888⟩,Z4218⟩⟩,⟨⟨⟨Z164,Z4700,Z164,Z164⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5244,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R Z2210 u44 44),Z6976,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3439⟩,⟨⟨Z500,(R Z4854 u76 76),Z500,Z500⟩,⟨(R u127 Z1597 127),Z5513,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2515 57),(R (R Z7316 u44 44) u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3792⟩,⟨⟨(R u1 Z817 1),(R Z4979 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z5632,Z1825,Z1825⟩,⟨(R Z2718 u84 84),(R (R Z7584 u44 44) u108 108),(R Z2718 u84 84),(R Z2718 u84 84)⟩,(R Z4062 u78 78)⟩,⟨⟨(R u30 Z1081 30),(R Z5102 u84 84),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1990 7),(R (R Z6775 u44 44) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2929 u128 128),(R (R (R Z7844 u44 44) u52 52) u108 108),(R Z2929 u128 128),(R Z2929 u128 128)⟩,Z4358⟩⟩,⟨⟨⟨Z270,(R (R Z4749 u76 76) u78 78),Z270,Z270⟩,⟨(R Z1364 u28 28),Z5418,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7025 u52 52),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3517⟩,⟨⟨Z609,(R (R Z4906 u78 78) u84 84),Z609,Z609⟩,⟨(R u1 Z1666 1),Z5535,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7419 u44 44) u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3833⟩,⟨⟨(R Z885 u26 26),(R Z4998 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1869 u108 108),Z5657,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u126 Z2803 126),(R (R Z7639 u44 44) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4112 u78 78)⟩,⟨⟨(R Z1127 u94 94),(R Z5124 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,(R (R Z6814 u44 44) u108 108),Z2030,Z2030⟩,(R u57 Z3034 57),Z4415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,(R Z5179 u84 84),Z1182,Z1182⟩,⟨Z2075,(R Z6876 u52 52),Z2075,Z2075⟩,Z3319⟩,⟨⟨(R u71 Z331 71),(R Z4810 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1449 30),Z5448,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u127 Z2430 127),(R (R Z7223 u44 44) u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3672⟩,⟨⟨(R u71 Z740 71),(R Z4931 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1744,Z5573,Z1744,Z1744⟩,⟨Z2642,(R Z7477 u52 52),Z2642,Z2642⟩,(R (R Z3974 u76 76) u78 78)⟩,⟨⟨Z971,(R Z5037 u78 78),Z971,Z971⟩,⟨Z1924,Z5809,Z1924,Z1924⟩,⟨Z2855,(R Z7743 u28 28),Z2855,Z2855⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4616,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1228,Z5228,Z1228,Z1228⟩,⟨(R u121 Z2123 121),Z6926,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3382⟩,⟨⟨(R u71 Z363 71),(R Z4834 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5486,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2482,(R Z7276 u52 52),Z2482,Z2482⟩,Z3762⟩,⟨⟨Z782,(R Z4964 u78 78),Z782,Z782⟩,⟨Z1797,Z5596,Z1797,Z1797⟩,⟨Z2697,(R (R Z7529 u28 28) u52 52),Z2697,Z2697⟩,(R Z4023 u76 76)⟩,⟨⟨Z1056,(R Z5061 u84 84),Z1056,Z1056⟩,⟨Z1968,Z5860,Z1968,Z1968⟩,⟨Z2905,(R (R Z7799 u44 44) u108 108),Z2905,Z2905⟩,Z4316⟩⟩,⟨⟨⟨Z194,(R (R Z4734 u76 76) u78 78),Z194,Z194⟩,⟨(R u121 Z1279 121),Z5252,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,(R (R Z6988 u44 44) u108 108),Z2228,Z2228⟩,Z3471⟩,⟨⟨Z515,(R Z4876 u76 76),Z515,Z515⟩,⟨Z1614,Z5517,Z1614,Z1614⟩,⟨(R u121 Z2541 121),(R (R Z7349 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3806⟩,⟨⟨(R u65 Z845 65),(R Z4984 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,Z5636,Z1845,Z1845⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7592 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4072 u78 78)⟩,⟨⟨Z1088,(R Z5108 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z6788,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2945 57),Z4370⟩⟩,⟨⟨⟨(R Z297 u78 78),(R (R Z4761 u76 76) u84 84),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1372,Z5423,Z1372,Z1372⟩,⟨Z2334,(R Z7178 u28 28),Z2334,Z2334⟩,Z3572⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R (R Z4910 u78 78) u84 84),(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,⟨(R u65 Z1692 65),Z5552,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2592,(R Z7442 u52 52),Z2592,Z2592⟩,Z3854⟩,⟨⟨(R u90 Z899 90),(R Z5004 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1877,Z5690,Z1877,Z1877⟩,⟨(R u126 Z2812 126),(R (R Z7669 u44 44) u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u7 Z1139 7),(R Z5139 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,(R (R Z6825 u44 44) u108 108),Z2047,Z2047⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4498,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1195,(R Z5188 u84 84),Z1195,Z1195⟩,⟨Z2079,Z6901,Z2079,Z2079⟩,Z3339⟩,⟨⟨(R u7 Z335 7),(R Z4817 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1484,Z5457,Z1484,Z1484⟩,⟨Z2438,(R (R Z7234 u44 44) u108 108),Z2438,Z2438⟩,Z3719⟩,⟨⟨(R u71 Z748 71),(R Z4935 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1752 106),Z5579,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2649,(R (R Z7485 u44 44) u108 108),Z2649,Z2649⟩,(R Z3982 u76 76)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5042 u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1937,Z5821,Z1937,Z1937⟩,⟨(R u127 Z2860 127),(R (R Z7752 u28 28) u52 52),(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4650,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1232,Z5232,Z1232,Z1232⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6944 u52 52),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,Z3422⟩,⟨⟨(R u71 Z367 71),(R Z4840 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u127 Z1583 127),Z5495,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2501 u108 108) u128 128),(R (R Z7287 u44 44) u108 108),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,Z3776⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4970 u78 78),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1813,Z5604,Z1813,Z1813⟩,⟨Z2704,(R (R Z7557 u44 44) u108 108),Z2704,Z2704⟩,(R Z4034 u76 76)⟩,⟨⟨Z1070,(R Z5068 u84 84),Z1070,Z1070⟩,⟨Z1973,(R (R Z6727 u44 44) u108 108),Z1973,Z1973⟩,⟨Z2914,(R (R (R Z7813 u44 44) u52 52) u108 108),Z2914,Z2914⟩,Z4326⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4739 u76 76) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 (R u74 Z1328 74) 90),Z5256,(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R (R Z2239 u108 108) u123 123),(R Z6996 u28 28),(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3495⟩,⟨⟨(R (R Z541 u73 73) u76 76),(R Z4886 u76 76),(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨Z1640,Z5523,Z1640,Z1640⟩,⟨(R u121 Z2548 121),(R (R (R Z7393 u44 44) u52 52) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩,⟨⟨(R u65 Z853 65),(R Z4988 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1856,Z5641,Z1856,Z1856⟩,⟨Z2758,(R (R Z7614 u44 44) u108 108),Z2758,Z2758⟩,(R Z4086 u78 78)⟩,⟨⟨Z1108,(R Z5112 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2012 71),(R Z6796 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2962 121),Z4392⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4771 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1384,Z5427,Z1384,Z1384⟩,⟨(R Z2344 u125 125),Z7189,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3619⟩,⟨⟨Z705,(R (R Z4915 u78 78) u84 84),Z705,Z705⟩,⟨(R u65 Z1700 65),Z5557,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,(R Z7447 u28 28),Z2602,Z2602⟩,Z3861⟩,⟨⟨Z922,(R Z5021 u78 78),Z922,Z922⟩,⟨Z1899,Z5700,Z1899,Z1899⟩,⟨(R u126 Z2818 126),(R (R Z7695 u28 28) u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4140 u84 84)⟩,⟨⟨(R u7 Z1148 7),(R Z5146 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2058,(R Z6837 u52 52),Z2058,Z2058⟩,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z4446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4508,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1201,Z5210,Z1201,Z1201⟩,⟨Z2083,Z6912,Z2083,Z2083⟩,Z3355⟩,⟨⟨(R u7 Z339 7),(R Z4821 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5475,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u127 Z2444 127),(R Z7251 u28 28),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3737⟩,⟨⟨Z765,(R Z4955 u78 78),Z765,Z765⟩,⟨Z1771,Z5587,Z1771,Z1771⟩,⟨(R Z2660 u123 123),(R (R Z7497 u44 44) u108 108),(R Z2660 u123 123),(R Z2660 u123 123)⟩,(R Z3998 u76 76)⟩,⟨⟨Z1023,(R Z5047 u78 78),Z1023,Z1023⟩,⟨Z1955,Z5833,Z1955,Z1955⟩,⟨(R u127 Z2868 127),(R (R Z7761 u28 28) u52 52),(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4200⟩⟩,⟨⟨⟨Z158,Z4666,Z158,Z158⟩,⟨(R u57 Z1248 57),Z5240,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2202,(R Z6961 u28 28),Z2202,Z2202⟩,Z3433⟩,⟨⟨(R u1 Z398 1),(R Z4846 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 Z1589 127),Z5506,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z7305 u52 52),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,Z3784⟩,⟨⟨(R Z809 u76 76),(R Z4974 u78 78),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1817,Z5621,Z1817,Z1817⟩,⟨(R Z2714 u84 84),(R Z7568 u28 28),(R Z2714 u84 84),(R Z2714 u84 84)⟩,(R (R Z4050 u78 78) u84 84)⟩,⟨⟨Z1076,(R Z5088 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z6759,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2923,(R (R (R Z7828 u44 44) u52 52) u108 108),Z2923,Z2923⟩,Z4348⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4745 u76 76) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1358,Z5286,Z1358,Z1358⟩,⟨Z2308,(R (R Z7005 u44 44) u108 108),Z2308,Z2308⟩,Z3505⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4896 u76 76),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5529,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2560,(R Z7409 u52 52),Z2560,Z2560⟩,Z3829⟩,⟨⟨Z864,(R Z4994 u78 78),Z864,Z864⟩,⟨(R Z1865 u108 108),Z5648,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2769 u125 125),(R Z7625 u52 52),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z4098 u78 78)⟩,⟨⟨Z1118,(R Z5119 u84 84),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z6806,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3021 57),Z4404⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4780 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1392 u123 123),Z5432,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u126 Z2377 126),Z7199,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3642⟩,⟨⟨(R u7 Z714 7),(R (R Z4919 u78 78) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z5562,Z1706,Z1706⟩,⟨(R Z2611 u122 122),(R (R Z7451 u28 28) u52 52),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3866⟩,⟨⟨Z956,(R Z5026 u78 78),Z956,Z956⟩,⟨Z1905,Z5723,Z1905,Z1905⟩,⟨Z2828,(R (R Z7723 u44 44) u108 108),Z2828,Z2828⟩,(R Z4148 u84 84)⟩,⟨⟨(R u71 Z1163 71),(R Z5165 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2067,(R (R Z6846 u28 28) u52 52),Z2067,Z2067⟩,(R u127 Z3257 127),Z4458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4480,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1172 71),(R Z5175 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2072,(R Z6867 u52 52),Z2072,Z2072⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u71 Z328 71),(R Z4806 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u90 Z1433 90),Z5440,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u126 (R u106 Z2391 106) 126),(R (R Z7211 u44 44) u108 108),(R u126 (R u106 Z2391 106) 126),(R u126 (R u106 Z2391 106) 126)⟩,Z3663⟩,⟨⟨(R u71 Z733 71),(R Z4928 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 Z1740 106),Z5568,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2635 u52 52),(R Z7466 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3927⟩,⟨⟨(R Z967 u84 84),(R Z5033 u78 78),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1921,Z5799,Z1921,Z1921⟩,⟨Z2852,(R Z7735 u28 28),Z2852,Z2852⟩,(R Z4166 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4606,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1222,Z5223,Z1222,Z1222⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6920,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3376⟩,⟨⟨(R u7 Z344 7),(R Z4831 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5481,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7267,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3759⟩,⟨⟨Z777,(R Z4961 u78 78),Z777,Z777⟩,⟨Z1793,Z5593,Z1793,Z1793⟩,⟨Z2693,(R (R Z7518 u44 44) u108 108),Z2693,Z2693⟩,(R Z4018 u76 76)⟩,⟨⟨Z1051,(R Z5058 u84 84),Z1051,Z1051⟩,⟨Z1963,Z5850,Z1963,Z1963⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7778 u44 44) u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4224⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z4704,(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5249,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2212 u44 44),(R (R Z6978 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3446⟩,⟨⟨Z503,(R Z4855 u76 76),Z503,Z503⟩,⟨(R u127 Z1598 127),Z5514,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2518 57),(R (R Z7328 u44 44) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3801⟩,⟨⟨(R u1 Z823 1),(R Z4980 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,Z5633,Z1831,Z1831⟩,⟨Z2735,(R Z7586 u52 52),Z2735,Z2735⟩,(R Z4064 u78 78)⟩,⟨⟨Z1082,(R Z5104 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z6779,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2930 u128 128),(R (R (R Z7849 u44 44) u52 52) u108 108),(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4360⟩⟩,⟨⟨⟨Z289,(R (R Z4751 u76 76) u84 84),Z289,Z289⟩,⟨(R Z1365 u28 28),Z5419,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2322,(R (R Z7027 u44 44) u108 108),Z2322,Z2322⟩,Z3519⟩,⟨⟨Z621,(R (R Z4907 u78 78) u84 84),Z621,Z621⟩,⟨(R u1 Z1668 1),Z5537,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2587,(R Z7421 u52 52),Z2587,Z2587⟩,Z3835⟩,⟨⟨Z887,(R Z4999 u78 78),Z887,Z887⟩,⟨(R Z1870 u108 108),Z5661,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u126 Z2806 126),(R Z7641 u52 52),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4114 u78 78)⟩,⟨⟨(R Z1128 u94 94),(R Z5127 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2041,Z6815,Z2041,Z2041⟩,Z3071,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4490,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1187,(R Z5180 u84 84),Z1187,Z1187⟩,⟨Z2076,(R (R Z6878 u44 44) u108 108),Z2076,Z2076⟩,Z3326⟩,⟨⟨(R u71 Z332 71),(R Z4811 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1450 30),Z5449,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u127 Z2433 127),Z7224,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3691⟩,⟨⟨(R u71 Z742 71),(R Z4932 u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1746 106),Z5575,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2643,(R (R Z7479 u44 44) u108 108),Z2643,Z2643⟩,(R (R Z3975 u76 76) u78 78)⟩,⟨⟨Z973,(R Z5038 u78 78),Z973,Z973⟩,⟨Z1925,Z5812,Z1925,Z1925⟩,⟨(R u127 Z2856 127),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4174 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4622,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1229 u84 84),Z5229,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2126 121),(R Z6936 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384⟩,⟨⟨(R u71 Z364 71),(R Z4835 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5490,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2484,Z7278,Z2484,Z2484⟩,Z3763⟩,⟨⟨Z783,(R Z4966 u78 78),Z783,Z783⟩,⟨Z1799,Z5601,Z1799,Z1799⟩,⟨Z2698,(R Z7530 u28 28),Z2698,Z2698⟩,(R Z4024 u76 76)⟩,⟨⟨Z1058,(R Z5062 u84 84),Z1058,Z1058⟩,⟨Z1969,Z5864,Z1969,Z1969⟩,⟨Z2908,(R (R Z7804 u44 44) u108 108),Z2908,Z2908⟩,Z4318⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4736 u76 76) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 Z1316 90),Z5253,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2233,(R Z6990 u52 52),Z2233,Z2233⟩,Z3472⟩,⟨⟨Z518,(R Z4883 u76 76),Z518,Z518⟩,⟨(R (R Z1631 u28 28) u64 64),Z5518,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2542 121),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3808⟩,⟨⟨(R u65 Z847 65),(R Z4985 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1847,Z5638,Z1847,Z1847⟩,⟨Z2746,(R (R (R Z7593 u28 28) u44 44) u108 108),Z2746,Z2746⟩,(R Z4074 u78 78)⟩,⟨⟨Z1103,(R Z5109 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R (R Z6789 u44 44) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2946 57),Z4376⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),(R (R Z4762 u76 76) u84 84),(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,⟨Z1373,Z5424,Z1373,Z1373⟩,⟨Z2336,(R (R Z7184 u44 44) u108 108),Z2336,Z2336⟩,Z3579⟩,⟨⟨(R Z651 u73 73),(R (R Z4912 u78 78) u84 84),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R u65 Z1694 65),Z5553,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R Z7444 u28 28),Z2596,Z2596⟩,Z3858⟩,⟨⟨(R u90 Z908 90),(R Z5006 u78 78),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1879,Z5691,Z1879,Z1879⟩,⟨(R u126 Z2813 126),(R Z7690 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4130 u84 84)⟩,⟨⟨(R u7 Z1141 7),(R Z5141 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2050,(R Z6827 u52 52),Z2050,Z2050⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4500,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1197,(R Z5190 u84 84),Z1197,Z1197⟩,⟨Z2080,(R Z6907 u28 28),Z2080,Z2080⟩,Z3351⟩,⟨⟨(R u7 Z336 7),(R Z4818 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1485,Z5458,Z1485,Z1485⟩,⟨(R u127 Z2439 127),(R Z7236 u52 52),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3722⟩,⟨⟨(R u71 Z749 71),(R Z4952 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 Z1755 106),Z5581,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2651,(R Z7488 u52 52),Z2651,Z2651⟩,(R Z3990 u76 76)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5043 u78 78),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5825,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u127 Z2862 127),(R Z7754 u28 28),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4654,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1233 u84 84),Z5233,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u106 (R u74 Z2180 74) 106),(R Z6949 u28 28),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,Z3425⟩,⟨⟨(R u71 Z368 71),(R Z4841 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1585,Z5497,Z1585,Z1585⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R (R Z7288 u44 44) u52 52) u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3778⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4971 u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1814,Z5618,Z1814,Z1814⟩,⟨Z2706,(R Z7559 u52 52),Z2706,Z2706⟩,(R Z4038 u76 76)⟩,⟨⟨Z1072,(R Z5069 u84 84),Z1072,Z1072⟩,⟨Z1974,Z6748,Z1974,Z1974⟩,⟨Z2916,(R (R Z7819 u44 44) u108 108),Z2916,Z2916⟩,Z4334⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4740 u76 76) u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5262,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R (R Z2240 u108 108) u123 123),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3498⟩,⟨⟨(R (R Z543 u73 73) u76 76),(R Z4887 u76 76),(R (R Z543 u73 73) u76 76),(R (R Z543 u73 73) u76 76)⟩,⟨Z1649,Z5524,Z1649,Z1649⟩,⟨(R u121 Z2550 121),Z7398,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3826⟩,⟨⟨(R u65 Z854 65),(R Z4989 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1857,Z5643,Z1857,Z1857⟩,⟨Z2761,(R (R Z7619 u44 44) u108 108),Z2761,Z2761⟩,(R Z4088 u78 78)⟩,⟨⟨Z1109,(R Z5113 u84 84),Z1109,Z1109⟩,⟨(R u71 Z2013 71),Z6798,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2963 121),Z4394⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4772 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1389 u123 123),Z5428,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R Z2345 u125 125),(R Z7192 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3620⟩,⟨⟨(R u7 Z707 7),(R (R Z4916 u78 78) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z5559,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2607 u122 122),(R Z7448 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3862⟩,⟨⟨Z926,(R Z5022 u78 78),Z926,Z926⟩,⟨Z1900,Z5703,Z1900,Z1900⟩,⟨Z2821,(R (R Z7708 u44 44) u108 108),Z2821,Z2821⟩,(R Z4142 u84 84)⟩,⟨⟨(R u7 Z1149 7),(R Z5158 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,(R Z6839 u28 28),Z2061,Z2061⟩,(R (R (R Z3123 u108 108) u122 122) u128 128),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4526,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1203,Z5211,Z1203,Z1203⟩,⟨(R u57 Z2095 57),(R (R Z6913 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3357⟩,⟨⟨(R u7 Z340 7),(R Z4822 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5476,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u127 Z2446 127),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3738⟩,⟨⟨Z770,(R Z4957 u78 78),Z770,Z770⟩,⟨Z1773,Z5589,Z1773,Z1773⟩,⟨(R Z2661 u123 123),(R Z7499 u52 52),(R Z2661 u123 123),(R Z2661 u123 123)⟩,(R Z4002 u76 76)⟩,⟨⟨Z1032,(R Z5048 u78 78),Z1032,Z1032⟩,⟨Z1956,Z5835,Z1956,Z1956⟩,⟨(R u127 Z2869 127),(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4202⟩⟩,⟨⟨⟨Z161,Z4676,Z161,Z161⟩,⟨(R u57 Z1250 57),Z5241,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,Z6965,Z2204,Z2204⟩,Z3434⟩,⟨⟨(R u1 Z402 1),(R Z4847 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u127 Z1592 127),Z5509,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2507,Z7308,Z2507,Z2507⟩,Z3786⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4975 u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1818,Z5622,Z1818,Z1818⟩,⟨(R Z2715 u84 84),(R Z7576 u52 52),(R Z2715 u84 84),(R Z2715 u84 84)⟩,(R (R Z4052 u78 78) u84 84)⟩,⟨⟨Z1077,(R Z5095 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R (R Z6760 u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2925 u128 128),(R (R Z7829 u44 44) u108 108),(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4352⟩⟩,⟨⟨⟨Z267,(R (R Z4746 u76 76) u78 78),Z267,Z267⟩,⟨Z1361,Z5299,Z1361,Z1361⟩,⟨Z2310,(R (R Z7012 u44 44) u108 108),Z2310,Z2310⟩,Z3509⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z4899 u76 76),(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5530,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7412,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3830⟩,⟨⟨Z868,(R Z4995 u78 78),Z868,Z868⟩,⟨(R Z1866 u108 108),Z5654,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2770 u125 125),(R (R Z7627 u44 44) u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4100 u78 78)⟩,⟨⟨(R Z1123 u94 94),(R Z5120 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),(R Z6808 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3022 57),Z4408⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z4799 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1393 u123 123),Z5436,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z7200 u52 52),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,Z3644⟩,⟨⟨(R u7 Z716 7),(R Z4922 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5563,Z1712,Z1712⟩,⟨(R Z2612 u122 122),(R (R Z7457 u44 44) u108 108),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3868⟩,⟨⟨Z958,(R Z5027 u78 78),Z958,Z958⟩,⟨Z1908,Z5741,Z1908,Z1908⟩,⟨Z2829,(R Z7725 u52 52),Z2829,Z2829⟩,(R Z4154 u84 84)⟩,⟨⟨(R u71 Z1165 71),(R Z5166 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2068,(R (R Z6852 u44 44) u108 108),Z2068,Z2068⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4484,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1174 71),(R Z5176 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2073,(R (R Z6870 u44 44) u108 108),Z2073,Z2073⟩,Z3317⟩,⟨⟨(R u71 Z329 71),(R Z4807 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5441,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2401,Z7221,Z2401,Z2401⟩,Z3665⟩,⟨⟨(R u71 Z736 71),(R Z4929 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1741,Z5569,Z1741,Z1741⟩,⟨(R Z2637 u52 52),(R (R Z7470 u44 44) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3939⟩,⟨⟨(R Z968 u84 84),(R Z5034 u78 78),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1922,Z5800,Z1922,Z1922⟩,⟨(R u127 Z2853 127),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z4168 u84 84)⟩⟩,⟨⟨⟨Z88,Z4610,Z88,Z88⟩,⟨Z1223,Z5226,Z1223,Z1223⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6921,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3378⟩,⟨⟨(R u71 Z361 71),(R Z4832 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5482,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z7268 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3760⟩,⟨⟨Z779,(R Z4962 u78 78),Z779,Z779⟩,⟨Z1794,Z5594,Z1794,Z1794⟩,⟨Z2694,(R Z7520 u52 52),Z2694,Z2694⟩,(R Z4021 u76 76)⟩,⟨⟨Z1053,(R Z5059 u84 84),Z1053,Z1053⟩,⟨Z1965,Z5855,Z1965,Z1965⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7787 u44 44) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4226⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4716,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u121 Z1274 121),Z5250,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2214 u44 44),(R Z6980 u52 52),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3469⟩,⟨⟨Z512,(R Z4857 u76 76),Z512,Z512⟩,⟨Z1600,Z5515,Z1600,Z1600⟩,⟨(R u121 Z2535 121),(R Z7330 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3803⟩,⟨⟨(R u65 Z840 65),(R Z4982 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5634,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7589 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4068 u78 78)⟩,⟨⟨(R u30 Z1084 30),(R Z5106 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1993 7),Z6780,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2939 57),Z4362⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R (R Z4754 u76 76) u84 84),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨(R Z1366 u28 28),Z5420,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2325,(R (R Z7031 u44 44) u108 108),Z2325,Z2325⟩,Z3524⟩,⟨⟨(R (R Z646 u73 73) u78 78),(R (R Z4908 u78 78) u84 84),(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨(R u1 Z1672 1),Z5539,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,(R Z7432 u52 52),Z2589,Z2589⟩,Z3837⟩,⟨⟨(R u90 Z895 90),(R Z5000 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1871,Z5674,Z1871,Z1871⟩,⟨(R u126 Z2807 126),(R (R Z7650 u28 28) u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4116 u78 78)⟩,⟨⟨(R u7 Z1132 7),(R Z5130 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,(R Z6816 u52 52),Z2042,Z2042⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4492,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1189,(R Z5183 u84 84),Z1189,Z1189⟩,⟨Z2077,(R (R (R Z6879 u44 44) u52 52) u108 108),Z2077,Z2077⟩,Z3335⟩,⟨⟨(R u71 Z333 71),(R Z4813 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u30 Z1455 30),Z5450,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u127 Z2435 127),(R Z7225 u52 52),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3716⟩,⟨⟨(R u71 Z745 71),(R Z4933 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 Z1749 106),Z5577,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2645,(R (R Z7483 u44 44) u108 108),Z2645,Z2645⟩,(R (R Z3976 u76 76) u78 78)⟩,⟨⟨Z976,(R Z5039 u78 78),Z976,Z976⟩,⟨Z1928,Z5814,Z1928,Z1928⟩,⟨Z2857,(R (R Z7746 u28 28) u52 52),Z2857,Z2857⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1230 u84 84),Z5230,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u106 Z2167 106),Z6940,(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z3385⟩,⟨⟨(R u71 Z365 71),(R Z4836 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1553,Z5492,Z1553,Z1553⟩,⟨Z2489,(R (R Z7279 u44 44) u108 108),Z2489,Z2489⟩,Z3764⟩,⟨⟨Z784,(R Z4967 u78 78),Z784,Z784⟩,⟨Z1802,Z5602,Z1802,Z1802⟩,⟨Z2700,(R (R Z7548 u44 44) u108 108),Z2700,Z2700⟩,(R Z4026 u76 76)⟩,⟨⟨Z1060,(R Z5064 u84 84),Z1060,Z1060⟩,⟨Z1971,Z5866,Z1971,Z1971⟩,⟨Z2910,(R (R Z7808 u44 44) u108 108),Z2910,Z2910⟩,Z4322⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4737 u76 76) u78 78),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u90 (R u74 Z1317 74) 90),Z5254,(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z6993 u28 28),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3489⟩,⟨⟨Z538,(R Z4884 u76 76),Z538,Z538⟩,⟨Z1637,Z5519,Z1637,Z1637⟩,⟨(R u121 Z2544 121),(R (R Z7379 u44 44) u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3818⟩,⟨⟨(R u65 Z849 65),(R Z4986 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1850,Z5639,Z1850,Z1850⟩,⟨Z2748,(R (R Z7595 u28 28) u52 52),Z2748,Z2748⟩,(R Z4076 u78 78)⟩,⟨⟨Z1105,(R Z5110 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2007 71),(R Z6791 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4380⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z4766 u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1378,Z5425,Z1378,Z1378⟩,⟨Z2339,(R Z7186 u52 52),Z2339,Z2339⟩,Z3613⟩,⟨⟨Z654,(R (R Z4913 u78 78) u84 84),Z654,Z654⟩,⟨(R u65 Z1695 65),Z5555,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2598,(R Z7445 u28 28),Z2598,Z2598⟩,Z3859⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R Z5007 u78 78),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1893,Z5694,Z1893,Z1893⟩,⟨(R u126 Z2815 126),(R Z7691 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4136 u84 84)⟩,⟨⟨(R u7 Z1143 7),(R Z5144 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,(R Z6829 u28 28),Z2052,Z2052⟩,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z4438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4502,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1199,Z5208,Z1199,Z1199⟩,⟨Z2081,Z6909,Z2081,Z2081⟩,Z3352⟩,⟨⟨(R u7 Z337 7),(R Z4819 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1487,Z5462,Z1487,Z1487⟩,⟨(R u127 Z2441 127),(R (R Z7244 u44 44) u108 108),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3733⟩,⟨⟨(R u71 Z751 71),(R Z4953 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1761 u66 66),Z5582,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2652,(R Z7491 u28 28),Z2652,Z2652⟩,(R Z3994 u76 76)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5044 u78 78),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1953,Z5826,Z1953,Z1953⟩,⟨(R u127 Z2865 127),(R (R Z7757 u28 28) u52 52),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4658,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1234 u84 84),Z5235,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R Z6955 u44 44) u108 108),(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,Z3428⟩,⟨⟨(R u71 Z369 71),(R Z4842 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u127 Z1586 127),Z5501,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2504 u128 128),(R (R Z7289 u44 44) u108 108),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3780⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4972 u78 78),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1815,Z5619,Z1815,Z1815⟩,⟨Z2709,(R (R (R Z7562 u44 44) u52 52) u108 108),Z2709,Z2709⟩,(R Z4042 u76 76)⟩,⟨⟨Z1073,(R Z5070 u84 84),Z1073,Z1073⟩,⟨Z1975,Z6749,Z1975,Z1975⟩,⟨Z2917,(R (R Z7823 u44 44) u108 108),Z2917,Z2917⟩,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4743 u76 76) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,Z5264,Z1341,Z1341⟩,⟨(R Z2241 u123 123),(R (R Z6999 u28 28) u52 52),(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3500⟩,⟨⟨(R Z545 u73 73),(R Z4889 u76 76),(R Z545 u73 73),(R Z545 u73 73)⟩,⟨(R Z1653 u94 94),Z5525,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2551 121),Z7400,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3827⟩,⟨⟨(R u65 Z856 65),(R Z4991 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1860,Z5645,Z1860,Z1860⟩,⟨(R Z2766 u125 125),(R Z7621 u52 52),(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4090 u78 78)⟩,⟨⟨Z1114,(R Z5115 u84 84),Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R (R Z6802 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z4396⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4773 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1390 u123 123),Z5429,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2346 u125 125),Z7195,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3632⟩,⟨⟨(R u7 Z710 7),(R (R Z4917 u78 78) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z5560,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u122 122),(R (R (R Z7449 u28 28) u44 44) u108 108),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3863⟩,⟨⟨Z938,(R Z5023 u78 78),Z938,Z938⟩,⟨Z1902,Z5705,Z1902,Z1902⟩,⟨Z2825,(R (R Z7714 u44 44) u108 108),Z2825,Z2825⟩,(R Z4144 u84 84)⟩,⟨⟨(R u71 Z1158 71),(R Z5159 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2062,(R Z6842 u28 28),Z2062,Z2062⟩,(R u126 Z3207 126),Z4454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4542,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1210,Z5213,Z1210,Z1210⟩,⟨(R u57 Z2097 57),(R Z6915 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3372⟩,⟨⟨(R u7 Z341 7),(R Z4824 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5477,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2449,(R (R Z7255 u28 28) u52 52),Z2449,Z2449⟩,Z3739⟩,⟨⟨Z771,(R Z4958 u78 78),Z771,Z771⟩,⟨Z1787,Z5590,Z1787,Z1787⟩,⟨(R Z2663 u123 123),(R (R Z7508 u44 44) u108 108),(R Z2663 u123 123),(R Z2663 u123 123)⟩,(R Z4004 u76 76)⟩,⟨⟨Z1044,(R Z5049 u78 78),Z1044,Z1044⟩,⟨Z1957,Z5841,Z1957,Z1957⟩,⟨Z2874,(R (R (R Z7765 u28 28) u44 44) u108 108),Z2874,Z2874⟩,Z4206⟩⟩,⟨⟨⟨Z162,Z4696,Z162,Z162⟩,⟨(R u57 Z1251 57),Z5242,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2207,(R (R Z6967 u44 44) u108 108),Z2207,Z2207⟩,Z3436⟩,⟨⟨Z496,(R Z4852 u76 76),Z496,Z496⟩,⟨(R u127 Z1594 127),Z5510,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2509 57),Z7309,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3787⟩,⟨⟨Z811,(R Z4976 u78 78),Z811,Z811⟩,⟨Z1819,Z5625,Z1819,Z1819⟩,⟨(R Z2716 u84 84),(R Z7578 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z4054 u78 78)⟩,⟨⟨(R u30 Z1078 30),(R Z5096 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1986 7),(R Z6762 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2926 u128 128),(R (R (R Z7838 u44 44) u52 52) u108 108),(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4354⟩⟩,⟨⟨⟨Z268,(R (R Z4747 u76 76) u78 78),Z268,Z268⟩,⟨(R Z1362 u28 28),Z5303,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z7018 u44 44) u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3512⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4901 u76 76),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5533,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7413 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3831⟩,⟨⟨Z877,(R Z4996 u78 78),Z877,Z877⟩,⟨Z1867,Z5655,Z1867,Z1867⟩,⟨(R Z2771 u125 125),(R (R (R Z7628 u44 44) u52 52) u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4106 u78 78)⟩,⟨⟨(R Z1124 u94 94),(R Z5121 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2022 71),Z6811,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3032 57),Z4412⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z4800 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u90 Z1421 90),Z5437,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u126 Z2382 126),Z7201,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3645⟩,⟨⟨(R u7 Z720 7),(R Z4923 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,Z5564,Z1724,Z1724⟩,⟨Z2613,(R Z7459 u52 52),Z2613,Z2613⟩,Z3875⟩,⟨⟨Z961,(R Z5029 u78 78),Z961,Z961⟩,⟨Z1914,Z5789,Z1914,Z1914⟩,⟨Z2831,(R (R Z7727 u44 44) u108 108),Z2831,Z2831⟩,(R Z4158 u84 84)⟩,⟨⟨(R u71 Z1167 71),(R Z5170 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,(R (R Z6859 u44 44) u108 108),Z2069,Z2069⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z4464⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22909 ok22909)
