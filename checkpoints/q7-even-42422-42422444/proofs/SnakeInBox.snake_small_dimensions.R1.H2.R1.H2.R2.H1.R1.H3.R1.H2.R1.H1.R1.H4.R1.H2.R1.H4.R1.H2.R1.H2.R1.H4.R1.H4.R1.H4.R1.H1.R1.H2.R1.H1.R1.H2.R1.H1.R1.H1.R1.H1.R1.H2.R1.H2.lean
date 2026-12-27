import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35280 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033491552) (lf 7674737340853250474026) (lf 90117)) (node (lf 12013887651) (lf 9371810766343270563868) (lf 12013887651) (lf 12013887651)) (node (lf 5704884293) (lf 7896161338824648720460) (lf 5704884293) (lf 5704884293)) (node (lf 62129454227497) (lf 7231817306008113594376) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 221195) (lf 102263910252602) (lf 221195) (lf 221195)) (node (lf 7046766601) (lf 810742498040643628) (lf 7046766601) (lf 7046766601)) (node (lf 44535388921869) (lf 139646433312858) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800679) (lf 5682263784414951669772) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027071633) (lf 11275157544) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 954862083894837300) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530389) (lf 137998776123414) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178785) (lf 7305793440084505690132) (lf 3178785) (lf 3178785))) (node (node (lf 837756402512576650) (lf 13690945612) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 100617327796375) (lf 1008906378935009334) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025162959) (lf 1130522265537675312) (lf 123710025162959) (lf 123710025162959)) (node (lf 3514795) (lf 8560226083593100328986) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138823) (lf 837755301926486044) (lf 1044942872669356094) (lf 1138823)) (node (lf 125906229436579) (lf 774711500924616744) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1008918473562914892) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 1071946880394756104) (lf 15906676909) (lf 15906676909))) (node (node (lf 112711552835717) (lf 1008918475777507404) (lf 112711552835717) (lf 112711552835717)) (node (lf 1044931881915941000) (lf 7822284272944942678060) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1062963875027648652) (lf 1130488177992351752) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1900760) (lf 7231799293808627335180) (lf 1900760) (lf 1900760))) (node (node (lf 12013756563) (lf 100067638165556) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 1026919677932896308) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610110881991) (lf 1130517866014703642) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162411) (lf 6125057705276382412822) (lf 3162411) (lf 3162411))) (node (node (lf 87971467526284) (lf 14362132566) (lf 87971467526284) (lf 87971467526284)) (node (lf 171528109342760) (lf 8855301948771138011194) (lf 171528109342760) (lf 171528109342760)) (node (lf 12986944728738332016672) (lf 1130514570432561222) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375473) (lf 747687702258040868) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1409392645) (lf 94567328858156) (lf 7969885260326791331908) (lf 1409392645)) (node (lf 30239321546787) (lf 837761895707918376) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436399625) (lf 1008922871877861460) (lf 5436399625) (lf 5436399625)) (node (lf 1657386792259289136) (lf 8191147077034557440008) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1302673) (lf 139647305891942) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 94564845830188) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 1130485979237498892) (lf 16040714439) (lf 16040714439)) (node (lf 3227907) (lf 7674611223571009454092) (lf 3227907) (lf 3227907))) (node (node (lf 954862087519248530) (lf 116560447045686) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8855301943827497287824) (lf 8265006136212335362102) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6510288983) (lf 1130494776941264932) (lf 6510288983) (lf 6510288983)) (node (lf 3522869) (lf 999881586957074454) (lf 3522869) (lf 3522869))) (node (node (lf 14966579355) (lf 15301689444) (lf 14966579355) (lf 14966579355)) (node (lf 69823216705591) (lf 8855446063959214129210) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 138004683014238) (lf 1876069) (lf 1876069)) (node (lf 3359103) (lf 8191237164420267802660) (lf 3359103) (lf 3359103)))) (node (node (node (lf 319495) (lf 864791188308672523) (lf 1071967775276744774) (lf 319495)) (node (lf 2751782949) (lf 963862685274521640) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 8855446079352376918102) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 7674737322161552801800) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 10469818396) (lf 3288473613) (lf 3288473613)) (node (lf 130304007577741) (lf 819754094268170292) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080978823360118928) (lf 1130491477332590612) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3162383) (lf 693635710636474388) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 12483084346) (lf 1269787) (lf 1269787)) (node (lf 6863008549520194945170) (lf 954863183674900534) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 794709) (lf 138004682555430) (lf 794709) (lf 794709)) (node (lf 3342661) (lf 7305631313796454940698) (lf 3342661) (lf 3342661))) (node (node (lf 864779649745649808) (lf 7084369465202851627036) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953452704) (lf 8265105220901695832128) (lf 12953452704) (lf 12953452704)) (node (lf 1062977070778040484) (lf 666607515802435592) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 12214919222) (lf 909818389160509478) (lf 12214919222) (lf 12214919222))))) (node (node (node (node (lf 155659) (lf 15301640203) (lf 972874282441359408) (lf 155659)) (node (lf 29140078370853) (lf 954848888949997596) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289283) (lf 954875278034370636) (lf 117111747289283) (lf 117111747289283)) (node (lf 132506789388457) (lf 7231844327605877866504) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1269899) (lf 102263641948218) (lf 1269899) (lf 1269899)) (node (lf 128104447402149) (lf 7822239236948668891180) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323595) (lf 8855464099248444571744) (lf 130306155323595) (lf 130306155323595)) (node (lf 7986798647) (lf 6272559594774731063308) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 100067101294636) (lf 1543675923) (lf 1543675923)) (node (lf 1071953480082866342) (lf 963869282344288308) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 117112082825364) (lf 1130522263792844822) (lf 117112082825364) (lf 117112082825364)) (node (lf 3293473) (lf 8191237155624174780436) (lf 3293473) (lf 3293473))) (node (node (lf 15944730714125) (lf 139651667968076) (lf 15944730714125) (lf 15944730714125)) (node (lf 135252212596886) (lf 1026920777712959542) (lf 135252212596886) (lf 135252212596886)) (node (lf 140202699579599) (lf 138001997414462) (lf 140202699579599) (lf 140202699579599)) (node (lf 3457381) (lf 7305658338692754096160) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204363) (lf 819747500486737960) (lf 999907975236206654) (lf 1204363)) (node (lf 125905424130181) (lf 7822230227550390878248) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768159698950) (lf 1026932872072429644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203907735727) (lf 7305658325498614562824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7527046280383705464964) (lf 1008922874092453972) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831877675) (lf 7822338316140471222316) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 1130496974085505032) (lf 6376005711) (lf 6376005711)) (node (lf 2048236) (lf 693631312589963276) (lf 2048236) (lf 2048236))) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 7084387493895012302902) (lf 106114751766697) (lf 106114751766697)) (node (lf 135804250415255) (lf 138004682457114) (lf 135804250415255) (lf 135804250415255)) (node (lf 3375405) (lf 7305658333195195957270) (lf 3375405) (lf 3375405))) (node (node (lf 4228128799) (lf 15033172058) (lf 4228128799) (lf 4228128799)) (node (lf 1414164371814629418) (lf 8412670162993851039802) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709622460577) (lf 138004682817606) (lf 123709622460577) (lf 123709622460577)) (node (lf 3482023) (lf 8560036937906308562980) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 1144008872681259052) (lf 7674755369545411149892) (lf 9463472261)) (node (lf 88859811120685952419553286) (lf 864783494277496872) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973352517) (lf 116555346919508) (lf 5973352517) (lf 5973352517)) (node (lf 132507191877809) (lf 936823494652968968) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1433739) (lf 92369446043676) (lf 1433739) (lf 1433739)) (node (lf 26941055082509) (lf 8412724198492798189612) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192783) (lf 1130494775330652172) (lf 62128917192783) (lf 62128917192783)) (node (lf 3318163) (lf 999876089398935564) (lf 3318163) (lf 3318163))) (node (node (lf 10256632915856606773254) (lf 125356540198966) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3959857203) (lf 9371810780636921724982) (lf 3959857203) (lf 3959857203)) (node (lf 15101272279) (lf 1130514568150859812) (lf 15101272279) (lf 15101272279)) (node (lf 3309881) (lf 7674728322658879438870) (lf 3309881) (lf 3309881))) (node (node (lf 53330676293661) (lf 16107044966) (lf 53330676293661) (lf 53330676293661)) (node (lf 96114251527134608856891422) (lf 1144016568390074426) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 13134550210374361710628) (lf 5903588682303826657288) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3473791) (lf 7969885242734605287460) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1368199) (lf 100064886997046) (lf 1071971073811677254) (lf 1368199)) (node (lf 26940786663433) (lf 1080956277062582312) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829979607107) (lf 1026943867054456922) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056439) (lf 1071965572092706824) (lf 2056439) (lf 2056439))) (node (node (lf 5435957257) (lf 94569274638376) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907596) (lf 837768492777685044) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 1130500273425743892) (lf 5839167571) (lf 5839167571)) (node (lf 3293455) (lf 1071941383641841684) (lf 3293455) (lf 3293455))) (node (node (lf 50031738724379) (lf 112163071557696) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387137825643986964) (lf 8265105215404137693238) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 696349) (lf 1130512369530224682) (lf 696349) (lf 696349)) (node (lf 3162443) (lf 747682204699901978) (lf 3162443) (lf 3162443))) (node (node (lf 1008911880453062800) (lf 8412535038512355262492) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13356277955) (lf 105560230543424) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 7674512142180183867400) (lf 57731273252903) (lf 57731273252903)) (node (lf 12886007872) (lf 130853024284710) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 548883) (lf 1138790) (lf 7969876242132420296752) (lf 548883)) (node (lf 55528894341157) (lf 1008892084881145884) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 963882476483821644) (lf 117111747289221) (lf 117111747289221)) (node (lf 58830516477995) (lf 6493992579054663139336) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 24740152582149) (lf 963875882702389312) (lf 24740152582149) (lf 24740152582149)) (node (lf 97318121808009) (lf 8412535047308448284716) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323589) (lf 1144037459111002208) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023607) (lf 7305577262904345001996) (lf 2023607) (lf 2023607))) (node (node (lf 5570256915) (lf 117659287601196) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446957) (lf 1008905279020679220) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721031) (lf 1130493676758532122) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309861) (lf 7674755343157132083220) (lf 3309861) (lf 3309861))) (node (node (lf 88521223397525) (lf 125358553464916) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362526773) (lf 1144014369366818870) (lf 4362526773) (lf 4362526773)) (node (lf 1144037465621446814) (lf 138003608223806) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3408231) (lf 972865486348337184) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597587) (lf 92368305602600) (lf 999913472794427454) (lf 1597587)) (node (lf 125906229436549) (lf 7084369471799921393704) (lf 125906229436549) (lf 125906229436549)) (node (lf 117661570228358) (lf 8855401042256591503444) (lf 117661570228358) (lf 117661570228358)) (node (lf 1144046262788145326) (lf 1071947979906400264) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 647185) (lf 123154631229530) (lf 647185) (lf 647185)) (node (lf 90068884532267569981440010) (lf 8265096202707324796972) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 1130512367248523272) (lf 14027448523) (lf 14027448523)) (node (lf 1720444884563509310) (lf 6051252709085342334988) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117108525670547) (lf 125356405981236) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 837769592289312822) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798002144061571270) (lf 1130500274231050272) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178801) (lf 8560036930209727168534) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 16107044954) (lf 6375596059) (lf 6375596059)) (node (lf 137451504287914) (lf 9371909862027747311674) (lf 137451504287914) (lf 137451504287914)) (node (lf 1013431976446263456) (lf 138004682850378) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424627) (lf 7305703376888051138596) (lf 3424627) (lf 3424627)))) (node (node (node (lf 10000375941) (lf 963869285632622644) (lf 8560226106682844512324) (lf 10000375941)) (node (lf 100617059360931) (lf 8265060171711282511912) (lf 100617059360931) (lf 100617059360931)) (node (lf 5973254153) (lf 9372026969911710318676) (lf 5973254153) (lf 5973254153)) (node (lf 132506789224625) (lf 130851011018760) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1695879) (lf 102265050841116) (lf 1695879) (lf 1695879)) (node (lf 1351106279510409228) (lf 9371954890327439704108) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085573325) (lf 1130512367516958732) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227913) (lf 5682272796012252938260) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279781031942) (lf 139650191573046) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550840499) (lf 8265060179407863906358) (lf 12550840499) (lf 12550840499)) (node (lf 6376087627) (lf 138004682539044) (lf 6376087627) (lf 6376087627)) (node (lf 3473723) (lf 8191246163922941165590) (lf 3473723) (lf 3473723))) (node (node (lf 10625756967207516225552) (lf 139654083887216) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4362592305) (lf 7896161332227578953792) (lf 4362592305) (lf 4362592305)) (node (lf 128108474425541) (lf 7231754255613330292744) (lf 128108474425541) (lf 128108474425541)) (node (lf 10470121500) (lf 1071950180942954534) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 9740061023700435124228) (lf 100064887095350) (lf 8560289158177139441734) (lf 9740061023700435124228)) (node (lf 57727112241161) (lf 9371954888128416448552) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455107) (lf 1144037459110920282) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 8191291192222633558024) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 105564391079976) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 8265006135112823734324) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1130525562193559572) (lf 14295916739) (lf 14295916739)) (node (lf 3162391) (lf 7231844334202947633172) (lf 3162391) (lf 3162391))) (node (node (lf 85232590957989897410068490) (lf 123158187999296) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 99517749035156) (lf 9371909859828724056118) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332690034775) (lf 1130525563669954602) (lf 53332690034775) (lf 53332690034775)) (node (lf 3408215) (lf 765696603209416730) (lf 3408215) (lf 3408215))) (node (node (lf 2886000675) (lf 7527109337371195686940) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1008911876493148224) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238713586106406) (lf 6124994647185017716744) (lf 13208400238713586106406) (lf 13208400238713586106406)) (node (lf 13691347020) (lf 7674737338654227218470) (lf 13691347020) (lf 13691347020))))) (node (node (node (node (lf 1138821) (lf 16107266160) (lf 891820483057057854) (lf 1138821)) (node (lf 99517145063587) (lf 1080949679992815644) (lf 99517145063587) (lf 99517145063587)) (node (lf 954875284410613892) (lf 112157031874636) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175177957) (lf 7674584199774221926408) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000834017446539126980612) (lf 1144019866924613643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792726454291169416) (lf 7084387488397454164012) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062963875027697860) (lf 131948912394342) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577798361) (lf 8191020978444014092300) (lf 16577798361) (lf 16577798361))) (node (node (lf 14161191059) (lf 11543560236) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 8412724202890844700724) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151174) (lf 137999044558874) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227943) (lf 8191048005539336503318) (lf 3227943) (lf 3227943))) (node (node (lf 720662262378037388) (lf 139652204838996) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1405158271735988264) (lf 864793389076840506) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1843297) (lf 1130517868833275972) (lf 1843297) (lf 1843297)) (node (lf 3391851) (lf 7674737335355692335136) (lf 3391851) (lf 3391851)))) (node (node (node (lf 872488965) (lf 1144006673658003496) (lf 130856379940926) (lf 872488965)) (node (lf 8412526037914533249156) (lf 8412535045109425029160) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047012421) (lf 116555346821204) (lf 7047012421) (lf 7047012421)) (node (lf 62129454063665) (lf 7231916385199915925512) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 647215) (lf 1144037459983581280) (lf 647215) (lf 647215)) (node (lf 783720904639398026) (lf 9371900847131911159852) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 1130525561388253192) (lf 13893198023) (lf 13893198023)) (node (lf 140204511772894) (lf 7305631306099873546252) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 117110136348821) (lf 139650057355316) (lf 117110136348821) (lf 117110136348821)) (node (lf 7084346957107568115856) (lf 7527136373262611120182) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 9076798002144061472918) (lf 1130517866417356832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3309873) (lf 882787994900611094) (lf 3309873) (lf 3309873))) (node (node (lf 10805829787) (lf 15033253984) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244535) (lf 1080966172667232314) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181492323) (lf 138004682899536) (lf 7181492323) (lf 7181492323)) (node (lf 3449251) (lf 972867685371592740) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 1080962875944468532) (lf 1071975471724036164) (lf 13221666949)) (node (lf 819750800968704134) (lf 8265096200508301541416) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7047094281) (lf 1080981565830021206) (lf 7047094281) (lf 7047094281)) (node (lf 1085498367650955440) (lf 7969876220142187741192) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7600842271574581133446) (lf 117658213859356) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 95119232770189) (lf 1144008871808647212) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579089) (lf 1130525561656688652) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195149) (lf 1071939184618553364) (lf 3195149) (lf 3195149))) (node (node (lf 963857191810515078) (lf 117660227125306) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12282388643) (lf 954863182601158710) (lf 12282388643) (lf 12282388643)) (node (lf 794715) (lf 1130512369261789222) (lf 794715) (lf 794715)) (node (lf 3277119) (lf 6125039693076896153626) (lf 3277119) (lf 3277119))) (node (node (lf 106113677893777) (lf 6715425576528734748700) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953452704) (lf 954868681233039424) (lf 12953452704) (lf 12953452704)) (node (lf 130307766132901) (lf 5534689829625983565832) (lf 130307766132901) (lf 130307766132901)) (node (lf 11543830572) (lf 7674638259462424887334) (lf 11543830572) (lf 11543830572)))) (node (node (node (lf 92368171745412) (lf 864793387331960839) (lf 8191327260602071187536) (lf 92368171745412)) (node (lf 2751766537) (lf 7896017206044386557996) (lf 2751766537) (lf 2751766537)) (node (lf 113263322349706) (lf 1144039658134208602) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859763) (lf 8560262102494514708488) (lf 1859763) (lf 1859763))) (node (node (lf 10805715081) (lf 11275026472) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 7896161325630509187124) (lf 4228243499) (lf 4228243499)) (node (lf 963886882651390098) (lf 1130493676490096662) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3195163) (lf 7231862348601457147924) (lf 3195163) (lf 3195163))) (node (node (lf 6862900449933387776138) (lf 131954281152576) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228309015) (lf 100062672404534) (lf 4228309015) (lf 4228309015)) (node (lf 69825364451415) (lf 1130511270421233712) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211615) (lf 7674728324857902694426) (lf 3211615) (lf 3211615))) (node (node (lf 15235063971) (lf 9371783744745506291740) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 9371972915721065496640) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498665) (lf 7305586267904576503816) (lf 57731273498665) (lf 57731273498665)) (node (lf 14362435670) (lf 891806189405847594) (lf 14362435670) (lf 14362435670)))))) (node (node (node (node (node (lf 155653) (lf 15033171979) (lf 1071965574374408234) (lf 155653)) (node (lf 15235113123) (lf 7822338307344378200092) (lf 15235113123) (lf 15235113123)) (node (lf 6778626117) (lf 954875277229064268) (lf 6778626117) (lf 6778626117)) (node (lf 7047258153) (lf 7674539163777948139528) (lf 7047258153) (lf 7047258153))) (node (node (lf 352267) (lf 1008908580441292858) (lf 352267) (lf 352267)) (node (lf 89464347790445215167578120) (lf 9371756731943835041836) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 42336231399437) (lf 1144046255204073562) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800663) (lf 5903624713299868942348) (lf 8523800663) (lf 8523800663))) (node (node (lf 14027202705) (lf 131952670539816) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 954862084163272756) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 1130512368188047382) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211553) (lf 7453367392674450538516) (lf 3211553) (lf 3211553))) (node (node (lf 1286173) (lf 123158993305676) (lf 1286173) (lf 1286173)) (node (lf 135801968320663) (lf 1008906379203444790) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202833862871) (lf 1130525564072607792) (lf 140202833862871) (lf 140202833862871)) (node (lf 3375461) (lf 8560289133987883630618) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204359) (lf 85771235967004) (lf 130855037599806) (lf 1204359)) (node (lf 99517413531813) (lf 8264916056523206393896) (lf 99517413531813) (lf 99517413531813)) (node (lf 6912925767) (lf 1008918473831350348) (lf 6912925767) (lf 6912925767)) (node (lf 15906480301) (lf 6494001586253917896712) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552966797) (lf 1008918476045942860) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 864785692495446060) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1130491476527284232) (lf 1695823) (lf 1695823)) (node (lf 2089211) (lf 6051225687487578062860) (lf 2089211) (lf 2089211))) (node (node (lf 14161240211) (lf 102266661453876) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783081) (lf 9371972909123995729972) (lf 106114751783081) (lf 106114751783081)) (node (lf 122610110881943) (lf 1130522264061280282) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195179) (lf 738672806421889046) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 14362165334) (lf 1302559) (lf 1302559)) (node (lf 171528109326376) (lf 918836584605384762) (lf 171528109326376) (lf 171528109326376)) (node (lf 123710025179345) (lf 1130517868967493702) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408241) (lf 7231871364596804927524) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483134469) (lf 94567328956460) (lf 8191246189211708604484) (lf 2483134469)) (node (lf 56628540153895) (lf 8264979106917989695528) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047159879) (lf 9371954912317672259668) (lf 7047159879) (lf 7047159879)) (node (lf 132507192107241) (lf 8560081958509419560968) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1433745) (lf 131950724382826) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 94565114265644) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 1130488178260787212) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 792710504392294412) (lf 3252619) (lf 3252619))) (node (node (lf 954862087049461892) (lf 117659958689846) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8855301943827363070096) (lf 8412580088802280210486) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6510288981) (lf 1130496975964553252) (lf 6510288981) (lf 6510288981)) (node (lf 3178809) (lf 1044917583901868054) (lf 3178809) (lf 3178809))) (node (node (lf 14966579351) (lf 131956697071716) (lf 14966579351) (lf 14966579351)) (node (lf 69823216705583) (lf 9371972912422530613306) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 138004683096168) (lf 57731139018789) (lf 57731139018789)) (node (lf 3383707) (lf 8560172045895129923620) (lf 3383707) (lf 3383707)))) (node (node (node (lf 581639) (lf 864791193341919286) (lf 7969930297422576746566) (lf 581639)) (node (lf 22542605918217) (lf 8265105207707556298792) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829040083011) (lf 8855464093750886432854) (lf 58829040083011) (lf 58829040083011)) (node (lf 811059) (lf 7969885227341442498568) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 10469851164) (lf 5435957261) (lf 5435957261)) (node (lf 130303739076749) (lf 8264961099116549947444) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670224) (lf 1130493676355878932) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3211535) (lf 7231817312605183361044) (lf 3211535) (lf 3211535))) (node (node (lf 32437673631771) (lf 12483117114) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 8855392018564662329398) (lf 1482805) (lf 1482805)) (node (lf 794701) (lf 1130500274902138922) (lf 794701) (lf 794701)) (node (lf 3227975) (lf 7674566195271317061658) (lf 3227975) (lf 3227975))) (node (node (lf 1008894837821505680) (lf 7527091322972686172188) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1597507) (lf 9371909865326282195008) (lf 1597507) (lf 1597507)) (node (lf 1044961022799544484) (lf 7231790284410349322248) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 12214255627) (lf 972868784883220518) (lf 12214255627) (lf 12214255627))))) (node (node (node (node (lf 286731) (lf 15301959780) (lf 999895880608235568) (lf 286731)) (node (lf 55528357437477) (lf 8265096193911231774748) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907840311491) (lf 954875278302806092) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638241449) (lf 7305631303900850290696) (lf 15638241449) (lf 15638241449))) (node (node (lf 1400971) (lf 102263910383674) (lf 1400971) (lf 1400971)) (node (lf 97318121824393) (lf 7896026213243641315372) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082829) (lf 9371972933313251541088) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986667575) (lf 6493920523659648335884) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 105564659515436) (lf 1812111379) (lf 1812111379)) (node (lf 1450033) (lf 8412679166894570913844) (lf 1450033) (lf 1450033)) (node (lf 118761551593620) (lf 1130525562327777302) (lf 118761551593620) (lf 118761551593620)) (node (lf 3195173) (lf 7674737328758622568468) (lf 3195173) (lf 3195173))) (node (node (lf 1946378253) (lf 117661971955796) (lf 1946378253) (lf 1946378253)) (node (lf 1107986125593821334) (lf 9371972910223507357750) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 140202699579551) (lf 138002265882686) (lf 140202699579551) (lf 140202699579551)) (node (lf 3506533) (lf 7969741125347505913888) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335435) (lf 837761898996252712) (lf 1044943972181000254) (lf 1335435)) (node (lf 99517413499013) (lf 810740297943646248) (lf 99517413499013) (lf 99517413499013)) (node (lf 963883583311200390) (lf 963886874530332756) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139654084813006) (lf 7674593206973476683784) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 7527046286980775231620) (lf 1008923970718318603) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 58827831894059) (lf 918828888023990316) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 1130500272620437512) (lf 5302214727) (lf 5302214727)) (node (lf 2089087) (lf 7231817308207136849932) (lf 2089087) (lf 2089087))) (node (node (lf 10182836931262867980292) (lf 117659824472116) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030833321) (lf 7527109351664846848054) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976631495) (lf 1130493677161185312) (lf 122609976631495) (lf 122609976631495)) (node (lf 3391789) (lf 7453232285785140805654) (lf 3391789) (lf 3391789))) (node (node (lf 6375612447) (lf 15301640282) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814629402) (lf 8855392020763685584954) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709958062288) (lf 1130517869235929162) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506545) (lf 1071947981785448484) (lf 3506545) (lf 3506545)))) (node (node (node (lf 10000343173) (lf 819754097288069172) (lf 8560199085085080240196) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 9371810772940340330536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047094341) (lf 1144030862041202772) (lf 7047094341) (lf 7047094341)) (node (lf 132507057856721) (lf 972852292208803848) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1695883) (lf 94568469331996) (lf 1695883) (lf 1695883)) (node (lf 1351106279510458404) (lf 1008900881376870444) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7583965261) (lf 1130496974353940492) (lf 7583965261) (lf 7583965261)) (node (lf 3482023) (lf 130851279454220) (lf 3482023) (lf 3482023))) (node (node (lf 10256777031044682629126) (lf 12214648886) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3959873587) (lf 7822338321638029361206) (lf 3959873587) (lf 3959873587)) (node (lf 15101272277) (lf 1130517866685792292) (lf 15101272277) (lf 15101272277)) (node (lf 3359035) (lf 1071964473520586774) (lf 3359035) (lf 3359035))) (node (node (lf 10625612834976808796176) (lf 17046683750) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 96114251527134608588390430) (lf 7822338327135587500096) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1603336999258325028) (lf 6051162634893771505672) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3506559) (lf 8191246171619522560036) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1630343) (lf 1026920779659116598) (lf 8191327255104513048646) (lf 1630343)) (node (lf 57727649128487) (lf 8412724196293774934056) (lf 57727649128487) (lf 57727649128487)) (node (lf 99739700883462732043010058) (lf 123152148201562) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 7674755336560062316552) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 98967321215016) (lf 3288604689) (lf 3288604689)) (node (lf 1062944631225090188) (lf 837768493851426868) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 137998641905684) (lf 6107603027) (lf 6107603027)) (node (lf 3178773) (lf 6051252713483388846100) (lf 3178773) (lf 3178773))) (node (node (lf 85231410240267290920763402) (lf 116561118134336) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 99517816152213) (lf 8412679167994082541622) (lf 99517816152213) (lf 99517816152213)) (node (lf 630813) (lf 1130514568553513002) (lf 630813) (lf 630813)) (node (lf 3195211) (lf 7305658335394219212826) (lf 3195211) (lf 3195211))) (node (node (lf 1335331) (lf 819740900933943324) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1080969471202115648) (lf 13624713411) (lf 13624713411)) (node (lf 13208400238713586335814) (lf 8191020976244990836744) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 12885426187) (lf 7305793449980110340134) (lf 12885426187) (lf 12885426187))))) (node (node (node (node (lf 548899) (lf 1106026) (lf 7674737344151785357360) (lf 548899)) (node (lf 88253503491431971867082756) (lf 1026906483659063324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311429) (lf 8265105227498765598796) (lf 125907840311429) (lf 125907840311429)) (node (lf 199018786078794) (lf 738665109840494600) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 42334217805837) (lf 105562445135936) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104984289445) (lf 819749697026965548) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724033677) (lf 9372026976508780085344) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114783959) (lf 7453151215494289850380) (lf 17114783959) (lf 17114783959))) (node (node (lf 10134659219) (lf 11543461932) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 98963160776756) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232775720983) (lf 1130494776270176282) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326245) (lf 5903651740395191353366) (lf 3326245) (lf 3326245))) (node (node (lf 88521223397517) (lf 14227914836) (lf 88521223397517) (lf 88521223397517)) (node (lf 3691421737) (lf 7527136375461634375738) (lf 3691421737) (lf 3691421737)) (node (lf 1144037465621381278) (lf 138004279394366) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3424615) (lf 1044923081460006944) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597603) (lf 1026913083346157608) (lf 1044949469739221054) (lf 1597603)) (node (lf 6641602578041397330052) (lf 7527091329569755938856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 963883583311200390) (lf 1008922871206723668) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1144046262788145326) (lf 7674611221371986198536) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 385035) (lf 9329000538) (lf 385035) (lf 385035)) (node (lf 102815948431523) (lf 8412670155297269645356) (lf 102815948431523) (lf 102815948431523)) (node (lf 14027448519) (lf 1130514566271811592) (lf 14027448519) (lf 14027448519)) (node (lf 210015244501054) (lf 6272613637970259607564) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 117110136283283) (lf 12080431156) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751733905) (lf 8412553067204515938358) (lf 106114751733905) (lf 106114751733905)) (node (lf 8191327264458147414166) (lf 137999447212064) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211569) (lf 7231916392896497319958) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 17046683738) (lf 4228112407) (lf 4228112407)) (node (lf 137451504287898) (lf 1008908577555562554) (lf 137451504287898) (lf 137451504287898)) (node (lf 123709555343520) (lf 1130522267685158992) (lf 123709555343520) (lf 123709555343520)) (node (lf 3506547) (lf 7674638258362913259556) (lf 3506547) (lf 3506547)))) (node (node (node (lf 11074117765) (lf 98965375369268) (lf 1071971073677459524) (lf 11074117765)) (node (lf 6715398561535624495238) (lf 8412634124301227360296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7046995977) (lf 1008923970718351446) (lf 7046995977) (lf 7046995977)) (node (lf 1085498367919587536) (lf 7305793433487435923464) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1433759) (lf 105563585773596) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 1026915280154820652) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353743) (lf 1130514566540247052) (lf 132506252353743) (lf 132506252353743)) (node (lf 3260681) (lf 6124994653782087483412) (lf 3260681) (lf 3260681))) (node (node (lf 118209782145171) (lf 105565599039546) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170915) (lf 8412634131997808754742) (lf 12148170915) (lf 12148170915)) (node (lf 6376087579) (lf 1130496976098770982) (lf 6376087579) (lf 6376087579)) (node (lf 3522875) (lf 1071971070590451734) (lf 3522875) (lf 3522875))) (node (node (lf 106113677910173) (lf 756690505345335324) (lf 106113677910173) (lf 106113677910173)) (node (lf 4362592289) (lf 954868680159297600) (lf 4362592289) (lf 4362592289)) (node (lf 128108474425509) (lf 7305541231908302716936) (lf 128108474425509) (lf 128108474425509)) (node (lf 11275395112) (lf 792724798043455526) (lf 11275395112) (lf 11275395112)))) (node (node (node (lf 756683911430455428) (lf 100064887128118) (lf 1071978770393186374) (lf 756683911430455428)) (node (lf 3288670245) (lf 1026913080863129640) (lf 3288670245) (lf 3288670245)) (node (lf 927853687049044106) (lf 125351171489882) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 8560226073697495678984) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 112161460944936) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 7822338320538517733428) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 138004682407956) (lf 14295916691) (lf 14295916691)) (node (lf 3227927) (lf 7305631310497920057364) (lf 3227927) (lf 3227927))) (node (node (lf 87421711769747) (lf 125357211287616) (lf 87421711769747) (lf 87421711769747)) (node (lf 12148048020) (lf 1008906378532306998) (lf 12148048020) (lf 12148048020)) (node (lf 69825498701915) (lf 1130531061228175402) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424599) (lf 891797393312825370) (lf 3424599) (lf 3424599))) (node (node (lf 11208532131) (lf 837755298638151708) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1008911876761583680) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 6493929528659879837704) (lf 1908841) (lf 1908841)) (node (lf 14228185172) (lf 8191246172719034187814) (lf 14228185172) (lf 14228185172))))) (node (node (node (node (lf 1204357) (lf 17046757502) (lf 936856480001851454) (lf 1204357)) (node (lf 125905424130211) (lf 1008892085552283676) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026932878448541828) (lf 112157300310092) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175177933) (lf 7969732104954111623176) (lf 16175177933) (lf 16175177933))) (node (node (lf 112710479126669) (lf 1144019867797536832) (lf 112710479126669) (lf 112710479126669)) (node (lf 1044931881915957412) (lf 7527109346167288709164) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 936861435992506508) (lf 1130480481410842632) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2015464) (lf 8559955859918876213260) (lf 2015464) (lf 2015464))) (node (node (lf 10403111059) (lf 11543593004) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 1008905279691817012) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511432038389123694614) (lf 1130511268944838682) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3260711) (lf 6051252714582900473878) (lf 3260711) (lf 3260711))) (node (node (lf 87971467575444) (lf 14362034262) (lf 87971467575444) (lf 87971467575444)) (node (lf 1405158271735988264) (lf 8412580091001303466042) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 53332689952801) (lf 1130522266879852612) (lf 53332689952801) (lf 53332689952801)) (node (lf 3441003) (lf 8191246169420499304480) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409359877) (lf 837764092583575559) (lf 130856782643262) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 819747498003709992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4765294601) (lf 1080980466318393428) (lf 4765294601) (lf 4765294601)) (node (lf 202317723664464) (lf 7305703361494888349704) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 81605370723245044590002182) (lf 1080989264223535204) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837765199746654346) (lf 8265105209906579554348) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14966972619) (lf 1130531058946473992) (lf 14966972619) (lf 14966972619)) (node (lf 140204511707358) (lf 7674566187574735667212) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 117110136283269) (lf 102266795671606) (lf 117110136283269) (lf 117110136283269)) (node (lf 8855301943827497320616) (lf 7822284278442500816950) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 9076798001593970114710) (lf 1130525562998865952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391797) (lf 891795194289569814) (lf 3391797) (lf 3391797))) (node (node (lf 10805829783) (lf 131956428636256) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956091) (lf 1144016568389943354) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789635) (lf 1130531064315183192) (lf 15369789635) (lf 15369789635)) (node (lf 3187075) (lf 130852890066980) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 1144013270727770164) (lf 8560289157077627813956) (lf 13221798021)) (node (lf 819750800901554310) (lf 8412670153098246389800) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7047159817) (lf 1144031961552732246) (lf 7047159817) (lf 7047159817)) (node (lf 1085497268139327664) (lf 8191237149027105013768) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1187857) (lf 10469720092) (lf 1187857) (lf 1187857)) (node (lf 130303739125925) (lf 1080958476085968940) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353681) (lf 138004682342412) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244301) (lf 6051225691885624573972) (lf 3244301) (lf 3244301))) (node (node (lf 963870385950048390) (lf 12482986042) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12282388627) (lf 8265096208204882935862) (lf 12282388627) (lf 12282388627)) (node (lf 745557) (lf 1130514568285077542) (lf 745557) (lf 745557)) (node (lf 3309887) (lf 6272613645666841002010) (lf 3309887) (lf 3309887))) (node (node (lf 123705863938193) (lf 810733700873879580) (lf 123705863938193) (lf 123705863938193)) (node (lf 1581232) (lf 8855392024062220468288) (lf 1581232) (lf 1581232)) (node (lf 128108474179749) (lf 5682263782215928414216) (lf 128108474179749) (lf 128108474179749)) (node (lf 12080701492) (lf 7969786164642314584102) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 92368641532038) (lf 864793387331960843) (lf 8560262142076933308496) (lf 92368641532038)) (node (lf 7046766629) (lf 810742496966901804) (lf 7046766629) (lf 7046766629)) (node (lf 1679437) (lf 7114375258) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 1071975467697504264) (lf 1728691) (lf 1728691))) (node (node (lf 11879456905) (lf 123156577386536) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 954862083089530932) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 1130494776001740822) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 7969732111551181389844) (lf 3244315) (lf 3244315))) (node (node (lf 711654513434574986) (lf 139650862661696) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 3691307031) (lf 1080963973643976758) (lf 3691307031) (lf 3691307031)) (node (lf 69825364418639) (lf 1130512369932877872) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277151) (lf 8560172040397571784730) (lf 3277151) (lf 3277151))) (node (node (lf 11476983971) (lf 864776896402423836) (lf 11476983971) (lf 11476983971)) (node (lf 8338874188302428700867) (lf 1080969471202213952) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584161895) (lf 7674521149379438624776) (lf 7584161895) (lf 7584161895)) (node (lf 1106010) (lf 999892582073352234) (lf 1106010) (lf 1106010)))))) (node (node (node (node (node (lf 286725) (lf 15033524320) (lf 891809487940730928) (lf 286725)) (node (lf 1351717) (lf 918820091930968092) (lf 1351717) (lf 1351717)) (node (lf 6778691653) (lf 8265096220299510841420) (lf 6778691653) (lf 6778691653)) (node (lf 7584161833) (lf 8559982879317617229832) (lf 7584161833) (lf 7584161833))) (node (node (lf 614411) (lf 1026922978950807610) (lf 614411) (lf 614411)) (node (lf 97318121824421) (lf 6863008545114027376684) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388872717) (lf 1026943867188707424) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800631) (lf 6051198665889813790732) (lf 8523800631) (lf 8523800631))) (node (node (lf 7674638256168252833928) (lf 139649252048936) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 8855392017465150701620) (lf 16040452267) (lf 16040452267)) (node (lf 118761551708356) (lf 1130514567211335702) (lf 118761551708356) (lf 118761551708356)) (node (lf 3244321) (lf 7674728321559367811092) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236565) (lf 125358016593996) (lf 18143888236565) (lf 18143888236565)) (node (lf 100617260679318) (lf 8855446061760190873654) (lf 100617260679318) (lf 100617260679318)) (node (lf 140202833862863) (lf 138004682637360) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391845) (lf 7305649331493499338784) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335431) (lf 1080949681804935196) (lf 936857579513495614) (lf 1335431)) (node (lf 99517145063557) (lf 774711501729923112) (lf 99517145063557) (lf 99517145063557)) (node (lf 56630687883331) (lf 8855446073854818779212) (lf 56630687883331) (lf 56630687883331)) (node (lf 1080994217999302828) (lf 747672309095251976) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 6346382602072256233604) (lf 1080976070084001868) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 32438747504683) (lf 864785693569187884) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465227) (lf 1130493675550572552) (lf 5436465227) (lf 5436465227)) (node (lf 2056379) (lf 6125012663782550487052) (lf 2056379) (lf 2056379))) (node (node (lf 7748434236364146507923) (lf 105565196386356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849705) (lf 1080962874132447284) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804250415303) (lf 1130525562596212762) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260715) (lf 7231862349700968775702) (lf 3260715) (lf 3260715))) (node (node (lf 2214846491) (lf 131955757547606) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 954865381624414266) (lf 1531963) (lf 1531963)) (node (lf 123710025179297) (lf 1130522267014070342) (lf 123710025179297) (lf 123710025179297)) (node (lf 3441009) (lf 7674593222366639472676) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630618117) (lf 94567328989228) (lf 8560181070686570725444) (lf 4630618117)) (node (lf 88858040197222780681601030) (lf 9371783751342576058408) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973270537) (lf 1026937270387376212) (lf 5973270537) (lf 5973270537)) (node (lf 132507192074449) (lf 882780298319216648) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1695889) (lf 139647305891946) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 1080958476085837868) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092566125297862) (lf 1130491476795719692) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3260675) (lf 7969786150348663422988) (lf 3260675) (lf 3260675))) (node (node (lf 954862087519248516) (lf 12214550582) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466419) (lf 864791190858891318) (lf 1466419) (lf 1466419)) (node (lf 123709622509781) (lf 1130500274499485732) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227961) (lf 130851950542870) (lf 3227961) (lf 3227961))) (node (node (lf 999887088878043286) (lf 139653278580836) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 69823216705567) (lf 1080966172667330618) (lf 69823216705567) (lf 69823216705567)) (node (lf 1603338648727339076) (lf 5460866824533992112136) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3408255) (lf 1071964474460110884) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1122439) (lf 918834388870463542) (lf 8191291226307494019142) (lf 1122439)) (node (lf 57727112241189) (lf 1008898681950912552) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829979623499) (lf 9371972927815693402198) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 8191246156226359771144) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 131951865233436) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 8412535051706494795828) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898653840) (lf 1130494775867523092) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3244303) (lf 7305604288900155785236) (lf 3244303) (lf 3244303))) (node (node (lf 32437539397651) (lf 131953878499386) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557187605) (lf 9371900852629469298742) (lf 3557187605) (lf 3557187605)) (node (lf 794653) (lf 138000118300714) (lf 794653) (lf 794653)) (node (lf 3293511) (lf 7231862351899992031258) (lf 3293511) (lf 3293511))) (node (node (lf 1008911880453079196) (lf 7822239228152575868956) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5033730115) (lf 1008911876090445888) (lf 5033730115) (lf 5033730115)) (node (lf 1062975421309026468) (lf 7305577260705321746440) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 12214951990) (lf 999890383050096678) (lf 12214951990) (lf 12214951990))))) (node (node (node (node (lf 548875) (lf 1106022) (lf 7305793455477668479024) (lf 548875)) (node (lf 55528894308389) (lf 954848889755303964) (lf 55528894308389) (lf 55528894308389)) (node (lf 125908377182403) (lf 8855392030659290234956) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175145129) (lf 7674566185375712411656) (lf 16175145129) (lf 16175145129))) (node (node (lf 1663115) (lf 1080966174479351866) (lf 1663115) (lf 1663115)) (node (lf 128104984289447) (lf 819749696221659180) (lf 128104984289447) (lf 128104984289447)) (node (lf 112713566560397) (lf 123152416686176) (lf 112713566560397) (lf 112713566560397)) (node (lf 2089207) (lf 666609714825691148) (lf 2089207) (lf 2089207))) (node (node (lf 1812127763) (lf 112161729380396) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605737) (lf 8855401024664405458996) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 138004682424342) (lf 1761367) (lf 1761367)) (node (lf 3227941) (lf 7969885233938512265236) (lf 3227941) (lf 3227941))) (node (node (lf 18143888187405) (lf 14227816532) (lf 18143888187405) (lf 18143888187405)) (node (lf 135252212498582) (lf 1080963973644075062) (lf 135252212498582) (lf 135252212498582)) (node (lf 1144037465621446862) (lf 138002668585022) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3539301) (lf 7969786161343779700768) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597579) (lf 864783496760524840) (lf 130855171833918) (lf 1597579)) (node (lf 125906229502117) (lf 8264952085320225423400) (lf 125906229502117) (lf 125906229502117)) (node (lf 113263053914246) (lf 8265105231896812109908) (lf 113263053914246) (lf 113263053914246)) (node (lf 139654084812974) (lf 7969741112153366380552) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 253969) (lf 117657073172566) (lf 253969) (lf 253969)) (node (lf 90067113590792198824411146) (lf 7896161321232462676012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 137997836599304) (lf 6375989323) (lf 6375989323)) (node (lf 210015244697694) (lf 7305604284502109274124) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 10182981046450943836164) (lf 12080332852) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 7822257256844736544822) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804653068487) (lf 1130494776672829472) (lf 135804653068487) (lf 135804653068487)) (node (lf 3440941) (lf 7969741119849947774998) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 835674) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814563866) (lf 9371900854828492554298) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123709958062240) (lf 1130522267282505802) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359091) (lf 792723698531827748) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074084997) (lf 819754097556504628) (lf 7969930296323065118788) (lf 11074084997)) (node (lf 100616656707747) (lf 7822338313941447966760) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436383241) (lf 1080980466318524500) (lf 5436383241) (lf 5436383241)) (node (lf 132507057856689) (lf 999873890375680008) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302663) (lf 98966515908636) (lf 1302663) (lf 1302663)) (node (lf 1351106279510458380) (lf 1008900881645305900) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7584096337) (lf 1130500272888872972) (lf 7584096337) (lf 7584096337)) (node (lf 3178761) (lf 7674728317161321299980) (lf 3178761) (lf 3178761))) (node (node (lf 10256777044238822162438) (lf 12214681654) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3959840787) (lf 7896125297933001785398) (lf 3959840787) (lf 3959840787)) (node (lf 123159866687700) (lf 1130525563267301412) (lf 123159866687700) (lf 123159866687700)) (node (lf 3391803) (lf 7674737329858134196246) (lf 3391803) (lf 3391803))) (node (node (lf 10625756950164884652048) (lf 16107044970) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 96114251522628260181950494) (lf 918839883140268096) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1603338648727093284) (lf 6124949611188743929864) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3539327) (lf 7969930278730879074340) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1122313) (lf 1026920779927552054) (lf 8560262136579375169606) (lf 1122313)) (node (lf 2751782921) (lf 1008898682622050344) (lf 2751782921) (lf 2751782921)) (node (lf 99740291179273090748661770) (lf 123152416637018) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023635) (lf 8560199052099731406856) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 100066832859176) (lf 5436088337) (lf 5436088337)) (node (lf 1062946280693858444) (lf 7822284277342989189172) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 1130512368053829652) (lf 6107619411) (lf 6107619411)) (node (lf 3195157) (lf 6272613642368306118676) (lf 3195157) (lf 3195157))) (node (node (lf 85232590831888008332066826) (lf 117660629778496) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12148162724) (lf 963870382661222454) (lf 12148162724) (lf 12148162724)) (node (lf 12839366270349736509468) (lf 1130517867088445482) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3473749) (lf 8191102050933888303130) (lf 3473749) (lf 3473749))) (node (node (lf 2617548835) (lf 9371765730346996776988) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1144019866924826688) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238713586335782) (lf 1071938084301602824) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 12886040640) (lf 7674728331454972461094) (lf 12886040640) (lf 12886040640))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107233392) (lf 7969885249331675054128) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 85768752807964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182341) (lf 1008918473160212556) (lf 125908377182341) (lf 125908377182341)) (node (lf 199018786078762) (lf 7231862342004387381256) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 80999653353768227677749252) (lf 105562445234240) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128104447385737) (lf 819749697295401004) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323533) (lf 1144039658134224996) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114783927) (lf 7674512144379207122956) (lf 17114783927) (lf 17114783927))) (node (node (lf 10403094675) (lf 123156845821996) (lf 10403094675) (lf 10403094675)) (node (lf 91880723694654925561987088) (lf 1080962874132348980) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106488855) (lf 1130496975293464602) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162407) (lf 6125012669280108625942) (lf 3162407) (lf 3162407))) (node (node (lf 86322065875085) (lf 14227947604) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362526761) (lf 7822284280641524072506) (lf 4362526761) (lf 4362526761)) (node (lf 9371954918370892693662) (lf 16846274622) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3457383) (lf 7305793446681575456800) (lf 3457383) (lf 3457383)))) (node (node (node (lf 7158066364012550996100) (lf 92368305700904) (lf 130855843004478) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 7822239234749645635624) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436399685) (lf 1026937269984641108) (lf 5436399685) (lf 5436399685)) (node (lf 139654017433774) (lf 1071950178929688584) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 385055) (lf 139647305891930) (lf 385055) (lf 385055)) (node (lf 102816082649251) (lf 954857686116761644) (lf 102816082649251) (lf 102816082649251)) (node (lf 14966989007) (lf 1130517864806744072) (lf 14966989007) (lf 14966989007)) (node (lf 1148555360443678942) (lf 720652910354235404) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 99516339626117) (lf 12080463924) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607913) (lf 837769593094619190) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076798002144061571222) (lf 1130512368859136032) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3244337) (lf 7305703369191469744150) (lf 3244337) (lf 3244337))) (node (node (lf 6375596055) (lf 125359358771296) (lf 6375596055) (lf 6375596055)) (node (lf 137451504222362) (lf 102261427224634) (lf 137451504222362) (lf 137451504222362)) (node (lf 6913040483) (lf 1130525566220091472) (lf 6913040483) (lf 6913040483)) (node (lf 3539315) (lf 7969786163542802956324) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13221601413) (lf 98965375467572) (lf 8191327254005001420868) (lf 13221601413)) (node (lf 783718705347707014) (lf 7896161319033439420456) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 7047159889) (lf 1026938369496268886) (lf 7047159889) (lf 7047159889)) (node (lf 1085498367919587504) (lf 7453367386077380771848) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1695903) (lf 112160655638556) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 94565114363948) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353741) (lf 1130517865075179532) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293449) (lf 7231799298206673846292) (lf 3293449) (lf 3293449))) (node (node (lf 118209782210711) (lf 112162668904506) (lf 118209782210711) (lf 118209782210711)) (node (lf 12148170899) (lf 9371864823832450269238) (lf 12148170899) (lf 12148170899)) (node (lf 6107521051) (lf 1130500274633703462) (lf 6107521051) (lf 6107521051)) (node (lf 3162431) (lf 1071975468637028374) (lf 3162431) (lf 3162431))) (node (node (lf 123705863954589) (lf 8264898035527627112476) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356162593) (lf 8265096213702441074752) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307497681093) (lf 7453115184498247565320) (lf 130307497681093) (lf 130307497681093)) (node (lf 11274616843) (lf 7231916401692590342182) (lf 11274616843) (lf 11274616843)))) (node (node (node (lf 79174032212100) (lf 1080963975456096310) (lf 8560226109981379395658) (lf 79174032212100)) (node (lf 26940786647049) (lf 6715425585324827770924) (lf 26940786647049) (lf 26940786647049)) (node (lf 113263389532298) (lf 125351439925338) (lf 113263389532298) (lf 113263389532298)) (node (lf 2056371) (lf 1071971069650927624) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 116559507521576) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 918833286070501428) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 1130488178931875862) (lf 14430134467) (lf 14430134467)) (node (lf 3277079) (lf 7453205263087864905748) (lf 3277079) (lf 3277079))) (node (node (lf 102815008792731) (lf 12885737536) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 1026920777310224438) (lf 1499191) (lf 1499191)) (node (lf 69825498701911) (lf 138004682588202) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490135) (lf 972862187813453850) (lf 3490135) (lf 3490135))) (node (node (lf 11476967587) (lf 8264979100320919928860) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 8855446067257749012544) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243941) (lf 675614715057192968) (lf 62129454243941) (lf 62129454243941)) (node (lf 14228217940) (lf 1071967773129261094) (lf 14228217940) (lf 14228217940))))) (node (node (node (node (lf 1335429) (lf 17046790270) (lf 972885277557686334) (lf 1335429)) (node (lf 99517413499043) (lf 8855446047466539712540) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276495052932) (lf 1080976068271882316) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175177901) (lf 8191093033839028895752) (lf 16175177901) (lf 16175177901))) (node (node (lf 95118293049477) (lf 954875280517398604) (lf 95118293049477) (lf 95118293049477)) (node (lf 1044928033423917192) (lf 837764094731173932) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062963875027697804) (lf 1130484879457419272) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2015448) (lf 1071938084570038284) (lf 2015448) (lf 2015448))) (node (node (lf 12013723795) (lf 131952938975276) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491159056) (lf 8855446060660679245876) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441748167) (lf 1130512368456482842) (lf 119311441748167) (lf 119311441748167)) (node (lf 3309863) (lf 7305631311597431685142) (lf 3309863) (lf 3309863))) (node (node (lf 87971467575436) (lf 123159664394326) (lf 87971467575436) (lf 87971467575436)) (node (lf 171528109342772) (lf 864793389882146874) (lf 171528109342772) (lf 171528109342772)) (node (lf 6510223393) (lf 1130525565414785092) (lf 6510223393) (lf 6510223393)) (node (lf 3457387) (lf 8560181050895361425440) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483101701) (lf 864785690750451719) (lf 130857453813822) (lf 2483101701)) (node (lf 8412526040113757855876) (lf 9371765736944066543656) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5973352519) (lf 1144030862041104468) (lf 5973352519) (lf 5973352519)) (node (lf 202317723664432) (lf 7674638242969750470664) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 1187979) (lf 9329000550) (lf 1187979) (lf 1187979)) (node (lf 837764100167843978) (lf 963864885103083564) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040714443) (lf 138004682309640) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 738667308863750156) (lf 3187075) (lf 3187075))) (node (node (lf 810733704834072708) (lf 105565330604086) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8855234388183685070992) (lf 7896071254737473241142) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1777753) (lf 1130531060557086752) (lf 1777753) (lf 1777753)) (node (lf 3424565) (lf 909809593067487254) (lf 3424565) (lf 3424565))) (node (node (lf 14966595743) (lf 139653010145376) (lf 14966595743) (lf 14966595743)) (node (lf 69823350956087) (lf 8412724206189379584058) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369789603) (lf 138004682965080) (lf 15369789603) (lf 15369789603)) (node (lf 3219847) (lf 7305793448880598712356) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73735) (lf 837769590141796359) (lf 1071984267817189444) (lf 73735)) (node (lf 1384489) (lf 954855487093506088) (lf 1384489) (lf 1384489)) (node (lf 12101532535098593296452) (lf 8412724221582542372950) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 974947) (lf 8560172030501967134728) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 123155772080156) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 1144008871808679980) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670284) (lf 1130485979774369812) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3260685) (lf 6125012668180596998164) (lf 3260685) (lf 3260685))) (node (node (lf 963870386419851398) (lf 123157785346106) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12550824099) (lf 8412670160794827784246) (lf 12550824099) (lf 12550824099)) (node (lf 745549) (lf 1130517866820010022) (lf 745549) (lf 745549)) (node (lf 3350935) (lf 720660606935629850) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454621) (lf 8264952078723155656732) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581216) (lf 9371900858127027437632) (lf 1581216) (lf 1581216)) (node (lf 130307497435301) (lf 5903624711100845686792) (lf 130307497435301) (lf 130307497435301)) (node (lf 12080021515) (lf 8560081975002093977638) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 92368641532036) (lf 864793392365174842) (lf 8560289163674697580624) (lf 92368641532036)) (node (lf 3288670217) (lf 8264952087519248678956) (lf 3288670217) (lf 3288670217)) (node (lf 44535388921925) (lf 131948912361562) (lf 44535388921925) (lf 44535388921925)) (node (lf 1126035161941164210) (lf 8560289124092278980616) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14026940553) (lf 125355600674856) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 8265096207105371308084) (lf 11879702699) (lf 11879702699)) (node (lf 12544182333624451366932) (lf 1130496975025029142) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3277083) (lf 7305658332095684329492) (lf 3277083) (lf 3277083))) (node (node (lf 837756402579759242) (lf 116561923440716) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 7986405415) (lf 1144014369366687798) (lf 7986405415) (lf 7986405415)) (node (lf 69825364418591) (lf 1130514568956166192) (lf 69825364418591) (lf 69825364418591)) (node (lf 3318163) (lf 7674737332057157451802) (lf 3318163) (lf 3318163))) (node (node (lf 12013854883) (lf 8265006121918684200988) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 1144019866924924992) (lf 1613893) (lf 1613893)) (node (lf 7047274537) (lf 8559964864919107715080) (lf 7047274537) (lf 7047274537)) (node (lf 1138778) (lf 130853292720170) (lf 1138778) (lf 1138778)))))) (node (node (node (node (node (lf 548869) (lf 15301927012) (lf 936845484885524528) (lf 548869)) (node (lf 29140078338083) (lf 8265060165114212745244) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926681115943859833552900) (lf 8412670172889455689804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175145189) (lf 6051252706886319079432) (lf 16175145189) (lf 16175145189))) (node (node (lf 1155211) (lf 102263910350906) (lf 1155211) (lf 1155211)) (node (lf 92919941079177) (lf 7084369473998944649260) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082885) (lf 1026943867457142880) (lf 114912724082885) (lf 114912724082885)) (node (lf 7986798679) (lf 6124985642184786214924) (lf 7986798679) (lf 7986798679))) (node (node (lf 1204243) (lf 98967589650476) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 9371900851529957670964) (lf 16040452263) (lf 16040452263)) (node (lf 118761551708308) (lf 1130517865746268182) (lf 118761551708308) (lf 118761551708308)) (node (lf 3277089) (lf 7969876226739257507860) (lf 3277089) (lf 3277089))) (node (node (lf 18143888236557) (lf 13691043916) (lf 18143888236557) (lf 18143888236557)) (node (lf 135252212596902) (lf 9371954895824997842998) (lf 135252212596902) (lf 135252212596902)) (node (lf 140202833862815) (lf 138001863180350) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424613) (lf 8191093047033168429088) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597575) (lf 819747500218302504) (lf 972886377069330494) (lf 1597575)) (node (lf 125906229469349) (lf 6715425583125804515368) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687948871) (lf 9371954907919625748556) (lf 56630687948871) (lf 56630687948871)) (node (lf 140203907735759) (lf 7231871349203642138632) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7526974222789667537028) (lf 116557561413716) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827026571307) (lf 9371810775139363586092) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465223) (lf 1130494775062216712) (lf 5436465223) (lf 5436465223)) (node (lf 2056429) (lf 6272586616372495335436) (lf 2056429) (lf 2056429))) (node (node (lf 1220629) (lf 112162266251316) (lf 1220629) (lf 1220629)) (node (lf 132504104607919) (lf 1144013269855191092) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311441649815) (lf 1130531060154433562) (lf 119311441649815) (lf 119311441649815)) (node (lf 3309867) (lf 6494001593950499291158) (lf 3309867) (lf 3309867))) (node (node (lf 2214846487) (lf 139652339056726) (lf 2214846487) (lf 2214846487)) (node (lf 34638576050203) (lf 8265096210403906191418) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025113761) (lf 1130525565549002822) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457393) (lf 8191102056431446442020) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483200005) (lf 1080958477897957420) (lf 1071965576119238724) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 7896071247040891846696) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047012361) (lf 9371972926716181774420) (lf 7047012361) (lf 7047012361)) (node (lf 132507192074417) (lf 891787497708175368) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302667) (lf 1144046256076603504) (lf 1302667) (lf 1302667)) (node (lf 24741897609229) (lf 1144008871808548908) (lf 24741897609229) (lf 24741897609229)) (node (lf 1712209) (lf 1130493675819008012) (lf 1712209) (lf 1712209)) (node (lf 3293443) (lf 972854491232059404) (lf 3293443) (lf 3293443))) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (node (lf 3691421747) (lf 864791191127326774) (lf 3691421747) (lf 3691421747)) (node (lf 14564384981) (lf 137999715647524) (lf 14564384981) (lf 14564384981)) (node (lf 3277113) (lf 7305793441184017317910) (lf 3277113) (lf 3277113))) (node (node (lf 1318945) (lf 868454) (lf 1318945) (lf 1318945)) (node (lf 96111964126363120197550110) (lf 1144016568390041658) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603338648727339044) (lf 5682227753418909384712) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3441023) (lf 7674737337554715590692) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1237127) (lf 963870384875814966) (lf 8560226107782356140102) (lf 1237127)) (node (lf 3288670247) (lf 92366091010088) (lf 3288670247) (lf 3288670247)) (node (lf 58829979639883) (lf 9372026971011221946454) (lf 58829979639883) (lf 58829979639883)) (node (lf 1666396739890462770) (lf 8560181037701221892104) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 139648446742556) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 819754095341912116) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 1130496974890811412) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 7674539170375017906196) (lf 3260687) (lf 3260687))) (node (node (lf 50029725442067) (lf 139650460008506) (lf 50029725442067) (lf 50029725442067)) (node (lf 3557072917) (lf 963870381855916086) (lf 3557072917) (lf 3557072917)) (node (lf 696397) (lf 1130511270018580522) (lf 696397) (lf 696397)) (node (lf 3408201) (lf 6272640667264605274138) (lf 3408201) (lf 3408201))) (node (node (lf 1008911880453079184) (lf 819740900128636956) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5033746499) (lf 105559962107968) (lf 5033746499) (lf 5033746499)) (node (lf 1062977070777794724) (lf 7453151213295266594824) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 12885426183) (lf 1044926379994890278) (lf 12885426183) (lf 12885426183))))) (node (node (node (node (lf 286739) (lf 835595) (lf 7674728336952530599984) (lf 286739)) (node (lf 29140078338053) (lf 954848890023739420) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377247941) (lf 9371900864724097204300) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957033566376) (lf 6125057697579801018376) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 1155085) (lf 1144016569262653498) (lf 1155085) (lf 1155085)) (node (lf 128104447402121) (lf 8264961094718503436332) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886871693) (lf 1080987063388291168) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023639) (lf 7231790286609372577804) (lf 2023639) (lf 2023639))) (node (node (lf 3422773267) (lf 116559775957036) (lf 3422773267) (lf 3422773267)) (node (lf 62125695672361) (lf 9371909858729212428340) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721043) (lf 1130491477735243802) (lf 52232775721043) (lf 52232775721043)) (node (lf 3260709) (lf 8560181044298291658772) (lf 3260709) (lf 3260709))) (node (node (lf 2214830093) (lf 123159530176596) (lf 2214830093) (lf 2214830093)) (node (lf 1107986125593821334) (lf 1144014369366786102) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008928926440472734) (lf 138003205521470) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3359079) (lf 891800691847708704) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1335443) (lf 963862688562855976) (lf 972891874627551294) (lf 1335443)) (node (lf 125905692565637) (lf 6863008542915004121128) (lf 125905692565637) (lf 125905692565637)) (node (lf 117661100425350) (lf 8412679184486756958292) (lf 117661100425350) (lf 117661100425350)) (node (lf 131957436039342) (lf 8560036922513145774088) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 385041) (lf 1144031962425442390) (lf 385041) (lf 385041)) (node (lf 90068884478223274941366282) (lf 954857685043019820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989319) (lf 1130511267736879112) (lf 6375989319) (lf 6375989319)) (node (lf 210015244697662) (lf 7674539165976971395084) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 99516339626131) (lf 123157382692916) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 7896044233139708969014) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 1130496975696117792) (lf 122609976533143) (lf 122609976533143)) (node (lf 3522861) (lf 8191102048734865047574) (lf 3522861) (lf 3522861))) (node (node (lf 4228112411) (lf 868442) (lf 4228112411) (lf 4228112411)) (node (lf 1414162721943142426) (lf 963872580879171642) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123709957996704) (lf 1130525565817438282) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391859) (lf 7231916400593078714404) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221568645) (lf 837768496066019380) (lf 8191291225207982391364) (lf 13221568645)) (node (lf 100617059377319) (lf 918826689000734760) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047159877) (lf 1144030862041235540) (lf 7047159877) (lf 7047159877)) (node (lf 132507057660081) (lf 1044909887320473608) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1433735) (lf 100066027552796) (lf 1433735) (lf 1433735)) (node (lf 1351104630041640972) (lf 8855446056262632734764) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6510223377) (lf 137998105034764) (lf 6510223377) (lf 6510223377)) (node (lf 3211529) (lf 7674737324360576057356) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044239291965446) (lf 131953610063926) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282405043) (lf 918834385582129206) (lf 12282405043) (lf 12282405043)) (node (lf 6376087635) (lf 1130531060825522212) (lf 6376087635) (lf 6376087635)) (node (lf 3440955) (lf 7969885235038023893014) (lf 3440955) (lf 3440955))) (node (node (lf 87046201075363972919820304) (lf 17046683754) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1581121) (lf 8265060184905422045248) (lf 1581121) (lf 1581121)) (node (lf 130307766132963) (lf 630578718783406088) (lf 130307766132963) (lf 130307766132963)) (node (lf 10470088732) (lf 8560054953404329705510) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 2751602697) (lf 100062403674119) (lf 1071975471858253894) (lf 2751602697)) (node (lf 7046766631) (lf 8855446054063609479208) (lf 7046766631) (lf 7046766631)) (node (lf 99740291233317385855918090) (lf 1080987063388209242) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023603) (lf 7969930263337716285448) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 102265856147496) (lf 5436219409) (lf 5436219409)) (node (lf 1433647) (lf 864790090541957172) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 1130517865612050452) (lf 14430150867) (lf 14430150867)) (node (lf 3227925) (lf 720657308400746516) (lf 3227925) (lf 3227925))) (node (node (lf 85232590957989897477251082) (lf 12885639232) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12148162708) (lf 8855401025763917086774) (lf 12148162708) (lf 12148162708)) (node (lf 1826911) (lf 1130522265135022122) (lf 1826911) (lf 1826911)) (node (lf 3490133) (lf 8560036932408750424090) (lf 3490133) (lf 3490133))) (node (node (lf 2885984291) (lf 7084387479601361141788) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 8412724209487914467392) (lf 15235326147) (lf 15235326147)) (node (lf 108203214755541699262988326) (lf 6051207670890045292552) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 13691314252) (lf 7969876236634862157862) (lf 13691314252) (lf 13691314252))))) (node (node (node (node (lf 1106053) (lf 16107044875) (lf 7969930285327948841008) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 85769021243420) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1026937276964839618) (lf 1026932871938129996) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 199018785882154) (lf 7305649318299359805448) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 81000833945388945089052676) (lf 1080969473014235200) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 128104984289417) (lf 9371765739143089799212) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886822541) (lf 1144039658134257764) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577650871) (lf 7969660049559096819724) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013707411) (lf 125355869110316) (lf 12013707411) (lf 12013707411)) (node (lf 91882494649641645491191848) (lf 1144013269855060020) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 52232641372183) (lf 1130500273828397082) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211559) (lf 693636810148102166) (lf 3211559) (lf 3211559))) (node (node (lf 88521223348365) (lf 131955623329876) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362510377) (lf 7896071256936496496698) (lf 4362510377) (lf 4362510377)) (node (lf 1144036915261587614) (lf 1130512371275055172) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3359083) (lf 7674728328156437577760) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1089541) (lf 1080956278874701864) (lf 999917870841004094) (lf 1089541)) (node (lf 8412490009117514285188) (lf 819747497198403624) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973270597) (lf 116555078385748) (lf 5973270597) (lf 5973270597)) (node (lf 1974385) (lf 792708305369038856) (lf 1974385) (lf 1974385))) (node (node (lf 647199) (lf 123154631311456) (lf 647199) (lf 647199)) (node (lf 6862972516324592599178) (lf 8855392013067104190508) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040730831) (lf 1130522262853320712) (lf 16040730831) (lf 16040730831)) (node (lf 140204511772910) (lf 7231844329804901122060) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 117108525670533) (lf 131953475846196) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030800529) (lf 837769593363054646) (lf 132503030800529) (lf 132503030800529)) (node (lf 9076770979996205891734) (lf 1130514567882424352) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260721) (lf 7969786155846221561878) (lf 3260721) (lf 3260721))) (node (node (lf 6375858207) (lf 15033221216) (lf 6375858207) (lf 6375858207)) (node (lf 1126002723126591642) (lf 102261695660090) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7181475939) (lf 1130531063778312272) (lf 7181475939) (lf 7181475939)) (node (lf 3252619) (lf 891802890870964260) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 98965375500340) (lf 8560262135479863541828) (lf 11074183301)) (node (lf 819747502366670982) (lf 954855486019764264) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5973352457) (lf 117654858448982) (lf 5973352457) (lf 5973352457)) (node (lf 1085498367919390896) (lf 7674728314962298044424) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1695919) (lf 116558702215196) (lf 1695919) (lf 1695919)) (node (lf 130304007577771) (lf 1080958476085936172) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085556881) (lf 1130522263121756172) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178765) (lf 7305586274501646270484) (lf 3178765) (lf 3178765))) (node (node (lf 819742003734659206) (lf 116560715481146) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550856883) (lf 7896161326730020814902) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 137999849865254) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244351) (lf 6051252716781923729434) (lf 3244351) (lf 3244351))) (node (node (lf 123708011454623) (lf 6862963500321660567580) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362477601) (lf 954868680964603968) (lf 4362477601) (lf 4362477601)) (node (lf 130307766132933) (lf 7674476113383164837896) (lf 130307766132933) (lf 130307766132933)) (node (lf 11275427880) (lf 7305703377987562766374) (lf 11275427880) (lf 11275427880)))) (node (node (node (lf 756683911430455428) (lf 1144014370239397942) (lf 1071984268219842634) (lf 756683911430455428)) (node (lf 57727649128485) (lf 7822230229749414133804) (lf 57727649128485) (lf 57727649128485)) (node (lf 112163810721930) (lf 1080989262411497562) (lf 112163810721930) (lf 112163810721930)) (node (lf 1859795) (lf 8191327221019652587528) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 117659019165736) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 8265060178308352278580) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1130491477466808342) (lf 14430134419) (lf 14430134419)) (node (lf 3293463) (lf 7674566191972782178324) (lf 3293463) (lf 3293463))) (node (node (lf 102814874558611) (lf 12885770304) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309031) (lf 100062403969078) (lf 4228309031) (lf 4228309031)) (node (lf 69825498701903) (lf 138000520953904) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178845) (lf 999883785980330010) (lf 3178845) (lf 3178845))) (node (node (lf 12013838499) (lf 837755299711893532) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 9371954901322555981888) (lf 14161633475) (lf 14161633475)) (node (lf 7047274597) (lf 7231799291609604079624) (lf 7047274597) (lf 7047274597)) (node (lf 14362402902) (lf 7969930279830390702118) (lf 14362402902) (lf 14362402902))))) (node (node (node (node (lf 1597573) (lf 774704907143184412) (lf 999906875724562494) (lf 1597573)) (node (lf 125905692565667) (lf 6715389554328785485864) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839556) (lf 1144026463994593356) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676941) (lf 8560027915313891016712) (lf 15906676941) (lf 15906676941))) (node (node (lf 112710479093893) (lf 112159514902604) (lf 112710479093893) (lf 112710479093893)) (node (lf 1044931881915957384) (lf 837764095804915756) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1062962225558880396) (lf 1130485978969063432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16510681304) (lf 5682272791614206427148) (lf 16510681304) (lf 16510681304))) (node (node (lf 14161207443) (lf 139649520484396) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526761) (lf 9371954894725486215220) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441748119) (lf 1130514567479771162) (lf 119311441748119) (lf 119311441748119)) (node (lf 3522857) (lf 8560009908611962896406) (lf 3522857) (lf 3522857))) (node (node (lf 86321998758028) (lf 125358687682646) (lf 86321998758028) (lf 86321998758028)) (node (lf 171527438237736) (lf 864793390150582330) (lf 171527438237736) (lf 171527438237736)) (node (lf 53332287299617) (lf 138004682801220) (lf 53332287299617) (lf 53332287299617)) (node (lf 3285391) (lf 6494001601647080685604) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 954857688331354156) (lf 7674737355146901635140) (lf 4630585349)) (node (lf 1368103) (lf 7084387486198430908456) (lf 1368103) (lf 1368103)) (node (lf 7047094343) (lf 8412724220483030745172) (lf 7047094343) (lf 7047094343)) (node (lf 202317723467824) (lf 7969786148149640167432) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1187975) (lf 131950724382822) (lf 1187975) (lf 1187975)) (node (lf 837765199679471754) (lf 1008900880974168108) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14966972615) (lf 1130484879725854732) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 7231889365801174908940) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 112162400469046) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8855301943827497320592) (lf 864791190053584950) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973401685) (lf 138004682506272) (lf 5973401685) (lf 5973401685)) (node (lf 3473717) (lf 972859988790198294) (lf 3473717) (lf 3473717))) (node (node (lf 10671579287) (lf 15301656676) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956063) (lf 1008908578226700346) (lf 69823350956063) (lf 69823350956063)) (node (lf 125359560868002) (lf 1130531064717836382) (lf 125359560868002) (lf 125359560868002)) (node (lf 3416479) (lf 7674728330355460833316) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 837769595577647158) (lf 7969903275824812474438) (lf 188423)) (node (lf 26940786663461) (lf 9371900844932887904296) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101532535098593280008) (lf 1008923971389489238) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 974899) (lf 1071964472581062664) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 125354795368476) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577765) (lf 7822239241346715402292) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322190992) (lf 1130488178797658132) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293453) (lf 6272586620770541846548) (lf 3293453) (lf 3293453))) (node (node (lf 7896026205551422750854) (lf 125356808634426) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550824083) (lf 954863183406465078) (lf 12550824083) (lf 12550824083)) (node (lf 745501) (lf 1130525563401519142) (lf 745501) (lf 745501)) (node (lf 3547567) (lf 7231844337501482516506) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454609) (lf 6863008536317934354460) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953452704) (lf 963875879414054976) (lf 12953452704) (lf 12953452704)) (node (lf 1062977070778040516) (lf 6051198663690790535176) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 12080734260) (lf 891803990382592038) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 106507) (lf 102263641817146) (lf 106507) (lf 106507)) (node (lf 7046832169) (lf 810742497772208172) (lf 7046832169) (lf 7046832169)) (node (lf 5436448843) (lf 131948912394330) (lf 5436448843) (lf 5436448843)) (node (lf 2023543) (lf 5534689831825006821388) (lf 2023543) (lf 2023543))) (node (node (lf 11879587985) (lf 11275124776) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 8412670159695316156468) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 1130500273559961622) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293467) (lf 891794094777942036) (lf 3293467) (lf 3293467))) (node (node (lf 837755303000948874) (lf 117661435084876) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 34638307581975) (lf 8412724203990356328502) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 1130517867491098672) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3490145) (lf 8191291202118238208026) (lf 3490145) (lf 3490145))) (node (node (lf 15235080355) (lf 864776897476165660) (lf 15235080355) (lf 15235080355)) (node (lf 6778560579) (lf 1144019866924957760) (lf 6778560579) (lf 6778560579)) (node (lf 7584161893) (lf 5903651732698609958920) (lf 7584161893) (lf 7584161893)) (node (lf 15033171975) (lf 7674728333653995716650) (lf 15033171975) (lf 15033171975)))))))
set_option maxRecDepth 524288 in
private def p35280 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47ee1618d108dd7012407881e882570b0468c8cad23f2333c88c8d0101e2467c0c98d33034e47d4675805f02921bc437a87bb0f3e1bac38d812b2236011c6ab82871a8d47e616382c51a8e0a446bb46ed9a3247e469981b922aa333c06e86eca3f303943765119837e4462376d1f700ba0b0403886cd0d9e1eec3de87150dda446c6ab812b199e0b1c1628d47050a35da095c0890d4a47d4675812b030605f40bf80c1003602928fac0890d4a47d28fbc0890d4a00e401d8ccf19d647d608a819502fd458e0799162a3e701343d351f184ce356a8f7c2671a25427684e8ca0a3db099c6af51eb809a01d28f4c6a30c69479e25b80d8a3cb0bc41798d528493464c12e8d531ad2092412285e903da35cc14a8d42a3c7012c3d351c7895e12b48e351e181e2467a886c0c1018e44328efd1df23c232fc0c28cc2a3c306340c38cdea3bf3384687818919894776351862d0c6a18dc251831aa37702ec8a287228e431eec39042c9859246ec66550d1809a43428edcd6b219e35a28ecc475091611ec8ebc039012d47563db8718a3a7052467e51d181ce038464d51cf84be09a465242c985920b146a151cd8e0a472e3db86d0a39332cc8678cb0a373018413491b8a38f356c8678d58a38b017c05d916902a1470e351850d0a2e165c6af51c181de02ea3a5c7c30e9546fe1f584a089170234867847519a2122c6d151bd81d6039c6515177a2ee0c628ddc2c3198d46e601d8070a36f1ef436c5115a22a0c628dad19d215d46ce8438782a363368c8c58db4a35f33448c58cd8a25b199c8968782a35b03dc8d5c053014946a60249100a34f07741f051a580c2463a8c5c4bf2315468e0d281870176025c8d0c6e10f761b5a8cfc087009202928cec067233701d48ccc0490096067a894c4b12251465e37280baa32b1edc3b1519380c2018c6ac519183d60afa8c7c1f1048d44a60439128978b0aa45e2518d87ce145c214518b8d4646128c4c02f057d461e8aa8d30a30b14bc2cb51839afa433c6bd5119811244628c0c03901ba444a8bfc04b215945f68678da68d8734748678d1e8d7b017c073827d01761b8437286bd0d861b34379917b80e2000c0a450a3809a428a18dc31b017545e60268076a2ef1ef43995175809601ca8b9c04b01f201f28b8d16901751ce639c80baa2df1edc379516d81d60f5c88b516b80d201da8b4c6f30f6e1b9239cc6e7218a052218dc6e906361b263648738a2cf09f465051658102020c68a5163810e065c886474380be0d9c1cc81490e8645863dd86f099c7021c0c18185014a0144671515f80be00f4072911380e202ec88986cc8dfb1e7c37e515d8d4a07ec15f515b879e072a866d0cd062945661948076847b1a8c88891171b72442c11e5157835a05228aac1932275454e1438076a2a30194039514f8f7a1be28a6c2ed229707d415f514981e60f828a3c0bb0df245163de86e2a2871c040e6514181060bc41eb80eb227f072c05d913da2261c0289dc6a5227302240be510fa21e061c0438cdaa26f044c0ab5135848a44ce37a879f0e3544c60a48071225f1bc43dd86cca25b1f0c3d6512b809201d2894c48b08e942ee04690baa24f1bdc0f88245224b1b2438e512383ba16ba890c7c50f331efc3cc511f8e3a02ec36486e8a2331a9488c423da12e370211ac235003a08f288ec0892231446e0f88244a233046c0c05117862a445605d873122271eec370511181de0c5439886bd0dc202ec25284a72211443e0c18185030e33cc66d910d80a20292885c4af095a44266d490cf1b6144168828076a20f07cc12944e589ca1aba3d3c06500f11b2e36587a6a20b1a9c338804d009e1792881c04f00ed44060788074a1ff013c84c50fd81e201da87dc0f900e543e6113836ca1ef1a9487ac089030143ce1f4909b085a12fc2d550f18a8e1a720ffc1fd03fe19f239dc7bf0e7543be34384230a3143b61a7836ea1d71a4434e50e983ee00d2873c6850d6141a621190688f631ec433350e58d461a3435b50e383ba16ca870c6a507660ed41ae82b8a1bf16fc33e473d8f721cf286ec6430d5116fe01780310b7d436e04d81db0339436610183050571435e18182b8a1ab187c20784988f831ab4272c63b0f821f0c3d044dd89ba031427250d3803600c420c50d180ca0a5403c50cf811a12e41f88478a19b1c543dd8730876f1a941db47558f761d52865c6a30d51432606280d503c5431e035842ca18b1e7c37a50c386a20db2860c0cb01a200d20fbc1f703f219f285fc06b097210aa85ec08d197242ee25d8478a1731a34347858ca16f01940808074a16b03e40dd81e0a167194c32d830109860362858c1bd0b1d42be07c81bb03c542b607c81e980ca01d20f2c1e901820792855c68d0d3942a62d390a7896a138a5e4c6a30d4a2f22852c06501f60a4403b50a380ca0a5403b50a181fe0cfa29cc3010c6514ce29c866d0a65427e25a84e30182164a84eccb30aae32e2239c08d07d611ca84dc4b30b2301ac1f4842c8b1b164406a858ca133019407e8076a12f06f42d384b50b25425603284b30859424e032848781fa01d2239c487096211ca848c4b30855423e11882210069423618282baa11707ec15b47858f7e1e12844c6230d51421e3e187c08247048c0bd508589e213cc01a508386221902840c1fb0606096a83fc3110595) (ReplayFast.packedGroup 6 0x30419c5215a3961b6a909c10d029148461d382aca41f01a48834ad595aa02ea0bec0890d4a0bfc19c80c101ea05f4902d0f7022a06828bac6a70d4a0bb4175916785fa0afa66fc6a522e91d363df874c97ff017407281a7039605248b7870490270abc88c8bff11110abe15792051a2e459c4098cdf055e09748f152059026337c157825d240a4836032804b01f601da902cca1111219d43348389111219d4334920500ce0abc12e920d04f247f4688520d9112482e33a8669070d481617f83868dbf1df436f51ab810e03d416e91aaa2eb07ec18182be9027049c8ba82af04ba19a449a83671026344434d90d1194209b413e8d131a2e0bfc8fec1f304a945d633a836ea2bb1df43634bc9a2321a8c06a86311a192efe17f825295cf006c02481a102fd2b563cf86e69113222456a8ae695d703e41ef4ad58d4625341e089ce91170304066917491132b9c5938ad50d4a2f245db888922ba222c67a8aeb0226055c0dd81c31a4a15cc6948bbf0d460f7c2d78301096e45de324863091174574352888b15ce2c9c56a86a3223245dc4fb817d02fe034c06080d50372006c08a83df19ee33740c68d0d198218c419780a4a2ef44648ae86a5176e2f245738b2715aa1a8c5758115032243dc1ef80d301aa070468585731a1a2efc31886490b5d2bae352867522ee0dbc57551778d4a2cdc1c982aea2bb1a9459b837915cd441e17f9106992f034c06081b922ba0ce2573c94d15ce25dc33a86a51a320f7404481b9192e060408a836ea2bb0b740d04c97855e0e4c49a4b1b8ab22c6a573c2af072a2532552c6e90175246e68c91191a010eb61a483aa855f2404095c12b12360eb457382af1503034c06a88458d461cce31a8d94855f446457387331a6621143528181005e2a041578d951a663404334867323d212dc26184c11b1a36442d78d890a76166c28b8c5e855f35dc6b282f1010603ac35180d71b2a0c1c6ab81f1055e18ac391863722ed2a063528a948e672114573873322321a940dc818122aa00bc08a8a81152b0afc1828d94950319d433486a705d22a941c4836f152a0e4454047339aee1a941e783df037206040be9155005e04540c18ccf19d601fc0708041012a1b643de8733062a0bbc1788b89857e3592573d11917122b9c5ffc6750cd20e225c4c6750cd20e24593c3cf0d4a2c9a1d6c6a51a320eb45c483cf164f2d1c5938bc8971334641d6891b15cf0f6c56ac6a515a90eb61d686750cd22b76127838695b71a8c3528a9f15ba0eec55243ad923604ac56d83ad1a252b6e68c88450d461a948ae8adb153e2b741dd83db15492b6e33486a7240e0b9a56acb47173d0eb648d823f07b60eb2422c6a70116021c1748844875b246c68b8d190d4a0eb468c86750cd20e1c5a34ad380c21a9488d82452322345248dc12b12362b4c18f832b0d4618b46944ad39236346457386750ce219a435186a715ba0eec1e08aa5152a0cd456d8387050a0a3469385e115aa17d45694b478d462d1c1dc83c117fd2d1e3518b9107762d1a48dd11917120ca448d4b898cea19a41c48ae70d46325c5a38bff07822e246804c978cea19a41c48ae70d46325c1dd83b91721325e33a8669071234044a6866917130dec9018d5695cf19d433486a517922a7c1948b9f15ce44641c48b37077a34041bd83911aae2bac142836c95cf2b9c68c412b82561ac2593c3bd166d2b9e5e486750cd21a941de9205166d1ac63528962875b0f445cf434d863a0a9631b862a829b1a0c2ba86b08257325c5938d192232340402f82c123fe359415283ad1aae446c38e877d0dee19d4334838f16f20d3409590f7034607046c88579029d04ae5938c971a324464680805f058247fc6b282a5075a355c88d871d0efa1bdc1a6812b0ea61d7c3e68107029205340da86830d610eb616091ff1aca446433a866907122b9c6bb83db058a2d1c66783d7075a34ca573c6750ce21a9c142828d1a8e0db42f08ae704222e2264bcb27192e47f488c837b1a0147fe04486a523fd47f63348d5723fa481c6a351fd81120b0433a86a5040a0db48fe90f701a60aec6b282c7199e47d46758367126947f604482c10cd21a9401782bd1aca0b0c9018d76992f3464593c2c10d461a945938c9707820ee44628bff23fa345415d82fd07b547f635188c505821a9488c91fd23ff0af415d802f01a643da8fec37919f9325e59386750cd2325c88c8389129904ae0958b27075e0d2c1a48c9722320d341dd9119011219d433486a507122d1c57383dd06de06e408a8180992f0b043528d1501160aec1828d28964f47f48ff8b270776325c33a866924160a141c3894ca417325c33a866907b62d1c904c387240f0a2434d4c97858219d43348d1105860b1c68b8cc306da325c902c38724070a3434d4c97968e2b9c1ee836722c6337a593c6a31722480c68882c31a2e19d433886690d461a9c1c3836d051a2c9c2f08211192d480e33a86690d460e1c1428d1707b60f445ff51ffa3fa1a8c1e083b917fe47fc1ed828524030ddc68951ff8cea19c435186a71a220db45938211192e182c2f051fda3fa0f0435189cea3fb44641a683bb2232022433a86690d4a0e245bc8b4707ba06e40be81dd0ab22e0a1d6c1b922a90d3633a86690d460e245c8412b87560eb41a6834b06920a9409546eda2c60f82095c6ed0255)) (q (ReplayFast.packedGroup 6 0x22aa120c2410e67486c06a80d3079b1a8c31a8d7484830f3489e913103460174120800323ee052417c917084830f3489e91310346034c06680c700ba1a94120817f005e041c0a486f10f761b34038825d04a90f360dc806d01ca46f49148d30848306e4036873304821ccc91e8183247644f48988161102606e40d1805d01761b8437286e716fa1eec3db879f24821c043798759058a0aa40a78d311aee07342ba83cca47b0be41788d768e67060c91d81a301aa034c02e86a3248648a45be80bb05f21cca5bed13d226206e488c81a300ba19d433486a30dc21b9437387bb0f6e1e7c38086f30292053c0849245247a07342ba838916f9491666291f519c148a60dc80d501a61a8c07280e9245234e2921c18302c2204c0dc81a300ba037492082c1054e02ec37087bb0d9a01c412e83dd02f9490606e923b227a44c40d180d5019a017404a86db0db21edc3de86f30dc6053c05d850d0a2e0be42188d88a477070491c513da262070489e83791b2148e606a80d30d4618d46e0513da27a02ce059923781aa034c35186351ac144f606a80d30d4634f489e5229a2ee34fa8c8c3d50639457e1bc8d8aa27b0dd4898915f06f2035406980cd018e44f46c5515f86ea46448af9228a4630de46ca522981aa034c06686a304b618d40f98d50a2bf021490d91310372068c06a80d30d4618d46ca8d3f1aea0be48af519181a6033412e8258a27b11e4019825aa263446444ccd0d10f7035406991e88167446406a80d30d4602cc31a8d0c816706e4036887b0166090607291bd1a6102ce43d80b3223219d4334823f071e06e40e081a301aa034c02e889904d2098c6bb8d831a6248a4918879f0dea1c1c91e923f0481226605981a311320bec0024a3781a6031c352911b048a4644697400580ba45ec3be871d048a003c002913090f702cc0e081a301a6031c02e86a510f6226417d913d146e45ec3be871d223609148c88d70a2f7017436a86f722f544f643d889905f602cc0dc81a301a6017407280dd198a47d416a8ce11a5e042488d8dbfa266052251bc87b11320bec05981a301aa034c02e86a3146e1e7c373871b048a002c05d8d3d8c6a442a51bc0b3146e48f40dc80d501a61a8c69f86310c9234f422c8d38946f1c1c37a887b113202cc88c86750cd208fc1c781b901aa034c3518a37247e2cfc12083350c6234fa44cc0b3223219d4334823f071e06e40e081a3018e017435186a523ee34cc6c880e500e21b3436886d30f761edc3cf86f10e0a48f40a4814f16fa041c2ba923890f70974138923b10f622646c9487b90f6034c060825d24760d040dc826304e244f405991190cea19a411f838f0382068c06a805d246e48c43cf923f0372070469e923d1b82191c6df4d3d9a7a191c69f523f8d461a945be83bb166148f638386f50346031c02e86a50292053c0838571247305fc0c181cca46f48f490c92391ae521ee06980c104ba48ec1a081b904c609c489e887b246e48f66a786471aa148ee0dc825d04c609c489e80d501a61a8c1e7887b246e350c8ff832f0c62354291bd2191ae648dc91cc6471ae948de90c80d501a61a8c3188d74a4671e7c3ac52219a5e4864695513d8182034c07280dd01d234ac69e8cc51a720b7464bc651067921ee05981b90382068c06a80d300ba1a8c918879f0dea1c1c1208d3d244234fa120c1a3018e017435281490396041c91b40b381aa034c351824106fe02cc13482711aee364c43d86311b292f2605d913d03a1226606080d3068221ee3238d94848306e488c805d0d461a9467b8d0101ca0bec12083df22b609a41ea846310f60f0444c4463a23206e467b8d0107aa070468592330346034c05d86e10f761cc418e86371791090688c8c97198200e40e08d0b2466340417d81b919ee03940d1805d01a648e405d86e30f7a1afc37087bb0e021b3436b81611026030406386a500e20974120846302fe060c0e58095079e0b0419c4463a23206e467b80d5018e00c4083811508f2005466e8d0508c6063404b4c97a232070468592331a020bec0dc8cf701ca068c02e80d3247202ec37087bb0e021b348fa8cdd007601c412e826319f2325c8d55239810601fc67e82d5198148ce25684af1a0a433c68140b38372034c063805d0d4a0dfc8fb8d3301ca01c436686cf0f761ef437086f10db248cc05982f305ee35dc6b291ff05aa0afc1608ccf005e025491bc18302fd48ce0dc8d3301ca07046c881a300ba48cc67581090296145c6c490cf1b16021491ac4ad017548ce0dc8d3301ca07046c881a301aa031c02e86a523ea0454667817f00fe060c05d84ad095212bc8ec8d8aa2b735dc1bf8cfe992f060c0dc9119034633e467b915b192d48c617b80830d461b9c05d8635245948be0d3913b0d4a02240c08115038e068407a810703060bdc04181490de21bd43dd879f0e021b9c0e680bb0b321a94044818100461a8c25180d90b260c04916d10b1b81451600a80bb228a1afa393c6e9055a1df4393522b8c8e18b2914c6a51a8a358c045914aa44f0c0431a5223a44634a290cc1f52431489603381c30a460562911c3a71ae91bfe0d780810dfd0b5604386a505aa0aea910c6470c611bfe1e3816b0eb61df437f51a1a34202ea90fc6e3017548766b183a71aed486e0458cdea4331a9404582d3057947368e681caa42f) (ReplayFast.packedGroup 6 0x3592663c147243602cc0d180c100ba492c0e1924d19f2351c6888cc719c6350c1d39240a49b051c06980cd0cea19a40f982890712094a925c0d3019a35348fec28923f948de37080baa4530f541d38a989a7b035406986a31a7a18dc0598147243645940d1805d244209f48be5221a47a0bd46b2517d81761b843dd873107ae0c720a3c0d501a61a8c31a81468d8712b425786c2a24f039c0748d310c9234e25bec0d3018e1a940f581f124991c561d38bb28dbb12b42578d8b219e36220a3c147038b358417d8d94828f1c540a381bb038a02cc0d180d3018e01743528d611a5234fc6ca8dc12216020405d86e10f761b345be8d75057e07d436e8d50a23f0cd41ef4b7d816634a404081a300ba442c05d86e30f7a1c8c37c80d50182031c1d381f1055a0b04887816f0aae36c486784791b520fac519c43b1b3d22668be8dae8e2b051c0dd80e51a7d09c688f8246847b129405d41c58386051e44c81a301a6017433a8669028e09c45be923714660bec1bf838f04da1c5411e924b01ba07140de9221146e331438c82d50f6e34bc3ab9246838b0dfc17d81470166068c069805d038a48a46c18cd905aa484c8938d70a45304341bf82fb01aa034c063805d0d461a9491483a7249e09140f58635057e35d2927c1a30e3a1c643be87b70dee1d5c0a883cb0aea15e488681d716e5492e1bf826d05f6068c002423d84e22df491b8a33028e19d4334838f047948861bf826d0e2a06f41ef9220847b017417d837f04da039c43d8715010202cc0d180d3018e492c91486a5047a488c16082ba8e2b0bec05980d501a6031c3518ad30e2a1eec3988d290c6218dc9278d1701ce0c72927c0d50d46034c31880b30c92191c69084591a4d28ce5be826d016634645be81471465493615f8d2ea46f02cc91b8d1916fa09b40a3923716fa28ce33a8669071e0dec51952498f7e1ebe3d7866694672e240d1805d146649241224a3381aa034c06386a30d4e1a9417982f71aee35946ca82bf05760b543188033199e192419584791b1a12746c584811465492e02e81a3146e492638e877d249148de5be81470cea19a41c79236a4931bdc90946df812a1b7c38e523f877628ba910c08106fe0bec0d180c101a601740de92130dea1e7c38d8725146e097413482631a62488419c923b83e20e9c16082aca46f0dfc351922907762542914c6a512752df613881470166035406980c70cea19a435186a50ce6344c69681bd071e355c6af8b7d238e155c6ad90cf08f2356429d80330a2e0afc6a983a7165e0ef45d851c78d461a9491f83b9077a2eea5bec2711a5a06f46af91c701a6051c6ab86750cd20e3c0598d130102068c06a80c700ba1a8c3528d610c6218dc5be8d53057e0aec01982c108f2356c2ab910d065e355407382f50635443635186a5167e2fb41e08b9896fb02cc68981471aae0e9c33a8669071e1a941bc893a8dbb017413182d9807a01c2138d229016648dc1388d19021a2ffc0c191d684e3068c91b82d9227a48a407281c701a6031c02e86a505f6001412e826304e21b7415d910d021a484c5ff86f30306061c3db8b7d0eae0f7c1e383a7199646ac6a1510d8166034c0608d171a4e48ec19e46dd85b2068c91b913d245202cc06a80d30d461b7468b8b7d065e18c469446dd8346039417d800504c6071c06a80d300ba1a8c90986f30f6e2df43ab83df065e0f1c31883a722610b6691b81c7028e02cc0e2922901ca068c069805d1a26355c08692130dba2ffc3798cc9030606143db8ce50eae443416c8d5305f2491e1d383c6a46f0dec91b42d98582017416a82d91aaa350417a8275007a0c540389243a3961cd236ec0b31a26020491480e50346034c063805d0d4a061c0e592410e0e0e9c3cf8d530dba0aec1608039012949060868081248605aa914d22924820dfc92391d69713034c06386a503d607c45c451d7838e051c05981c50d4649246c691d71b0e10ec2288d891b1e14842d1858ca493110422b924d1b1214846c751d7816634640868081038e051c0e280e503460354060805d2492052c37887bb0dae1c0492581cd0b32137c23d849323ae333a925c0c1018e06140c38ceb199e014424980a6a493035406686a30a1a16342d18d8f0a2a49246c4524781661a8c1bf8d19021a071c0a381c501ca068c06a80cd00ba060c92381cd0e0a1edc379814b0a1a16349268d8d0b46363c28a84512495493606a80cd08821134925cd891b0e49261f4842aa48f071c059819d0d460dfc0a381c501aa03042cc858d248e363c2908d89087611046c38d8d0926137a923c59901aa03042cf8d8d08a2137c2498d86a4871a8c37d86f90f6e1ef437987030296073428685990b194906914923786f2355a914c3cf246e2df65be9228a477191c6945229816645c606a80d30d4618d46944b7d834644f45be8240a27b039413482f300092df602e81a324261bc43dd86cd01ca035406986a316fa45c4038803d227945c613180d501a61a8c89ec635226335d490c8d5096fb01740d192130dea1e7c392808101ca035406080d30d4607c417b800504ba0ce431a82c1055a22ae1d38d948483035406986a30c6a3612059c0b3226206e40e0911901aa034c351921b247622ac69e8240915719a4339808300fe02146978ccb1ad6476c86791290a2e14ec2d78d6d0b36))) (q (q (ReplayFast.packedGroup 6 0x111431586371b66168c3228dba9b6735746bf8db304d216948c88d38a51b154c2209286a517154c05986a3088249049438593060236e4944c5a3088a36f2943c0b30d4649042c984450c6a4a166dc85a31b79490625a84c31b712c9e2a98b270976023423c83eb219e49bc9208a32a4df12ec23091db01661a8c2c98445088249ba941c0b300ba1a8c6ac918b097e33ec69ecd3d0b2d4a0635184bf0b2e164c06c8521020603fc2d94b278aa6090405986750cd21a8c3528d751b62022c66f8d612502331c2528467231636e41c78d0d212e2c9c086837f1a7e2cdc0b48bfea50335d40458cdf1ac207140d7808101661a8c9408da9231612fc6868597021a0dfc28691c4a50302cc3518445088236f46dc84b50b46164a93fc6e50f6e1c646ba808b19be35840e280b300ba1a9489882fd04c607b415f8245004a00bc1ba837f02ae3432120c6a30986090493ec3070c69090605984c3035e49b4938824124ee462c3998d531ac633f493dc26924f30dfc0025277a4ea36846b484a5221e368a93ac4ab094e35ac8878daaa4e30bd417d8d54848302cc26186a324e249cc1208d68a4e71a8c26185970a1a06bc040918b0e66354c6ce8cfca4e31a8c05984c30b2611142208635060a49be6b685a31add051e6b5910f028d49b635184c3244d3676086837f2389154e6ce85531b810b5617e82d4a4d703141a05267811a499a934c0f50941499e258810324af495c23c4a33946636a2932c0390131498e1bb8d5a9b3b154c931808d219e12f423c8da707d610ec6ce52638aa615546d7526181ce0374666525f896e47a2929c6a501160afc0129252a4bb334c174925b858a48a2929c6a70d4a022c15d82bf01b207d492952598c6e0c7292bc02701b1494e07b82eca4831a940458305057e00cc25e8478a3af130431a510f896e1cce3518241860a18d20a3c4411b5502ce35180d301aa02cc12080e701d2051c68b8d2122ee475a0a3c0d501a6443c0de91e91b821a8c92086a524a62eec06980d5048203a48f4910f037634346dc8147175e144c2ba8dbd0b522eca0a3c1a30166051c90d91652482443c0dd873301a603548f492310df61edc3798d0d021a017492ac50d0295494e39980d301aa47a445552519b82145c686524190f6090407480dd24a249046d8525199b644a46dc5241a21e06f443d92398aae3702893cd71199635b42ab91291ad5443e12080e51a7e090407280d501a61a8c893863084830354069824123d2475a120c0b3028e486c8b281a301aa034c02e8241221e06ec0de8845247202ec37187bd0df247a46ba92319a1a365408683a702e1443e43d910f038609040598147243645940d1805d0e6634346ca810d074e05c437d87b70de648c49095111a43635d2887c14701aa034c422887b028e48e412080b3243645940d1805d01761b8c3de87230df245940d1910f02de22ac6ba510f834603046ba8a819a7e365488783a7058205c400782ac848309040598147243645940d180d501a6017492081bb037a44444228a8124720e9c05d86e30f7a1be443d8da9219e493c2af810d02d5493e68585571a09492e06a91e8a483051c0d180d501a6492c0e1855f079a47a46ca83a71a1a34fc02e9240879b486c1e64845a49e0be4422524fa43635948f491408d831edc360524da282365291cc0d501a647a48859238a497090443d91fd9b82155c88451119b12364486785571b152a068ed85571ae109061208a809a9f34bc0c28ce685b301740a54241828e486c43d8d7510f6475c05981472436459488881a300ba450405d86e30f7a1c8c1d38241055a0b046a7424190f602cc0a3921b22ca44440d1805d228202ec37087bb0d9a090406980cd03d6095422382d89a9f21ec8eb83a70166051c90d91652222068c02e914101761b9c3cf87590dc21eec36682410182034c066844723fa0b6602e825d050a0a3416c8d4ea3fb096419c8375079e0f1a8ebc0b31a511cce3998146a2830be46ba511190f610840a3921b0166068c02e84af094e331c6948d751b8236e48948d95037a070c66d83a71a7e34340c392409a7b1434671c10d02951b4617c83a70022004c0b884690561090612080d501a61a8c31a8d9519c6051c90d92210da202cc0a3921b22ca068c02e8d3f244606ec0de8d0d1b82442c05d86e70f3e1d6491883c699c70f446ca4ba18a2e4712368c3d70da2051c06a86a301a618c40e383df1742338c90d9221016645940d1805d0d4e1a946ca8d291aea488c9148b99173e0ba413e91172222119c6dc91291b61338e06a86a301a618c46ca831101aa1a8c0698631028e486c05986a519c6488c5cf4ce3861e0c4416080d50d46034c3188147243602cc0d180c100ba1a946718b99147e34a46ba910f05860b146a88cdb0512370c31c8db9228244a42338db099c7035435180d30c6202cc0a3921b24452e860a3921b01aa1a8c06986d10c62071c1ef80b307ae1a945d092231b291b460e381472436034c06686a71a7a21ec32a83df24421b448fe82e6998f36a42558db08da318dc0e380b3028e486c368924b198e070c047819d19c60b1492691d71a01493635292291a51338e0e380b3011e06740e181472436068c02e86a31a2a359467e818707aa04349208bff07822802368c05d007a09d403886d10f6e1cd418c91910586) (ReplayFast.packedGroup 6 0x20402e80bb0dc61ef43b586f90dae059c93f83a7087605c40b78d9f002236e423992871b611c5604084bd096e36ac6c68d6d07ce0be41d380bb0dc61ef437c876b25251b5e05986a30dae1c540d781ad1b6e34042cb852f108b11046c447158dae001c17f808100ba110442280bb0dca1edc37987151b76338c6e04715800e486c040805d253a493405d8d950dae001c17f921b00d2059c0b080b30d4a1c5407f80d92446220238ac56f0e294a86240889ea53b001c17f86d723d14a266408c6d0aea315a8f2c6a30d4a2eec5d98575175d1b5e22086d7035e36dc25f8d888daf47946ca800724364794926808100ba02ec22086d6a45b06bc6ca51e5800e486c0b3808100ba130c25e84c11b6e11046c48d691b420e9c17c80bb0dc61ef437c87230ed64a626dbc1af03623642155c4c7038e166c2d786a30d4a2ecc6388c6d05560f0c6b2418b85ee446a003c007031636346db8d9522ef1a8c18091769b6f001c0c58d8d096e36520c5c00702ce02cc33a86690d4606bc0c584a31b6e164c9138599245a36a48c5838f238e1a8c6dc8ce3212e1bc469f87bb23c948b625186a30166164c2108cc71b7236662398d989b6f48b42519226831706bc003808100ba062c9209227038a02ec37287b70de61a8c05985931b724a24671418b9b6e489c6b081af010201746db9227038a02ec0e280070dc61ef439186f9035e059c0408db924fe040c1d381f102de05c41568a8102160b04679818b22c6336a6dbc0071b6e071494e529f9b5212cc6dc529d835e020402e80bb0dc61ef43b587230df2059c6dc927f096236c494dc3a725331b44949c16f250f15ac2354db781ae03440d78007010202cc02e86750cd212f425b84c11b5636d46ae8da307ce0bec05d86e50f6e1d8c69a918d0852341c6a7c50d1a9d34d635185e90c5a191c6db4007a526001c69a9286a5274a4c25184a7094a489c884529781160bf406c4475811a11d2003c441000e22649499286913312a42528898a527001c2209227038a36a404081af00ba02ec22b927f035e02040b386e30f7a1be41d38171020e01ac05992311b7a149c0ac528d8d4a022c15d833101b148ee07f81e2800f11040038d8909823652003c4a30882059c040805d035e001c0e286d701753346286842e8daf1b8c3de87230df206bc040910924fe1b4437187bd0ed61be40d784a3018a032c0b38081221249fc23583a708f611f4240816f1b3e336c0c18055014d001e0d784a301ae032c04086a5097a13046d08d5905f602ec37086e30f761ef436b86f90e461dac91d846b000e1b446b482d5057633441608098a4770bec06280cb010211ec23e84811b2e334416a80551ad248ec0544715898e16bc0b386a51b8234fc93f859b0e290c261848cce9b3719d43348d4f870e05722a9c0d10cea19a42a9838702bd154e0d780d701960204352802f020e044c15f817102da0e9c6a742b1835e059c040801107ce05c41d3814682cf154c0b382b101ca03a494142b18562366c0b3928ca51f05a43e851e58e020742158c1671b2a154c0b38d9b0d4602cc2cb85932526489c94785990a1a02046ab8d891aee4a0c867918b0e6647940d28d8b1a02359494b8467021a07c416c86f10dea1eec3cf87010e4a07340b482b0a52f4a3c2a986a30166366c2cb850d02ce020402e8d892316340408681ad252b02ec8b4814aa5274a3c2a986a30166366c2cb81671b12148422b8d8ea51f11042a986a30166366c2c98167251d4a4635182ef0c694a3e2228d8d0b46363a946cdbb1b294a2e0d28d32a50f489c6ca52839a6649f635190971b1949a604684789b37059c2a98d3589863652184c2d51ac9059e2a9816701ca03a40738d350612366a8ecc06905fe03626cdc6a3244e36e484b8d3e9a6b1a8c69890971afd2c9e66a82d51ad9122e6ba82d519b50c260b380e92482154a0b3cb27074e0c240b3848a93af1a8c93e9108891702342a984bb08f20fac8678d970d460a8c0b086a70d4a366c9138d7b089a122c6d1808f058a425c1748d35033a061c4eb4d9b88c244220b3c1670aa60c2425386b1811a12ec23c83eb0d4602cc35885929b33168c222843b1b35059e2a986a301660c2425d8593011a11e41f5847508f6433c59382f9035e020402e80bb0dc21b943dd87b70dae1bcc6cc8d97007e059c9418da51af6113424582c501313696046847907d6009c23a86a705fe499c93480d882cf0c240468553097611e41f590cf0d4602cc2c983e30b2e143459382f9010206bc02e80bb0dc21eec6cc8d97007e1b8c3de86bf0dae07c46ce80151a06059c29191d908ae36926ccc4410d63111421d8d9b0b463662184cb27035e154c0598309094634f43588da123164a1c6dd8db0a50f341425182f91ab60dfc00282691b62489c6be46b1964e0c241d384670d61489e35192269a7b1a8c05984a30b2612ac6d64309964e0be40d78553010202cc02e86a301761b943db86f3061215546d0918b097e34f46824dbb8d4649f2671c6a3016636cc2cb850d00ba338c6dd5285a362341a6ddcda9231634326cec1af010236726d9c4bf098636a26d6c445088236b42d18daa86130c242a980b30d464a3406b83070b261114220928486134a2c59382f9010206bc02e80bb0dc21eec39882a30aa602cc351844124824a1c2c98309088e)) (q (ReplayFast.packedGroup 6 0xf94888814688df01a421843e58022338c040805d079a001c0a3921b244202ec37187bd0e461be4351830707ca11bc1588d8c88df0c1c008816701021a8c35283a7110205c40b7800f0216060c15682c1058a0b0c1588cef19aa352c6dd8057018a02921f2c30724361a8c6b682b1896e18d20a3c01119c60f34040805d028e071405d86e30dca1ef43db86f90e320ac41f28d948857426c6c343e5838a35840088ce30102059c1d38171020e1a9443f80b300ba09a488d837502ae48c2158c42b0022338c040805d028e071405d86e70f3e1dec37187bd0ed6001c0b380b3056236346c492931aca01ac86792531b16030c84d8d8707ca11ac228847b0862363c26f850d0a4216642bf8d908563051c6b0842b0022338c0a381c51b721b4415880cf01ae36a484d8d9f08a210c42378dbc8da3051c6ba42b181160f3435282b088570044671808100ba051c0e280bb0dc61ef439186f9079a10846dc842b1156059c04086a5110205c40b7800f0216060c1568cf314660b04162805919b611fe07b80a48857051c6ca81471ac2059c0038011028e36e4671808100ba071405d86e50f6e1c6437087bb0e620f3405986a504d210ac6ba808b24a6030c23f8637222a0c7416091c7057a0dd40f5824488ff059c0088db90842020402e80bb0dc61ef43b58a3308e636c41f386d0885700440a38ce3038a0f3435280cb01ae35d4158c2bf08560aea0a3c01119c6001c351814724fe0ac491e847f0dae3624315909b0c8a361c2298d928daf020402e80bb0dc61ef439186f9002249fc1e681670d461a941d38bbb110205c40b7800f03060ab416082c505861b5c1a6c05d01761b943db87190dc21eec39886a304d2446c1de834c88ff0044671808100ba001c158923d01761b943db87190dc21eec398814724fe0f340b386a31aba3634134911b06ea18ac8e3925885630044671814724fe0ac43998d6485630044671814724fe0f340b3808100ba19d433482f501761b843dd87310e66354c13482b10c6e0c741c391c68563004493f8610828f051c1588007247a0f340b3808100ba1a9405d86e30f7a1be4391847f1aae0e9c440817102de003c0c182ad05820b1416186d7999246b46a0447f8dca1edc38c86e10f761cc425b805d0d4609a488d918f06ea17a431586370c8a0c748e38d928563001c00881670cea19a43528d8d074e0e1c1ed91c71731051e0b3808100ba1a8c23f84b7221e4a446b281af01761b8c223843b0f7a35cc6b386f90ed6191423982b10c62051c06186d188d611ec270447f879a00443528d5d1ada363417d808b060a0afc15d81af085707ac160847e879b001c6c28007002235fc25b8dbb0022001c6bf84b71aee06bc0b3808100ba49c405d86e30f7a1be4391876b079a460c3998d63243a4a621e6c0071aee06bc0088d7f02ce0204887921d02e205bc222843b020e042c0c18d811af233a402c8503027d00460b380b30cea19a435280110946129c25288992212275c21590cf2316362c6ad83cd048110ae25384a509463684046847907d611346cb43cd871e3414087c3a706fe2cc2008c011079a00446ca8011038a11046d4806b021e358422b844d1b7a367c1f4842b08df14342938d9d1a19043e008810f079b486c9268d95035e020402e80bb0dc61ef43b587230df2486c1e6410f802211046d484bf1b6e004408781c51b2a004406b80cb0d4a11bc15f82bb03d60b046b0847f8102017405d86e50f6e1c640b38269222e09141ba91c688df020402e80bb0dc61ef43b587230df20f3626380070d4e004432b844102ce058435291091aea488c3688bb9099611aa087c0071b0a004622084c7000e059c040805d0022043c90d8dbb2442130c25e84c11b6e36846c48d6901761b8c3de86f90e461dac368811188fe11aa087c4c70882004405986a3079a043c0d781ad1b6e36248c28d00821f11042638011079a059c040805d0d46043c6c48d57219e1ccc13482f31b16359405d86e30f7a18d431586f90ed603240618637222a0b0416282c3199e351c02980a9014a11ec0c1846f055205ba087c4c70882004400381670102017435186a70d4a0bd405d86e30f7a1be436b865b0be61ebc1d38bb7177605c4088810f176a16e4340927d8bd6369692487908f5f131c2208011079a1ccc6b4806b089a10b41f48d668daf131c2208011079a1846351862a879b059c040805d0d461a9406580d7098613046db8d591b120bec13480bb0dc21b943dd87b70e621c643168637222a0c7416091c705760dd488d8d688023001c0b3808100ba1a8c35386a51aee35ec0d790cf09821ccc6be8dbb1ac648749388bb7177602ec308862b176a1b8c32d86810f7a17cc2f586f90f2205c43df8111021e1eba003c0b3000e01a417f801109461b5c1e691e91b2a442c0b380b30d4a37041d38da911024a0236bc6d709460bfc21084ab1b4a499c8bb8cc69b4b36946d546d78946129c25289d680231b5c0088ce3835e4a2c93e8db68023004436b800705fe486c034816701664a1c8f48d951aea1a9467152939b1a12cc6c45287a53e49fe25b84c11b45004600382ff002247a46ca808100ba001c90d82ff0dae00448f4924d017601a40b380b30d4a49fc671c3a7110203640818db88e2b130c25b8db480231b5c003921b02ce017438a924d1b2a) (q (ReplayFast.packedGroup 6 0x41c88c805d03e2005401d8ce919ba09a41bf911a8da31a9404480b3030204546b18ce72372354a16cc167000e1a8c2238d270c5619142208d2082cf051c00380b300ba1a9406580d101ae128c25b84c309820b6403786d1223206040178107022a0afc59381671af636846818ced010a00ec05d86e10dca1eec3db86cd0de646e403881491ab22ede12e837504a5059e35280d7019602cc3688181005e4464068887f02cd2c9e91e92211ac5059e35280d7019602cc0a386d1030200bc15f8115020e446400384c300de12dc16c84a300ba49c40b3808301761b843dd86cd0882226616c8d5d19de46e46bf46d1800e12dc2608d21088234720a3c1471b2a051c0598899164e0bfc36883c2964f2c9c0a3889901661a941e18089175f06040118031085a36a2593c8990d4602cc59385970b2610840a386690ce60f0c88c86d10a6e0bf42d185a505b202cc88c805d1a1a35d46b08d3f06fe48ba593c1471132001c0598b27011a11e401890f71a512c9e0a38421038a22640598cc707861b4417e8d7501061ac63528089016606040839119000e01bc68692511ac20dfc35891c48da31a943684899964e035c06881470786446435280cb016622625d0c08323892c9e5939241028e2c9c06b80b31742499c6dc4ba1800e01bc0a381c501ae032c05986a5078644640c0802f020e0afc36e86b181ca037435846dd8946017436e81678946035c065805d02ce354c67e808506fe02ec8b491d2964f051c1e1911913ae034435280cb0166060401780d710fd29061c48bbe93af1a9406b80cb0166060401782bf020e44644eb8a33836634324ebd14101d2128c02e8d750dbb020c05d86e50f6e1bcc6b0805d1a1a0dfc0a446b19a7e455466d43c3800e34a20a3c00701661a9418083cd0d621a8c18081470c6909063538089010e0234661849d2542347a0a3c241079a0b6400380b30cd21a8c35286730196128c25e84c3098201bc0a384411a421c546d5911903020214683853b020e145c62d8baf0786275a0a3c007098601bc26084a301a2032c1e682d9060202cc02e86a5028e347404182f92232060405d8d03020e1b8437287bb0f6e1b3437981490dba0dfc6ac49d78782471244cc181005e21fe33a86690712096a422c2fb1aa51d8e3238d2684830f34180800701661a9412086b19a323634044913b0302008c08a86b109822112368c0892276060401181150d631ac406c42418d460c041e682d9048218d216cc0070166039406e80e91a7233548aa8d208483001c261806f0982128c06880cb04820be404183cd0166017435280bb0dc21b943dd87b70d9a1bcc16c86dd0882348438a911903021b4468346dd800e02cc02e86a51a3a44640c08d03005e041c08a8ced007601c40a4825d06ea2efa368c1070a2e052a16cc24101060be400384c300de128c02e80bb0dc61ef435f84c1097a032c1e686d10882357416c8daa8da3020c0038813016601743528d1d1ab236840c081f108d2041c08a8015007633b223fc37f174109061e68301000e02cc3528241243635b468a80892276060408a847f23b21ac607a80ff034111fe0038d15011213042208146879b12dc8bb4241a44e0f341808007019612f426184c10482051c0b3806f05f60b621e6c0dd01d22c9a16cc08509460c04003805d01761b943db87630882348438a8d35223246346834147800e02cc3528d1d028e35a2120c00701661a9468981471aa5059e00380b30d4a347c6b58147a3120602037c1b3036e342c88c8d24800f001c07382411b0a09046ca82d9074e059c0a386a50cd201bc9018a40828f09046ca816705b20e9c12086a50cea19a40a38d6085b3001c07382411b0a001c06e848b0483090425b9177000e039c0b38d770d6202cc12084b722ee001c07480e7079a35dc1d386a502ce036c930808710fe0364183920a8483001c07480dd01ce059c3528d7f1b1a2c9c1d3895a80df01bc0034147870e0ddc59840119afa12b46c14007828e001c0b386a30d4a0904008910b1b0a11fc16c83a71b82425c1ef8d3f08570f545cc42d99b2a004644c8011060e497a008c8990da2051c05b84a301660174351801113ae1b746ab8d911b1209a42cb852f0a1a340408682d90de21eec3668071007e10aa4ebc167000e22ae90586b187b61eba008c8990da209040a384a301661a8c25584af002236446c58d990b2500460a384af095600440038167074e22ac3588d3c91570a8c35386a51b5e44a41748cd9058a2a7244cc241028e128c0088167016619d433486a51b1a36ec1d38d5d1132368c8678dab095a4a148d8837f071e2cc244cc147002212ac2578dab0d6236d2368c147094636ec0038d77002235fc0a38167016619d433486a30da235ec8c184ad1b06425c8c583df071e1ebe8e3910c8da3051c0088007095612bc6be86b11b0509060a3800702ce09048858d850da211fa36bc3d522191b4633a86690d4636546ba8dc10116337c84b83df1a7e0f541c3910c88ff00446dc4241828e0f946b2847f23b6118425682411ae111fe257927524de35c21f2c4a30e650f366bf8d63060a494a0a3c3e51b2a1b441f2801119c6020402e83cd000e051c90d922101761b8c3de87230df2059c35283a7110205c40b7800f0216060c15682c1058a0b0c6dc8cf319b6354402b847e8da3) (ReplayFast.packedGroup 6 0x3c05980110cea19a43528479049236446af83a7070e0ddc49d4479a32603fc03380070cea19a46598d8b1ab6133c23c838724c61d5c0ab87b700361c6487d825d2235133e8ce90b488f30f3c9319246849313048c984a3001e03fc059801122ca155c23c87bd0dc61de405d84cf0d621434124857e8d63019c6cd44cf8aae128c1e68067000e19d43348cb5099e353c2bf44798aae130425183cd0ed61ac423c8d8d1b120f9c2358481199e1b7602490ac88f3128c23c46b18ed61c8c37c8557000e4a6c656400f879a00443588d211a1e03b400792268d63489c1e680b30022130c00785530da21ac469d80ed0e291b466d580ed1a6d1ac61d386a50aae256a2a9cd8d01da34ca23cc76b0e461be42ab929a85b3001c65180ed196902ce0598d74849316648da4167809203ec033919d00ee0c7c8cf407d809e0a5c03e40b3800e32a407d8067060202cc06c801900e902ce6b583cd1ada12941808d5300c234546b28007195200448b286750cd21a8c06584c3098235c42ab80b30176038c665804921fa0e1c3d78147866a18b2059cd6b1ad20f9c68a8d710aae12940038ca901f6459437186e50f7a1edc3b5871908d611ec23e84811ace332c02780a921fa0ca40a382488023004417c82f71aad00464228d64801f13048c984c309460f348b280bb00220f74059800f24023462007c4a30982464c05d86e50f6e1c642618007001e09740a38cad1aae362414b918f0bd2364a0a3c3750f5e498c2ab83771abd003e25184c1232602ec37187bd0e461be426180c5079a0c041a083390c8e0b0400783a71b1a362421f8d928167128c260919301761b943db8719018a032c18080b31a26347456981f1049609742f48763068102ce25184c1232602ec37287b70e321b8c3de87230df2130c33a8669070e02cc12e911b1aae356c6af85570f5d02ce26091930986031418083410672191c160800f074e355c6c48d9303e217a4125400f855a003c0f881711ab6155c6af40118dce1e7c3bd86e30f7a1be42518d651ad634546b68d711a5e155c2cd857f0a1a154a003c00701661a940088d190112060401881471b1611e425e8d94828f001c008891b1a321a9404480b30302041c011802f028e1b448fb808502ce355c90d8b271b2a0c1c1a682d9036a36441e1c4c31b750b6602e82d901750d362518dba85b3017437086e50f761edc36686f300e22edc0a44167810a001c008891b1a321a9404480b303020454675913b0306051c36891f71aee46e436787bd0db2059c0da81a71b2234cc9419155199e120404b4167828e00446bb80071236346435280890166060408a8ceb0da246e436687bb0de21b841798085020e017435180bb0296128c256850d0b2e3642008c01102ce0b642309109011a02cc35283c3030200c423c84b106990b6625e8dba82cf00440b3808d01661a9416c8181006211e44eb84b11b710b661e18167a19e001c05984bd24d200c41f590f71a3610ec68e401180220f0c88c8a3300220b64884801102ce486c1e186a5011202cc0c081070062051c3689119000e204c6c2914105b2017435180850d6202ec2568467094a37046dc909707be34fc1ea896e8d63343437287b70de601a402e8da919a2052a0b3c011078644645198011038a051c16c83c30112446436886a501660604017810702ce1a9404480b3175d0b66008814705b2486c1e191190da228cc1e180b32282108466386a30d621b742208dad2482164a36ec6a5011202cc0c081072232450402e86a3010a343405d86e50f6e1bcc36e92550b2d1b7622092408d630f0c35280890166060408391190842331c02e86b1010a02ec37287b70de63434928814a8d6301746b58d051b5e020c28b929485b3108400880070786446416c806f19c6275c92042d9828e00440e283c30d4a02240598181020e00bc33491190da21084351867302ce0b642cb85930a6e168c1a6c4411b710b6600881c507860b642108cc70d610b660428db082cf1a9406b82bf0db900460b38dbb05b2059c0a3800701661a8c1a69119002206cc0db81a900de338c67b85970a42425c6848457250900460a3816705b20d34044911901661b443528181022a47a4182810724e2017435180110b2e14343998d5319f6356c041814b0de21bd43dd879f0d9a1b9c44c80ba8e67059c059814705b20d3404491190da21a940c08023006249c4399842d1af5226633a8669071e051c00388130d46129423388990f5e425c1ef4011828e059c16c834d011202cc3528181004600c4008842d1ab100460a3816705b20d34044911901661b4435281810046041c018927100221cce134842d24f2340a008c1471afa35ec8ad8cff002202148e2850d08650d36938800701661a8c68b8d1f1a3a344c0738269069a165c2978cf5036649e21a6c0070e66345440980851a2e09a4073805d0d461a940378d250d860d343158637222a0aa42a88bba85b3059c6dd82d88d7f03dc0d042d982ce108416c911919c6051c368927123d20c1435f8d7d1ab649ec6824ce3800e02cc33486a30ce606cc0d4806f19ee165c2c985a50a6d1b4605980e501ce461c93046bf87ce12ac04292710d4a02240598181020e446402e80bb0dc21b8c37287bb0f7a1edc36686bf0de61c643688ce319f6470c0a54ce38d4a02240598181022a))))) (q (q (q (ReplayFast.packedGroup 6 0x332c67e8481030e0dfc4f144798d4a336469d8db50493061c24089f0838b16bc00386a5213a32e465a8ca30b362eca0b3c6a5166e2cc42328b2a8123003c06a92271b2a003c06a92271b62024400780d5244e19a406080cd0cea043c1c78167037a001c3528cbd1ac234346d4824906fe370c2f48b3516ee488c0b482d5033a27aa0b3c6750cd2043c1c7800f01aa489c06080d3019a031c3528167028e35d415d857f057d043e334800f0cea06ec1c383dd0aaa1eba048c00f01aa489c6d8800f01aa489c0e28669034619d4048838f08f206f408782d5198e02043528d611a1a36e46d48d3f24460dfc08680ed166a108c8e2410f998e464c353849d0d4a35846868db919b6043c1bf8481074e2caa23cc091001e0354913919301a6031c35281671aea0aec15f82c103d61ac2048c00f01aa489c0e28cc72326020406686750cd206ec0e1814708f235d490c838707ba1ebc2ab8d4d1b6a34ec16a809119b1043e0408db9091644c469f80918902038c02191a2801f024469480911b2a0244352800f01160bf415f802505aa0a8c33a86690d82108494086c5021e0e3c6d885818d4e12742c08d6106fe36e424591fd09022d3a362c10309660362360c0910d4a003c04582fd057e009408786c1061236c404582fd0d4a0aec16082bf232607ac15186b1810234346dc848b226236a408686b08d8302446d886a5001e022c17e82bf004a0aec048814701f619a40878675071e15fe00e86c10afe1b12360c6730cd214ec2aa8b6724a236a2184c103048312d406c410f8d4a003c04582fd04820afa048c6a5001e022c17e82bf05aa19d433486a70ce60f3424e810f098613040488d251a3a346468f8d131a42330c1208481071e33d429d837f0a2e2d32048c00f021e130426186a705aa0f3424e86a501160bf415f82a30cd219cc0488d8b1b1a0c246c88d89048212042ab8d010a76145c608410f8d4a022c17e82bf004a1a8c94686308123020404883cd001e022c17e86a505760b0415f82d524320a8c8c9926d24ee043c12086c11ab634146d08dab19a636bc17d837f021a145c07191c48d8349b43348675071e489c062919301020b541e686a501160bf415f81eb004a007415d82c12432160408686c10aae1b168ac87ae8d8336d46d38d4d19b21ac61f380430902038c04c80150d821b6a2c0c6a7093a1a8c352924f1a0e33042408ba3183e0f045a7410f800e043c6594241805e009433a8669070e055a087c007194e32d46528c9b05f6010c24080e30167468404c400f801e02449168d288123024468c926d00dd02469368db6801f459400780b31a52043c1208d951b6219d4334838f002210840a380fb012213161bb84c48aff155c927837f1abd02461d386a30d4a217442f8b31166e119c2ab8d0d08d204346b08dc11b6607c42cb850d1b3a054437a86f30f3e1edc36287250df60054156816b006e02441608183014a336a120c0b31b2a02cc6d8810f016634a41d386750cd2003c1c78167028e15fc25a82408aff03ec03286690d461a9433985930b2e14dc2d28075009601248cc83dd23be27e423fc9df077a27ba120c3a7028e1a9423f8241166111fe23f84c586f233ea23fc37f1a19090606280d10d4e1a9459b8b3508ca35846d48b2b0bd212746e1804902df0a5c03b4167874e48e4262410f9aea02ce33a8669001e0e3c00386a706020f3405982af1a32347c6508d1319ea348403280fb06fe043c26080d9010e059c120410f9a2633d41bf86690ce649b468e853b1a4a145c2a88b6681670c0400786a30166475c33a8669071e00448b2867324da14ec087816f1b16355c6c48d911a02145c2ab837b16cd05be339866924da14ec91383cd0d4a0e9c0b784c5249e11fc6ad8da11b5e0dfc28b8b2e898b1a944ad447f8d4e1a9492785571abe0dfc59b846516561b7424e416f8ce619a429d84a3232616bc262924f02de04346ad8da11b5e1b4423f44c58d4a2cc48f28d5f06fe342a0b7c4a30aae493c6af8d3b0e2a04341bf80ed0e71043e33a8669071e001c3528ca7193e32b484e810e81670f3418086750cd20e3c00386a7195235946b58d5319fa019407d837f0166130406c808710e621a40b3c49d08ca2192059ccfd0cd219cc9368d690a7635c428b855716cd003e0078d29028e05bc07d857f0166003c694816f098a051c6ca8d29074e462c21080fb00ce1a9469f91fd110203648ce816713e6061c66d44c5828e03ec262857f899e03ec03386750cd20e1c0ab80290036036419190fa898b051c6ca8db101f6019c35184790b26165c29185b3049236a46de84431b8511e607d8da91b82155c23c82490b5e15fc6dc416f818a003c059814702de1ac426284bf0966149c2d591b4898b051c35880c500ce004433a8669098a160485781e703060f3c1c38157020e36541d386ff0e670ddc6b0416f801e36c4007916500ce02cc0a38733231612d40088d952326128c06283a71b72155469f80ed01761b8c3de86f90e462a040b74733898a10842598db10b5e37042ab92871b2a15fe35283a71766166c69f44c5818a131426382491b6237042ab92871b2a11e635283a7176a35842f48dc284930a5c32891050c1d051e0038cbc801f489c00780ff0602019c00386750cd21a8c1248ca1099e0e1c0ab801b028e43ea124c4c10986) (ReplayFast.packedGroup 6 0x184223ccd771a6603ac23c86118dc21eec39882a506390c6604086a5095a155c88b889317322fa416082a9211a35920e6c0eb034a001c65686a30b26165c8c585990a1a3404086814b0de21eec3808731039a0c640c181870582467c667448b89861842152c4c30d460a92215c0f900ca466c0f041678d46059c1dd8b5488432ddc5bd85f516e90aee35292391731024604882bb1b610ab6156804901e210aa15dc00f0aaa22aa077c08b0d4e1a948a682ba8123003c93881af01021a9c352809101160c1415d82bf058200940fa82ed084203cc35883e501b2122c25b84c11ab635f46a48dab2326097c07746b181220c14925448b8d4e003c048808b060a1a9415d82bf03ea0bb421080f3004a0b0493881af01020f9406c84c30982464c37a88ab0aae1c548f680ef81de0f4488b442181221a94182808b057e07d415d82c1001e49c40d780810842356c6be8d491a6e018412f83d501d60f9488b4421801e024418286a30d821a9c04583050d4a0aec15f81f505da00941609271035e020400383e50842130c06c80f10dfe32aa210c3df24e206bc04086fb0dfe03c406c84b7098216bc8c9848b1aba34b42108d5e891702040d7927109161b843dd87310d4618b431b86b11a763534075825f23211bfe0038ca7194646f48e7806107aa445a37dc0070d461a946558d311b0603c42ab80d9096e16bc6bf859b17ca2ecc1dd8c7081231a8c04880d30d83035431a4091801e19d433486a5012235f46b583a7070e0f6c93183d11651160607784a9017515fe2fd87c08857001c0f48cb2855b35ac6be86a70d4a4972048c00f0d4602441569097085615fc2c086c1009242da360c6a3212e003c003909d115516061d3800f24e206bc04086a70d4a0ba436082c501c22a7441d8a9f0aae119c6af80bb03e21c9a2bfc6a3212e1bd2215c6a3212e1602156c091096e003c93881af0102001c35186a507be0ab46538d531aaa34b403280fd074e0f540758879173e2e6423385570176357c37085930f76166438081cf030a061c6728cc900a201d2156c00f07be024425b92710d46018421585930b320ab42bf83a70dfe22ac1e886fa8dff003c0488061085649c41ef84b70d46164c2cc82ad0afe0e9c69888ab07a61bee25b86a30d4a2e7c2328b9309aa18aa2bfc4b70d46164c2d1859907be49c43528d631a5e35bc1ea80eb115615fc5cf846508ce2e4c93984931ad210dc6b3457f835e020433a866902d2073c383879f0dce02ec2339277168e462c1c742ad80c206bc04086a70d4a0ba40ce86fb074e07c437f857f0e46331416280e1153e0ab423391ba8e471c8c352922905921c9602690928e47001c3528ca324b6326a37fc3a70d4a34c4666818707a627ba37dc1af0102358c6658d2f030e03841ea81cf13fe27ec383846715a91b4637380ba8857018400783df24e206bc04086a5049210ac1d386f51156155c69d83d501d62e7c23380bb0dce1e7c3ac86d08deb1ac46c1442b811e131c89388aa84931a9c35282e9033a09241d3842b0afe155c69d925b19b115fe3528b99153a0f541628cc488571a946988ccd1b06061c2ab89f28493358c6658d2f1ae2061c1ea855713f5042e00386a5195232ac651909d074e10aa048c00f0122042c6a983a704921b746aa8d531aba1a9c35282e9093a332424082c51535042e00780910492042c36e857e8da30ddc92346c5894a47022bfc4c30d46165c28685930b4a15bc93886a70d4a0ba424e857f074e1b146bf8cd5058a2a7c54e846515351b1625286c5199a335c0778d9d198210f48d746c5874e03e403286a509022a6c16282c723d635122bfd2711ac6332c6b68d6f01c21294939843d1ad1042e0309271035e15fc2c083a703e21ac46da84a501f202046c180ef01761b8c3de86f90e460ab4160919f22c6060c678810b02d516063588d708aff1a9c35282e9093a15fc1d386c10b0235fc6da82c50aae2a72360ccd90d63155c45545818d4a120454d8ba3058a155c6c1457f8cea19a435186a5199635c46b6855709022e8c60f83c1070e2d3a124c00f012201948d48248891711e46bf8d391b6a03ac91a4479894a02ec07780ed1a6110861ea85570b362f92124c00f07be19d433486a30d4e12740ce84210986164c2cb85b30a460e3c12444218d4e0ba435285af08420e9c23c855713e62e8c5d98b99153a024c0e48cc4884316bc6b18ccb1a5e35c46b6848107aa166c5e74091a4e206bc0408007194e32d46548cab00c203bc25283a703e202ec37186e70f7a1e7c37c87230eb20ab416082c50586326c652808700a602448b180f3193a0294085818302d502461d381af000e1a8c65181c507aa130c2c98597248e16cc1bf8523193d003e00791710122122c6ca42d5803a01da087d1031b0d02462458db10d4a003c06980c7021e0afc019809101aa0334216410f801e0b540de810f091603040668147225619d4334838f033a10841d386a51ac234fc66d8d0d06fe061c4ef44219aa6332c67e8d2f06fe061c2aa89e685ab19d4334810f071e122c0488421001e034c06386a50afe0a8c16a82bf0066160484a81468b0310842c0457f9aea0e9c39986a523fa2cc2245c87b001d092635386a5093a067424583a702ce15fc1bf8d5d1a5a0924664457f8d4a33dc68382491981122e6b68d2f1aa6)) (q (ReplayFast.packedGroup 6 0x45d41bd823c80eb00c400d841c80df44640b088890372455404486a5030201bc00d802301fe01d211ec36714e90736352916680e71a940078089002206e40c0801b004603fc88c86750cd20e3c00381cd00e632b20e6c6a5011206e40c0801b004603fc8aa81611112446403b806e82cf07343d7406f800e1a9c6538cb3193e0dfc65e8945079a119424e893e8023003c88c807902c201bc48d8d8b1aae34cc0d382af04ba0dec00891ff05fa0cac0b38d94802302146ab80111aca446c38e8d950efa0f343748d8d0aa608f2157c007055e32b2088c1110f5d01be007806f01f60ab40f442af855a03ec8a842ad809602243528ae684970f4c12542a587a61d0a125cb2905522a1a0b3c6a30c590446232811106f2059a0e6c46502cf059c59c416d809a4292088ccfb19ee0f4c1bb8b3880f3017c0308cfa80df44640448007194e32cc6518c9f05f606a41bf8cbd010a018400386a506020f3465a82d9094a02ec37287b70e3201bc12581eb03e20afc654406f8602001c351862d0c6a191c2608cbb0bd232c2007c0070cd2003c0378d1f194234a418380911a3a12ac03c811102da345c0038ca11a3201a433a866907b60aec1e88cf507120de41298a3103e609cc68841119a2e024468e80631a32486c68a82f9000e32848b28d0f035203ac1ea811104ba0a1c8fd91168223486c68c8d0f0352345417c8d1701d60f540038ca123e6345c0488d1d00c60c1c90d8d1522ca344416191dc80f301bc0078d29012234741e681cd1a4210fc693406f801e001c3348111195a05b4088800f00de01e40038cad00d219d433483db05760e246ca8007195a03e4034830705aa094a03cc00700f232b2088c00f0cd204440b682ac82230a941d3811100de003c03486750cd20ab415782bb07120ac46c286a51a1a0f441bc8b28857742d48cc90fa85630c1c03486750cd20e2412c42af82220f6a156c2a5074e044400780070d4a32ac0a383db055a0f445cc42ad800e0f0c84e42a5801e486c0888b27035e01bc8b280070d4e32a46b18d6b054a097414383db05ce0f4436e8ccb0592038456d8aa3107a119c88b42a5801e486c6ba8111001e01a490d806f07b6001c65486750cd20c1c152801d2332094c85a8388854b001c90d8ca901f245aa088c00f00de044403c81468223003c03782a500f30a2c17f8069022201e2155c1bb01b10a96048800719620f3465a81cd087e32ea0e6c2ff0d4648aa0e2c4c323b1044600e825480f30a2c07f916a80df003c90d916500de01e46c58d950d460c1c158834d1a6606946bb80eb24362c9c0488d8900c602ec37187bd0ed60f9c6c68dbb098636442ab811080f301bc1ef800f2436001c03c8cb3055a34da085c1f3046d01e6007806f07be042c03c866902db0a3c34d4079801e01bc1ef810b243605b46ba83a7039a01a403c416d801e01bc1ef810b035e486c593916500d21a8c183809102da12dc07e86310c6e19140e283a7039a121a124c0eb01be33320e6c6a70d4a012c0249199009e477c24f89f313ee11944f841c59ac634bc93b8d691ae603ac03180bb0dc21eec398919104ba09dc8bc8d4282db003c183806f07be042c90d80690d461a9c6dd80c509860924024862d0cb60a3c03b410ba436042c1e1814680df003c037814701f60a2c17f810f80d20b5412a406f80de003c17f86a3098618d2037c00f243645946db806f1b1636442ab8d951b2212b40038cad01f60a2c699921b00d20f340488d8d0aa63624155806307ce02ec37187bd0ed611ac23e810e80df003c90d806f1ad60e9c6d88007196603ec1458daf1a6e01a435283cd0b5e36ac2cd8073009601248cc91df13e901be007921b00de0f746ba83a705760f4c69f406f801e0bfc90d8669079a01bc07d828b07ba0d04323869a812313046dd406f800e32a41d381c4801f003c0488d1f02da01bc6948d170d46425c69081bd1a2601840428d1924e2130c2c985a51a460f6c0e686c5036633d48c5843d1a39073637287b70e320732037c16d0122347c042800f1a5234940038ca101f2345c6898d190cea19a4351867300de0f6c1c388ab07a20ddc5a485790ae62cf45a085a9099e14d2037cd251a3201bc689806124e2345c69085810dca1edc38c83db039b344c0308d190cea19a41c391ef07a20ddc4318ad322360c1468a416d8122347c0078d1924e2345c1ef8d0f02da34a468c8d13055e19d433481cd0956119c68e86d7071e21ec8c541cd810a0a9407581a900c202ec373879f0eb21b843dd873107aa1a948c8831b0582073468a808b2119073615786a505520f1c1218b9c82db003c0488d171a1e03ac68c83d503520f7c68980611a3e021493886750cd21a8c69286c301761b8437287bb0f6e1cc438c838723de0ddc8c8886315a618dc06b862b1a51024600780911b1607346ca816d07b606f4003842b195905b66bb8d571b22155c1ed816d096e19a4351862b0c8a1a6a0b6c2671b2236dc0038cad01f20bcc03080811b1a160437186e50f7a1edc37c871909163404086837b02da09140c18b8903c1122e07c84ce88f3013c84941cd8122003c6c581cd1b290c662cc81d0839b35dc69980eb034a0f7c6ab82f300c202041eb82670632364423c8611017612ac6c48007195a363407e84c305e6018443d848b0c6e0732308c0eb05e6) (q (ReplayFast.packedGroup 6 0x329215dc00719450ac60038c9a855f001c65042ad800e32b2152c00719750a4630f86a88497473403842498376019c89b423d892a1aa20c0c62305cd05f617a80eb07aa0c52023c377008d059e02690ac822306bc030837f242503be0118031085903860de85a503c502ee2d281e4816701ac2194091837a165a03cc10109c101de3be875a808f0bec03081af248e011c88d4073835a01be1bd8004808f1c643db8756802b0ddc1bc8f2a8023001c64f837b194d003e00386750cd21a9c352800f02c2446400883db0712222400a8cb31b1635f4682915f00ca0f445948047243635ac154807905d20b9c02480f122a5011e33a8669001e44641c4801107b61a9400a8d0522be35f46c583d11652017c17a81611112356c8f8806f1a6e06e48aa8cd301c2011c6b580ef060a36c2037c015002235f48f88d5b07b619d4334800f22320e24682915f1b160f443528b2910c206cc02f82f502c2222407580471ad647fc160916d07ca36c2023d11b0552433200ac00f0cea19a488c838901121a9400a81b9030200bc011804700de3654183825a80df003c00a81b922aa011c667913b032233ac02081611236017c0088d770d4a02240c0802f030602146ab837b04ce01bc54a8d6480df0bcc070911b058a1b7a023c015001e06e489d819122aa058433a866922320e24444801107b61a9c11e87af08ce1194023921b164e0ba4037807300ee0a1c164837900f31a8c3528a87150a0eec54b4077801e446400883db002a06e48aa913b0322058433a8669071222243d7846708ca011c90d8b2700de08f435280890302006c0be837902cd01ce007911900220f6c00a81b922aa44ec0c881610cea19a41c488890f5e119c232804724362c9c037823d01f21a94044818100461a9c6c28379060e059c06c84b7093901be353921b05d2021435186a519fe33746608cfd07a2010407082c501222a9c54c83c50165011e00781610cea19a488c8389111200441ed8015047a06e48aa86a7098a0ac40b34015810a003c0b086750cd244641c4801107b601cc03b825d002a246c6998d7700be069c0238d5724360a1c5938d651a8e0b0c6ca834d22d9011e1eb81611236069c02f808511121a941bd82f3167e2ca4233916d05820aa48ff8d64802b01dc12e800f002201cc04281610cea19a488c838911120f6c35387af08ce119400a921b050e2c9c1738079017643dc0698111008e34ac69783d106f20b0c54340478366017c59381610cea19a488c838911120f6c02391f500dd04463528d311ac60de412540bb83662c9c0b086750cd244641c4888907b6041c08a80bb00de34ac67083d106f21d0a037c1b300be0de403740bb836634c46a28ce906f20a9203cc085223202441574015801e058433a866922320e24444801107b61ebc233807704ba01cc04280890d4a01e426292710222005412480d30346070414882ad057602ec8a5806e8177068c6968ce1146e04246df406f8d4a03ac1ea911701762ca437282a90f6e339c379806e8577003c35391f50563127423c849e855b1ebc2a88d828523446467b8cff01d6118a124c2ad00ca0224352913b0302045488081a082570dec1338a3080ef003c0088073001e0ab4032812b018201da0bec6a721321272095c00f055a019404486a52276060408a90fd034101ce33a866922320e241ed8089000e32b46558c9f05220bd41e8837902fa28c466f8267194d00561ef911900f219d4334838f0522021412e8161025649c43d7846708d2119415781b3002a034c06082491a6234b4695837f16fa28dc38e877d0dd21b1c05d80e1248a04240394249836649c488c8079008e47d415880eb07aa02ec88b86e105821eec8cf87010306072a023c24901de011c1ea82c9222d011e6668d451ac60b1c02180b2802b446403c9271055e02243528181020e045415d8d2d1a5633841bf81ed008e091400a915d0e390aee35280890302045489d8183036649c488c8079056203ac1ea913e856301e46aa8ce91a8a456c0f6913500dd0abe88c8cf719fe33e40d480eb07aa445c16082c323fe33f2148c08504ba058409591190112001c33a8669195a32ac64f823d05ea017c0d983df237a328c0be83d523fe337c160838f222e119c36b423d810a06e489d81910306455488c80070d4632ac64f91d11936327417a805f0366010411e80950db21ef437186c5017632d42569097197108f600382c1058a47fc654409180c6340c0488d0c82fb021488c8007195646f464f8ca300be06cc1ea817d193a042411e81c1197212b405d86e10dca1eec3db87010de607440a4814b06ea15c43d7423d800e446464f805f010a1a8c89d818303961c1438387b70f3e1bcc373814b0176143425184ad0b2e32e20bec007195232ac35391f5022a326c17490f7058a2a8c0e08551197101be0848148802300440be828b00dd05f60088069001e446404486750cd21a940be81b9030200bc520417d8022486c034800f223219d433486a707ba0e240be9107177e0bac037801d01ea01da037c011001e001c0378cbc839b02240e0830880e7011c00a406f85fe01a488c80890d461a9431a887f01aa00bc0c04011801e44640b08089000e19d433486a5071e00440dc9155227606040c8802f039a01cc037891b195a355c6678ceb1aca0a448fc836f1a8e) (ReplayFast.packedGroup 6 0xb1c1618ec2858b3af41628fac99a716dc2e34cc581163314669818703123bb2669ccc5010e022c74481851d653346046800e999f07740ce4ccd8c02171a665c7d10fbe04a43fa4cc7998e0dfc7688f13031a3a7a664c03900e1331e04380891eb23b740c68ea48ea3187417446e38dc61d42662c087011602247538f5b031a3b7a661c3c1113532ce0438089196332c46594cc18052031c0ab4cb199623bbc0c48eb4996732cc7ae4cbd82da0f8265dcf751f22061c7634cb9810e02240ce4cb7831a06147574cb58e3a1f1a659cee1031a3aa2658c185030e3a32657c30303f60952656c0ff050a07cc17f8cab846e0cf4654c6190d51329e17f81f3050a095252dc0550151080e52d84031499080610082030cf932960f9828904a9328e2d285949943021425686fe84c7098c0f68212993f1a043574c9d81fe06f406c4c9b898210c264bcc971c8609b47ee4c9784fe099c13e8e2e977f16dc2e54bbb80b61dfa5dbc48108fa3a3a5d7c4c1090d2e7e08080f31d292e661fa90c69727015c0a14095a42a02525c4c109021a3a025bec05f25292dd602d803496ab06fc08d815e969b14845a4c4bf08612d1e17f828b06792ce630a8b3785460ec21a1c2e101ea02a219dc34301860cea598c2a91ff92cae1ab83b096530de47964b278b6a171a573c5ed15b71b643c149e78cde0dba0a2c69113cd05060a2801b02812b562828ad38cda1a72553c5c50e221e6a20fc623082f105c00f841e954703dc0544a9f8cf2179254ec68f0d392a6e1a883b6953308b41b84a9786a20dba54ac69707112a1e2778506950b0d3c1b847298dba1ca2540c40f0bc929060ee83dc946f16f401a4a3384461eba4ffc1370a1127de2de85bb006927c64f585ae93df18a406c49eb83b6075406c49e78c0e1a6a4efc32f07bd275e1a883b092370cbc32b486183ea0ae23b2c13906e5136e19483da802b218400a837b1fc1091e25a84db01b1002e0308765232a44948cb800b048d22ae04380f301b11c0e6d285ec8397072c3818094913311d48df9268911322640d688889133226478b81b51eed22660d981af036e3c62444c1b1035e3d02120c1bd0202090243fc2f507aa0f1a43dc2f507aa2a9403b83c690f321e480a8451201921e621d8445202121ce1808649096e18ba430c0151e7921760df811b02f121162c78693091520f61498c9690770de40a4481382420d440bc407d81f601f23e1c115037206440bc47bf846a08dc1a9836e8f7b1e4c8b147bb87ea0fcc33e47b98966431a3dbc4ef0a091ed631384868f6719ac34d47b18982431a3d7c34f06d91eb632686a88b4f169c0f345838d26160c23447a986f605223cfc01922a11e7600c81e88f2f0ddc0c542ab80ce0aaa3cac64f0d5105ae1d381af02d51e4e17086a88f1f04fc0a2811706d91e2607d81e88f0f186c35447818226057a381d1b70e051dfe1f6841c8efb006c0f4477b897e1dea377c6ef0db51dee29784308ef31d840c5477786920ea23bac41d0c3e1272325c64b0d511dce019841a8edf07dc11b476b8dfe450a3b4c02f04751d8e0fb823a8ec31c6c36183988ebf0dec0c5913301e11d762ed841c8d731b9c35c4493834a061401d824a87df03dc24980a8847b03cc11e80a687db0fbc1f6867c8eb7014c171849701511d66038912f01e11d4e17186a889bf040426f47498bb21aa23a3c04d03d11d168ea818a871b056434b8386870b0e14337838c84e30184138474381be468a3a0c04b03d11cce04192108e5f0bd48c8472b85f63672393c06b21e505be035816e8e47069c89e471f80fe4992038c05d00e105ae040816a848b0184122409980fe02620b8c08102e1025603f809488db0214236442980c610a2123c061048d054602f81508297017c0a5414f80be053a0a4c05f029111ae042846a812f01fc04b471d8f721ec238cc7b90f251c563dc87728e231ee43c3470d8f7e1caa385c7b70e891c1e3db870c8ddf1edc37746ff8f7648da37dc7bb0ed11be63af87528deb1d7c3a046f38ebe1cba378c75f0e3d1ba63c0877e8dcf1e043ba46e58f021dba371c7a90f391b863d487948dbf1ea43c446b78f861ada36ec7c30f2d1b663e1878e8daf1d743b046c78efa1d22362c77d0e211b0e3cf87468d831e7c38346bb8f7a1c2a333c7b50ccd1ae63d986668d6f1eb4333456d8eee15b2125c0e500ba092a35ac3a7035e0be41e3418b80c2062a078c10d00be455a024c0f100924542237c4b308dd1ac634790f08c23022c86c45818116435a2a9c06b212114d608090a88157021c05540a9810e02a2129c06904a511de046847684b701a412d425780d2095a12ac06904a909660348258857f022c15f42b781160ada15cc08b0571133e045908a857b022c15e44c58d461aea245c6a30d6d0ece35283b2890f1a8c35a44698d461ae20abc06702ad0576033815c82bf019c0af407b80ca01ea053c087014d029604380a482b7019c0ad415980ce05621dac6a507690ec635283b082470224091417b811205ea0bcc08902f105fe044817e885f01ac217443180d610c2233c461001d119600391c888c70fc485f443381fa428a216c04f215910ae034908087cb001c65c43cd800e32da1e2c00719690f0e0038cb2871f001c658434d800e32ba18dc00719550b660038ca885ab001c65342c9800e)))) (q (q (ReplayFast.packedGroup 6 0x5fc018913901aa3686934800e899f0c0c2674d9fa0023ffc21d8e329b3b0fac2844d9b883614126ccc66f07610b3e10882ce9b2f0d5c1c34ccd841a33326cac54b0d39364e34186ac9b2317e41058b269b1f0bfc12c4d8d83e6095a6c5c35107653626142920e82fb0b0c0be4d87897a0c143174d8583da09841224d839afa36062ad8d7f8ace26026bec98d0abe235a6bdc0f505ba0cfa6bcc4411aad025601c80949aef173441a863c9aeb07b417d82449ae707d411b41cb87d2154a057c0b5015e061c1638043039516060fd8580812b037404a80709ae303e403d4d6f81ca01c26b6c28d04b135ae25d85929ad30ce430e83409acf03fc19c8d41068118b60f9825a8c5718ac06b862c95cf16d45738b269acb19ac3388677051a07fc17f82549ac701540524d61809e07a2684c0fb1a11357e03d87a7018a007c0594d5d8b46163a6adc1a701d62df20a5c1b50a2e052a6acc4050a7e41026abcd57089a114c8334d57a07e116482240df831a037c04b412d8082037c0964d558bbe354e33b85089aa3382470684351c15353e21a8dfa9a6f10fc69b472386fe1c8a6a6c3bd193d352e221844f1ca535266a4904108b641126a4c45108a641b26a3c43b088e111482b42f785ee46926a2ce67086e39726a1c4371c75350630e86a89a7f1a3434f446781a2019401392690787119c1e14d3d9cd6120c6eb4d3b804e005c20e861f083134e67ca84411f2d34de21c8e568e8702043a14d358b6a1712699c2fb24f11d7601380170eb904b60c6812c8ccb19947b081891d7119960c681851d59197e332865f0a3134c68b081489a5f188c05184a09a5b34b46ee8dc5030e376a696cd2d1b9206246ff4d2d831a06146e346ef84221732096c0970dde04b23b8c7850ee134ae7a3837b1fd534a61ca87d29a4f1a3434d4d258c32177a691c4e921dd347e0358d1f1a4311042268f009a3f01ac0328d1d9bca10d46f14d1b86f637d268cc85704712006347869a8a6f14dc3478d188a6f200468c85370a861fca68cc8010a821fda29bc06b00ce13bc29b47fb900215643fd4d178d221a6a68ac017004a187c311823a9a27203421187f69a231f4c3f483950fc12a7e310822d153e0db2687cd0b1a1b1f843e983930fb51ae634386b921dd342e03480670709342614b807a90ff06a443f4d0785e609c2682c3570765340e29381589a03013c3d34cffa182431a67ec0d5018a079a67dc695091533e61e8827f063905462ab8170821b06b4086815099ef13d467ac3f90cf933c60ef8cf099e706740d0811521e933c626b85ae99df24c446f8ced825226423e7c7cf0fe604a43ed4ce980ce056401480d899bf01a412a802b01b1024e4848093119d32ce34690e50c861a7a553c6a50d5122be34b867c914b1014436c5b70b89219634a8468906f1a5c29848338b6e2a9c309482186aa04cc1b847518b72184a381c62301460ba2302c8211982032c064860510521c0c3468635107222bc1e0837b1e891c0e34d86050b9e1d44668870310ae20ca381c5c10c1d18162e786050e0621c4452886d106e16d4043808b164e171410282eb0c46100c43248378b9e181441b88bf8f0a22ee3d183db061618f2452c5cf19a2215e31086a88e072044410834b0b9e18140158cd1010e00a404586890486229431088a9115e0bac1b0869b0ba619f427388570b721c0a42bc39310ad229612185cf114a22be2e787510196032431788210c0a00ac1298cc1005a022c347868d016622ec34c8fe91fa202241e083a7165222bc78a85151ed522ee04580891f9e3dbc1d38fe6914b1d4466e48378ea221d441b8cb30ea222ec45f80870116230c2dc8cdf0f062c9c2e2820505d6188c20188a499bf22fc46185b90d1220dc12186d90bd93376307869a996722a41c98858906b1c443d246058b9e1d4430288370bfa22fa302c6050bf620d2454c0870116188411682ea9107021c0458329107f088c17245cf8b9e208641f8883199e20842af8880907f1564440481f86f23e822e7c7e50b9e333c67488a9103e32cc34e481f903e152c2b4883e9967330406580c90d1a18d442483c1118b3d14456c37b1fd122a666787d119d233946678cc10196031c04487fd02d222a434e868d0b2e33b465982a9115a15e44624cb3811602247b383771ee122a6044808719be024c01480190a9604fc65985a90fe21dd60468087005a00643ba849a8ff3169423445cf8b9e1fe466e88a90ab622c266ec5cf0ff23372675cfed06f63d223fcc6b10ff122d632683da8b9f14346778ceb0ade22d434684870d361a742e7854c99d733bc28687e50196031c678868d0d361a742c784870b9e14342a645cf99a202340438029005602240cf86a919d6140428181390c86126c1b0867d0b9e1892678c50d19d2330406580c70b2a22e41e0881c91733d041bd8fe4916b22e44588575116922e62b88579117133be28680cb018e163c3f28cc119d233bc3fe8571100933be0448ced251e1ff2676cf1906f63db2675c0cb017a19142714ce9819200ac12d4ce7867a0f82672c5491539338e3e8855f0ff933861e08b3099bf3a7c1bd8ea499bb15843fa4cdb866a196a422c8450989336633c836c8e7f1b7c39f4751810e022c1978750999f021c0448cce99af15145434cc79dd6061c7424cb3810e02246638cb299ab) (ReplayFast.packedGroup 6 0xd5c34a8d8097072e0c5f9c5610ab230e25c1d08b18812c8e377883521052c863058d2696373ef428b8f24959b108c67c4a0b899a1a042fd85750f81246e59087b518d914c627785308f6b15746114707937215644d74653a11a2fa2314c61f154d0fe6046891b1d660fe47ee8d991fc216bc23a847701ae00cc018801f07ee0fac6ce8509032243821fcc65307f22c6c58943f99b3211dc1fc83f708ea12f425890cf0ca6246c3148a0b164231b45f985310f6a42bc62f8c911b822e0a314cd9908ee0fdc00f8033219e194c48d8707047618a45908c6d159a321c64885310422317c646857908463f2a590c5630ab2306a50bc565142d194e48d86530a963f742d546539236366423a847707ee0fac28284b1097a194c29e83f9219e42bc29887b508c22c845108fa3164615746358c0f18a52c865908c7918ba3bb48488c730aba30a262ecc5d190a37fc6344c7998f2319464a8b8b191615c427685b9068e1ae27d1c5630ab230446078c189ddb15cc7764b239826303c6104b2196462c645908dc31615288e108820d14453c665c3839117ed14c62a385309b8715d484846638cc60da26cbc19107b936066cb83b099ef0144625c0f501492bde57b855d1621311e58b8559163d309e04689ff006a0fac25089dd832a14224edc9db13ba157c58849db8ab215944ed4bcf928a15644a34a21944215642b18c1e9443309c2ae8c7093fb27f45e7855d17c927f62ac8563179927ee1088a208e7b27ec2ac89fc8b971cf438883691816172a607c6830b6e1d4421185f70f361c642f54c0b87fa049c2844c0186ee1e6c38c85ec97b3016c02b85089237366423b891b17b21c1e30c870697b336046008c0b12362ad4581847707d60fe41fb801f006611d406b8c45047608448578b611892096c1c88bd9188e29742018f1892373604600847707f20fdc23a84bd09622c0c30e891b17b242bc6e14c019b323604230847508ee12c425e8033003e194c6008a0b0476303c67b4c478c1a0cd414d4c0f88ea11dc01883f707d612f41fc90af01ae00cc12d84b114160ae455386530f6a035404684611896196419a8c0f181216e4340875121221e6c87083b102f60d148918c46989711d425e84b1141611dc1f5865301ae0fe401983f7215e096c326860d181e312c604cc370aba3022625c477006611d406b82b90062035404684610b721a043a890910f3643841d883df02f60d140ee8c478e3a153c84b4c0f988e303c55c8b651896297c20182111e33090c7d14cf795fe2c042fb90a88ca718643294c0188ea1ed406a847707ee0fe485784bd219e360467b90b518022f4c61b8f191856108c8164c018aba30246ff8c00a16b30f42ae8c0ea15f1a941ab86910cf942a657f8af316021d442018ee09b7736ec15c50a5955e1564558509d969615745ac509989da2ab2505c61d1235282650485590abe282a504cc330aca28225e5c55d1795425e60185631865425657d855d15e542463a891211c8542361c88b789fc318745534a118ad228426ccc61b154d18a62628d99097a18a47f092689b032a9c30d8d80982f156c2b38c16942f156450b4dbb8b7a36ea845c55b0ac231b2508c55b0ac22842840c7c51c853f762588fdca0db156c2b38c1ea08b156c49650158ab6159c57a4fff8ab6159c2b08c149fcb035c7f0c03305713f7626a847481e703cc0524fcf8a2e3a627e1c35716561a442c083869f5b15d43564fa18d220e1a7cbcfc30c9a3eba51bc5b91b79179e2f385e1082628da7bbc33507b53dc606981e09edf1a447ac4f6d89aa16aa6cbc5811b2d3dae5b0839117b13d9e3068d269ec30e445a54f5d8cde1a6a67ac3f719e9194e30386529eb3183434d47078066007c7ac42138e0e084a7adc34706d13d661fc83eb0bca177c304823294073d647ad8a030ac6282a7adc5650ad630127acc5670ac215a45034f3d80a6029a5adcc43077a2d6a39fc73f06d13cb626385aa8caf12c432b4f2ba05e409c21a901c9b3336642344f1996b20ef461e4f15839226d2789c13100693bbe93484b1094136760468035027a3672776c57518a927fe20889fe9dc31e6c388886c9dbf03540ab4edd83ba33ca768c031003e050a761c01f04713ace0138eb29d7b1b743d04eb58d0a0ef43574eb381a249a23e5c7cb0d5914c634785309d5f09842f64ead8cd21aa2754c10109c53a963d1863a9d3f133431d4dff8af237fa721c6810d5933362db8ccc84bf369c31e825f0bd9383629e90ea9bff108c8394de38ae615d46154ddb8252239a67bc3f700621a94347853b19ee0d5c0ab4dc18af237026e4c03506be371e27b867c8f6b1a343da4dc387222d826e0c3bd207536fe2bc88b88caf12f432b4dbd884617aa6ddc1f50bc936e629e869c9b6f08bc2f24db5837203626d9c96d084625d26d8c5ff114936be19783da9b5b07ec18182be9af31a34234407384da01ca573c5f515cd33e634085ea80df09b40374cd585ea33e2162ccd50589352607e87409a8f131c6bc4d37888e34da0d8cd471a9105460d8815084c700f41314ca3837a328a41ec103107920ee0d9883a8e670be4399472f81d61cba6b6c2ff1ad935ae0e08d6a81bf07040bd40418082037a6d5c1bb02b12d1e07d8b469b4f17d45934da5877a439a0b7c0fb02dd1c7e06e871e800f001c85e4da38d4a)) (q (ReplayFast.packedGroup 6 0x156c6168c430af217524fecbe50ab62f523a8c9fd15ee0e443a84b1d970a0e4458e4c138d6e1e0c6694beb982605d44fdcd7921e6163a359c08d24ad190e3218d268bab1acc621442188421ac42e5c5590ac22632210c3f9226215644d783f90baa446c2ac89fb13361a94210878718b910862ba85591f86172c54682111b261f143c2842119a5172e2ac85cb0422244a2e5c5750b6e15642e587c71b25172e1a3871d09ce172a4fdc5d5223615642b086a5180642946f18787042237046c987c50f0a369c61b4845841a27ea38ec3470d161c722eac8450d4a311c5f58af51ffe1e1c2ea4fff8ab22c546c987c90d9644ea5f5cd9717d5311e4228c47108a44aa65ac3471969365e1a88d8b1b2e0dba65accb51ffd44de30086ad224346cc6694d939ffe364a359d0e722421aca89ac05702152fae2ac8c53226a1a943c38beb0ab226c25f5c559122644dc5f58561135e1a3c4c6854718220ff434f85f3227a41fa89bcbeb0ab22fa489b8c1107fa17fc89d913d906a21b289dc5ff1d3d44de2b08bd297d72fac89ac3f9226315644d54d939b2644d2885c08f07fa11848854beb97d631662ac891297d7446c352878717d615644d885590622449c8988c590d0a44d67e18b66a263449c188868318b31ab43e486cb099a18fa613c5730aea31625f5c6a50f0e309c5f585610ab22f4c5f491310f8a1e1469f8aef042217fc66951319b262f7a88dc845223544ae1a885610ab22d4461e51298ab2158455751278ae615d44cd4beb8ab22faa613c573184d446e2ac89b2992332441c8839711d944661c88950a1cf16dc30a484587f2439c553861b182605d464688450d62441c88c8dc18ac2370288cd119221b15848865119899a17fc31d87a30ac242943c2821119a62fca888c20b11d5443e41a8640a20f1584883510d8ab230d2885c4c70935442607c81a0a20f156457d51058722250a881c391128944061c88940a1fb31d45618c7f0b9a1c4439650fb848617b2879d0e5098635e2878c03309f143be872830513ad439e1fc86a5191a300c2a386a9196618927b0cf6115e543861f6841aa1b3423457d50d787222d5a86ac7bb0165433631286a88c231a9430850bf818a165285ec4f5211d21164eb8845057207d4861484581ae0c1442250b9823e056a85bc4bb08e942d6187863ca15f12c423a50a988c20ff424c509f8a7e267284bc54113152bf657e855b16212d6634d86a10d1e1532530cb670726298252bcb590726295a848cc3b06222aba846c54f17a5420e3528ca8a0ff0c4431e5069872e295a314c6d90f410fe61fc862918052ce63d187a10f32421c356865d1671185e3d18799166e185a7ffc6850d5930ce0fa8c9498073ffc6014c05803a00cc20c4c03980a158c2ac8c02980b30142ae8c329fcb0d741d843b587660ed47f2835d14b51c1e06387069fcb02240108dba9b83156461d4a5b94b637027d1c08907653c4e0ac8384991b1a3423490e50986163c0638c8c9ddf12ec25e84c49dbf16e430a43f987f234fe1a88b5182720dba57acaf5162e15c458743f98c520fe44504af58aea15cc5844a5b819e0ae2450caf70bab158c2ac8af487f3228420a840d081e1a941fc8ca90d1a1aa42eb85d51a7e2d4433e85030a8e31e41af8d9d14b643046e090b11dbe13126ddc3b3076a022c6dd4eed8112022c1da4edf819e18ba759c5630ab2133460e4dc3817a031c0f38cb89b8336ec01a817782ee0eca52dcd9d0342066c52d8177017e00d26ddc35d06be00d26cec089010e067a648c93d072623c24eec1e7033922866088d9d21721fec4ee8c791922142409b8131019612ec25f90c111420fea609c3b50766022c3378c1293bb27746cecd7907f1360686784751dbe14ea6b5ceef093d306e60d8946992b0bf415c4c91a162163c65c8c8d83821c1a4eec9dd07f1306e1c8897093bb13bc4ee4c13a1c20ed4510c3050915277633d866d076607042c784c3091518461d886110cf91ed660d89a887f30fe43da89dd14421ed46098415081a163427790b90ff6151c283813118f200d486080c70b2531e6352835d0b7a19f2609c3f90f6a277462e8c790f6a0fe44ee8c13135131e63da83f91236277620790d513ba427a62fc19107651ed63da862918bb1564629c563130130a60ec83de984f15d45ef49dd8c321a9486a849f0c96177c33b867913ba0eca3dac7b50c5228823dac7b513512d4633684ff0d3d2a1e1c88b72914319dc2de85bb1e2614223dacc270f6a103c2ae88a111462d4420a840d0d4a13bc2988547150e04c4614868f006a0d7433e4c298b7a33fa613c7b50c52304a612c5791b25304e2ae8c1116a3304c2bc868309da1ab43e38fc316a20d1c38e85b91841308e25b84e2983715744c147b598da18a43da4c1189de151c282479b898202ca1fcc08d07f212ec6b585930e0f034c87043f986c60fe22a7c39116b10fe61fc90cf0e0e11842988629144215642b18c111b8630621fcc70707f2306c86786a508c2308c35485310c3e11d451084b1097a1d441a386850a9e314c60a8c6b099641a22a7c55d0a9d1d465b9855d16a1153e61087510b7242443cd854f0e39306e5958c1b08ea3f9423b4c238d4a31bc2ae82911849306e207861f1d66341459581771b76030c06b82b524d20fdc2718c268e5b1cb459b907e981f) (q (ReplayFast.packedGroup 6 0x15c44d34a5b972a0f0459d49b9932a09fe64b828104fe09bc7114995992223aa08cc6911329045e08b81190cf926561ad83868edb06f42ca46df872e25ea32fc9990a7e269a275c96b0a7e25b20bbc4eb02ed064e2ad891282ef05dc7068d990325185e24e889908e242ea2b6c941072224a2273c02913290d7e86b8af8832705dc29e82a30d4a1aa40c98db90cda19bc283850518be29821aec4e72491064e547835d032605dc1af8ab50ab62b0a1afc2a319ca16dc5548a7715722ab45448a87155d0d7615186a50d522a3c0bb853d0ada33941ae82a30d4a1aa4672865e86bb19ec1ae835f13fe14142048491218216ac30b85968adb0a8c6728a8f032605dc2b6855b0a7e266a2b6c53d14ce1db486c86df160a2c1c2b68aec832705dc54781930a7a26e41518a5b09a20d441d985ad02ea165a554c53f12212a3e0bb853d215526e61a889b894b70a8c2d983510546075462f837114b6035c52fc5970b55296e43089d6876b3d246fb84411e8d05de52f8a670d4a05dc52d82a31b320ed466b813714be13bc282868f21c10ed61da8a5f14b605dc3298c5f054616b42d9861709a6165a52dca5f14ce0a8c35286a90c4a297c0bb83b314b6335c608819114c312442d94a5b854605dc35286a914be18941da865f8766197c0ba859709a216cc0c8865395a6141a1daca5f076a1a9465986a8876b297c35282a302ee1aa431286530cf6141c28289ff081212441da81910b65194e1518fa309f20ec432982b5060a122c336850513fe102452d46538ca6298232fc65f032216b2533c66f0d39298658f85ab0b6616144f54a5f8546152c0bb4a5d87d210ba309c5b70c251ace25e86b2949f0a7c3a3829a8cbf142c24885aa8ca7009415c46438ab6159c5a7454f9876157460643ff93fa0db20bbc1770546339432982a30d4a1aa4312835706a2190c2a781dd223e0ffa2a7c653149e197c1a8855b0a9d197e1ab908d06a2197a321c6530d4a1aa4312864321c9295e2d28d78949f194c1a88a21a02a42524cac01902863672329c2a319ca0a8c52086528e5b17fc32046538e5a0d5c1a8876d0ca60d444ca46538ab6194a4cac55b16251db67b58b028e5b0a8c5208d9906ae0d441a2872d0ab61db44a2839112dd1db62db8b09162a2b84274868b225a36c2396cd9906ae0d44396475189da1ada396c72d154229dc1c88a888e5b436449486dfa2022f445ed8b3b09da17fc36f470797ba2c1c1c88b6482ef064c0bb46038f0a3a922b6c5ff062215b431e419399ca0a8a0bbc17703250ffe1ff855b0c062974581839316c1180e3018a5515f20e4c5ab460389da180c341855d15522bcc52687071695180e55c8b0716ca297c30186df8d1628821ffc6df07fe299c5bc839316250ffe1ff8a6116110ffe1ff868309d2159c80a8aab149e2d3c383c60314411b7e52b8afa8cbf3f0c5e5855d1ec1153e35286a90c4a153c32f8f6f046a105c2028567202a2aac5e68a4f108a0c343018f968cbf159c80a8b4f07222f322a7cbd315f6153c7b7906887ff41b461e417782ee0ffa30bc1750e0d0ffe1ff84eb94820a8a235c5f718f90ffe1ff855b132a156c3528787133211ac5ed8ab718621a0c2bc84ed09d62a3c102821106da2c12275cda51f862d8a235c5b70ab617fc2b6863d0c7611ac2758aad0d0615e435687c50f8e1e14924871510da10d432f446b88d60c445e8456d9672154430b446b8bfe1a0c2bc84ed0d5a2ce43e28a8f0c7a1e643a843ff8d4a1e1c1ff8c5715862fa461c8c7f09d210142ff846b024e13f43b686df0b9a1bbc102836d162511ae56190fd040a08441b88b1287ff1cb415183ff08d61a943c389b088d710142ff8b3708410ffe352878708f616640c1856d18562f4c61d86fb212217fc31e87a31672185c3c2857b10da0ffc235472d8d4a1e1c62d8c81158e30f45f68c8309d210146d8878b0e221b9427e81270e5a08441b78b16944316dc108834718250fde062859682ef05dc0c9c1930ab615744be41939afe26320bbc2a302ee3e8c34683b303260fda308d12d1b4d13e60ba83b289d713ac84c43f78c22122a0c9c1750d4a19b427c802707da0fdc0c98a210761064e58f849b0326026c2d7858501b12c7e26b84d101b12c7685b8d80962315644964af18c724452547c7c50f8e1e1438a8cd3151e2efa568c4090a112afe02d841b157700cc11b4a8f887214624fec219044a00d24dcc3b303220dba3dac61b09411d4616190e688433b8487343f98ab625ba151c3f908420a8c4da471d8ab631a2151c42113720a8c21086b10c7d1c362a3869e8c7f26a42ad898e854710843da8c8d1f8616dc21082a3137a26a4386863f14f91c36210899d08423f0c35287870b6e32344de89a90d0613b42bc870d04221ab43e287c70f0a1c746698b850bea2e02386c421054624ba31fcabb150e2a3a151cd971f861084151875108420a8c5f58fc30d4a1e1c2db8af10c7e29f45688abf15762a3c2768eb50e3a1f1a31fcb1d062227f4588892f042218fc75a8c2516d118fe2db87c50f921e1438687990d962efc1688613221618fa588cb8707222c7a578cbf717ca2f845788b41150f1a0c2768579196927f65438b1085470d445a88fc30545175655f855b15610a8e2108beb13fa275c15185d515ee156c5ad4af796e60ef463845d59352) (ReplayFast.packedGroup 6 0x31c2f98d27105a3bb4065808d011600ac34d868f04b618d42cb883917ca3adc54d83912076155c4344839872221c2418c5f31a4e216c2f98d2710623dbc46385fb118120c61c88876905f17cc2238d56905b345c4614021804227d2415ccc71db520a67588f5703123baa010cf6b0041059606580c70a96151c2c7402182ca022c04485f31a4e1a6c337868f076e0a0406380cb0b2e00a40af80c9004202f4880882d105220e44158831105e0ee46df41658be6345c525416382c605948a2488191020aa44594be5a00617a47e84a918bd239a2525ceed0c0919963328a9093eb1e744fa49e793ce1a6a3cec0bd0f39170e74285c31d1d1e7e05e879e93eb3dac4fa85f314961a6a54dc3a710fa217c1de888e94971a34337808b01120edc064802b04b6032c31a8e511c6217a443888c10782221a424ca4b1091230e77684db0b9d223604580891535211e42388c3055222324fac5f31a4e032c06486351cd1179e30f85e68bbf187c2ef49f3881e354c540483390662ecc2b289f29067157c2ac89f4893b128424e83fd08c220ca39ec73d0aca157c5f24a1b8c4210546db4a17942e286c2af8c6c9e8b17fc7a251598b3606ac0e851578dd6068238fd2150e3d45564908941163304a44674a6b945a2c641058a7c9447288c564820914d5454e1058a76a29b07742d6512da25a17128a5c25b05312a3e49588d90252262a543ca8f150e26f21d7c34905520eba890d1210d5d43ee34490fa8cab3e8c6c78654a28706e491d51418416334a290c52108c544fe70c84451f8d1dce00e8772a27b0d4c1b65011889a404289dc40f0a0944ae4328cfb07ba0f6c640c4c31901443e88785cc9b7b17ec6de512780ba017c0318df8a1b3435c13a90d8a237014c5514cd799ae151488bc0590a0944561e0834b0751442e2fa90778d021f025fec08b060a27ba15bc2c1074a0ada5cecbfd173a0f045a250618c5618bc26184689feb0c1415f4f5f896610c2778c4030b893b9630686a09dc741dc75bcff50bd24182755ceab0312061475b4eab9d5606347af4a9195223a42572cee3030e3bc2548cef3030e3b9253aca7515ca08245484a75841a082c53a510181b200ac12950d7807a435a1f7c75307dd43f6017813ca1e711cc00750e18bb63e5a86cd2430629435e13a8070a1a7368c15750bd8d82074285bc10309c1429606080d509c1047e08f815ea12f006c84b509983860572753c08301023a9a84bc03108350d86019803106c20fb284ac08305e20b0c88b50918e7e1bba790c3771e41378e1bd8de2a11b03f403d4af595ea24ba836c1fb0606094a445c1131116055a834c0c322a12fa608d8be88efb012c0a1427182ba056c060877c80270d3c02b836e801b00340098270a02b25ec4de81c911cd404e37582988d5b187417345778aee1ab27ffc11302b53e8e18382589f2f016c11d4f8d844e3d767ae836c9ed717cc68b4f61827243b27a4c60319a53d162658403106b18ec41a85c48ec30ddc3b08d809e5f136c3124ee185260f6a573cae706ee369a45fc8bf164d3ad6756869a9d4b1b843e44da7993e46cc6d34e0d80b62efa6fec0671b76046c01a4df78fc20e443f44de386f23f7a6e3c43b20a137060338f449b730de41bb8f2e9b530d2435b4da595b617ba6ccc4051635097e2da87c50f8e1f243c287190d96097a66cc6211aa61792573c68115cd28463478cd8941328445044a818c3e2a026cbcda9219e003a6c9c4910d511ce602f873890f706a443d4d8186ee35d266ac2f5154a1b2466a432d865a0c8406c4d7f80b2434c09f4cb58d1a32d46bc4cd98a921a7a65ac5a30d3932ce111836c993b0d541b749ef8202479a313c62713dd325e11190c2991b122c23483dd07b632061808c9c98e30bb41758321057d317e02a8059033118c606180c50c61316e06980d50c61127e043808d093d2d460d88e5916a239e262bd0cf0f721262623c15307150496336866f02492aae555900907ae3e425e5cbcb179a159c5e94c438ab6159c44f4c3d83ba068261dc3bb127530b60dc90f4972706840ce8115172530ae02c814289eb13d41fd4b2f84622cba612c8fb1827158447a4c118322362a165c2a905952f2e2ad8bca981b103c2504b03881a13c42844659960619625dfc08d177d2fde25a8594867302fc067833897db1aa4902819c97b7035c5ed4beb85fa0ada5f4c1bf02b12f86069921697b7031419c4bd583ea0af25e8c1bf0236055a5dfc3eb00692e4609c8b798a1219ec1b74b17915e2c5c85e4b73886a0e3a1fbc0c107ed2d8625f90c682e705cc0cd81bb024922be1a788ae96b70e9c477438d871a0e125abce3d201e10ec8094b518872398a5a7c6191675195e32b8474967719d43544b2fa11e2c245974b3987d22c22525c3b905522e42522ca3d148a0ee45254a3f947e48fc5184b37823e19f2597c12f06dd2c5e34b8dc68bc333642f04b13825e00d2584c35306aa00d257dc35915f50fbe02a83ee960f14a4582c51f0cf92c0e06180c50c692bee1ad803495e738ec28b8df295db37f428b8e66947f0ef41e08a3e95a70c1c12a44f78d2e13dc1ad867c958f421401a81310a0d2b0e051849c956b0eec1de8b2e955f24b42bc892a87f30fe44b54aab87a20f4c7c64aa98772259a547d127135215e44ce45438a86425a543c9b314c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac74282810346035465f81bf07b20e041c181551d1a3a040cc87e7124a25b446990d50fd625d417a8e91084e10948b6887b040e083c0b1417d82fa07ae5fc8dc482fb36245ad81bb1d06039402e81c31d3206fc7408e8d0502068c06080d300e21b3436986d523961c8436186c91b3a094c83681eb03e63a24742817d05f21ccc74584a905820cf474e86491d2936765ad81bb1d063a34140837507a60e826c4c0d3007a3a14636c1f304a92d6e5fc8e7f18da2d6a662ce9b194a3a125adc0d304aa3a0c74681b91d020a040fe81fb16b63a22636cdc50502039474e8d8703e607ec7428e89007a01c436a86c91d1a31b40be8cc485030a0412e8bf9818201ea140c0d31b8a0a0474d8ca517f10a061408dc49b0f034c12a4d57838606f473f8c6d1d052d6e1db8b5a998b3a6c6628e8a8a433a642908e929aa71b348b0883a998f0de47464cc581aa034c323862e98db37141408e8d06f23a746e280e5034631b4742803d0eb201c474086cd0382458474c814f0a1a145c64d8e9098db31b474e4cc381e23a0261dcdc51d1a0f5417a80e518763a1486c82c119830b0c74481fb057131b661d83751b8a03940f98e8d03462b4c653825d1d1645ec1ea86c78d8e0e82621d09b1d1d30ee0e38e8d1b123a2c1ec83d506f224f25fecca717f309e474242ab81fe0aaa382c0e922b116762208e90848b0c1c31741c580c6022c74181a7094e03b41228e8706f20f4c5fc81c522de1c142ce41c581163a0c0d38063029e052428b800917123a64368808903820bd47458e9d01f607125fcc08b1d0603b40d386c10b3b16740e8424586f207b413082fb048a1c6c8ea90c5232e00240a44be586f239fa18bc3071d39022e74e808b062e3a42045c42d1d1e022c21c8e9a862f03e45f2408b862e3a440458e8c97cb1ec443ac01f03d1043e43a81e88117043c743808b1ae12cd66c28e84917b431c1f48e8e862f03e4086c1e9003e02b63d88e9c811703e48518e8504ba36048ea87350e3648cc86282971d160f441bb82fb1d3a02b4744808b060a0c5c06a81b9037622f40868e80862f0c1404580f900ca2ff474a8b3501b102b674e80f921463a141618317062a18dc05683cb0d5618aa5f1c4e31d292cde08e8b3697bb0be4746452b997e129425384a91d263a4474c852b08c504360868e7e978f01bc7434bc38e3643141bd814e976f019407d80d887931aac1ba83a51d1a0f4c1e44bb1830605e25bac1a905ea1bfa17cc08305f2465a1f6c3ed16e92eb60348cbf21ae01c4742803703e600fc01a83ed1d1d22ce03184a5010a03b421a843d16863a3c74b8e9900fa3a2c5c581a5232e475445941a58346069c0d28e7f1d02148c08d8158973b06a474648b3969a3a448688e8511662e6e68084351d1d22ce12e828f11652d0e042843f1d3610d4747807d1d162e2c4538e8301da129c03181ab154a44945a14b8b85de0bc41798e891d0e07ec1478254968710d4747843f1d36013c3d390d104ba0a3c4598e84966b0314599c4351ac23a3a554c3d703a12a6e01990c6949707cc143825493eb06cc746410f9d3a03e4183828f021d231e6848e8a9183169485848bd81f2019415580d91cfe06f47e748b985ea3a32459ce871163360474648a7888210d46e2842d1d1d228e6c38dad1fc2160244fc4b71d3922768678e92913749e473f48979d0206bc7464895863a0f5c741489391263964220904c912710d421d8e6e91230db4876888f80ae04fa443cb9d178e0ee45c7488597162fe41dc8bc29107220c5a183c11735220e1de83bb166514b65ce83bd07762cd2292c5250a3a19f2295c52b0a5a07fa440c85b155225ea43ec87d04b1216e42d895090fb18b4150485990b2266243bcbb71e09120e43b8f1109063a5243bc48508fa3a4a43ac01f218d21c6027915090d332bc65382ea84f709ec7d482811c1d09ee13c827b1c5d218e6dc88b890bf24f44a381c9119d216e61d893c90b3376c49c485591f623c40e488c890a304840bc484f96ca2eb41dc8bdc909b2ec45b883b917c5212622084351cb9211e00e80330839210e09c8d9c893f187c24f4825810e02240cc8825108e331224fc40f093d210642088a30ab2227a420c55d0ac622c2418cc43114e157444e482d801e1aa231ac15907110086010802d005200640158cfe80433dac416888d004217cc31a88871f1a17dc4424635804220b441c89f500da20c431a88949073223444185ce906320b401089f500da0f3c41886358192031c446802b04b6032c046808b011217cc693829d1072088c428869b0d1e165c31a8ee317ca40ec2ab8881108120c6064882d0056096c01089f500da17cc43883b9053a20c41118843055222f241cc8391986218a41cc855077221da418c08b088e3fe2416c9f500423dac2f9882d1a4e21342f980c91ed6349c776883100da032c045802b0112096c14f8839109e0cac31a8be510a22154424888e90ab0eec1de885e90a33dcc2f48f68909f3dac41c85fb10ea0e4442c483990722152418c5f3105a349c418884d1ede225c2fd8894909b226c776887d0192031c065802b1982218c34d83c10d1e096c2cb88911b7e224a418c0c9018e17cc6938eed019600ac418885b109e0eec4348cc1109a1a6c347825b0b2e21446df885290d33dbc42c85fb10a9216e2f98d170192) (ReplayFast.packedGroup 6 0x41c01782b71d120e9c2aa81708887046c7408031023a0a0437e8107005e3a6493483379d2605441d38336884f01b474943c98a5e1e6a140ce9d078e046c74081af05023a1c0308081034600c436883c91d32109c25384a51d223a4c2978462884f00c474e811b1d0206bc04081a305023a1c03083c70da200a4011810f094603641e48e990e6e3a545cf830901fa3a0c7458dc507aa09a418e86370c5d0f2625787b11d210f1e0118029021e036c07680d9096e3a5219bce89056f0ecc15f4281804600a4087828101b603b406c889f1d290a0615b8e9100c6046c74082811d1a06bc1ba808103463a7419b8e95094e2a9403b83c707a6229c74143c7835e068c01786b5078e3a241d28ff4866f0a0474682b71d223a740a980230052043c4f784b71d0603641e9810307b236ca15bc28102a600c43cd8e9c851705441d282be83473a740d184b70982130c25e8e951d223a64749824b88822d0c6e241a380520bbc011810f01b2068c017862f04aa0cdc0bec8b91d1501b625e926880073a0c06d8e8b00da04140d38375060e043c13e83d722f601dc1e480030292431436990d702fa3312001c1a7020e000c5c48bb104950a06017825a84cb06cc8e5805f01da0be474486cd00121bfc17d82f51d0e3a2c1328dc5195e0a3422c8e9a84cb0a2c6574215807a329c742416f8982043c1808bb7003200840b78e9a841f0c048f341eb836e3a320d2c3010c5d044625a80fd03d63a5c2d184e30e663a6c74e8065096a03f4087802101b207ac74b85a309c6022c74181a5029e3a4418383050c4e3a1c7448595022217a417b850d0a462f0c73f41eb829e3a440f584431d3507ae07e84b500ca043c0f58e8b052e1e7c06c820786023a720f5c4331d0a03f425a808b1d0603ac0f590ff04ba0a3c74383d71d3a191474684e3035236042cc90bd0e3507ae0a78e91086e3a3a0a7cb61003e424c1f48e8f1d2a2d342248e96822309941358e8502da3a2a087c10f02223a540a78e9101aa070e22688bc81db03a40768280821f37140a78e9101aa030408741a38d8e3a1a0a7c1111d2a053c0b1c4411b89053e0888e9501822cca088c1631d0e044474d826f029e070c74582071b8a058c743816d11623a120a7c1631d0e068c06a871b218a085473f81eb06f63a640a7850d041d08560b18e871d1a0bec0df8e81040e37140e18e8b02da3a140f6871b24661c5c35d81111d36022c74181a30182034c23c81e906ee0f4c02385c3003a00dc1e38e89056e08520e1c163040e3714088842703860c2c14d442781821d1a0f5c4271d19070e10381ea8223081c6e2808b1d06058c7438cbf03863a2c17980eb0221070e06080d3052e194419e9089214904460b18e8702223a640cc872f0102002474081bf1cfe3a34390837f0ea9044608881c31cfd04460e08e811d1a058c743837f02221d5689981631d0e081c6e2843316691cbe1038dc508663a140b18e8700c2068c552912502c63a1c74683771b091c860b18e8703461ea2103ce8d02fa3a6c0b18e870346035406082fb040e39fc0df81c303763a0474c8e83010203943978e8b0ca20f4c390870103a21664271472182c63a1c03081a30e411cbe1038e7f03763a0c072817d1d36068c06a80c107aa1cbc0e8859909c61cce3228e9c8e5f081c73f81bb1d0603940df8e810102070c74c81631d0e0bec03081a30e021c8637f8199895e0664748420782c63a1c1bf82fb03461c841038e8301ca01ba390c1631d0e1bdc892826d02c63a1c1bf817d1d36068c0698d331aea062c0738e851d123a2c169883c8c9319242714705888e3a42363c2fb1d19133e2298c42850b080415f4199895a22720bec453088e10920b1c17d03460a148b081631d160a341458e9b1b8a355c0cc8e8d1d321b4c36084cf1d0603941e981d10e0a166474a862d0c923a72316c0d50182138a267c1bb17ca081a0b1c163074303ac07382819d06022c6e2416382c60f447464163850a45840be81a305021cd439b91cb0d8206646e2808b051e3a0c74d81d10742058c74843a18b32022c741830b034603540608e8d07b2109c74c859b07423a5431b84e2884f070c0e08e7f171220ea1d0c063095e1fac66a416382c603540698a9b04b50a060b1828101a63a3417a83150c5a0b040698cc11d090a160be81a30d9a1c0439881991b8a022c1458e831d160f5c07581d10b320a040be828f1d360a2c745808b1d060a141c1c72f1d190a1606a80c10c6e18e45f1419982fa066474d828d05123a2c74280e721ad06660be828103323a2c1428e85007a109a0ccc16301a6039c86b862d1d09058e0be81631b8a06641448e9b08a63a3c22c844707423a520ccc1631b8a05f41408e85007a0664745828d1d36109c1c186cc884f01c40748453088e3a54212ce8f0743426c74843839d1a058c7428dc5007a0dd41409161040e3a0c1e98d6f0da61b0c1d04207837606e46618e7e8333058c6e2803d06ea0a040d180e700e21b343aa8e8d01ce0f4417a90d9078e0b04161820682c705f41ba82810516058c0cc8e7e840f3a241d284ce8333022c7418e8b07ae068c103850d0332053a103c08b1d063a2c1eb80d5040e3a040e083d91d3225b4107c51708623a42103c08b1d060f5c078c0f103331b1c37b416382fa0a1c542837501163a0c1458e8b07ae)) (q (ReplayFast.packedGroup 6 0x3a0c032800d021e3a4408880ef1d3a12dc06c8307060a3a1c7448e8d010607c417b83d50352341c38d84af0d823a640e7818301be011c740414f80c20ada077c0611d2a3a44088859901dd044607e805f1d360084032810f0bd23a1c74e830723cd03be74880611d2a0974088880f01dd0446257811081df022c7418e8d05ea018c07e83a116ea1cc40b8863718463a72030c25d01163a0c1eb80ef1cfe069c0a780611d21053e02f8e9b0c720e840458e83029e074438486c90705053e0458e830b36053a030c0611d0e03bc73f82871d0a071474640ef81163a0c1eb805f1d3603bc5ce8e8d05ea062c076406180be3a6c006810f00c239fc21f8e911a06115474b41718742022c44a406180be3a6c03080ed887e3a42030c08b1d06069c179806100be3a6c31c83a104ba03b40b88e9722fa1294254852082e3017c22a8e9a829f053c74c40ed810a227202fc08b1d0605c473f805f034e06bc74a80ed039a097414b828f052a3a2c7438e8517160f5c1bd8d850e36475489290c50d821cd40a481a3063a00242648aa4839b3a740e68e910f62007c3d341cd835e2e6c74a41af8be606b20b8c5f302e23a540d6c0b11d39068e1d08aa88223044474c417181163a0c5ce8171118d0666006810f02b105c60778b8b01163a0c0b88e9107ae062e74180ed098e003408781590a4e14bc74c85b10952200c3ff8bc882e3022c74188b31d26003421a8e8f00ca013c5df84a700c603b40878cbf07ae10f474b90d11a020564742825d0a52147c84a82011d1103be0458e83001a166c2cf80ee82d7130474e4125969a115c74b411b874a21fa083cca71d0a00f407f8e8302063a5402e80db01862e7408382791d3601c414691cb04aa32bc2958bdd1d11041e08184591d2903be74b92251d3102ee73f81b3113502de2228451084902c64398e9b016212dc32280c30c5d02c67458645096e02c474b862f07420bbc18283071d1a3a24743837707a2099c0c591d50e6a0c541618e850866371422884451d1e3a441f487b08163191425b84e31d160e842d185a91d323a0c0cc81ab048a3a1c03082670c5e0c147468e8906ee1d1417c406d8206083a001cdc5016202dc05c806d0176043c0018301061102ee006802b003200b40468e93095633fc748406d80d22f1a001ce831b8a3a2c03684a3021e036405d8e8701de000c08382470c65041e251810f0b2503be6e2806d187502ee05880b7017201ba036c3071d0e1c8c746400d806203bc748800d094606ba006c0bb1d0201b473f81a3020e008c014810f02363a640b8816b1d3a003426180d9024a3a545cf81cd1d06356c745412582d6046c74c8e9d001a04940b8806d1cfe068c08381ad1d06069c5be41ad81de229c748416b835a05ac74e41ad8742081c745416b82e205ac743806d1cfe068c08383051d1a3a240d9837f174105c608d8e9901de3a440368e7f021e143428a8e9702e203b40928e9501ae35720b8c06d1cfe27d4746806d1cfe05ac74381a3020e0dfc74e800d0e7105ae08d8e9902d60c0c744808303460bfc74583a100da39fc02f8e8d03661bfc38080d7020e043c0b88e8307aa2df40d9850d0632163a0b8c16b00da39fc06b811b1d3203bc74881710a1a14544608e9682e305ac17f8e8b074201b473f8e8d03660c0c74480830346041c5be416b82363a64092806d1cfe068c083802f02d637140458e83034e3a74006817082d705ac077859c82e31ce41ba825a82d7046c74c812501de3a440368e7f004600a40878e95048212d474180d9034e03f46e2816b0a1a14546ae8e9682d703bc748806d1cfe068c0838b7d010a10ec74984731d1d04960118029021e036c07680d9096a3a5208dc0230052043c0b58e8d01de3a44083806d1cfe046c0da85170346471474e800d80620214213400b8016003421440bb81763a740928e8700da39fc0d681a30052043c18083c702e22edc0378dc482e33a740778e91097a130c25b8e931d32092c74a40bb80da39fc0928e8706f63a2c746817107423a740928e8700da39fc0d6808101de3a4402f81a3004600a4087828b243e2a9439580bb229e01dc28685170a2a3a2474c8e97050203641fb858f0d5616941e583d51d050a2e0778e9100da39fc0118029021e128c25380d91d2a03f45cf8dc50e463a0a0b8c3a11d3a0494743806d1cfe03bc748803101ae0c147468e8906fe06bc05d416b81b603b41d08e951d16083c74e41259d3a01b40b08125005e0c1c12d835b071102ee0778e9100da39fc04081ad020e068c8e285151d2e145c74c805f154a01dc90f914f02d60e9c35a818310f60f3c05d8e8281df03bc08d8e8c82a309b474340ef81de12fc74c806d1cfe128c0da84b31d2a03b408381a309723a4c042873882372f94036c1a3020e00c408d8e81010205c41458e9d06020c141838e8b1d1a3a2474383a1074e018419b8e9107923a640368e9302a212b48a3433782e23a741808e8b060e3a1c1338e8d060a3a243cb81711d3a0c1c743806102363a041808e8b07420a2c06b8081034600c48ea81af232d0ade3928e948517046c44b417182e23a32140c107005e130c25e8e9905163a4a0b8c11b1d020474083802f1d3a0a0437e8171098612f419b8e98835f12ac9348e9282e300c4221817121763a4a0b8c11b1d0206bc08e82810dfa) (q (ReplayFast.packedGroup 6 0xade2a58506823f047c3c08506851715e41f24281820a106a109c2130db509ee3118aa684ef16d487d41498436052213ac68309d2146437387ca816f02dc831426f88560ec202ec07f00ba4602135c4b70c9109a62da8e4304cb3a9467c42538a86427c4c741cf8a06073a125c0ff03cd091e1a48368816b1a941ab80b51a0909167b7869121d6219467d922507120e141ac8ad28483175c307423f94ce0db210ac54b0d41083e1a78b1683d707ac234420786964922101c71919f105be10887850e76198c2e3416b82de05aa0fdc395124907ce291909883e316d4343866683d70f741ed8c810915043625d810c83a301ac59c41b79cae120472a41af835e06dc52941cf80b23b4420e40458072010c0228e14839b0074017813e838b030c7b841c3805e00cc60285e7083906de2008202836701643bf41af880a080a0d6c8e1132604a449941a9833a01440cd41a385523b7a0ccc6150dc60ea20c5c9f7045a01da058c115016105f63dd842e82e32ad459e416f84de09ea0b5c27b04da098470f41638cd242220a8c0330579053e017801b046d05264fb85e2824b1044284401380261eba08dc34f06da2a5411581530069044631182ec821f0d3c3d790ed07b60f741c38057195904361f59268820f161c23441058062007c09e40ef8ae2319a06fcc6f184e320a06dd0c90b2902ee336867b071102e621185f0816f224c2268e62816b1a4468b90eb1f420e241ed8d65160a2fa2058c1b902f502b630e862309c102162fa85b51069020e1a48211075e0aa4167818906d10206277913a80ef18842f2406d85524452030c32907c1017e115813b06e1003601a908515a1002e3118ac2801319e433583868007216c44083bd0782254a000c00b1cfe331c000817d1d1a01840818e9500123a1c001800b1cfe017c6e28001017202d406d821500e21b341328d3080131b1c000400380be37140a8800100be371474682f517fa3a2a000c0610002000c0068b9e8007000402f806d00c204140018e93001202ea001c00b1cfe017c256800280db000403081031d2a00360048e9100be371425481108013002c73f806100be129c2578e95173e000e74e80031d31000603080c500be37140008e8b020602c474a4001801a017c6e2800104ea09a40408e8503e63a1a000c06101b6017c6e2800b1cfe3a340d980011a663a1a000c00d00be3714000803d1d0a07cc03080c304b500060058e7f1d1a06cc02f8dc500ba018406d9113001a3a340058e7f010600040048e8900da3a140fa80811aa601da040c0610186017c6e2825d04d2094c743407780c2036c02f80711b8901b6746805f1b8a00240058e7f0366018406d83790101003674680ad1d0e02dc03b8e8f001a020c74481fb010a3a4c03080bf1c1a3a140048375001639fc0d980db00be37140368e8b0103052489790d680ef018402f8dc500ee3a2c081844d1d2901de05b80811d0200241ba800b1cfe06cc030805f1b8a003408780df173e3a0c1ea814917fe1bdc0c1807701dd037e02f844d1b8902de0058e7f0366017c6e2837500da1af4745406d80da0182058c44d1d1e11042c88e90815b002c11f838480db017c0838dc48017018400581031d2a066402f8dc508ae3a5c293859c801706640058e910a4e3a5c02f8dc508ae02dc74a400b80be3714745806d1d0e0664286800b1d32148c2228e9680170bcc02f8dc504d20184257800b03563a0c4538b9e8017018406d805f1b8a002c08d84411d2901b6745819900c2036c05e805f1b8a003408781570d2e0e0413e806d0d9a2eb2036c06d1d22017c6e28e8b015a111c74d40ad80be3714006827d1d1a0f4417a806101b6030c02e8ca51d0a02b474b92251d3212bc0f5909519423a2474988a31d3902b602f84451b8901b6087800d02ae0e040cc869700c2031465f87bb218d01860308e9500be371408680df1d220fa406f80ad1d21018606f8e91029e01840368e8705e60e840928e93010a017c6e2805d0162037c748826921363a3c01f9112829f3a340d981b71cfe1dec74c412581be02ee8678e90816301840368e8705e60e8402f8dc504d202c405d8e8c8163037c748805f1b8a003408781590a5e3a642548e951d3a133c05840df81be3a5402f8dc5088e06b208dc5e9035901b618b806c8223049474c406d80da3a5403481ad021e008444f80d880db01b406f8e9080c3018474540eda1121382030c06101da3a42030c0611d36044474a865109663d7c67284e2822305ac02f81c31b8904362268e8e81db01840d68e9501bf017c0b1408b8d8a1b52036c10f02d601ac06c802d218d0186030805f1b8a01ac382406383fe0952030ce9d0042017c6e2810f00da0c0474a80d90982167202fc0df1d22017c74d80631d0e17a4030808b1d0603b4745826b1d1a0f541ec8a4881db037c7488e9d00be3a6c0108065021e01b421f8e9480c73a74030808b1d060c1c6578ad314962e74744801d1d0a454404180df1d22018c02f8e9b01b603ec07e8e8b1d2a0bc41618277094e2bc206fc05f1d363a7408680fd1d2a130486383e908963a3a030c05f1d36008408780611d16019474e806d02de03b474a40619d3a017c74d802100ca018474a80fd021e037c25980d906160c1c0a7829a81df046c0bc40df80c23a5407e83a104ba017c74d80210116) (ReplayFast.packedGroup 6 0x5c01a45f5802e421229bcf011e12145c76a44679a0a2fa41c4417784f605da1ffc5b50d0e18421a1c01701aa42944f843398c46432a168c27d1c4d0b2e3518d4083e31a8c3c341b7836e334a0f5c62301460baa0dbc2cb0f19064600b81ea82d7005c8954149805e43c2068c0171919033682d904b0aae3dea05fc01707fd02a600b814880d730b40d04069837206440f0406788121412032c017026a2c4a013c11302b1009659b8158804706dc6e84017802e05ac01287fb00460dcc11f854b14821e3a011c7fb19ca1fec0b58467017e008c00b806700d2152c03285a302861a6c3ed87f7004e1fcc37184e90f9e0d9c1b286a9234e30f4185808f05c202a43ec861f05a2201c40686f303e101a603380d1019a42ac2cb40678ff6019c3368017004605ac032914d027a0adc3f987cf00d61fdc689853f1e190196348802500d2019434c829d1a19019e3fd802500d2019401180170d361a742a581430fb61fdc3f9802700ce0ce43e986e71bd60d9c70e4339804a05ac035806900ca0a6430583291a26201c3ec82111f95019e3ed802502d601ac034806700ca343c14c860b0652201c3ec82111b31009e2338027002e1074076c5d70d51009601287f719ca1fea067c5f5117d009601283390d4217cc34e866d004a081428285db0e1a3b9435e40258ff6009436286c0804b0d0c34d853708ce034405f8017004a198c11b80ed0fa6033c0b584670046005c0ee813f0d521b5431186c9102a132c3f7466388ce1d2229bc16b1dc21a6a1a1c34302d6008c00b866f06de290409f43438a1a14dc0358023002e1fec0a183430f9e1ae43488d0d0cc61b4437e8d131e191bf623385a90dfe1b8a368c06b0e0a1a644068d13102a17ec787434382d6119c00b86a903ba469c5c98d1506851ae634d875d0d3a005c011814308ce034405f80250f9e1b8c37e86d10d72182c076823a8e1310ec7f645378e1214f429b47098a7a05ac01180170d421a74336866f0e0a0774384836f027e14142ed871b0d7a183a38dc16b0a7a3b8435047178b7236f2386c16b101a201c45f88148e1305ac29e870503ba1a743368a9d0046005c09e82b70fe614fc3fb47058d42033e0b583e10526033a0dac1b51e423c8a380c34303411bfe69d86a88bc308b431085e08dfb033405f85a903c5167e2cf836e8def078c1f046e380d6019468f8f0b1e0a10ec6f446c98d9201a40328fd904da38f235ec4670d79033e0b58467019e02fc00b80250dc61aa2373c27904da3e9a371c3e105be32aa36ac467019e02fc00b86a905be0cf465487be8da3005c012823308ce005c0128d188d9301a403286b584fa1ad2363c43b1f311b162338ca88d83119c33186bd802e00946a082368d770aa421046b9a23e05aa331c16b017e01a419a860d149d145628a8f408223028c088416b9a1605aa31cc4e90d0e16d4202912c82d71fa40b587e10c7218346944639819e18e43f086b901a218cc3f483bd00d2198a35cc6391035198e4568dc08b8b16d421185c515b633e231cc7e102d634443058807215605ac688860b00d601a40338027002e1fec672854b1a2610743f984051a550ce62a587fa82d701ac034806702d60ce431c8663088e378c79d466380d2019c0328d1b1c490ce6035806900ce0194331837906ee37c42238f2882d71fa435c806900ca21ac35d8827072e05ac13f884b045a0ce235dc3091bee212a35cc69b0d1e20342fb86b90cc61f8235cc06b0c7240ac21188668d6b099c71546ad9c72350c71f466784ce3842331c06900ce19261bc83771e6118e60348067098313047f346159bc63cec1bb8f288be3145479f45e98b6a17d42e240838f061e343a586f30dea020a2f3ceed03d5170e19b8e731b8e419a2d3cf6906f63c5a2cfc67b0a0d0cde6a383371ccd16760f98d788b23187c2078d548aab1a9463c8dc88a5f288c53541898a5e20aa0c2c1850312061c77b41858002061475d4543811236d2297c829031a061475142cb8de60b2a143c28723e514ae84285088a2b145428b8513204d14568148515206d14a613c8d6e8a4316cc0de85aa8a33182c68b45118ac615ac46e44cf88461992264caed1cf910ce1118372877310cc1dc89f8836b0dec40f41ab835606d478f44c186f63d0a25ec20b041a2a0a25cc8e5025224da257c48b190211a2256c10309c512a62b78268894f14442898f3a894b17dc2da8ef0890344ec33b8a8088ff150427685710d7111ae305869a888700a409e443388fe0ee61dc8a0107822782214c0dd19910ee61dd83b913d905e642890df02f1109e3758d01211a12821e4c3c912e510964bc8903072e24da096c10902590f561468dad05c90f2e4dd8979039223921e4c8fd072e24c21e3c88311090ebe33786750cf60a121d0c589175d0486090817e870713b42bc851884d317d41344381872607ea1bfc6831f590cde21f8848863b06f42d341778b8205da135c10304d50c6619786ac81630644058407f80fe3a9a18bc4ef19ad0c560df911c8613182c7c643058bfe11aa181c0eb10f50be61f483f30a110bde02b90e8816f02dc4498445087a10dc72b40b7816e0bdc22884491cc10bde81f84571ca502de05b904085eb152c2d542f18d1e1c32167c27b05450b0e1998c28848b21948758523048a0d6c54a40db837a036a12fc25f1c85)))) (q (q (ReplayFast.packedGroup 6 0x2224251862508f601fc038c3a30d861b4c038842901d23b3c21d8ecc80ff01fc36d8af10132372c6e687611b9d2bc66cf8e031c562bb60238e48854f113421d8f4c8133038c04c9197054e38d256bcee10f1d2b461848ac3083a00c409f8ac79dc20dca561c05900b60dca55cc54d16b22aa6770823e954b06c46a24aa1896a16b254dc6251896126a54cc3c516e60d32544c74703d204ec1b94a83a2c61d540524a818a0627ae20489ea910f221c2828507081204cc39ac735017d29f68f191f306e529de20784dc949b0dbc5268ee10c1e08b42ed913b09ba02dc21880ef81ae03148648ce681bf03bc06f4a6b8cf20fea529cb4919361312528cbc515ad293614a91e2949742642344a4985b61aa2511c5fb137d284e2b4855b11b5283e2568ea907c1037e6308c930af2037a077cc2701de037a503c42324f928166248da7189d231e8648ea880bf2a7c281805e86530ca42198c970446231c3c747e18c1e1a6c3378163105d153e3f0854e905320a460c85591841280649387998aba24b2309c7850f3221b4854861293fb135430b8f6c93ab27542af8a6493f30f4431e49ed96ca15a44f646438c8642724fbd163014a135c2d949f5860e122a449c89319b127ce1e08c9e912708bc00b471d9126443438e49f194ee158453e44158b6e44b202fc8a9045a017c54c8b03082a1b8a4f7c40b0dc527ae39a836e913b22741b7470d8e1a1bce5c88843081a1bca4f4c07b0dd6478c8844131826e04c437f49e3a0da275a005cd2f0dfa002a386c76502721c345c844b98972265a4f0d07f1571263e5508bd703462e524becb9505522a8243dc56712d10cae111861d06560b9a2c8c2ff04b50d0e069834285cf0b9c176842b202505ce0ad815d023a05ca0c5ca81093e16444f9407790f6281202fc821031601dc33c805e911f237c78a897287e710bc1f9850487430e845cc47358cf6223a294c6a50e690e0e341838284bf1a0412f41c38056070a01ec03d0a510e8634983a0863b040418e45df8b76177a460c4f115a122461a7889084bf180412f41c3803a070a3b0c2610ec120fe7768dfc831722a40c547178d0e1c5a379c6f310a11ffe7ff8c9d02b50606219813b192e0ca40c0883f118236b43ff4925a056393c21d9020918f014402583d505312306194843304461d9409d883f07aa452405348bd8c46088c2198cb306a622fc3c780a105d70bb445e82ea917f07ac08888bd863e0afa0c0c223030236b441fccb304460a6437581e9107e030c1d748b9880a100c4be47ff84461ffc41f48b3880a2d2a458c56b12fd01b60368b62915b26c42ac89ba915705ec1d948a7914e15a447148a7941e157c61c410da19e043429d48a39b86216a44fc5590ff9227633d8ad1111d226e4a288978ab6250244ac31115111b263c486c906e5223e1a98789024a1b8a3cfc5d5111e422c154879e911f223c1548ba50ab22e9a449d10d187d223e5f98c40910f19ec279888589e202fa360c6c10761220e4da856511bd1dee3bd89908f6f1edc52c8563149901b66268c51156e01b45d5488182b63ffc279850690f715645034873938a25241de89728a5b14b4443486b90fa0a7a433cc17180e157461a485b90a2089410c884a90a30db41b981350dc5212e371806506dd21264b8856112d520f64a08569119d20ee2b4896a8127024c49f483586a2200c861482f86da0dbc0a7888e905720ac5a5856b13c920ae2b4856713c520a62ae856318d50ba617482e6904f0fdc2d7481fa1f2206e20683530f1120564178d371ca6112c730480d822a0eca403c6e30f120dba401c86107611ffe37582a08ff72d742b489e88b6311f42d847f7818a0cfa2ead1290ba9177e20585de8fb332bc3ec47f3822e04fa3f7c40f0bbd1fa630f90ca845313cc11447e7818a0292114c229043600d23f0c55b0ace30722c8c5bb0b7a1e22004c5df001216423edc0d301820cf2004c66b0cf20e24089815901a600223ecc25505fe0b9a004c5bd04aa00220e4c8e1039226da174cf3d05d11f4e65383da820f1a5408345bf8ace261a27bc5bf09ed1f3e019801f046d02ee5f4838480c702ec03147cb83a60f723dbc5610ace29423d8c84514551ea606090be8f1304ec3c4446786ae119a3cfc55b0ac22eca3cdd1170a0d1e5e0858386898721942618cfa8f1304cc01a477b8ad2156c509475d83be1d5619983e08e8b0d441b6822507662a5c08a813e8e7715143db473989aa16ca100c20105791cde2c784688e6b3504151473386660c8c06c4731a0c2122a397c7830dba439a012c02507091cae31290ca8e4b06ec0ae447d818a03540f040d189363bbc0684023804634f423e84851ba91c8e08390f480d701ac0cf47218a9642aa38dc2e705d603d41a0404f853a0a6c02787888e1b016c3df46bf885a455a295c7050d721afc06c43ff89d20ffa00bc0170a55150e00b85428bcf005c2f34555802e155217bc01705ed12be00b84ae8317005c0c541c3802e070a08dc01702351c1600b89f087db005c1f6400d802e003237fc01713ed0cb600b832c8c4f005c31346fd802e2efa379c017165d083e00b820e8dcf005c56346e3802e2c2236ac017163d1b4600b8afa8d93005c4fe46c5802e36ea360c017252d1af600b88aa8d73005c4f54663802e42ca308c017211d036600b80d8806b) (ReplayFast.packedGroup 6 0x3c0a1dac68509c90a9e1cc82a708a2112473942a79cba115c828405f82ce2c1201bc03700be1d141b9403780be00dc09a917f23c61d540f4405f806e017c1da82a7079b210c5408b90876b00dc520803700be153409c8b910eca1bcc69f836f212e19d435483b503b21d6c03543b582720dbc33a86a917222b0c38083e080bf1a8411f869d0cd21d2411f86a100be3b84307439b908604e44f5439996060e64225844d1cf10e66737845320f5017e02f82bd8c32085e3038eb480bf085c01b82bd054e210c09c805f0eca2a041b7860d102a2afa15ec217006e1a8434e86070cd219bc3c3836f0272105a10bc217006e2e44153ca410a99085e35080371722290412983cc81df118c7ee8098807f391c21a8e48806f00dc01f8a8914fa0ccc57540719d6626ec265898280bf1a6c350866f0a060dba01fc03f06e600dc10b8503047d00fe15e8f7700be03bc0f682bd006e00fc10b805b00e22ccc02d8abf0f7e27dc1cc40718a0601c45a7836e821f0dec1da82a709bd03be15e8037007e017c876813301de043c281839907363ddc55f439b9952176c20682a5004218421ccc61b13f904863e98386821f017c01b8121021d0af602f8037042e016c1cc81ed1666017c1cc81ed006e00fc10b805b057a0e8c10c8887100e18941f5882c873300dc10b805f00b643ac15ec50321da0dbc0f686750dc62a04354840d0c49085e01b812115a907b644685ce821f14143368673021d048601f854b006d03be8d586ec807f0e6401f836d0cea3d7405fc8b50d5100fe01b839906da0d4c1b9813b00be1ebc86185cf100e19d401f881b0812433201fc03707320db41a983730276017c3d790c30b9e201c15e86790cea19ec3ff83cf06c63d74354848901de09741848a8307b60a34312849b0242118c01d803f15721d8405f8e47086a3912077c39906da19ec33c803706a60dcc09d805f0f5e430c2e788070cea1aa424483e3057a1ffc27d83cf06c603bc2e18625015617042188257007600fc55c84a304c207b402282170e1e1c4c36186d707360dec1da8dfb090a101a2e1c399006e3d740c5860e89bf353c6fc448989ba283c24484b307f50e661cc8f770732017c01b84df0d421a74303866d0cd219bc3e7878706de04ec6cd44df8732017c01b85c30d3619a4337866b0f0e0dbc2818d250d521f3c59a864f07c2432426f45c38732017c30387cf085e0e6402f8839006e181c03886991532170c00e81f70a021efa2e1c60700e208dc09d8b78807f00ec2e1803e907319441ed4399873200dc350869d0cda19bc526439980be00dc4448227044a08641ed82930d36345c33686690cde19ac41c836f100e1aa43128503165e0e6454d4b2f9ebe12241fd4889806e017c59b82210462222428185dd081a2a9c87685cf100d222659b803700be03bc2188a0f013208c411080ef0bb2174c1ed91ab165e201c2fa888907f52cde01b805f01de283c30780710d3619bc1b7813b046e00cc59ac42f01312cce110840d100d2cbe05e80c90679060601d82670b8638ec5ab84351c7101c602d85030f7d017e01b818100e236bc11f805f0c1e3d72594c8fb163f156447c43c38b862ae2038cdaf006e01c411681810747183c10a439988c60262038c22b043a08b401b81811b5e183c038808d08c6201c1f58eb50c46137404c407187b60b7c1e186a8807f0e8c36186d3073201c4214803e962f0dec0494a91952238c2589cb490b5d098e1318e2b08a23fb2131c4570892389a045c08b04c522ce4598b52807f00fc1bd8ea0961323242b488f4960b45fc1b94b03a0ae413422c8e58879b0f6c1e687ac95f7386c7e684411f912bc602c841c806f2bc457d80370d3619a43378f77195220ba57dcdaf006d2bc61ed8037066a0cbc3268607167620ba576d011202d1de67168fef089a3fda1ccc26d0ef20e6436186d308523afc2268ec095af176c55d4ad195a2099c1368e3e95a338b413e8fda958f2b1c1bd83771e7d2b1e5948fe2914f3f5421d8fd6902b19d46a0403b8076205201bc037114d2aee55d841c9113128423a47e18062007c09f47bd8186034c0f1474582ce32f220cc2d3186501fe25984ac80a31eec86090d4806f014453e80370d421a6c334866f06da0dbc02b8b59027e00c4217807f0e8a106404c474585221f8201bc0510e8a0db43d790c30cde181401b81910c551e3e13e827904da3e7a01bc3cf06da0d4c3d7805104ae08fc33a837306c60f741ed87bd0a9a1e3c2d4801f006e016421788891c4239d47188e5f0ec210d47234889911201c255cce171c3210d470a4815902a38aa554c4411f49226624d8a02911309e41368faa902b389c21a8e288e8b0144307822d0bb20f6c8d583dd01fe0cf406980d703c61b6c2d486a90e13226400746db9d5a1a722e1c26d007700ec22684411fd500ee3848ff0807300ec01c8000894737446eb84351ba50ca671c84351c7502fe7158e0315da38ca028c30915721d7402886a10d3619bc1b6836f044a1d1c09f8031083a10bc03f8099902a170a028caa91572014403fc5a907b9014655c875d158e1d041e7825d06c6014438583a280a30f3c55c8ac7039a0c243ae869915ae004c02b83db051a0c8c3ff801f085e449c00d8019017e19d4028803706521d1415e8ad104ba0d8c1ee906103ae16943e180d90d52)) (q (ReplayFast.packedGroup 6 0x7bc354849709223b2c81a80e30086025c163821280db00dc019859102a23ff400f840b07d6003c347877f068a0ff42f981d30d76081414482b100da35dc7f4897d06fa225235dc3eb001e3eec354849709223b2c81a82c7099a2ac20e8c1d10ac22ea46228b311565196603f841b095a2e442cf80330b2205443cf8ffc83a731345d58ab70b6e074a2cfc5f300fe00cc25685910612167c1fe839b0841167e01b807f095a0c241e385f3006616445c8829f080a10822c8c223117d16062b086ba89b30f1c14f870f080a4172256c4d9001e01fc18484ad082e04e421990cc8a4b19ec5354187a1ea27720bfc18702fe40642259024830f40ac0c3903289b30fac256c07f1722300a23bc29f0ace156c5e68ba30776307a1f8c08d07e2216a23ac7870cd23d6220dc07f0c5610267728f590cde0dbc09c872887eb0c0419f4171909a05c41e08ab5172d043e087803a85cf393c819844120550b167289023089a40d2036c2b119a61e0c3c2874b0dba1e8c036898f22422782158ca0518990a7e4278a5b07760ef459642258542164414e420181a603042504187886a40820bfc43f0872406a086c94f129625246d3895080ff01fc1a88a9721860894086880d027d043603f835119660432055c26f053d01fe03f803702fe006401480bd018e032c0f080ab027e152c67285970b5905fe1728187044605fc11f418782fe167c0bf8133027608042828187103e106c1f5800f0d523b943124219a05e392c2209026840319ec442418788121cd20bfc54b00fd05b67af847682432d342d7407f80fe227c40240ab810e02240018cb10fa101fe055807f19660d4445e8a0280ff02ac659866f0d3a02ac2198cb306a61e2433a82230cf60d44337808f006e140c2a3807f0b1a2a1c0019031203e1134726407f9966088c33d832b0cf2137403f862305cd03ee2af8565182902ae504812101f63b9407d80ab02fe0dba055c201044a03ec01b850302da478405580a50c3613643a2849882db140c1008219044a201c2fa80fb006e07940b68d49030e192c3ca86b10f0e3d64335886b1ebe0fec06b8474830f0ab486982bb0562061c1dc416d84020864112880701f60b14025816d052a1962162c5030f6a0dac0188219006e0b1438083f107ea003c292858d0862035c12d8003150e3b244318092858b1ac40ad420181f607261b6817f8cde3d6207dc0fb02430d44086ca97106a04cc06988aa81f703ec08682950d42043402580fb01fa0a54113803713ce081428185470f52000c0e48a87203e112c818410d81f608641128807021a086411285f5006e000c34e868f0a0a10242c68a8709ba1602086c0fb043208944038031006e05fc01b80fb044e086411288070bea140c08686690cd6151c3548625165e1c043aa87e70861043628180fb06d600dc10c8225100e151c08682ad0f761c043168bf7150e393480f843b205104361dc855f0aca2bdc39e40fb86da19bc34e836d0242012c37586750cf619bc100803701f6151c3d48003021a2a1c1628ffa82430db41a988210d9200dc1b9836d0a060d4c090829904b6151c06180d709c610c43804121806e19ec281867900fe1c042a3843101ae1fda03fc4dd00fe0484256475589361d168678700811f012c37580fb0186023a394c54d0d1e3d62389ca6706dd1c3e29685f7078d1c06001803e8ddb158c4a345cf958e24f22c0c071206114ee5e883b282ff2304055800303ca05fc65883cb91ba158c46a41c983ca000c7c990150796223c6d381c912e91396725843b204d128619f914a88ef42bc1fd432d992a160414f42e5942635f2142c68109c9074e1548198824311c41fd410d98b22452025c74703d2012c1b9408f850a0b9201bc08f0f5e00dc34b834f0241023e3808a41006e023c33a836d1002074c303822d0219074e01b808f0cea20040e98cb31b5e183a0e9c0370e02023c33a836f027204d41b686690d4e19cc0868f5915761f3c1ee8197001e35ac23b410d806e1c04047867506de20041b686690d4e19cc1ee81d30b9e065c00783db021a11dc14986ed0941023e0478d4110ae00dc047880109b6183a166c32d07b508ae428821d0456212a047c08f0e020a443798c02811f023c1ed41ed899a1682047c03710021eb4047803703da183c40041ed806e0a4c40041d196fe2ef46438ac919c2322a047c36d0cde023c3d6869a811f0db4337869b0c1e1c041b681ed0eca430c428830b0a7601fc0e883f10e1e023c38e879f0baa2e0c166872921cd1c3e24d8c028a771c041b6866f006e07b43b290c310a20dcc34d8333064617cc33c867b07ba074c12480d90a7612ec1fd83fd08431c743cf842117051aee6448bc1159e1aec64747018e02339401b47098d4e1c22380c0370def1ac450446ed88aa12b2371c6e304f209b47d246e39c32098471546d7817a031c37b41d195860742308c8c90abe23e2131c2630ef1173e1248c9d02ad170e58b8ece89bf137c2e1845108ae403a2e1ce3d089238e226fcaed1c7d11de58e803108ed128e4e18405132d116e2818d7e88ab035c062833c889f016c55d43998aae39b2153c2a70732116c22784551cad06c65a881b11a962a9201fc4a3007e10ec22690248947406c244ce4508824062242cd211e0a10ec7854483889a110480644079a3a37a21f1c48310ee) (q (ReplayFast.packedGroup 6 0x3d22233c5b50e221c647578b26886716d4566442191f20df62ae88f2849f26142008990804b1a54351824f06fa0092199c0fd09c10c8e199832311860362140c5070f360a0428241a58b6a069213bc5f904ed106e00a8a7c815300740544413802a278a033c4f100cd0026207800882f3368c0bc43d586121d8a054c02b01510a2614483d4875f1e4c76e425184a21f6207dcaa10b6501de07d8076826319dc0988508857f36b41d782bf005e0e321fdc01b026e01aa1fbc15909e614220ddc1bb07090fd61ac825487e336b41c3437d8cd619e41be873087af2b8c2b08ade879b1c7c21443b982e2108c2964251995e094438d43558d2a119a1a9c1350f2d0d16569832b829207fa08dc7e102350ca61548286861300543b742958d2a034c39842878e5e334a116c0150e19074e00a82cb0e19069634482430bf236946c84187802a095c6c6913c827708b41b6411f8ab2274a01fc945072a25ba00ac11f19ca04ec0e980151a2e047c3478015069e0ee43d74015827600dc01f811f19ca370c42d801f006200cc3478f59002a1a8c69390ab0d520fa46bc858b0a462d3439880c303ce429c0f48187034a125c1498227844e043c49e4227844e0f5c100413b823e339437b411f823e0d4486183f5027507be2a590ea8277047c8618351196600548778802823f0a1c01f811f006e00543518d271ece42ac3468a53079a42243548d79027604d4097859d0a9a1fe42d187230eea436c0ce885b03d2125c24780330a4a0fa41b6810f0526242449e894f0622089a09dc015007e047c85583cd0d1a0dbc1aa854d0ff21c8c0cd411f850e0b9400a868d21563d9c3518309007e1c84844831f052a04cc09d811f0a0207bc1b582f719ea43941f880a51846126a0f7c0150d1a00dc855831f052a04ec01f86a321121c847b3836d06a607ba18fc68d02ca11a214ac89d007d089e5ab808f89060ca201fc08f06a2430c01f83f5002900fe01f808f152e04bc8618227040a0d44659888d10b634fc27c8c0f1a4e3d9c0ab82950d4a1a343dd8d270be609bc20b86430a9e0d14433810f164e131c301408f811e0054143c34f07ea1eba111c287070d023e35183f71466088c659832b0cf619bc1a9808f07d20a6418f8730865728cc19543f58d224822071c42301c500fe01f80150d220d3c1c39207007e1ebc00a41a58d260fa414c84690b120694245403f87ea280c35883f514120fec01b83f503ca04ec7b390ab0d1a294c26e850307e207a4100803f081325c41ffc55912dd00fe1e9803e87f710cc1fbc6a306123d9c86643f58e420b920f7c3f103d207bc87243f18182031439b43eb9d562b9400043e993ea096a1dcc289070d0e6e0838626817702ec1d9437d8d2a2b72077c3f701dd0d162df8c08858b16d42f642b18ade3cb2109c9150aca232a100cd511a721134363411f8a06047a0f0ce4f2042113481941d181ae096a0b6cf391bea10ec79d4151924a054472284472031054622984391c8d047e3f08af0821b06ec08f40ef8a4207842d940ab81de02ac27240efa0323914222901c8157114421b8e4680ff3e3c1eb900480db104c4f7405f877205c4267852c80973cac025901b087a4062025c4370892409200ac01500be3f8441a8351064a030c025860d0155017e00a8475006e01b403f8015021a089c0a8860d042a3d64337836f0cd619b402f80ef1062216a077c41702da000c07783fb19360b120e4c45308b2406a077c41701dd0546672806c821b072400ac01506a2430c03f806d044e32cc35283b3106a05d406b8ce50d5210c42cb862502ee18ac4cf89ab138a37fc4df401580fe005442d801919a2210c06580bd006e431c02583090d521074001810d015a00fa086c0c9017a00ac2508205042500560368ce5061200c401b807f02b60544219837306de01ac102867b0cea0d14337869b056e1aa42f982890c4a0df424784970a4a10c45a480d521ea04342d3801510c6155c4cd89ab136226b41ff898c82a301b46728309006e01fc02f81511966000c15686a90c4a080434d866d0cd60ac40e883f107d22d2424d81970b5d0ac62488b2e83a318ac0e8420180da054401b8ce506120db410280030062056c086836d051218ac462415180da01fc672805f027200c418480330c5600dc33a83450cde0dac354869b0be60ac42c8820121ea436c25080d708620df41cd849102a10e6e33c867b165e00fa1bec29f078e14b431c8170856301b403f86790cf6339402f8139061200dc20b847702da105c31582c480bf012c02f8d49104d084e40c881d1022369c40541ef87ea1284183829880db01fc03681d386a232cc151406d80fe00dc451807f081201b20e8d03d205a111c7284151a05a40d42208e5080db00cc20d803700fe12b42c8815100da177c0e983fd073607bc81e8ffd042607420f7c52d078e17dc21041d3883612b403f806d03a6177c0198591172205440f781d0842717dc2ff8a51193107be5c8903d204610142fb899283a701fc5c8841b095a01b42ef803709b1038e2da85eb15b6171a036c4ad00fe00cc20d859102a2167c32c839b0816074420d84ad00fe19641cd859f00da1534129903880db0ff42f980330b22102c0a88ffd01c608142e687850f460a5472883e9205a01b4220863b0b01038e1f5800f08f6060c1b1825d1f76) (ReplayFast.packedGroup 6 0x1a8c844835b91e6249c1cb8968852b15640b589b283f30a542ac84ad03f224b214ac5cb115a02fc2cd8547001a02d435585590b1a02743d38c5d211204441f28205052a4a221a9c35b11910afe1a786910d6203c2105c9050dbe24e20fcc39707fd07ae2c683e482231f2c08881eb06420afa0e6c7b1108a082c53d4135869e04d40e68371029e079e1c38c6d0712034c0ac4135869e0d4a05fc1e7017e18fc358899d136e1a1c07140bf817e003426186910d3a15341a786910b8213dc3d790ed0f9e47cc09a80651ae6042c0fc838b160e1a943cf82d889ef170441743538f5e0d4c87644c3898602fa279ca590ab62992261cf610b3512f64858397120d12b60068b1e88cf119c424839709b1119e60983f4817f003405f83f508ce0ffc1cb8b1088cf02fc0068b1f07eb23ec4b88397125d0d6e46983971199079e10287af001a01120e6c1cd01e30e241c38d87004d02fe01b8d17001a170411a835b02d6121405f83e11a121934323865105761ac407884bd05921e1c20b88b91f8903c62e0800d21d6345c1f08d090c9a194415d86b11f861f2c11a83cf06ea0fd416484f70f0e43d420b81af03ce3d9429380f11e490aee11a858d0d520aec1e282c9095a0f9205fcd17090a05ac00685c1046a43ac6b880bf0d62119c25e82c90f0e130c1ed832700c5130e2e084bd001a08d429383db0ca2079a25ec20b041a27c2233c0bf0d6200346b885c1046a0fd416487870f6d02fe68b800d1ae2170411a85f3098602fc2e0852f097a082c1068a7f14f21a0423387c706fd130e6b885c1046a0fd405fc2c9017d121600685c10823183c68b44078d620f743e581d905f10fd62e0854f0a5d018e348806307090e6e16486a886b70034155c3db07ba1a443de90c905560e241fa838482ab05541c243298d22078c12a81bb8376027a0f1c02f06b2196203bc07703c50be61ed809f08aa47620f3c5c1082e22e42df41e38f1e199c707416596363f0203bc27304c209e47114045873623a410689068043041417c400d801a3dbc34880c90e62011401086910d3a152c6728410808b003401480150032031c05e802103ce32e409e8f6f0196032401685c10c5e01140108f6f001a00a400c80c7017a079c65c85c101960234043802d005633fc2718077083a2262022d0ab098a05948538b6103d2011203bc00d0196031c2c585930a61011620e8ccb023100867b7800d0196032406380bd0052006400a825d06ea43ac0f48021199e33942a5813d19d2332c26d80c9019618bc2e0808700020064016841d0056022411d80451bda03747748ed90eb237b2010c4db001a345c063801500420f6c146809f0d62139a010c00d003200547b780cb0112341405e84e30042031c0468087005204f40f1882506520c2c1ad863d0f461e14436851107fa126c03b435b916e159441143298dae003214ac5ff0b4d0a1e1ad8c468233121420340178986163c432400d852a003400b8a4105c9027e08c8f12802f00547b78d170be613646018a0917060b3c0b5862b0cee42243cf85d504220a1a006c1ef052a05ac14a80151ede345c31585f3013e003450b89db0cee42247e18213065220ca006c295013e1a4412690eb059e003427984ff0a02005a006c295013e27fc1ed87cb0d621a441268d17051a00340138384801b0464006409f9a2e3dbc31585c10cee3cbc3544017802e027c03546599b560e2220ac21101c50a5614a8ce506cb1ac41aac5cb0c7d0a5633c82950e42349c2f990ab0a7a0d547b78015082a19642da83651252262c4ab86931319196632c8992882b170449b89a5132e27344e4896509461a1c27484148d2713b41a48687140d0a5633c8f6f052a27ea33cc6910b161a742a584119ede1a4434d85f3002a104233bc6750d22051c1478386882319dc4b5897712da10444ba46778cf21a4c34a86b7134219dc4c546b78d0610cc2db8993126636c47a2856909d21e0c4c388e11b5205dc4b04695934610cc4e34693934a265c4e68411139119e64e789d11332272c6d887830b8e1b644e78717134d0d9620285e90ab61e0c2da899b125a13a4343836509fb13f42f4467792da171c20285e88cb3156c4d6458b9ede19644568a870b1609a48858423099a267232cc9b70ab226b2208c6870bee229456d8a3681c717dc071432984220ca209bc0670dce104409b850a8107084404145c78f061e1484387a30b8d18a62da912c882b0d2420a44fd89fa1e2a301c211019d10ce21986e10e321f243d285c68bbf177c74f45ed8aea09a21b2c3650d6d13f637284fc8bd746cc2f445df8c521c5a2e3c9f9193d16fe7de8fbf08822ae22d3c4cd1e91167e4658569121d0e6e1089110804b160c67d84c3020e1d741cd802501b1166e2ac85918aca236a2c5c9b30ab226f22c4c8f50ab623e22c0c56511f505be3c2816f18161bba2a7c5590f61080e10187a48a5b0f740ef807a87f70acc7f2409d813a0fea292c34f0052031c31a411b869e0db410e811b21d9002e097800a8a4700ac00c823889f31b441c344f1806a054e3688153152909361ac824d070d13960e781a089b3441c57e44cf8936065c28444ad8b3614ba250c0331d85123e3a98b92891715a456f411f93aa159408f4483890615642af8a1c890731bc2b28a188107020c669447780ae1da409e4469898e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c6578ca70216003c3818656806b02740168697006a1a7404f8d41005a1a5c004834f0716147c0d78015010e1f3c17b409f813a00d46a08009002a44d4043409d805a1a5c004801519b900b601680090d220d3c00a90ed01e208843d740878f5e002201ad0ed001100b6004800d869e0054348813521da04cc0f387ae801300246728d17013e0034310800902361a440f78145005a215c865862b0ce219d401a82f9020e108c6cb40358c422a9c8d381dd0f960c8467980bb01460b741c585e5180a0952016c00903de046c01681d706a500b6004800d013e188408d802d037600d2016c62103de176c0168c05006b082c043402d81420bb44348086801b002408d809f00160f240b58d1721d633944e2860f133e18744ef85a51ae21aa414589aa8013002434b869b00121ac408d8467001a002404f81d90376046c05a86b121d600d4601400d80121ac408d8467001207642ed802d0d62027c60180b502210026006811b07ea1a440ec809d0d3e158c1ad80090a99027608d800d039a1a4404f81d90c4200b423381f9143602742ed840d04a213e204ec1bb0d2218844498b3b01e1003604f816b03b21884016811b21d600342a6809d0f4e2a1c0aa40a38c46028c5f6415583d61aa209fc3eb0cca10d4031c1851ec6061465b8ee6805b046c016815907e900b610f81e300c6027c126813f013e046c0318621043e08bc0aa802d07b909862dd84f0843f04fc04f80630236188487580b5006a087c1ac81bb01420bb44348fa0814312340079088806b0284310820b02aa06bc01a86ff0816098427a85270709098623882cc849b30140dd422f995e0954061832105d1082e3e987d8807700ec1e140a18c42007411780a118e1078e358813e837718842de821f0bc904fe1ee811b0f7a0ca208dc11b19ca146408d86b1027d06be34b8286828715d411c411b8a32078c00581ef1322305c0f186910d3609340f7809f0c4609ec08d80a305d60a240dd8b928237002c0f181ef0ef5027e08d8143013e0aec39081af0416159c1ad420b82861fa413041438236339404f82610576046c10581430d221a7434d81ef028a14f42f981af084a041c16482f90af20a5217cc8f712560e5c4b642c99c861f1c3e487150d96348c85a907f148d075e2b481ae820f23fc4ba83971265027e08d82bb013e29040eb409f83de339434886a3020e33ec1a2809e83af075c08d81ef1b05075e08d8261028a0aec0eb83e119ca1f6c22a859719e20be20ebc14519ca075c0ef82f8857f151439d84ef0e4e20da15dc51904c10aae2318f5f14ba1262130c261001626442ad89aa84c307bc08d42398d06390c7528a36845317ec2ef421d80ce1204114913a835f06bc47a411b8236078c1fa8559052907e62e8813083c714640ec4153803600c40a941d9801644c44da41cd80163dbc0a283c882b315941a94143897a23a208dc11b028a3dbc0b590eb1a2e002c0a183e10c9a194468482bb0a8e1c720a1c11b0286002c0a2871c828743ac2a38f6f07b60c9c194411b87ba05640e681430f96046c0ec83db08aa47647d086750522300a0e6c1590236101a01dc2610075056608d82aa8287104408dd0eb0236151c28c813f80161c7208dcd1707b60a3404340bb862a009c0cd408783760f72031c00b110500b691d83da801b0d5c5958caf0175002e00580c700521a44006834f005a339431a402d805a00a400c90ed027e00dc6e1402d8d621a44292400d801602f4006801922a20324063802d00521a442e0808719ca056434e854b083a1fd4202834d00c5021e0058019039a046c2e0800d0a4602f48a880c90056345c0a1825500ee194404685c1003200b420e8087093620c20a1c00b011a17040e68019005a107404380bd0196138c24d80290286139c66583e30fe1073608d85c1001a002c29180bd00324544064802b0d22345c0e68255070e01dc33a87ac839b002c06590eb017a170404680870112138c671819d033e073c28084cf1081046e005800d0fad02fe47a856711e5002e00586910d3a152c34d8ce5001a170405f8485026a0b940e681dd234e277c684864d0d5208d408d82c8839b0a542ad81ae823707342ad811a817f002c348869d0a961a6c672800d0b822c24242813503c607e42ad80bf234e073411a8d090c9a0e6a0fcc2950ab623d209ac34f026a43b4078821d0f5d078e348869d0a96003447a41af92520e5c4b5411b841a454a05fc6910d3a152c34d80b50f96469c76e83af1a12028c0d784170699002e34880bf03c60d3c87687af00ae08740fc82391a2e3f8434e854d07e2046c601800b0ca21c0a11cc1f903c602fc3d7821d040a43b402b800d006e282460188490016131c61288ad0c020c4c32087a30f0a334c5c141f9801a078c05f90ed0f5e087415f41e383f202fc00683f502d636bc0068d170be6078c50484f31376300c26c8b830c46028c10684690939078e00683f51a2e17cc05a90eb0a8e0e244dd83ff21d6151c68b85f3016a00342e0809d03c6228448d820d00e23d220f1c7cb016a1a4431180a302222fb40f1823887ff17cc50b89db11761e14666438994c628b45378a7114da290c34185b711760d2492484ed14c907e60fc80bf0ab200346d78295852a23e20fcc69103f21a7214ac92d072e25ba0fcc563017e00340fc82950416) (ReplayFast.packedGroup 6 0x1ae06280d700121a6c334866f00d60ec4354842b013207a403d801d149e0b5c15c409980121a6c52080d70cde01ac1d8842b0cd21aa406280991ad2106414e40998176290406b806b142207e454b809918222c4a05dc0090d36290406b866f00d60ec421586690d520854062822f149e07e41b68ac305b617746b9406b948200245088d27018a035c035814510fa21ac13f81070176297408541459422349c01a87410d7e05120fcc00910fa21ac4dc406b8d3619a4354869b0cd2035c52081f90b5e359c00a866b0012284410a8d27045e05142178035006600c4768822500d60b7c01e821f1af505165208009028908be06280d7042e0cfc42b841e842f1e1c654841683f329043508009042a349c2d284bf042e00540cf81f8842f035406280d7019635a43318340833f1bac0d740b1833e1a6c3378a111a4e002452082171dda0ecc1d881750856165c2d7870503b602c417e8a97149e26e210bca41033e284421880091a4e07e600180bb85ce02ec81284471c91067e10a86eb033e45fc8f18015035d067e34d866f02fe067a0f3c933037f252c0dcc39112e905fe0bf89e8833f1bac0d090ad003601aa0bfc6eb001206840cf81b901f2059c13786c105350516001817e81d307e44a740dd8bee079c2ff80dd07222fea073ca23138503762fb85ff1719022e49b80738c3600244908073070223ac7568f5880e70024490861b011601cc499893107b60c2c193832f066a09644838045046a23ac6c881a50bf2090c3c6822f0de219445548282812b195413f408b89aa002430d8ce5125636bc04582171261022e483892112661a24045833511d6108c0d2408b8c36196c306804501c501ce303869b0d4219ac34787ef0a9901368228928807b00cc00f823a800b01341198005025e23b40748ac6800b08cc8558005009a041c01e8e4b111606fa01ec2332156001402681071fc600f48048073155623c201ec04d046600f412481be807b01348558005020e0d8c1198fe31f2200f476384290da61b0c0458ac7073d022e85581071d8e217465d8095153a0b045f08780807b46ac67b8fb90582022c01e407381ce0bcc12487c31e7e01cc7ba404d81ba0132095c33b0d520b7c11f40e9953a056a06ec0dd0466222c2e740dd84660374568917315550376906804d800a08cc85580031fc609b4725400593ae430c00282d3009a0cea002ca972186015c3528233215604ac8048fdb06ee0bec0a28a31147a2aac1df91730492304471f8f37000a03a406e9017047a3b120a2c12b201208cc7ed8377152e2b448b98aab127904ae54b83a506c608cc0a2824b025608dc568826701f2222c7c58ac710fe1d5c385839c825708cc12583511fc604ac29d8f3e84972a5c1e88aab1fc6092413381bf958e23b20a2ca97037e099c11b8145155508de1a88233146214ec56341bf952e430c02b8d8b04663f8c1e881bf04662b1c518915115a106fe0df8a9d0f0108ce1198fa3207108ce11990ab020e095c8368fe48467363c119827d04f236347da42338466095c12c801d20d108ce71f82731b1a386a0ddcc91037508be32a8fa8839316e40e44209922e24c410488fc83930aa41a581c8844712540568aa2843f182469242198b52086431684dd033e0b3c87a42198e523d643368508841f0aa41d481990df219743e686ae841714fc69141fd8012250c47b81f7072a00dc4b641fb81ca1daa0eec99f134225fc4c589a5080a132c04240f1843207740784133826617c20fcc937072225e20fbc8f7072624aa0fac503185507ae0fe83b083cf17fc2fb8b2483c7007487e41e18c9213020eec457088a40920ecc01f03b20774007801f006200cc23090cf0dfa11941a68a9908720a94322814683bb00cc12b801f03b20b540a386a30d4a00c40198ff518b618c4156800f05b243dc3598377055e0c041d3831b04ce28ba0ecc04922a2031407e870883af075c3c185e883af1a1484386d9193e0ddc16241cd827222720e4c3c1033106f657d913f08ae10f470b41bb924207ec47541b181f221c20d7c1a1033a04543be4185854e1ee40d8404d809a420c5ea404d83ea05640268185046a183419640c9819210e42298e0a830b056402b8a9717a905660fa823b002a35ca0a9c5eb1c85014e0298753046d05260a481f6826b04d40a9890a82ab06f46bc411b81a6046a0a9c313061a24720a2c0691b1504d6187830d12f104ce2538514823703041a0411185be0cea085c1e1039239242258e44820f28fc52240ff8af209d2078ce47087a3922064cf95088e3822063c0d724d502f635286a3001e118415683b908c902ee22c843f1c8d028e5a484311ebe16c2050c61d009201ec19882ec813b092c069809c813f00544f4409d81fe0d02046c9970a7e2692043cfa321c9018e69680630882199201ac431085e031443a4021804210ba016c9cb0846269a014c26b21c9004e5a48c9b090d002e25b863280130024046800f00160d3c00a80090196032406380bd0052337c1c6400b801202f400c801322a2032c06380c919be002c01587d710ae32a419e823300ed004e28c800b8012002c4054009806a002400a802d00260d3c34b87af044608841c38ad3028d004e0048035005a1ebc009822104c2083a01ac02d0d2e00241a78015006a0dbc3d7805719ba1ac40a98891070e)) (q (ReplayFast.packedGroup 6 0x2862cc85c106c6002405f8ce50c1a012c05d81fd02620e4c197894b0142108c03b84a1085e0e3c6a040ff80ee012e02589050b121c8459440678c36152c26a8f6d0c2615bc840404b8b121ac447b806711fa240407f88ef0306047c02588fe8307019c0488183120203fc4778195154e23f431281770c21065603388fd0b6e09ec6d788f31e8a240a07fc06711fa16dc2c486b111ee0024476868507821abc3e2820709da23e2048c589012210843eb81cc81232c24040c009119202040338565074623ea040c8ed006e23c446486b111ee23fc2118081120a02442c040818d1a1c840438a4b0026079442a8f1d06f63e22033c8f906fa019c3f4890480cf2ca404088f701d6240c341819511e6187c21380ff0a96103c0338c5711f223fc05b8579098e15fa07fc08111ea23dc29f88ff084603fc47c4195810223dc59480eb12061a0c26581950afe23fa0cac57911f1020659480eb12061f5c2c484ef0a8a02042c1873b062e23cc482840d09961a3c50885f30ba223fc2aa8681050a23bc3e083c10ade0afc47640cb806e01ca025c4210a1a186c26a804b05ea2c2421182ab01961aa2025c4d50fae14342b78611032a1ce4290804b03b6241431390e4832b152c47a8405041617dc3b88d348097186c55388ef09aa1ce487188f107762d2402540918d56232428683cf0ad62c24479854b09aa16ac39c847d0121047e294811e830700244ca417f8012306a054c02f015105ce0048c9082cf016c56b41519a8208b20a2c4fb06a902868f980a0826336342158318824b16d43e287c70f921e1438c86cb0bd233e421a863a82170f0410740c7818e42da065c9e9071d022e282835480e7280402689310c3e432c022404d8116011602686b100e624dc0658045099a24ba022c073126e042c06584c7127224ac341804d0a960bd42d984cb124e024449c893100e624dc08388eb0ade12ec49a9137001e4224022410b8196131c0268073126e1334265892f124e152c17a85b3081e12040338b6102ce02da065c93912561a0c0268073126e042c49880cb15ea15fc499410b820e23ac0398937127224cc557825e820f24cc02686b112721a040398937020e24bc2668af50afd041e0268073126e24e42a5810b126224cc092866d0d1e141449583fd020d04966ca804c821701342a58073126e24e43ef80cb043a132c49341078bfe1712039c073144201cc49389390ac624bc075893112661a042da84a50bee152c358878312561b6421181ef1dca17bc490824311d5032e065893312561a0c557857e81971f7c34784ef0e76284418b840d0ba217cc2aa893312460a14340857f078215bc15f8920811724cc0458107120d022e045810b125e0b042fb89350196248c2b282a31199042e0458583125624d438b87910f0a36c408541078f320ce4493408b8116041c493410b8e4224a2083c04d0ac61c84497410384ee2b6c69a40f7835a108c54740eb8c0e013a025c04b036203c2073ca75144e287c1088a38808b011410440d385520d2c34485b9034630040cc40cb83463af474f40c9a15a45fc09240c39ffe42e40b940bf80d6013c0048d27017e306c1c9869b137a23ec4db866f01860f044ae83b107663ddc2158bd1137617ec0f040c3809e1a6c347899d136e1a84211853d1a4e26f464f87c70e2a0e0c4d440bf8162013c49740b180d6013c00a88fb072a00dc4b84089899a15fa037c7ef081e127c098406b80122534004806b12920174693895105e2250c02789470aea252c2fb823880d7002402e806b127e1ecc3f7406b8012013c376405d86aa013e027821505c9013e2cc81831482284434d806b01621a842d485a308620224177800901a60574061804f0e8e02fc33482151a4e01741b1806f0bf603a426a8d4122362e4a037c009037d017606187470012034c0ae80dd00ba25d4499894b072a005447f405da24e0bbc0c185990bf617f42fb80cb0192108c02e8f9b1cca3d440d380e500de3fcc183907281bb07f400a892a819324e400a890480bb17f4177857d0af60174705876b01d638ec18082ff1521017602e81fb01920fbc75c40cb902e32a440440bfa24e349c00480dd01ce0e541c880cb002a07f448288ff0faa02fa073d1270fc625444a180bf12950376893897b12da1fac05f89748197449c495893912661f7405fc423099241c47ce81ab0af607ea05dc0090375013e52080090d3619bc1b681bb0d3619bc1b6806b0d4202c42d48215009e067c150404f94821a6c337836d0112030c035866b1a4e0c9429c82ff053a013c3a085e302fe02ec00480dd01cd02ee6938009000640f204cc00903cd02260358a410d4202c434d866f0b4616a47568099011202ec060810301fa14ac0fc811506da042c87a40bb801201ac52080b10d4216a434d8ead013202246938a11042a19a4218866f0b4603640ba80bb0342352405f83430922000c0a840bf9a4e0024327821710d621f413f810702a102ee3758195092a0dbc270864f03f102660ce81a901ee088a035ca41013201ac26980d70196035436a80c50012085405d834104b209fc05f410b87620b6c43040bb80d612c4004800f0d4216a410a809909a6035406280d7002a21ac19f848f0d52089414e82d705c207ac679409980d6031437581e90e8201ec23c809f00361a8410a8219035d) (q (ReplayFast.packedGroup 6 0x144009869d0cde049c1b780530359004e009869d0cde049c1b786a1153a020405880c70c1a014452a839315f1031e54e80b10102004c34e866f024e0dbc350866d0a0e031a03ec07d03620f82063caf9018e182c1c98a54818f30c43078c2f09b6180c55640b1824e02c434e866f00c902c6093869d0cda02c41b380c70d42049c34e866d0a0e290430580810cfe235c0718cec818f0204009869d0cde049c1b7866d0a0e01cc1c988f4811f183c35040818102023c2748145148213ec009869d0cde049c1b786a10be619fc54e834702520e4c025860b11be03dc2da927c811f05145208a9d010204a446c40818d3a19bc093806586de01ca01dc3931205004e875806500762c64032805121d6004a032c05100a729041aa4051824e194a01dc69d024e19b428390eb0d3a19bc093836f15be15a401d40138026279201dc69d0cde0dbc87589d914820f5a009c69d0cde049c1b790eb091643ac0948940801b002400987211a4e1a34351808f0076015c1b58053001a1fcc1d885d314920562006c053111a031c047803b06d6015c346801319ca1c843518149002a478c01b80811496349c00686a9025e01942ec805107da1f3c844804b02fa067c0a78bcb0626128a029c08f00761a340098ce50e421a8c0a48d27215600543fc80ff0d5204bc2ec872300a6067207fc08f0076015c00980150d1a1c84693800d0d461fcc2e9860e818f00ec01b800d002a0444865403b8026005404791e3006e02046728721001a1a8c09a908901fe031c8728c9b10ae105c01d40ff802a023c8f1808101fd04d601b8015011e478c040800d067606ea047c373002600dc3908d27001a005410290d10122054419d813502ce023a0a8c013006e1c8435190891796005404883950c85053e0a78151032904ee18090e48113253c1ca89788027349c00680150026183a036c06d04ce09b46f9406d9be209f4793401380261bcc1aa4013801200dc6938015010e42ac00686a30026106c0c18749002a01dc19d88a9153e0dcc036845a8027349c01b80150012021c855800d0d1a04ec19d80890a9a004c0b683710316478c28184dd036505b634686a3044208c42e9867d063e17d2044c0892155020600a8086801b106c0b681d306aa05b40f88d270c0e074c20b8081098e42ac01b80150d463394354800d14a643743268087018613142d2822682db349c30380150302069c0068087034606fc39081a902d906fe351868d1a4e181c0c090ab002a068c1aa84ff0596024403b805b80b60f520d3c6a30d1a349c3038181215600542a381a6837701dc0c141818102131c69390ab0d1a00dc00a81810012021c0d1859d044e1fe40d9c009215616740f2822683030604855868d006e00543518013074214742a388af012225ac1ca8940830342ac0c081ab969a35e20c0c4fb1a4e181c34680150d4606040d3c1a7034606a404380fe8353349c3518607002a350422741a7869e06cc5dd8a848303005404084c70012021c27d868d03023394525810f107900ee00a803b0095060600a8081098e00240438d27006e079410088550302068e32390e4833f22cc201840116b906561bd8f3282fb05f471c826d1fa905f613382d082a3053c1bd8df308763cd20a7c8a71c4502060408d270d46192a040d0ab1af22d34040800903e60054043841b021e05442a38d270c0e00dc0a74151883642ac0408d79169a00240f98015010e349c30380370d46043c0a88721029f25044a4893d080a053a0a8c54d02a2079442f8200810305f401b8409001205f400a80810b120e545e74081a15600546808009010e349c303868d0d46054427f82cb01021b8c02d830882fb349c303872103e2105a0a7cd2720a6191c80d83d1201d02c62838354811f339404784df1ebe21e4356408f8b3202c467280150d32023c0be814f1f5e3ecc21d8fb108de05b603b8090829f00540a780091b1a3f64136804a829f33942d18009006e00541b180dd012209b40ca87cf029e154c0ad88a70826021c001816d200a145c8054195802a088412b8f5f114d05f634c808f19ca0c6c00a8e3d1c22168c720874900121f3c0a7855302b62bcc0fe408f99ca0c6c047819500120c6c01b801302fa0d440018e36832b002400a844d1f5e10bc6c687cf1faa0a44136842083270b743df40a1872201aa044c54706a9019e340808880bb01740ca895c80bb064c0cf807312b6258c0d1896700ba157c2ad88d112ae152c0d3895f014208440d4896500ce25820d4c05d03321e143d18f4920fe131c8718952834f44ec33982908143028404c89648347256c0d181950e4225720cfc015006e067c02541a38ab6255a0cfc95300120e5449d419999a645040258015042201ca0cac55912b501762f9805d033201cc0ca895f12c217ec2fe8965009603ac7b782f112ba24ec4ac834712c616e423f895a8327064c4aa4199802a012c2fe896080bb17cc02e41958bee25820c9c55d12b5060e00a804a826302fc1c9860b0095026608f80a10132188c21385ff0b82188c354860f0549026608f86232196136c13d800906c6000c04c8131223225ea098c5ff024a327a08fc11f19ca244208fc11f0326243a08fc0a1123a17fc2a590eb123224241a3811f0f0634d41fe8ad4823f1a1c2da875112250286050804f0c1a012c00483931211) (ReplayFast.packedGroup 6 0x9740b98393001200944a3800b0726021e004854b112d01de2b9857916d1009601f83930196009201fc00912890096004803e802f0034355802501161aac012801702aa43941ec86471a4d005e35580250d46349c3d683e10016295c355868d004a3d64006808d0b8208d400b80870bce35c430284af00ee23e200bc245002d023e0e08d78811b1aac165802481171a347ac8294810b00244d9802518ee2c84534800d010a2c52012c025016226cc0068072804b02344d8808b13660034012807313661ff41c9816b1289022e4d9800d011a022c4d8402593660034012808b95de002459f8347017500964c6808b1366023c1aa80250692256c05a8944804b00344298a2b004a2b82045c9b30d1a00344c6808f068e0d2c045408f8ac217fc4d48ce5011d02ee5e985ff17ce18e45ef8ce506a9023e4cd863913590236047808c8173152c005408f93661a8c04789a92112314a058c0092205023e39089b2811b26c44d98913011e25bc188808d0e4226a2047c00b0a96151c4d4899b135a08a44d7408d899a17fc39687a30f0a06644d7408b8bce2ba2042c39316f5020e1b88851102501f616d815880cf003405d868d00120034025807307261f940c840538be6013a028c565017d00ee24b819d034204540fa40198032110a016c3fb0545004e39290990b59002e01b8073005a1a743368505001600ec54e808d001600ec35080510c1600b41b1801300a629040a0806680a7002c01d86a100a2182c01690ab153a014a033c4a31e0d014e06f858d09464152028d0eb0076002c4818393129d00ee016869d0cda2a74033803b0a0a094a01dc0670076014410686a10c0e1834016836300261a74334866d148214146a08053028208d477c84511bbd019e01d8051041a1a84303860d005a0d8c009869d0cd219b40458a410a0a35040a082351df5014602886a080771a84306804b0d42181c8758393129100b6350803b0c0e00b4875860d12920e4c47e403b80ce00b400586a10076182c4e1403b801600ea033c00b21d6253a016c00b005a43ac4a7869d0cd2350454e86a114ba43ac306807d005a17041b1869d0cd208d4073864b037900b63508393005a0146306804a805b0d1c02885b507fa004c35085f3005a1cfc2e4402d80160e4c481821109b62472005c0510d4217cc00583fd005a019c0eb86a1153a0214305899f01061a84042860b005a15e44d540858106019c01686370d42183c04285750261021654e806706c607da041c083010a1a8454e860b133d0216028802d1c861f1c38c871500ce1a842f9869d0cfe02e421180c919f1019e016800b07fa0144033808f02a60ac4042408fa1d6023c4a44067805a014487580671416251a033ca9d00a243ac5b480670ae62d9a041c083011f1a8400585d70db5020e31b808e805b42ac01689bd153a42ac31b800b14ba00b402884cd134e108c2a090630c5a2fdc543906a8103124426e402d81062a740058a5d0162004c85590eb01023ffc01680c79e9e0de481340838d3a19b435083630016031c5208a9d2156197c15b879b0502058c5208363027a045408285f30d8a239c02e891f138a020c4e740c78d3a19a407686a0816342ac875895080171a7433690ab21d6002c06380b1170e290428289ec818f0144005869d21d6031c50580e301ee1a74334866d21d6022c2828a41052220aa07bc66d16fe290428287fa81c70144211800b0c6e1a7433f86a121d6170420a82690c1e15e426d8a8c818f002c31b80510d422a7487580c70c1e2dac26d86031515031e3508a9d0c1607f2005c69d0cda002c058c5990115002e34e866d01160d8c87586a10d3a01441c980b10016004c3368a9d1482141406340c986f6198428d40c78c6e0d8c0a0804b04e204c401a828f018e108c4cf81dd15ce084404c40c79dfa0dec76b40b18016004c34e866d21562a7428283551482050401a865f010300b4786400b8c6e2a74875808100261a7433690ab153a43ac64d8631016e002c25b8301060e138c1ec80ab148214141bc837702821c947694081810202c48379059087639ea058c0b1208e111472f40b1886e11447344081885e3d7c218805900620354131815f06f63d2c7aa84491ea50166217843100660742028c69d0cda014404580cb0d4243ac02c80810c1a031c35080810c0e18341fe80cb002617cc87580b1019643ac1c9894a818f2a4c1c98a24816328ec0588a7281031a8404082410db5020602c83fd00a2032c00986a10be61a7433f90ab153a43ac30580c701021564639408181021bbc2ac8ac081031e0c843808104222af41bf8ad881031e3437a878b0dd21e0c843880f06d2091c1a3886f16da2e3c5c684cd029a15d42bb910f06060202063cb81190a2b2c058c3470422424202cc4db00b102062a081ec80b31a7433488570d42183c34e86691a81014606583630d3a19a43368a4100a2016484488570501016634e866d00a20adc28280591482032c1b186a1153a04f401790e10102182c52e828107ba032405889bf023e08440de40b180a21a7433686a10102290406583630c160a0428286691b25020634e866d00a2141435080810cd2090435440818d3a19b40288a4101960d8c35086690c0e1e1c14040538d42183429640519482014c520805080a715a42ad8a1480a328342af8c368027)))) (q (q (ReplayFast.packedGroup 6 0x1741a4801700cf15644db899d084613b44da85b500cd03b60768948811338cc7158dfb0112380a061c0c3002d03ae0758e5b1ce210d473240eb81d61134220904281d7413c21d90648187002405c80370d6203742c68073018603aa076c94d1212038c0db40eb80161a642358f5907b6136c6b6829301d3218c07180ce81cf37e41bc8e4681c724241088948819f06d44a4894f019e252a06ec0dd14c226f206ec57901b903864d08b810aea2e3a06fc9c510e625241da89c281bb15cc4ce40d992da25c44bc85ed12e5034e8329079088a39c2012c02506a9032626680c8819717ec06940c9884617ec22e40bb8ab2005a05ac42320cd02c630d8cda81473e0483e855720e9028673585571ce1011e7cc90251fe240041e98046813716b407d8596804b290400a80730172013c30585f30012026c006802501421dec05184050b9a1e3441e86f51eb5028e00489971326266457389408143290400a80730172013c30584db0ef608442cf409f937e245c4e089c50392252204ec8b9049d0096007802501371834027402587ba003c00a8a41001616a40ef80e1009e182c01240999cfa0e64702409580ba238446588e7119e072447140538be6014c15e8095001e00547bb8099009225ca04cc5f7037224ca029c053010217cc75a40958be601aa048cfe505661892046c4b50b1d022e00480e8808f00140234089800a1d7a025c3910095021e0028d6e810b002478c40838b8e17a203dc17107720a7c6ac83c680eb1a3403240678d0e49f2032cf59001d018e35181ff07d100f60088ca2804b003400781070a96448c0d684b919de0d9c067401f89720d9c573400d8d1a42ac2a58549196a35e42d2803d001a009403180090112007c2ce91a7044d018e0d590aa804b35e42c285872156005c004800f06460092006cd790b0a161c3ce800d02762eda006d0ab0dd6152c00b800d00c605048d3802480c742ac2a5801705ca30f4012403da15600f42a58599082e021c05f403da15635e42d2803d02760f7c041403da156152c65a87751af216942c28587001a036401e809b00c600ec30b40638136126c0d08ed1217500f6855854b196a1dd46bc85870b0a03642d2854900f6005c0428d270be6019c529803d052e0f6c012403d801a050400b868d01120ff403a817b00e6002400f806500c6015407a841d007a0a62044c00d02821a3408c80090b3a455400f810e810f182c00740859642019a041d0ab004a005a03fc949072225ca03dc07b215501f670085571ca901ee35180170d52188c00880258ab6152c012896a80cb2364276806480db245c04c891c80cb233c46c88df11c20d1c3458628804f009c1fb405797b20f52026c55b002d01260508072802f005c02b896e802f005c02485631351005e00b80499482012200bc3550092005c1678980802f002c2a3804900122604032800f058611d40369089009a1aac00b808518d2315463a822918e5013600489b3135601345bd8bb918fe31f40e48ac4809b0c144d980370012013403d807d16ee2b0463d8bb5068e042a03ec1251c8501ee0058547150d01b602486730d4627fc31581e9028d0136004804d15c10196148861f00de103c339860b0a120f740ec81971ad5015e01f80b100e5013653d893515d20d2c085404b800a012c00a804c809300fc0248073016225ba024c00b0092152c4c6856911b501262c889a8807f00540028090804b0034004856c803f1a8c19583e88023019c26d868d00ce3d9c235872a801f001402540078c3e3032002c009000a061c05d4005811a01cc02487130092007c0038005004a09740079173002204ac01f4049803e001c012825d001e00146b88011007e02742a58048803f007c0038005072a234c41d8005072a001c4ba825d00ce25ec00780090112015c4b88a0b0d6225b202bc01f000e0094002839519ca152c0518db30c29007e12e8025000a001c007839507021fb420d8011007e0cec115801f00921bcc3b2813903260682024c25d001e0cec002839512d6422443d403f804a0014036837b06f200fa012c0bb006e02ec012825d00ce003c0028395001202245e8815702b6362c08d8ce5000625c4060800f04ba01ec31684cd0d6a401a01fce2504fa3f4a012c113023a0234032400f817600dc05d8005072a003c4b989750bf2090c20d8009030e0b5401286b112d61014081402592ea36cc0d28d411215003e003861901d600141ca825d00120e044b886070d36349c32a85e10cd61a3c4bd8d2512da34042ba809517b62f840ae859510c5001e04680ca800b02d42cc80df0d5600140458044800b003c00290c3152e015c06f8363016a339406e800700d61aa42ec807d13ad003e05a8ce504ba0024024807b1ae21e7468087a723c647cc6af908d0182007c04f8083027e233a002c03f016a021c002400784ba002400781d9004a15e40034005806e037c355800906c602d467280dd04ba1a7433680050a0a220452e8003127a252c09980f108460c740718d8f00fd001605a869d0cde0d8c01b8ce501ba097400480050191038e723826d1fbd037e00480df0175001629f800506dd037e0068950816b00942ac80b4819300244a040bb811a01ca05ac009128d0236046825d00cd0236045859906aa00241c9806b011625442f9894b0d62250c0a1894c8117) (ReplayFast.packedGroup 6 0x402f408b80020ee2044c0010115021e0008872810b000405e4081800205c203fc00108f901d600090a080d30004034406f80020712001c001000501ae0008cfc80cf00042754065800205fa031c00112d9018600081e480b700044b44057800225ca02ac00111a5014e000897a80a300044ba404980022d12023c001127901060008bf4807b26845c080e10a82168201cc0010a8201cc5fa8bef004e2d045f885ff04d21a141a385b50a1e49f2008c001007e003c0398039057a18340088037017e01244b689750ac625a430d82ab0bee02d201cc001007e01cc004808b007200dc01e83911296010c35889430846011c8558023110201044a84047800200fc039803d0722010c2a580bb02fd010e004889a807b00041fc8001007e25d40398039006e022c00486b112da108c01e90ab004622044bd8041a0c63d34289910a807b000401f80fb12ea1ac44b68423001224f43448073007200dc2da83470be6152c34c80d912f6294c2ce8f4d06f617bc7f8879106ba018a01cc001007e003c305804f017e01242b183550aca25a403788d2806f0004004807e805307d40e786990ba2045a013c03f0002021403940238d6229741f9401580021ac42a580ef05e900160118015000a00fc5144023802a00240114025800225ac012839116022bfc2118d4d0b6a0992012c00112d62d8c5af843316b900560008015001215b44b54023800225ac1c8800514690086000896b001200fc672835e8033000401f80090e0d0046347806480030004007400b838602a2003c53706ce0592000c0250002030c003800b1ac6015407980f507b10006000800b89b6003a000c00b000e13fc06180b9002200240078f77010229dc55390f30002015c00b8699004500060058037000e02e4008800f08f200247bb8081154e0174358862d02ba137423d8a7708e6030c4638073000a072c02984c70a060f3c00c80210072021c36791b700020d9c249804122723a8a000c00b000e140c00884c708f2014c35881cb017200dc00780091eee29dc23984dd08f618b40ae8081154e017403980c3118e00640108039010e1b3c8db80e50002063c04b4021801600dc0398349224e0024003850307fa13ec29e83cf08be1d9c3a680211bca00046ef8dd91bce010c07184ab06f20eac3bb80af0e8500861b38def025a372a00cc0191c0e0d9c6ee4019801218b40ae84dd08f6001400c80011de63bac77a8429079a038c1f384ab0d9a084437d89c3137e032c2364019800a0d9c7588f851e3610a408486cd22c2052c0468f868023003c00880c30172084a008c0090022006430680b08033004406180b90042120c00586b10172030c00383fd006e01cc207803d0d32297427f853d004e1a8c2f380570032237c47088d911ba084421184cd1f8d00660058007081e00dc03986b114ba140c05c8029136a267c4df84cd08460062014c00b000e13fc20786a300ae140c06182110312023c0bc4027804e1ac4441816f0ece00a402389a7139603244de4047842215944a38ae7136d00a61088028807b349c241888304220144014c8e1119e2b9c4734027804e270c2fb89c8804f17fc51140239a4e157c04a4021800e103c06180b90d621ef421680231a4e1a6c43580db0cde450c1d9801700ba025406e809f004205a42ff8f828047001c005842d081e13fc06180b90d32008c351815500c6015c91d8298804702e4003840f0d622a1c005800709fe1a6421680c301721ac406d83e500ae1c9401b807307b60a340744011801600dc03980c3000e13fc05c86b1004643243de842d007a1c940088f7700e20f2c1e280270d32182c02d877304b6033c00b80a101c5009e003842d018602e43de86b10d3621ac33791430766005c02e80dd02d23dfa011c00b01861ac40038a5d0a0602e488f8071079600644148423116100667858ecf031a3e62003c06b01ee01ac00586990be6030c01b80b90d62001c00b800f0c1a182c00c862d0a12009c33d8123001201cc01485e7004500a605c86b10c1a18b404680dd0766017401b80730172183406188c700c2182c2f983d906160a3443180ec803301ac007860b002e002c34c85f3006e02e435880190bce01cc011c05d0692019a010c55f11c9006600b80c3006e02e435880210145001e0078007011202e41ec8029001600dc035800700c21a6404485e70186078c35880190012182c23b83d917d633dc7ff850100c601d4082842f017203440388093008e3bbc0668022808f1ccc0478046800f022403a86a3001601ac01b80c30a02006434c80b921921ef4257801102aa231c84486bd000e0024007847700c60a62044c6b100d600dc0618105085e02e41ee800f0c1a231c0518016808f022421d80471ef9033621d80cd1e99024e67580931d9903362e18ff08047126c6eb80231c663864163890c81471634075406b87ba003c26d8d271a2e030c05c86b121921c9406d843107b648ec19a862d002e03ac69386b101b6005c5a3806b014303744314099866e1164225843f1ca501f604c80a300fa033422980a11c05033682485571ef101f622c844b00f9028e05184590896396a051ce7108a6413a04cc099019a113405140eb81ba03aa061c0c301f7005c2ac80be8187030c00740f79a120f6a061c00b0d3211ac2f9803701721ac403980c30bce)) (q (ReplayFast.packedGroup 6 0xc0ad803102ba03546d0801b0182029484480a68007000c01f801700e615640324003800600042a5800d0b3200fc00780bf000a0114305860d10b206b48aa801f006d00162cc800f017e182c30685f30041000e000854b19ca003401f800f000a02140038a5d009e182c3068029108e105c8448f97000616a40088019001a00fc022800b0882384c1b38de080173bfc1b38fb68007003c6728001000a02142a58007009e182c20b9089007e183434c85f307fa003401d804500da2a9c001805d06c2107462f8161075a1d3c37c87110f9a1bbc4a489c513e626fa003cce5000200740058007009d002e7af8120800f003c306860b0be600746728001000a02142a5800d007e00542d18025008a002c84486a90342027417180070025002e01f800d008a003c3058037000200fc0068005008a003c2f9860b0c1a0054263854b0016008c4848941008e10145914023807e00340228023007e0034022800f0be6182c306802107220d9c5738052804b003c2f9860b0c1a049c010c0010a963394006853d007e009200ac0010a963394006803f0022004c00c8045002a00dc2028488803b00140078021003900960448013008a005401b84e9080a13f44a5802387220142010c00f0c1a182c00085f319ca152c006803f0026013400a401d800216a400881db03aa1694672869b013219bc231842f0862016400b80330062035c527829d00fa43d455383b105be0ae200cc0890006021c26581771312016c1de893e800b003c000854b19ca00342cc803f0dd600d405f80450be64344305860d006e004c00a8405000a06bc2d2917f000d001600086eb007e10b42724001801e002454e800100a200642fd800100c60064002808f2156014402b8053084616d4101863a80032a743508019000a023c855803f0be600040398065006e012c00e89510aea250a000c0050032000404790ab007e16b42b78073003b00dc025895120ee252a00cc03f1dca0222005c03f0111001601f8ee5098e00042d9807a80030024013803f21563b9404786a10be6001467280130032005400080d501ae01fc0ae808900e6002c01b825b080a2b1c4a8894b0106011a002c6a10be6023c77290ab007e1ac4011801d001200840138d950cda141c282917f07fa0094002808b01e214d4099402780d60002012c001004a365433780c500d20eca012c5070cda3654035401d8d421ac42f9808f1dca42ac01f80270056131c224802d00120014012801c805b1a84013802b08ae008c1ba80210c2a0a3c073402b804e1a8401186b10002035c2f9808f1dca42ac01f80110a6a00ac1ba80210c2a0a3c12d80e708a20014099801d06f213443b98f468057000400884b7004640b4772803f011200240008011002e12dc772853500461ac404790ab005600b45b5857920e500b600480170d6200b41e8804900c615e4885402d8012005c35886a10be6071c85586410f461e140168d950cda14141fe85e9129500b63d586e90f42421c03b8e43007900ae0048950804f008c0008ee5004e004429a84b1002e41ac2a8905e804f42ac011800900020084063803f011e3b94263806b004b00242d5808912922544254894a80431ac40864013800a004c2028020803b15040398027003a00e41c88b7f01062e0200ecb8507220102002c0631342001400985e90b8e024200cc53f002b009400c401380c62dac1c88b0a800b018c0468b6e80032a740028355000242ac2908a5e800b0004855801500120014855876d000210c400e80f90026005a00ec76d002e004c6b087410a15004e078802b003a0202002c0011dca00140168eed0022004c09b8070805b42ac00ac2f50a42165a009c02d1fca0ad435c4005800242ac00a806080033b9403c869d0cda19a40008d930a09000608086a11dca01e475490eb012a42ac000806f0a861a74337801300ea0edc2158005158e010a002c0670cbe0ef4002853f1285000626385f3011e3b94855800080eb025477286a11d5243ac00980790a6a131c21885f3011e42ac09989a100ea05dc631828518c901d6772810121d610c485580950c56025c34e866f011e00fc03780750a860edc215809308f2211c7cb8298812b3b9475490eb002614d42188094812f1a743348101015a1aa204ad0ab007e01cc0018133220a018a049d039205a10dc811409196e20e44587408f8c161a82046c391161901ee0448073099a0192015c0d30056399421e8e768057115c220906a803b15c42bc80268017002c4238033003a003434e868f0d220234015807b0156023c2d981db03d1023e00e869d0d220034015800b108e00cc046868f00f602ac047802f1dca0244199408f818a07a2015c0330d3a0234347866f001a002c423802f0056007404983b302ea026c0ed86b903d2061405b860d011d024e15a8fe4811b1ee404640918122002c04990eb09ae003401987b90be6131c04a800182ee000204ac68f001643ac0068847003a01ec0f480aa812700cc3dc800b011e211c27180fd21d60b3c055869d0d1a1a3c03d40918016023c42380330122024c27180fd0309024e019801d09ae07a40c2409186660612005c60b0436002a047c4b3096e12d426280d5018a0074423808f21d6055c0f48533015601ec0488aa6811f13441aa408d96c216aa000c00101bd01ee000807a80bf) (q (ReplayFast.packedGroup 1 0xc2a483648007000c3928fff16aa066c001815b0062057406a80b3000a006c01780010b3a20fc3928fff16aa00fc02f8cb100e6233c1c88054800b) (ReplayFast.packedGroup 0 0x90002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35280 : (runProg 6 (evenMask 217) (s35280,get4 s35280 0) p35280).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h55 h64 h76 h94 h95 h100 h109 h115 h117 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s35280 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4022 u12 12) u76 76),Z7668,(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z4990,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1723 36),Z5708,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2679,Z6771,Z2679,Z2679⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4392 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z990 28),(R Z5204 u117 117),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1928,(R (R Z5834 u109 109) u117 117),Z1928,Z1928⟩,⟨(R u57 Z3029 57),Z6885,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4764 u12 12) u76 76) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),(R Z5377 u115 115),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2166,(R Z6200 u95 95),Z2166,Z2166⟩,⟨Z3469,Z7145,Z3469,Z3469⟩⟩,⟨⟨(R Z651 u109 109),(R (R (R Z4851 u12 12) u76 76) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1381,(R Z5489 u115 115),Z1381,Z1381⟩,⟨Z2432,Z6520,Z2432,Z2432⟩,⟨Z3763,Z7390,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4068,(R Z7774 u95 95),(R u65 Z24 65)⟩,⟨Z899,(R Z5065 u109 109),Z899,Z899⟩,⟨Z1765,(R Z5733 u115 115),Z1765,Z1765⟩,⟨(R u126 Z2816 126),(R Z6805 u55 55),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z292,Z4526,Z292,Z292⟩,⟨(R Z1022 u92 92),Z5237,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R Z1976 u110 110),Z5968,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z6909,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4784 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,(R Z5403 u115 115),Z1210,Z1210⟩,⟨Z2220,Z6276,Z2220,Z2220⟩,⟨Z3517,Z7202,Z3517,Z3517⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4871 u12 12) u76 76) u115 115),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R u28 (R Z1419 u12 12) 28) u60 60),Z5518,(R (R u28 (R Z1419 u12 12) 28) u60 60),(R (R u28 (R Z1419 u12 12) 28) u60 60)⟩,⟨(R Z2479 u64 64),Z6632,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3826,(R Z7492 u95 95),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4224 u109 109),Z7799,(R u1 Z40 1)⟩,⟨Z919,(R Z5107 u109 109),Z919,Z919⟩,⟨(R u36 Z1825 36),(R Z5770 u117 117),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6836,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4708 u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R (R Z5287 u109 109) u115 115),Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z6036,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3321,Z6977,Z3321,Z3321⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4803 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1233,Z5436,Z1233,Z1233⟩,⟨(R u36 Z2247 36),Z6352,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3570,(R Z7262 u95 95),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1566,Z5569,Z1566,Z1566⟩,⟨Z2560,(R Z6708 u55 55),Z2560,Z2560⟩,⟨Z3880,Z7543,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4319,(R Z7822 u55 55),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z972 28),(R Z5157 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1871,Z5799,Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z6864,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4746 u12 12) u76 76) u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1118,(R Z5319 u109 109),Z1118,Z1118⟩,⟨(R Z2079 u100 100),Z6112,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3382,(R Z7059 u95 95),Z3382,Z3382⟩⟩,⟨⟨Z599,(R (R (R Z4821 u12 12) u76 76) u115 115),Z599,Z599⟩,⟨Z1282,(R Z5469 u117 117),Z1282,Z1282⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6448 u55 55),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3641,Z7300,Z3641,Z3641⟩⟩,⟨⟨(R Z805 u76 76),Z4953,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5618,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2608 u122 122),(R Z6739 u95 95),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨(R (R Z3990 u12 12) u76 76),(R Z7599 u95 95),(R (R Z3990 u12 12) u76 76),(R (R Z3990 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4027 u12 12) u76 76),(R Z7701 u95 95),(R u1 Z12 1)⟩,⟨Z875,(R Z5013 u109 109),Z875,Z875⟩,⟨Z1743,(R Z5712 u115 115),Z1743,Z1743⟩,⟨Z2705,Z6785,Z2705,Z2705⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4406 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1000,Z5212,Z1000,Z1000⟩,⟨Z1953,Z5840,Z1953,Z1953⟩,⟨(R u57 Z3033 57),Z6889,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4769 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1177 u95 95),(R Z5382 u109 109),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6220,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3473,Z7149,Z3473,Z3473⟩⟩,⟨⟨Z657,(R (R Z4858 u12 12) u76 76),Z657,Z657⟩,⟨(R (R Z1390 u92 92) u95 95),(R Z5495 u117 117),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2444,(R Z6576 u95 95),Z2444,Z2444⟩,⟨Z3780,Z7416,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4132,(R Z7779 u95 95),(R u65 Z28 65)⟩,⟨Z906,Z5078,Z906,Z906⟩,⟨Z1791,(R Z5738 u115 115),Z1791,Z1791⟩,⟨Z2860,Z6811,Z2860,Z2860⟩⟩,⟨⟨Z296,Z4564,Z296,Z296⟩,⟨Z1032,Z5258,Z1032,Z1032⟩,⟨(R u7 Z1986 7),Z5984,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R Z6923 u95 95),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128)⟩⟩,⟨⟨Z459,(R (R Z4789 u12 12) u76 76),Z459,Z459⟩,⟨Z1219,Z5418,Z1219,Z1219⟩,⟨Z2225,(R Z6292 u55 55),Z2225,Z2225⟩,⟨Z3527,Z7220,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4876 u12 12) u76 76) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5545,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2498,(R Z6652 u55 55),Z2498,Z2498⟩,⟨Z3830,Z7499,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4252,Z7803,(R u65 Z62 65)⟩,⟨Z942,(R Z5122 u115 115),Z942,Z942⟩,⟨(R u36 Z1829 36),(R (R Z5779 u115 115) u117 117),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2914,(R Z6851 u95 95),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4733 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1088,Z5292,Z1088,Z1088⟩,⟨Z2038,Z6052,Z2038,Z2038⟩,⟨Z3326,(R Z7006 u95 95),Z3326,Z3326⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4807 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u57 Z1242 57),Z5442,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2274 124),Z6380,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3586,Z7267,Z3586,Z3586⟩⟩,⟨⟨Z774,(R (R (R Z4895 u12 12) u76 76) u115 115),Z774,Z774⟩,⟨Z1576,(R Z5583 u117 117),Z1576,Z1576⟩,⟨(R Z2584 u58 58),Z6716,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3884,Z7548,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4340 u109 109),(R Z7826 u55 55),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R Z5169 u109 109),Z976,Z976⟩,⟨Z1888,(R Z5817 u109 109),Z1888,Z1888⟩,⟨(R u121 Z2954 121),(R Z6868 u55 55),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4751 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),(R Z5332 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),Z6128,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3388,(R Z7067 u55 55),Z3388,Z3388⟩⟩,⟨⟨Z609,(R (R Z4827 u12 12) u76 76),Z609,Z609⟩,⟨(R (R Z1313 u30 30) u58 58),Z5474,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6468,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3661,(R Z7323 u95 95),Z3661,Z3661⟩⟩,⟨⟨(R Z810 u76 76),Z4960,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1689 65),(R (R Z5628 u109 109) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6743,Z2623,Z2623⟩,⟨(R (R Z3998 u12 12) u76 76),(R (R Z7604 u55 55) u95 95),(R (R Z3998 u12 12) u76 76),(R (R Z3998 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4032 u12 12) u76 76) u115 115),Z7708,(R u1 Z16 1)⟩,⟨Z882,(R Z5029 u109 109),Z882,Z882⟩,⟨Z1756,(R Z5717 u109 109),Z1756,Z1756⟩,⟨Z2738,Z6795,Z2738,Z2738⟩⟩,⟨⟨Z259,Z4436,Z259,Z259⟩,⟨Z1008,Z5216,Z1008,Z1008⟩,⟨Z1962,(R Z5849 u117 117),Z1962,Z1962⟩,⟨(R u124 (R u121 Z3048 121) 124),Z6894,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4775 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1197,(R Z5390 u109 109),Z1197,Z1197⟩,⟨Z2194,Z6240,Z2194,Z2194⟩,⟨Z3495,Z7158,Z3495,Z3495⟩⟩,⟨⟨Z679,(R (R Z4862 u12 12) u76 76),Z679,Z679⟩,⟨(R u28 Z1395 28),(R Z5505 u117 117),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2450 u109 109),(R Z6592 u95 95),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3786,(R Z7457 u95 95),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4160 u109 109),(R Z7788 u95 95),(R u65 Z32 65)⟩,⟨Z910,Z5089,Z910,Z910⟩,⟨(R (R Z1816 u100 100) u115 115),Z5758,(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R Z2875 u117 117),(R Z6817 u55 55),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4624 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1049,Z5270,Z1049,Z1049⟩,⟨(R u71 Z2007 71),Z6004,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6932,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4793 u12 12) u76 76),Z473,Z473⟩,⟨Z1224,(R Z5423 u109 109),Z1224,Z1224⟩,⟨Z2236,Z6308,Z2236,Z2236⟩,⟨Z3545,Z7225,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4880 u12 12) u76 76) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5558,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2505 u128 128),(R Z6672 u55 55),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3837,Z7515,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4280,Z7810,(R u65 Z66 65)⟩,⟨Z954,Z5141,Z954,Z954⟩,⟨(R u36 Z1833 36),Z5787,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2923,(R (R Z6855 u55 55) u95 95),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4737 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5297,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2058,Z6076,Z2058,Z2058⟩,⟨Z3353,Z7037,Z3353,Z3353⟩⟩,⟨⟨Z519,(R (R Z4812 u12 12) u76 76),Z519,Z519⟩,⟨(R u121 Z1268 121),Z5457,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2297 46),(R Z6400 u55 55),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3594,Z7275,Z3594,Z3594⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4902 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u28 Z1611 28),Z5608,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2589,Z6723,Z2589,Z2589⟩,⟨(R (R Z3976 u12 12) u76 76),(R Z7577 u55 55),(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4352 u115 115),Z7830,(R Z162 u12 12)⟩,⟨Z980,Z5177,Z980,Z980⟩,⟨Z1898,(R Z5822 u109 109),Z1898,Z1898⟩,⟨(R u121 Z2958 121),Z6875,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4755 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z5345,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z6160,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3422,Z7074,Z3422,Z3422⟩⟩,⟨⟨Z625,(R (R Z4831 u12 12) u76 76),Z625,Z625⟩,⟨(R (R Z1339 u94 94) u122 122),Z5480,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2402,Z6484,Z2402,Z2402⟩,⟨Z3718,(R Z7334 u95 95),Z3718,Z3718⟩⟩,⟨⟨(R u1 Z823 1),Z4968,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),(R Z5633 u115 115),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2638 u55 55),Z6751,(R Z2638 u55 55),(R Z2638 u55 55)⟩,⟨(R (R Z4008 u12 12) u76 76),Z7613,(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4040 u12 12) u76 76),(R Z7769 u95 95),(R u65 Z20 65)⟩,⟨Z892,(R Z5033 u109 109),Z892,Z892⟩,⟨(R Z1760 u100 100),(R (R Z5727 u109 109) u115 115),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2809 126),Z6801,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z270,Z4467,Z270,Z270⟩,⟨(R Z1017 u92 92),Z5222,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1971 u110 110),(R (R Z5863 u115 115) u117 117),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u124 Z3105 124),Z6898,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4779 u12 12) u76 76) u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1205,Z5397,Z1205,Z1205⟩,⟨Z2210,(R Z6260 u95 95),Z2210,Z2210⟩,⟨Z3501,Z7185,Z3501,Z3501⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4867 u12 12) u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5513 u109 109),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2454,Z6612,Z2454,Z2454⟩,⟨Z3803,Z7469,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4188,(R (R Z7793 u55 55) u95 95),(R u1 Z36 1)⟩,⟨Z914,Z5096,Z914,Z914⟩,⟨(R u36 Z1821 36),(R (R Z5764 u109 109) u117 117),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2897,Z6831,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z316 7),Z4672,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1072 u117 117),Z5276,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),Z6020,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3260 u95 95) u128 128),Z6939,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z485,(R (R Z4798 u12 12) u76 76),Z485,Z485⟩,⟨Z1229,Z5432,Z1229,Z1229⟩,⟨Z2240,Z6332,Z2240,Z2240⟩,⟨Z3550,(R Z7257 u95 95),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1554,(R Z5563 u109 109),Z1554,Z1554⟩,⟨(R u57 Z2518 57),(R Z6688 u55 55),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3861,(R Z7535 u95 95),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4304,(R Z7814 u55 55),(R u65 Z70 65)⟩,⟨(R Z968 u115 115),Z5150,(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u36 Z1837 36),(R Z5793 u109 109),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2929 u128 128),Z6859,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4742 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1108,(R Z5306 u115 115),Z1108,Z1108⟩,⟨Z2072,Z6092,Z2072,Z2072⟩,⟨Z3373,(R Z7052 u55 55),Z3373,Z3373⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4817 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u121 Z1276 121),(R Z5465 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6424,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3610,Z7294,Z3610,Z3610⟩⟩,⟨⟨Z798,Z4937,Z798,Z798⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z5613 u117 117),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨Z2599,Z6731,Z2599,Z2599⟩,⟨(R (R Z3982 u12 12) u76 76),Z7583,(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4369,Z7843,(R (R Z191 u76 76) u100 100)⟩,⟨(R u28 Z984 28),Z5199,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5827 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2962 121),Z6879,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4760 u12 12) u76 76) u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),Z5373,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2131 u109 109),Z6180,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3443,Z7087,Z3443,Z3443⟩⟩,⟨⟨Z646,(R (R Z4835 u12 12) u76 76),Z646,Z646⟩,⟨(R u28 Z1347 28),(R (R Z5484 u109 109) u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2413,Z6504,Z2413,Z2413⟩,⟨Z3752,Z7372,Z3752,Z3752⟩⟩,⟨⟨(R u65 Z847 65),Z4978,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),Z5642,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2670,Z6757,Z2670,Z2670⟩,⟨(R (R Z4016 u12 12) u76 76),(R Z7653 u95 95),(R (R Z4016 u12 12) u76 76),(R (R Z4016 u12 12) u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4023 u12 12) u76 76),(R Z7672 u55 55),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z5002,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1724 36),(R Z5709 u109 109),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u36 Z2682 36),Z6774,(R u36 Z2682 36),(R u36 Z2682 36)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4396,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z993,Z5207,Z993,Z993⟩,⟨Z1931,(R Z5836 u109 109),Z1931,Z1931⟩,⟨(R u57 Z3030 57),Z6886,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4765 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),(R Z5378 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z6208,Z2177,Z2177⟩,⟨Z3470,Z7146,Z3470,Z3470⟩⟩,⟨⟨Z652,(R (R Z4852 u12 12) u76 76),Z652,Z652⟩,⟨Z1387,(R Z5490 u117 117),Z1387,Z1387⟩,⟨Z2433,Z6524,Z2433,Z2433⟩,⟨Z3775,Z7395,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4108 u117 117),(R (R Z7775 u55 55) u95 95),(R u65 Z25 65)⟩,⟨Z901,Z5066,Z901,Z901⟩,⟨(R u36 Z1773 36),(R Z5734 u117 117),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u126 Z2818 126),Z6807,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z293,Z4528,Z293,Z293⟩,⟨Z1023,(R Z5239 u109 109),Z1023,Z1023⟩,⟨Z1977,Z5972,Z1977,Z1977⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6918,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4785 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1213,Z5407,Z1213,Z1213⟩,⟨Z2222,Z6280,Z2222,Z2222⟩,⟨Z3519,(R Z7206 u95 95),Z3519,Z3519⟩⟩,⟨⟨Z705,(R (R (R Z4872 u12 12) u76 76) u117 117),Z705,Z705⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u60 60),(R Z5534 u109 109),(R (R u28 (R Z1420 u12 12) 28) u60 60),(R (R u28 (R Z1420 u12 12) 28) u60 60)⟩,⟨Z2485,Z6636,Z2485,Z2485⟩,⟨Z3827,Z7493,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4236 u115 115),Z7800,(R u1 Z41 1)⟩,⟨Z926,Z5108,Z926,Z926⟩,⟨(R u36 Z1826 36),Z5773,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2905,Z6837,Z2905,Z2905⟩⟩,⟨⟨(R u71 Z321 71),(R Z4712 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,(R (R Z5288 u109 109) u117 117),Z1077,Z1077⟩,⟨(R u71 Z2023 71),Z6040,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,(R Z6983 u95 95),Z3322,Z3322⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4804 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1234,Z5437,Z1234,Z1234⟩,⟨(R u36 Z2253 36),Z6356,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3581,(R Z7263 u95 95),Z3581,Z3581⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4891 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1568,Z5576,Z1568,Z1568⟩,⟨Z2576,(R Z6712 u55 55),Z2576,Z2576⟩,⟨Z3881,Z7544,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4320,Z7823,(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z5158,Z973,Z973⟩,⟨Z1877,Z5804,Z1877,Z1877⟩,⟨(R u57 Z2946 57),Z6865,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1121,Z5320,Z1121,Z1121⟩,⟨(R Z2081 u100 100),Z6116,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3384,Z7060,Z3384,Z3384⟩⟩,⟨⟨Z602,(R (R (R Z4822 u12 12) u76 76) u117 117),Z602,Z602⟩,⟨Z1288,Z5470,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6452,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3645,Z7302,Z3645,Z3645⟩⟩,⟨⟨(R Z806 u76 76),Z4955,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1659,Z5624,Z1659,Z1659⟩,⟨(R Z2610 u122 122),Z6740,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨(R (R Z3991 u12 12) u76 76),(R Z7601 u95 95),(R (R Z3991 u12 12) u76 76),(R (R Z3991 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4028 u12 12) u76 76),(R Z7702 u95 95),(R u1 Z13 1)⟩,⟨Z877,Z5014,Z877,Z877⟩,⟨Z1744,(R Z5713 u117 117),Z1744,Z1744⟩,⟨(R u124 Z2707 124),Z6786,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4408 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1002,Z5213,Z1002,Z1002⟩,⟨Z1954,Z5842,Z1954,Z1954⟩,⟨(R u57 Z3034 57),Z6890,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4771 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1182,Z5384,Z1182,Z1182⟩,⟨(R (R Z2188 u110 110) u122 122),Z6224,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3489,Z7153,Z3489,Z3489⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4859 u12 12) u76 76),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1391 u92 92),Z5498,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2446,(R Z6580 u95 95),Z2446,Z2446⟩,⟨Z3782,Z7419,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4136,(R Z7780 u95 95),(R u65 Z29 65)⟩,⟨Z907,(R Z5080 u109 109),Z907,Z907⟩,⟨(R Z1813 u100 100),(R Z5753 u109 109),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2872 u115 115) u117 117),Z6813,(R (R Z2872 u115 115) u117 117),(R (R Z2872 u115 115) u117 117)⟩⟩,⟨⟨Z298,Z4595,Z298,Z298⟩,⟨Z1038,(R Z5260 u109 109),Z1038,Z1038⟩,⟨(R u7 Z1990 7),Z5988,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3211,Z6924,Z3211,Z3211⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4790 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1221,Z5420,Z1221,Z1221⟩,⟨Z2226,Z6296,Z2226,Z2226⟩,⟨Z3528,Z7221,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4877 u12 12) u76 76) u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5548,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6656,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3831,(R Z7500 u55 55),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4254,Z7806,(R u65 Z63 65)⟩,⟨Z943,Z5126,Z943,Z943⟩,⟨(R u36 Z1830 36),(R Z5782 u115 115),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2916,(R Z6852 u95 95),Z2916,Z2916⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4734 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5293 u115 115),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u36 Z2042 36),Z6056,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3335,(R (R Z7008 u55 55) u95 95),Z3335,Z3335⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4808 u12 12) u76 76) u115 115),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u57 Z1248 57),Z5454,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2280 124),Z6384,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3589,(R Z7271 u55 55),Z3589,Z3589⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z4897 u12 12) u76 76) u115 115),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1578,Z5598,Z1578,Z1578⟩,⟨(R (R Z2585 u54 54) u58 58),Z6717,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3885,Z7549,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4346,Z7827,(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z5172,Z977,Z977⟩,⟨Z1893,(R (R Z5818 u109 109) u115 115),Z1893,Z1893⟩,⟨(R u121 Z2955 121),Z6869,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4752 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1127 u94 94),(R Z5336 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),(R Z6136 u95 95),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3412,Z7068,Z3412,Z3412⟩⟩,⟨⟨Z620,(R (R Z4828 u12 12) u76 76),Z620,Z620⟩,⟨Z1322,Z5475,Z1322,Z1322⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6472,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3663,Z7325,Z3663,Z3663⟩⟩,⟨⟨Z811,(R Z4961 u115 115),Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5629 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2634 u55 55),Z6745,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨(R (R Z3999 u12 12) u76 76),Z7605,(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4034 u12 12) u76 76) u117 117),Z7713,(R u1 Z17 1)⟩,⟨Z885,(R Z5030 u109 109),Z885,Z885⟩,⟨Z1757,Z5718,Z1757,Z1757⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z6797 u95 95),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z267,(R Z4440 u109 109),Z267,Z267⟩,⟨Z1009,(R Z5217 u115 115),Z1009,Z1009⟩,⟨Z1963,Z5851,Z1963,Z1963⟩,⟨(R u121 Z3056 121),Z6895,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1200,(R (R Z5393 u109 109) u117 117),Z1200,Z1200⟩,⟨Z2196,Z6244,Z2196,Z2196⟩,⟨Z3496,Z7173,Z3496,Z3496⟩⟩,⟨⟨Z680,(R (R (R Z4863 u12 12) u76 76) u115 115),Z680,Z680⟩,⟨(R u28 Z1396 28),Z5510,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2451 u109 109),(R Z6596 u95 95),(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3787,(R Z7459 u95 95),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4168,(R Z7789 u95 95),(R u65 Z33 65)⟩,⟨Z911,Z5091,Z911,Z911⟩,⟨(R Z1817 u115 115),(R Z5761 u109 109),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R Z2876 u115 115),Z6824,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4636 u109 109) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1054,Z5271,Z1054,Z1054⟩,⟨(R u71 Z2010 71),Z6008,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z6934,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z476,(R (R (R Z4794 u12 12) u76 76) u115 115),Z476,Z476⟩,⟨Z1225,Z5425,Z1225,Z1225⟩,⟨Z2237,(R Z6316 u95 95),Z2237,Z2237⟩,⟨Z3546,Z7240,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4882 u12 12) u76 76) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5559 u109 109),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6676,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3840,Z7517,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4284 u109 109),(R Z7811 u55 55),(R u65 Z67 65)⟩,⟨Z964,Z5142,Z964,Z964⟩,⟨(R u36 Z1834 36),(R Z5789 u109 109),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2925 u128 128),Z6856,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4738 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,(R Z5299 u117 117),Z1103,Z1103⟩,⟨Z2064,Z6080,Z2064,Z2064⟩,⟨Z3355,Z7040,Z3355,Z3355⟩⟩,⟨⟨Z535,(R (R Z4813 u12 12) u76 76),Z535,Z535⟩,⟨(R u121 Z1270 121),Z5458,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2299 46),Z6404,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3596,(R Z7286 u55 55),Z3596,Z3596⟩⟩,⟨⟨Z787,(R Z4913 u109 109),Z787,Z787⟩,⟨(R u28 Z1612 28),(R Z5609 u109 109),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2590,Z6724,Z2590,Z2590⟩,⟨(R (R Z3978 u12 12) u76 76),(R Z7579 u95 95),(R (R Z3978 u12 12) u76 76),(R (R Z3978 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4356 u117 117),(R Z7831 u55 55),(R Z188 u76 76)⟩,⟨(R u28 Z981 28),(R Z5178 u115 115),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1919 u109 109),(R (R Z5823 u109 109) u115 115),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2959 121),Z6876,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4757 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),Z5363,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z6168 u55 55),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3425,Z7075,Z3425,Z3425⟩⟩,⟨⟨Z626,(R (R Z4832 u12 12) u76 76),Z626,Z626⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5481 u109 109),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2404,Z6488,Z2404,Z2404⟩,⟨Z3719,(R Z7363 u95 95),Z3719,Z3719⟩⟩,⟨⟨(R u65 Z840 65),(R Z4971 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5634 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z6753,Z2666,Z2666⟩,⟨(R (R Z4010 u12 12) u76 76),Z7615,(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4046 u12 12) u76 76),(R Z7771 u95 95),(R u65 Z21 65)⟩,⟨Z894,(R Z5038 u117 117),Z894,Z894⟩,⟨(R Z1761 u100 100),(R (R Z5728 u109 109) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2812 126),Z6802,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z288,Z4468,Z288,Z288⟩,⟨(R Z1018 u92 92),Z5224,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z1972 u110 110),Z5956,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z6899,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1206,(R Z5399 u117 117),Z1206,Z1206⟩,⟨Z2215,Z6264,Z2215,Z2215⟩,⟨Z3503,Z7188,Z3503,Z3503⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z4868 u12 12) u76 76) u109 109),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R u28 Z1416 28) u60 60),Z5515,(R (R u28 Z1416 28) u60 60),(R (R u28 Z1416 28) u60 60)⟩,⟨Z2463,Z6616,Z2463,Z2463⟩,⟨Z3805,Z7471,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4197,(R (R Z7795 u55 55) u95 95),(R u1 Z37 1)⟩,⟨Z915,(R Z5097 u115 115),Z915,Z915⟩,⟨(R u36 Z1822 36),(R Z5765 u109 109),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),Z6832,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4684,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1073 u117 117),Z5278,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u71 Z2018 71),Z6024,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3261 u95 95) u128 128),Z6941,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z486,(R (R Z4799 u12 12) u76 76),Z486,Z486⟩,⟨Z1230,Z5433,Z1230,Z1230⟩,⟨Z2241,Z6340,Z2241,Z2241⟩,⟨Z3564,(R Z7258 u95 95),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4886 u12 12) u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1557,(R Z5565 u109 109),Z1557,Z1557⟩,⟨(R u121 Z2541 121),Z6696,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3866,(R (R Z7538 u55 55) u95 95),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4312,Z7815,(R u65 Z71 65)⟩,⟨(R Z969 u115 115),Z5151,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u36 Z1838 36),(R Z5795 u109 109),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2930 u128 128),Z6860,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z334,(R (R (R Z4743 u12 12) u76 76) u109 109),Z334,Z334⟩,⟨Z1109,(R Z5307 u117 117),Z1109,Z1109⟩,⟨Z2076,(R Z6100 u55 55),Z2076,Z2076⟩,⟨Z3375,Z7054,Z3375,Z3375⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4818 u12 12) u76 76) u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u121 Z1277 121),Z5466,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6428,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3611,Z7295,Z3611,Z3611⟩⟩,⟨⟨Z799,(R Z4944 u109 109),Z799,Z799⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5614,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2602,Z6732,Z2602,Z2602⟩,⟨(R (R Z3986 u12 12) u76 76),Z7584,(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4371,Z7844,(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z985 28),(R Z5200 u109 109),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1924,(R (R (R Z5828 u109 109) u115 115) u117 117),Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R Z6880 u55 55),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4761 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R Z5374 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨Z3445,Z7091,Z3445,Z3445⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4837 u12 12) u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 Z1349 28),(R Z5485 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2418,Z6508,Z2418,Z2418⟩,⟨Z3754,Z7375,Z3754,Z3754⟩⟩,⟨⟨(R u65 Z849 65),(R Z4983 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1706,(R Z5644 u115 115),Z1706,Z1706⟩,⟨(R u36 Z2672 36),Z6759,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨(R (R (R Z4018 u12 12) u76 76) u109 109),(R Z7657 u95 95),(R (R (R Z4018 u12 12) u76 76) u109 109),(R (R (R Z4018 u12 12) u76 76) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4024 u12 12) u76 76),(R Z7698 u95 95),(R u1 Z6 1)⟩,⟨Z864,(R Z5004 u109 109),Z864,Z864⟩,⟨(R u36 Z1726 36),Z5710,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u36 Z2685 36),Z6777,(R u36 Z2685 36),(R u36 Z2685 36)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4400,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z997,Z5208,Z997,Z997⟩,⟨Z1937,(R Z5838 u115 115),Z1937,Z1937⟩,⟨(R u57 Z3031 57),Z6887,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z386,(R (R Z4767 u12 12) u76 76),Z386,Z386⟩,⟨(R u71 Z1171 71),Z5379,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6212,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3471,Z7147,Z3471,Z3471⟩⟩,⟨⟨Z653,(R (R Z4853 u12 12) u76 76),Z653,Z653⟩,⟨(R (R Z1388 u92 92) u95 95),Z5491,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2435,(R Z6532 u55 55),Z2435,Z2435⟩,⟨Z3776,Z7404,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4112,(R Z7777 u95 95),(R u65 Z26 65)⟩,⟨Z904,(R Z5068 u115 115),Z904,Z904⟩,⟨Z1779,Z5735,Z1779,Z1779⟩,⟨(R Z2821 u117 117),(R Z6809 u95 95),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z294,Z4544,Z294,Z294⟩,⟨Z1025,(R Z5243 u117 117),Z1025,Z1025⟩,⟨(R u7 Z1981 7),Z5976,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6919,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z436,(R (R Z4786 u12 12) u76 76),Z436,Z436⟩,⟨Z1215,(R Z5409 u115 115),Z1215,Z1215⟩,⟨Z2223,Z6284,Z2223,Z2223⟩,⟨Z3522,Z7207,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4873 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1447,(R Z5543 u109 109),Z1447,Z1447⟩,⟨Z2487,Z6640,Z2487,Z2487⟩,⟨Z3828,Z7496,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4240 u117 117),Z7801,(R u1 Z42 1)⟩,⟨Z938,Z5114,Z938,Z938⟩,⟨(R u36 Z1827 36),(R Z5775 u117 117),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2910,(R Z6848 u95 95),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z322 71),(R Z4720 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,(R Z5289 u109 109),Z1079,Z1079⟩,⟨Z2024,Z6044,Z2024,Z2024⟩,⟨Z3323,Z6988,Z3323,Z3323⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4805 u12 12) u76 76) u109 109),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1235,(R Z5438 u115 115),Z1235,Z1235⟩,⟨Z2269,Z6360,Z2269,Z2269⟩,⟨Z3583,(R (R Z7264 u55 55) u95 95),Z3583,Z3583⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4893 u12 12) u76 76),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1569,(R Z5578 u115 115),Z1569,Z1569⟩,⟨(R (R Z2581 u54 54) u58 58),Z6713,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3882,(R Z7545 u55 55),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4328,Z7824,(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,(R Z5165 u109 109),Z974,Z974⟩,⟨Z1879,Z5806,Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z6866,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4748 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1123 u94 94),Z5321,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2082 u100 100),Z6120,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3385,Z7061,Z3385,Z3385⟩⟩,⟨⟨Z605,(R (R Z4823 u12 12) u76 76),Z605,Z605⟩,⟨(R u28 Z1291 28),Z5472,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6460 u95 95),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3649,Z7312,Z3649,Z3649⟩⟩,⟨⟨(R Z807 u76 76),Z4956,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5625 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u122 122),Z6741,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨(R (R Z3992 u12 12) u76 76),(R Z7602 u95 95),(R (R Z3992 u12 12) u76 76),(R (R Z3992 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4030 u12 12) u76 76) u115 115),Z7705,(R u1 Z14 1)⟩,⟨Z879,(R Z5016 u115 115),Z879,Z879⟩,⟨Z1746,Z5714,Z1746,Z1746⟩,⟨(R u124 Z2710 124),Z6788,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4412,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1003,(R Z5214 u109 109),Z1003,Z1003⟩,⟨Z1957,(R (R Z5843 u115 115) u117 117),Z1957,Z1957⟩,⟨(R u124 (R u121 Z3045 121) 124),(R Z6892 u95 95),(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4773 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1193,Z5387,Z1193,Z1193⟩,⟨Z2189,(R Z6232 u55 55),Z2189,Z2189⟩,⟨Z3491,Z7154,Z3491,Z3491⟩⟩,⟨⟨Z663,(R (R (R Z4860 u12 12) u76 76) u109 109),Z663,Z663⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5500 u115 115),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R Z2448 u109 109),(R Z6584 u95 95),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3783,Z7440,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4140,(R (R Z7781 u55 55) u95 95),(R u65 Z30 65)⟩,⟨Z908,Z5081,Z908,Z908⟩,⟨(R (R Z1814 u100 100) u115 115),Z5754,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R (R Z2873 u115 115) u117 117),Z6814,(R (R Z2873 u115 115) u117 117),(R (R Z2873 u115 115) u117 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4608 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1044,Z5268,Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z5996 u95 95),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z6925,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4791 u12 12) u76 76) u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1222,Z5421,Z1222,Z1222⟩,⟨Z2232,Z6300,Z2232,Z2232⟩,⟨Z3530,Z7223,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z4878 u12 12) u76 76) u109 109) u115 115),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5550,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6660,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3833,(R Z7513 u95 95),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4256,Z7808,(R u65 Z64 65)⟩,⟨Z945,Z5138,Z945,Z945⟩,⟨(R u36 Z1831 36),(R Z5783 u117 117),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2917,(R Z6853 u95 95),Z2917,Z2917⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4735 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5294 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u36 Z2047 36),Z6060,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3351,Z7011,Z3351,Z3351⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4809 u12 12) u76 76) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u57 Z1254 57),Z5455,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6392,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3591,Z7273,Z3591,Z3591⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4898 u12 12) u76 76) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1579,(R Z5600 u109 109),Z1579,Z1579⟩,⟨(R (R Z2586 u54 54) u58 58),Z6718,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3886,Z7557,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z141,Z4348,Z7828,Z141⟩,⟨(R u28 Z978 28),(R Z5174 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1894,(R (R Z5819 u109 109) u117 117),Z1894,Z1894⟩,⟨(R u121 Z2956 121),Z6872,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4753 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u94 94),Z5342,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),Z6144,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3413,Z7070,Z3413,Z3413⟩⟩,⟨⟨Z621,(R (R Z4829 u12 12) u76 76),Z621,Z621⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5476 u115 115),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u46 Z2370 46),Z6476,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3712,Z7329,Z3712,Z3712⟩⟩,⟨⟨(R u1 Z814 1),Z4965,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R Z5631 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2635 u55 55),(R Z6747 u55 55),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨(R (R Z4000 u12 12) u76 76),Z7607,(R (R Z4000 u12 12) u76 76),(R (R Z4000 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4038 u12 12) u76 76),Z7714,(R u1 Z18 1)⟩,⟨Z887,(R (R Z5031 u109 109) u115 115),Z887,Z887⟩,⟨Z1758,(R Z5725 u109 109),Z1758,Z1758⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6798,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z268,(R Z4452 u115 115),Z268,Z268⟩,⟨Z1012,(R Z5218 u117 117),Z1012,Z1012⟩,⟨Z1966,(R Z5856 u115 115),Z1966,Z1966⟩,⟨(R u121 Z3057 121),Z6896,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4777 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1203,(R Z5394 u109 109),Z1203,Z1203⟩,⟨Z2198,Z6248,Z2198,Z2198⟩,⟨Z3498,Z7175,Z3498,Z3498⟩⟩,⟨⟨Z683,(R (R (R Z4864 u12 12) u76 76) u117 117),Z683,Z683⟩,⟨(R u28 Z1399 28),Z5511,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2452,(R (R Z6600 u55 55) u95 95),Z2452,Z2452⟩,⟨Z3789,Z7461,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4172 u115 115),(R (R Z7790 u55 55) u95 95),(R u65 Z34 65)⟩,⟨Z912,Z5092,Z912,Z912⟩,⟨(R u36 Z1819 36),(R Z5762 u109 109),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R Z2877 u115 115) u117 117),(R Z6828 u55 55),(R (R Z2877 u115 115) u117 117),(R (R Z2877 u115 115) u117 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4648 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1060,(R Z5273 u117 117),Z1060,Z1060⟩,⟨(R u71 Z2012 71),Z6012,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3258 u128 128),(R Z6937 u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z483,(R (R (R Z4795 u12 12) u76 76) u117 117),Z483,Z483⟩,⟨Z1226,(R Z5426 u115 115),Z1226,Z1226⟩,⟨Z2238,Z6324,Z2238,Z2238⟩,⟨Z3547,Z7241,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4883 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5561 u109 109) u115 115),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u57 Z2509 57),Z6680,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3841,Z7518,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4296 u115 115),Z7812,(R u65 Z68 65)⟩,⟨(R Z966 u115 115),Z5148,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u36 Z1835 36),(R Z5790 u109 109),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R Z2926 u128 128),Z6857,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4740 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,(R (R Z5303 u115 115) u117 117),Z1105,Z1105⟩,⟨Z2070,Z6084,Z2070,Z2070⟩,⟨Z3357,Z7045,Z3357,Z3357⟩⟩,⟨⟨Z538,(R (R Z4815 u12 12) u76 76),Z538,Z538⟩,⟨(R u121 Z1271 121),Z5463,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2304 46),Z6408,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3606,(R Z7289 u55 55),Z3606,Z3606⟩⟩,⟨⟨Z788,Z4914,Z788,Z788⟩,⟨Z1614,Z5610,Z1614,Z1614⟩,⟨Z2592,Z6725,Z2592,Z2592⟩,⟨(R (R Z3979 u12 12) u76 76),Z7580,(R (R Z3979 u12 12) u76 76),(R (R Z3979 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4360,Z7835,(R (R Z189 u76 76) u100 100)⟩,⟨Z982,Z5193,Z982,Z982⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5824 u109 109) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2960 121),(R Z6877 u55 55),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4758 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5365 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),Z6172,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3427,Z7076,Z3427,Z3427⟩⟩,⟨⟨Z628,(R (R (R Z4833 u12 12) u76 76) u115 115),Z628,Z628⟩,⟨Z1341,(R Z5482 u109 109),Z1341,Z1341⟩,⟨Z2407,(R Z6492 u55 55),Z2407,Z2407⟩,⟨Z3722,(R Z7366 u95 95),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z843 65),Z4972,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),Z5635,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2667,(R Z6755 u95 95),Z2667,Z2667⟩,⟨(R (R Z4012 u12 12) u76 76),(R Z7622 u55 55),(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4048 u12 12) u76 76),(R Z7772 u95 95),(R u65 Z22 65)⟩,⟨Z895,Z5039,Z895,Z895⟩,⟨(R Z1762 u100 100),(R Z5729 u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2813 126),Z6803,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z290,Z4516,Z290,Z290⟩,⟨(R Z1020 u92 92),(R Z5227 u109 109),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R Z1974 u110 110),Z5960,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R Z6900 u55 55),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4781 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1207,Z5400,Z1207,Z1207⟩,⟨Z2217,Z6268,Z2217,Z2217⟩,⟨Z3505,Z7195,Z3505,Z3505⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4869 u12 12) u76 76),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u60 60),(R Z5516 u115 115),(R (R u28 (R Z1417 u12 12) 28) u60 60),(R (R u28 (R Z1417 u12 12) 28) u60 60)⟩,⟨(R u46 Z2469 46),Z6620,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3806,Z7472,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4201,(R (R Z7796 u55 55) u95 95),(R u1 Z38 1)⟩,⟨Z916,Z5101,Z916,Z916⟩,⟨(R u36 Z1823 36),(R Z5767 u109 109),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),Z6834,(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4696 u115 115) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1074 u117 117),(R Z5280 u115 115),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2019 71),(R Z6028 u55 55),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,(R Z6950 u95 95),Z3318,Z3318⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4800 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1231,Z5434,Z1231,Z1231⟩,⟨Z2242,Z6344,Z2242,Z2242⟩,⟨Z3566,(R Z7259 u95 95),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4888 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1560,Z5566,Z1560,Z1560⟩,⟨(R u121 Z2542 121),(R Z6700 u55 55),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3868,Z7539,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4313,(R Z7817 u55 55),(R u7 (R u1 Z89 1) 7)⟩,⟨Z970,(R Z5153 u117 117),Z970,Z970⟩,⟨(R u36 Z1839 36),Z5796,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u57 Z2939 57),Z6861,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4744 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,(R Z5309 u117 117),Z1114,Z1114⟩,⟨(R Z2077 u100 100),Z6104,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3376,Z7055,Z3376,Z3376⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4819 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u121 Z1279 121),Z5467,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6432,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3613,(R Z7298 u95 95),Z3613,Z3613⟩⟩,⟨⟨Z800,Z4945,Z800,Z800⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z5616,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨Z2605,Z6733,Z2605,Z2605⟩,⟨(R (R Z3987 u12 12) u76 76),Z7586,(R (R Z3987 u12 12) u76 76),(R (R Z3987 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4372,Z7846,(R (R Z193 u76 76) u100 100)⟩,⟨(R u28 Z987 28),Z5201,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1925,(R (R Z5829 u109 109) u115 115),Z1925,Z1925⟩,⟨(R (R u121 Z2964 121) u122 122),Z6881,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4762 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z5375,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2160 u58 58),Z6188,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3446,Z7100,Z3446,Z3446⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4849 u12 12) u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1350 28),(R Z5487 u109 109),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2420,Z6512,Z2420,Z2420⟩,⟨Z3756,Z7378,Z3756,Z3756⟩⟩,⟨⟨(R u65 Z851 65),Z4984,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,(R Z5646 u115 115),Z1712,Z1712⟩,⟨(R u36 Z2676 36),Z6762,(R u36 Z2676 36),(R u36 Z2676 36)⟩,⟨(R (R (R Z4020 u12 12) u76 76) u109 109),(R (R Z7659 u55 55) u95 95),(R (R (R Z4020 u12 12) u76 76) u109 109),(R (R (R Z4020 u12 12) u76 76) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4026 u12 12) u76 76),(R Z7700 u95 95),(R u1 Z7 1)⟩,⟨Z869,Z5005,Z869,Z869⟩,⟨Z1737,Z5711,Z1737,Z1737⟩,⟨(R u124 Z2703 124),Z6779,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4404 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z999,Z5209,Z999,Z999⟩,⟨Z1951,(R Z5839 u117 117),Z1951,Z1951⟩,⟨(R u57 Z3032 57),Z6888,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z387,(R (R Z4768 u12 12) u76 76),Z387,Z387⟩,⟨(R u71 Z1174 71),Z5381,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6216,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3472,Z7148,Z3472,Z3472⟩⟩,⟨⟨Z654,(R (R (R Z4854 u12 12) u76 76) u115 115),Z654,Z654⟩,⟨(R (R Z1389 u92 92) u95 95),Z5493,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2437,(R Z6572 u95 95),Z2437,Z2437⟩,⟨Z3778,Z7408,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4130,(R Z7778 u95 95),(R u65 Z27 65)⟩,⟨Z905,Z5073,Z905,Z905⟩,⟨Z1782,Z5737,Z1782,Z1782⟩,⟨Z2859,Z6810,Z2859,Z2859⟩⟩,⟨⟨Z295,(R Z4560 u109 109),Z295,Z295⟩,⟨Z1027,Z5246,Z1027,Z1027⟩,⟨(R u7 Z1984 7),Z5980,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3197 126),Z6920,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z440,(R (R Z4788 u12 12) u76 76),Z440,Z440⟩,⟨Z1217,(R Z5414 u117 117),Z1217,Z1217⟩,⟨Z2224,Z6288,Z2224,Z2224⟩,⟨Z3524,Z7216,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4875 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1461,Z5544,Z1461,Z1461⟩,⟨Z2489,Z6644,Z2489,Z2489⟩,⟨Z3829,Z7498,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4244,(R Z7802 u55 55),(R u1 Z43 1)⟩,⟨Z940,Z5118,Z940,Z940⟩,⟨(R u36 Z1828 36),Z5778,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2911,(R Z6849 u95 95),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z324 71),Z4728,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1082,(R Z5291 u109 109),Z1082,Z1082⟩,⟨Z2030,Z6048,Z2030,Z2030⟩,⟨Z3325,(R Z7005 u95 95),Z3325,Z3325⟩⟩,⟨⟨Z493,(R (R Z4806 u12 12) u76 76),Z493,Z493⟩,⟨(R u57 Z1239 57),(R Z5439 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u124 Z2271 124),(R Z6368 u95 95),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3585,Z7265,Z3585,Z3585⟩⟩,⟨⟨Z758,(R (R (R (R Z4894 u12 12) u76 76) u115 115) u117 117),Z758,Z758⟩,⟨Z1574,(R Z5580 u115 115),Z1574,Z1574⟩,⟨(R (R Z2582 u54 54) u58 58),Z6715,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3883,Z7547,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4334,Z7825,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z975 28),(R (R Z5168 u109 109) u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1885,Z5815,Z1885,Z1885⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6867,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4750 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),(R Z5323 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,Z6124,Z2083,Z2083⟩,⟨Z3386,Z7063,Z3386,Z3386⟩⟩,⟨⟨Z606,(R (R Z4825 u12 12) u76 76),Z606,Z606⟩,⟨(R u28 Z1302 28),(R Z5473 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6464,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3653,Z7320,Z3653,Z3653⟩⟩,⟨⟨(R Z809 u76 76),(R Z4958 u109 109),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u1 Z1672 1),(R (R Z5627 u109 109) u115 115),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2612 u122 122),Z6742,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨(R (R Z3997 u12 12) u76 76),(R Z7603 u95 95),(R (R Z3997 u12 12) u76 76),(R (R Z3997 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4031 u12 12) u76 76) u115 115),Z7707,(R u1 Z15 1)⟩,⟨Z881,(R Z5017 u117 117),Z881,Z881⟩,⟨Z1755,Z5716,Z1755,Z1755⟩,⟨(R (R Z2715 u100 100) u115 115),Z6793,(R (R Z2715 u100 100) u115 115),(R (R Z2715 u100 100) u115 115)⟩⟩,⟨⟨Z247,Z4420,Z247,Z247⟩,⟨Z1006,Z5215,Z1006,Z1006⟩,⟨Z1960,(R Z5847 u117 117),Z1960,Z1960⟩,⟨(R u124 (R u121 Z3047 121) 124),Z6893,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4774 u12 12) u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1195,Z5389,Z1195,Z1195⟩,⟨Z2190,Z6236,Z2190,Z2190⟩,⟨Z3493,Z7156,Z3493,Z3493⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4861 u12 12) u76 76),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1393 u95 95),(R Z5502 u115 115),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2449 u109 109),(R Z6588 u95 95),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3784,(R Z7454 u95 95),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4156,(R Z7787 u95 95),(R u65 Z31 65)⟩,⟨Z909,Z5088,Z909,Z909⟩,⟨(R (R Z1815 u100 100) u115 115),Z5755,(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R (R Z2874 u115 115) u117 117),Z6816,(R (R Z2874 u115 115) u117 117),(R (R Z2874 u115 115) u117 117)⟩⟩,⟨⟨(R u7 Z305 7),Z4620,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1046,(R Z5269 u109 109),Z1046,Z1046⟩,⟨(R u7 Z1995 7),Z6000,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z6927,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z472,(R (R Z4792 u12 12) u76 76),Z472,Z472⟩,⟨Z1223,Z5422,Z1223,Z1223⟩,⟨Z2233,Z6304,Z2233,Z2233⟩,⟨Z3534,Z7224,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5551 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6664,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3835,Z7514,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4260,Z7809,(R u65 Z65 65)⟩,⟨Z948,(R Z5140 u109 109),Z948,Z948⟩,⟨(R u36 Z1832 36),(R Z5785 u117 117),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2920,(R Z6854 u95 95),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4736 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5295,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u36 Z2048 36),(R Z6068 u95 95),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3352,Z7017,Z3352,Z3352⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4810 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1265 121),(R Z5456 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2296 46),Z6396,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3593,Z7274,Z3593,Z3593⟩⟩,⟨⟨Z782,(R (R (R Z4900 u12 12) u76 76) u117 117),Z782,Z782⟩,⟨Z1606,Z5601,Z1606,Z1606⟩,⟨Z2587,(R Z6722 u95 95),Z2587,Z2587⟩,⟨(R (R Z3974 u12 12) u76 76),Z7576,(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4349 u115 115),(R Z7829 u55 55),(R u36 Z160 36)⟩,⟨(R u28 Z979 28),Z5175,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1895,(R Z5820 u109 109),Z1895,Z1895⟩,⟨(R u121 Z2957 121),Z6874,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4754 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1129,(R Z5344 u109 109),Z1129,Z1129⟩,⟨(R u121 Z2112 121),Z6152,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3415,(R Z7073 u95 95),Z3415,Z3415⟩⟩,⟨⟨Z623,(R (R (R Z4830 u12 12) u76 76) u109 109),Z623,Z623⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5478,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2401,Z6480,Z2401,Z2401⟩,⟨Z3713,Z7330,Z3713,Z3713⟩⟩,⟨⟨(R u1 Z817 1),Z4966,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),Z5632,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2637,Z6750,Z2637,Z2637⟩,⟨(R (R Z4006 u12 12) u76 76),Z7608,(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4039 u12 12) u76 76),Z7723,(R u65 Z19 65)⟩,⟨Z888,(R (R Z5032 u109 109) u117 117),Z888,Z888⟩,⟨(R Z1759 u100 100),(R Z5726 u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6799,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z269,Z4460,Z269,Z269⟩,⟨Z1015,Z5221,Z1015,Z1015⟩,⟨Z1969,(R Z5859 u117 117),Z1969,Z1969⟩,⟨(R u121 Z3060 121),Z6897,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4778 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1204,(R Z5396 u109 109),Z1204,Z1204⟩,⟨Z2207,Z6252,Z2207,Z2207⟩,⟨Z3500,(R Z7179 u95 95),Z3500,Z3500⟩⟩,⟨⟨Z689,(R (R Z4865 u12 12) u76 76),Z689,Z689⟩,⟨(R u28 Z1405 28),Z5512,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R Z2453 u109 109),Z6604,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3801,Z7463,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z35,Z4180,(R Z7791 u95 95),Z35⟩,⟨Z913,(R Z5094 u109 109),Z913,Z913⟩,⟨(R u36 Z1820 36),(R (R Z5763 u109 109) u115 115),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2878,(R Z6830 u95 95),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z315 7),(R Z4660 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1070,Z5274,Z1070,Z1070⟩,⟨(R u71 Z2013 71),Z6016,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3259 u95 95) u128 128),Z6938,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z484,(R (R Z4796 u12 12) u76 76),Z484,Z484⟩,⟨Z1227,(R Z5427 u117 117),Z1227,Z1227⟩,⟨Z2239,Z6328,Z2239,Z2239⟩,⟨Z3548,Z7244,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4884 u12 12) u76 76) u115 115),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1498 u94 94),(R (R Z5562 u109 109) u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2512 57),Z6684,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3854,(R Z7532 u95 95),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4300 u117 117),Z7813,(R u65 Z69 65)⟩,⟨(R Z967 u115 115),(R Z5149 u109 109),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u36 Z1836 36),(R (R Z5792 u109 109) u117 117),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2928 u128 128),Z6858,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4741 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1106,(R Z5304 u115 115),Z1106,Z1106⟩,⟨Z2071,Z6088,Z2071,Z2071⟩,⟨Z3372,Z7046,Z3372,Z3372⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4816 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1274 121),Z5464,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,(R Z6416 u95 95),Z2310,Z2310⟩,⟨Z3609,Z7293,Z3609,Z3609⟩⟩,⟨⟨Z794,Z4923,Z794,Z794⟩,⟨(R u28 Z1623 28),(R Z5612 u115 115),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2598,Z6726,Z2598,Z2598⟩,⟨(R (R Z3980 u12 12) u76 76),Z7581,(R (R Z3980 u12 12) u76 76),(R (R Z3980 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4368,(R Z7842 u55 55),(R Z190 u100 100)⟩,⟨Z983,Z5198,Z983,Z983⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5825 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2961 121),Z6878,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4759 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z5366,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z6176,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3428,Z7077,Z3428,Z3428⟩⟩,⟨⟨Z631,(R (R (R Z4834 u12 12) u76 76) u117 117),Z631,Z631⟩,⟨(R u28 Z1346 28),(R (R Z5483 u109 109) u115 115),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2409,(R Z6500 u95 95),Z2409,Z2409⟩,⟨Z3742,(R Z7367 u95 95),Z3742,Z3742⟩⟩,⟨⟨(R u65 Z845 65),(R Z4975 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z5637,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u36 Z2669 36),Z6756,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨(R (R Z4014 u12 12) u76 76),Z7623,(R (R Z4014 u12 12) u76 76),(R (R Z4014 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4056,(R Z7773 u95 95),(R u65 Z23 65)⟩,⟨Z897,Z5058,Z897,Z897⟩,⟨(R Z1764 u100 100),(R Z5731 u109 109),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2815 126),Z6804,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z291,(R Z4524 u109 109),Z291,Z291⟩,⟨(R Z1021 u92 92),(R Z5231 u117 117),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R Z1975 u110 110),Z5964,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z6901,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4783 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1209,Z5402,Z1209,Z1209⟩,⟨Z2219,Z6272,Z2219,Z2219⟩,⟨Z3515,Z7200,Z3515,Z3515⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4870 u12 12) u76 76),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R u28 (R Z1418 u12 12) 28) u60 60),(R Z5517 u117 117),(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60)⟩,⟨Z2472,(R Z6628 u55 55),Z2472,Z2472⟩,⟨Z3823,Z7490,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4216,Z7798,(R u1 Z39 1)⟩,⟨Z917,Z5102,Z917,Z917⟩,⟨(R u36 Z1824 36),Z5768,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z6835,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4700 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1075 u117 117),(R Z5285 u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2021 71),Z6032,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,Z6974,Z3319,Z3319⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4802 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1232,(R Z5435 u109 109),Z1232,Z1232⟩,⟨(R u36 Z2244 36),(R Z6348 u55 55),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3568,(R Z7261 u95 95),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4889 u12 12) u76 76) u115 115),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1563,(R Z5568 u117 117),Z1563,Z1563⟩,⟨(R (R Z2556 u115 115) u117 117),Z6704,(R (R Z2556 u115 115) u117 117),(R (R Z2556 u115 115) u117 117)⟩,⟨Z3875,Z7541,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4316,Z7819,(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,Z5156,Z971,Z971⟩,⟨(R u36 Z1844 36),(R Z5798 u117 117),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u57 Z2941 57),(R Z6862 u55 55),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4745 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1115,Z5317,Z1115,Z1115⟩,⟨(R Z2078 u100 100),Z6108,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3378,Z7056,Z3378,Z3378⟩⟩,⟨⟨Z545,(R (R Z4820 u12 12) u76 76),Z545,Z545⟩,⟨(R u121 Z1280 121),(R Z5468 u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6440,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3620,Z7299,Z3620,Z3620⟩⟩,⟨⟨Z804,Z4952,Z804,Z804⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z5617 u109 109),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R Z2607 u122 122),Z6734,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨(R (R Z3988 u12 12) u76 76),(R Z7598 u95 95),(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4390 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z988 28),(R Z5203 u115 115),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u46 Z1926 46),(R (R Z5832 u109 109) u117 117),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3018,Z6884,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4763 u12 12) u76 76) u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z5376,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,Z6192,Z2164,Z2164⟩,⟨Z3447,(R Z7138 u95 95),Z3447,Z3447⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4850 u12 12) u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1358,Z5488,Z1358,Z1358⟩,⟨Z2423,Z6516,Z2423,Z2423⟩,⟨Z3762,Z7389,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z853 65),(R Z4987 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1715 36),(R Z5649 u117 117),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u36 Z2678 36),Z6764,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨(R (R Z4021 u12 12) u76 76),Z7662,(R (R Z4021 u12 12) u76 76),(R (R Z4021 u12 12) u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35280 ok35280)
