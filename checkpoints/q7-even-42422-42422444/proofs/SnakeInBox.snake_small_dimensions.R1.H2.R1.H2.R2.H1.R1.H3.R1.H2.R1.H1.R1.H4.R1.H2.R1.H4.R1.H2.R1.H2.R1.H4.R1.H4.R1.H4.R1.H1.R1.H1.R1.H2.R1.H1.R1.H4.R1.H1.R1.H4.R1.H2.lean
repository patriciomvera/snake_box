import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s38392 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326235) (lf 828755800259641370) (lf 57349)) (node (lf 990879889489035404) (lf 900825483422728199) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111478853827) (lf 819749695282135084) (lf 117111478853827) (lf 117111478853827)) (node (lf 1008928926708973726) (lf 792710508083281932) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 13490069641) (lf 3490125) (lf 936839987327451174) (lf 13490069641)) (node (lf 56628540153895) (lf 1035945571099918422) (lf 56628540153895) (lf 56628540153895)) (node (lf 59928820162629) (lf 8412616117599299239990) (lf 59928820162629) (lf 59928820162629)) (node (lf 130857387704486) (lf 828750301493461000) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 10805715085) (lf 3441021) (lf 10805715085) (lf 10805715085)) (node (lf 385067) (lf 1026906483658801180) (lf 385067) (lf 385067)) (node (lf 14698569923) (lf 7822320312737077985344) (lf 14698569923) (lf 14698569923)) (node (lf 16040911023) (lf 5903633720499123699724) (lf 16040911023) (lf 16040911023))) (node (node (lf 10134659209) (lf 900814492534374444) (lf 10134659209) (lf 10134659209)) (node (lf 1107986125593821334) (lf 109955995090984) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136904298930389) (lf 1080980466318344268) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905708208312) (lf 693635711173345300) (lf 136905708208312) (lf 136905708208312)))) (node (node (node (lf 1335429) (lf 3260711) (lf 7674755346455666966554) (lf 1335429)) (node (lf 14966579355) (lf 1035933476472012864) (lf 14966579355) (lf 14966579355)) (node (lf 98531217785703672605851654) (lf 900814488574951468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025179345) (lf 936859781019861066) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 42334217805837) (lf 3178841) (lf 972874282441424944) (lf 42334217805837)) (node (lf 26940786663433) (lf 1080987064931844192) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731147) (lf 8855419040162426601526) (lf 7449731147) (lf 7449731147)) (node (lf 7584129065) (lf 7674593206973476683784) (lf 7584129065) (lf 7584129065))) (node (node (lf 82814444134824463330082835) (lf 819740903416971292) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62125695672361) (lf 981870486714155036) (lf 62125695672361) (lf 62125695672361)) (node (lf 972894631594852500) (lf 8412670166292385923136) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 132507057660081) (lf 7674539165976971395084) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14563942537) (lf 100064886734902) (lf 14563942537) (lf 14563942537)) (node (lf 4094124061) (lf 1026926274868150312) (lf 4094124061) (lf 4094124061)) (node (lf 12765570287405265141786) (lf 1117019159478976588) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17248952513) (lf 7674539171474529533974) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630585349) (lf 3326257) (lf 101165807747104) (lf 4630585349)) (node (lf 12953329821) (lf 1035937874518523976) (lf 12953329821) (lf 12953329821)) (node (lf 5436416069) (lf 8855419034664868462636) (lf 5436416069) (lf 5436416069)) (node (lf 9445746396616225063072) (lf 8190984947447971807240) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 647179) (lf 3375457) (lf 999913478834339920) (lf 647179)) (node (lf 11745452195) (lf 1117024658312331376) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192777) (lf 1026926274868150330) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040878251) (lf 972878683709308936) (lf 16040878251) (lf 16040878251))) (node (node (lf 1243039678052057092) (lf 100059182333963) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1080969475564863632) (lf 8412724189696705167388) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804653084887) (lf 8486529200181396406336) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023603) (lf 765688907164893196) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 1008906381418037302) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 125351037075496) (lf 1581121) (lf 1581121)) (node (lf 6241869909) (lf 9150666041026793046100) (lf 6241869909) (lf 6241869909)) (node (lf 3260681) (lf 7231916392896497319958) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 7969876235535350530084) (lf 13221798021)) (node (lf 12013854883) (lf 981901273039798279) (lf 12013854883) (lf 12013854883)) (node (lf 118760746287240) (lf 1026920777309962294) (lf 118760746287240) (lf 118760746287240)) (node (lf 130307497435301) (lf 675614715594063880) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1433759) (lf 3457393) (lf 1071978764487606342) (lf 1433759)) (node (lf 130303739125901) (lf 774704901707366428) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069898621072) (lf 1035945568885194810) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1941733) (lf 5534689831825006821388) (lf 1941733) (lf 1941733))) (node (node (lf 1237015) (lf 123151745089547) (lf 1237015) (lf 1237015)) (node (lf 101167016476820) (lf 1026915279751708712) (lf 101167016476820) (lf 101167016476820)) (node (lf 53332287332425) (lf 8412679177889687191624) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130791) (lf 7674755338759085572108) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736280084) (lf 109960491499578) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033746499) (lf 1026940568519524392) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 8855464095949909688410) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 972859988790263830) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 548869) (lf 3473693) (lf 8191120065332397817882) (lf 548869)) (node (lf 270367) (lf 954868679756480523) (lf 270367) (lf 270367)) (node (lf 117111478853765) (lf 864785690750566444) (lf 117111478853765) (lf 117111478853765)) (node (lf 1843297) (lf 1071933684980760588) (lf 1843297) (lf 1843297))) (node (node (lf 221195) (lf 3244369) (lf 8781587019075087368230) (lf 221195)) (node (lf 88859811120685952352403462) (lf 1080981565829988363) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947140) (lf 1008906378532192310) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584145509) (lf 7969714090555602108424) (lf 7584145509) (lf 7584145509))) (node (node (lf 11879456905) (lf 3359103) (lf 11879456905) (lf 11879456905)) (node (lf 909359) (lf 7896071240443822080028) (lf 909359) (lf 909359)) (node (lf 46734814781461) (lf 8412616123096857378880) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946257) (lf 675616914617319436) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12416458903) (lf 94567328743468) (lf 12416458903) (lf 12416458903)) (node (lf 12953526455) (lf 119852807700520) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 1008926169741606988) (lf 16711885013) (lf 16711885013)) (node (lf 761917) (lf 828753600833699860) (lf 761917) (lf 761917)))) (node (node (node (lf 1335431) (lf 3195179) (lf 8781587012478017601562) (lf 1335431)) (node (lf 53330676293663) (lf 1116998269764829248) (lf 53330676293663) (lf 53330676293663)) (node (lf 1646665) (lf 963864884029259820) (lf 1646665) (lf 1646665)) (node (lf 123710025113761) (lf 1071978764957499486) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 95118293082253) (lf 3359067) (lf 8191291214212866113584) (lf 95118293082253)) (node (lf 3288670245) (lf 1117015862219309152) (lf 3288670245) (lf 3288670245)) (node (lf 14966989007) (lf 8486529194683838267446) (lf 14966989007) (lf 14966989007)) (node (lf 8121098313) (lf 7231889363602151653384) (lf 8121098313) (lf 8121098313))) (node (node (lf 14161191059) (lf 900805696441352220) (lf 14161191059) (lf 14161191059)) (node (lf 91882494582086001678942224) (lf 7896161312436369653788) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 48934106587207) (lf 8043744292016778559552) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085498367919390896) (lf 720652910891106316) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 972865490509791368) (lf 900819990092513334) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 4362559543) (lf 109956263641128) (lf 4362559543) (lf 4362559543)) (node (lf 121510733373595) (lf 8486466160781729382484) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195139) (lf 828750302432985110) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3309887) (lf 972865486348402720) (lf 2483200005)) (node (lf 15100813457) (lf 1117002667811340360) (lf 15100813457) (lf 15100813457)) (node (lf 4899512329) (lf 8855464070661142249516) (lf 4899512329) (lf 4899512329)) (node (lf 15369789635) (lf 828743704423596040) (lf 15369789635) (lf 15369789635))) (node (node (lf 81605370723245044590002182) (lf 3514795) (lf 936856480001867844) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 864776894657396764) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 963880277192015930) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 130857723248810) (lf 7674728314962298044424) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10537312403) (lf 105557411561483) (lf 10537312403) (lf 10537312403)) (node (lf 3959840803) (lf 9150611967044938924060) (lf 3959840803) (lf 3959840803)) (node (lf 999917878962176150) (lf 9150620994035402981440) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 135255098540210) (lf 8781415867995595816972) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 981871590655615114) (lf 1035927976698888203) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115288670369) (lf 963886874261880872) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321741) (lf 8486511197877514797142) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 8191147084731138834454) (lf 3195149) (lf 3195149)))) (node (node (node (lf 319495) (lf 3293511) (lf 7969930278730879074340) (lf 319495)) (node (lf 8338730055520019054755) (lf 1008922874092453972) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50032947060803) (lf 7379562420672666271798) (lf 50032947060803) (lf 50032947060803)) (node (lf 1062975421309026468) (lf 8191029983444245594120) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1187857) (lf 3506547) (lf 8191327260602071187536) (lf 1187857)) (node (lf 130303739076749) (lf 9150359765465805717532) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 1035947767908483130) (lf 5704933443) (lf 5704933443)) (node (lf 15906676909) (lf 6124985642184786214924) (lf 15906676909) (lf 15906676909))) (node (node (lf 10256777044238822162438) (lf 126450682626059) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3691307031) (lf 100059450884136) (lf 3691307031) (lf 3691307031)) (node (lf 12691792317210438565960) (lf 8412724213885960978504) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577781943) (lf 7969930265536739541004) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397525) (lf 117653516009483) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 1026943867054456872) (lf 15235326147) (lf 15235326147)) (node (lf 53332690001951) (lf 8486529217773582450784) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326229) (lf 7969903249436533407766) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548875) (lf 3211553) (lf 8191147086930162090010) (lf 548875)) (node (lf 6375596059) (lf 981890277923356683) (lf 6375596059) (lf 6375596059)) (node (lf 954873085387358340) (lf 1116987273641410604) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 53332689952801) (lf 999883787524096026) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1269899) (lf 3375445) (lf 972878685991010346) (lf 1269899)) (node (lf 819750800901554310) (lf 1026940568519524363) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114897932) (lf 7896161326730020814902) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121098343) (lf 7674584199774221926408) (lf 8121098343) (lf 8121098343))) (node (node (lf 14027202705) (lf 3473791) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 9150449837458353291292) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726246480931749908) (lf 954868679756578880) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584194641) (lf 8781325796003048243212) (lf 7584194641) (lf 7584194641))) (node (node (lf 14564139159) (lf 981879282806915083) (lf 14564139159) (lf 14564139159)) (node (lf 16711688377) (lf 131948912001064) (lf 16711688377) (lf 16711688377)) (node (lf 16711885001) (lf 1117012562409111628) (lf 16711885001) (lf 16711885001)) (node (lf 1941725) (lf 882786895523250196) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1597579) (lf 3440941) (lf 747685503771656224) (lf 1597579)) (node (lf 10625756950164884652048) (lf 109956263641099) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 40136939708425) (lf 1080958476085723180) (lf 40136939708425) (lf 40136939708425)) (node (lf 141302345441489) (lf 6124949611188743929864) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 774698310208405636) (lf 3490139) (lf 936856486981271620) (lf 774698310208405636)) (node (lf 32438747504683) (lf 1080989264223535204) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040845519) (lf 9150620988537844842550) (lf 16040845519) (lf 16040845519)) (node (lf 13282160192310947151912) (lf 828759097586614280) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 12013756563) (lf 963856091224653852) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 8265105201110486532124) (lf 132504104607919) (lf 132504104607919)) (node (lf 47834326425623) (lf 8855401031261475225664) (lf 47834326425623) (lf 47834326425623)) (node (lf 958547) (lf 7969732107153134878732) (lf 958547) (lf 958547))) (node (node (lf 972878685320413320) (lf 954863185621057590) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 532535) (lf 1026930672914726952) (lf 532535) (lf 532535)) (node (lf 120410684874907) (lf 8412724220483030745172) (lf 120410684874907) (lf 120410684874907)) (node (lf 3285391) (lf 7969714098252183502870) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 8191327234213792120864) (lf 10000343173)) (node (lf 2617548835) (lf 123154362794060) (lf 2617548835) (lf 2617548835)) (node (lf 5973286921) (lf 9150666019036560490540) (lf 5973286921) (lf 5973286921)) (node (lf 15504007331) (lf 7674512142180183867400) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433745) (lf 3178857) (lf 8191291225207982391364) (lf 1433745)) (node (lf 90671650296583557193433100) (lf 963856087935942684) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 123709085524113) (lf 1117002666804314170) (lf 123709085524113) (lf 123709085524113)) (node (lf 1941613) (lf 936823494653034504) (lf 1941613) (lf 1941613))) (node (node (lf 1286293) (lf 9060319272) (lf 1286293) (lf 1286293)) (node (lf 1466515) (lf 819749693805658152) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951382) (lf 1035937872303718472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 936849886958714892) (lf 2023543) (lf 2023543))) (node (node (lf 18143888236565) (lf 1116992772206690358) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115221553312) (lf 1080980466318344232) (lf 106115221553312) (lf 106115221553312)) (node (lf 6241755165) (lf 8855464093750886432854) (lf 6241755165) (lf 6241755165)) (node (lf 3326221) (lf 999900282413105174) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1368199) (lf 3244363) (lf 882806693175001126) (lf 1368199)) (node (lf 11611185315) (lf 1080980466318344203) (lf 11611185315) (lf 11611185315)) (node (lf 120410416439491) (lf 8043645207327418089526) (lf 120410416439491) (lf 120410416439491)) (node (lf 7449927751) (lf 7231817306008113594376) (lf 7449927751) (lf 7449927751))) (node (node (lf 5435957261) (lf 3424633) (lf 5435957261) (lf 5435957261)) (node (lf 1062944631225090188) (lf 8412535038512355262492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839151123) (lf 1080987063388209210) (lf 5839151123) (lf 5839151123)) (node (lf 7584211023) (lf 7231790286609372577804) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282159251) (lf 131950724382760) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 963870381587218472) (lf 135802102669463) (lf 135802102669463)) (node (lf 136903762043093) (lf 8855464086054305038408) (lf 136903762043093) (lf 136903762043093)) (node (lf 1693419988264583256) (lf 5903633724897170210836) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 121506572230797) (lf 125353654517818) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 1035953265466703912) (lf 1613893) (lf 1613893)) (node (lf 123710025195735) (lf 9150666047623862812768) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277079) (lf 8781623039076013375510) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 999900282681540634) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 1008911876090232843) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276696404100) (lf 7896071249239915102252) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 12986944728738600452128) (lf 101166210785318) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 24740957921293) (lf 3359063) (lf 8781623050071129653290) (lf 24740957921293)) (node (lf 8486322024707295297670) (lf 1026943869403299936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 8265105215404137693238) (lf 6376005711) (lf 6376005711)) (node (lf 8121016361) (lf 828753600028393480) (lf 8121016361) (lf 8121016361))) (node (node (lf 1812111379) (lf 117656804573195) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 8412616103305648078876) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307415701) (lf 1026926274868248640) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107185) (lf 6493947545257412608012) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12416360585) (lf 1035922481624170540) (lf 12416360585) (lf 12416360585)) (node (lf 3959775259) (lf 954868679756480552) (lf 3959775259) (lf 3959775259)) (node (lf 12765570287955625001034) (lf 1035953265466703948) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 17249018097) (lf 999880487445512212) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 792721500045443104) (lf 7158066364012550996100)) (node (lf 12953329823) (lf 963880280480464968) (lf 12953329823) (lf 12953329823)) (node (lf 5973286983) (lf 8412679162496524402732) (lf 5973286983) (lf 5973286983)) (node (lf 8302034753247350751392) (lf 630578719320277000) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 253969) (lf 3244383) (lf 122058139484230) (lf 253969)) (node (lf 10994520702001000833034) (lf 1080990363735162982) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 62128917192783) (lf 954868679756480570) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040960227) (lf 7969786148149640167432) (lf 16040960227) (lf 16040960227))) (node (node (lf 46731190509587) (lf 1116978478555529244) (lf 46731190509587) (lf 46731190509587)) (node (lf 1080969475564880044) (lf 8412697168098940895260) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511432038939215151126) (lf 8486484164185122619456) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 679987) (lf 7453232280287582666764) (lf 679987) (lf 679987))) (node (node (lf 85232590831888008332066826) (lf 981884780365135879) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 483359) (lf 116553870311464) (lf 483359) (lf 483359)) (node (lf 990912328639266970) (lf 8486529211176512684116) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3514795) (lf 7674611229068567592982) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 8191102056431446442020) (lf 11074117765)) (node (lf 11476967587) (lf 136348502523980) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013001) (lf 954863182198292534) (lf 119311039013001) (lf 119311039013001)) (node (lf 7315693637) (lf 6124994647185017716744) (lf 7315693637) (lf 7315693637))) (node (node (lf 1695883) (lf 3162479) (lf 972891874627551302) (lf 1695883)) (node (lf 90673421238059478307602444) (lf 1035913683047612444) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1008921229322158224) (lf 136347495530554) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7315693645) (lf 8191264170624869285896) (lf 7315693645) (lf 7315693645))) (node (node (lf 1745045) (lf 117656804573224) (lf 1745045) (lf 1745045)) (node (lf 12013838485) (lf 94563100622888) (lf 12013838485) (lf 12013838485)) (node (lf 66526426882133) (lf 8486457146985404858440) (lf 66526426882133) (lf 66526426882133)) (node (lf 974951) (lf 909804095509413900) (lf 974951) (lf 974951))) (node (node (lf 33537319477269) (lf 105557411708939) (lf 33537319477269) (lf 33537319477269)) (node (lf 1153027619828400288) (lf 1035945568885194792) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15101305045) (lf 8412724223781565628506) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 7969876227838769135638) (lf 3260687) (lf 3260687)))) (node (node (node (lf 79791760605864921497911300) (lf 3375437) (lf 972878685722574886) (lf 79791760605864921497911300)) (node (lf 15369347237) (lf 981902375571374166) (lf 15369347237) (lf 15369347237)) (node (lf 981897982089117834) (lf 8855301946572114755638) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407143526567) (lf 7969687068957837836296) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288604689) (lf 3219847) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 900805692213379100) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1117018059967332410) (lf 14295916691) (lf 14295916691)) (node (lf 16175194319) (lf 7969660049559096819724) (lf 16175194319) (lf 16175194319))) (node (node (lf 14429905047) (lf 819749693805658123) (lf 14429905047) (lf 14429905047)) (node (lf 1107986675685277862) (lf 1035927976698888232) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101272279) (lf 9150666034429723279432) (lf 15101272279) (lf 15101272279)) (node (lf 141303956054201) (lf 7674521155976508391444) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 720662262378037388) (lf 131950724382778) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042086981) (lf 1117019159478976552) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099727) (lf 9150666050922397696102) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195163) (lf 720660607472500762) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 90117) (lf 3375389) (lf 7231889373497756303386) (lf 90117)) (node (lf 1302559) (lf 900825487650652224) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 8412535047308448284716) (lf 125907571876035) (lf 125907571876035)) (node (lf 1008928926708908190) (lf 101164465954828) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 900799099506311300) (lf 3539277) (lf 972868784883286054) (lf 900799099506311300)) (node (lf 88858040197222780681601030) (lf 1035945568885194763) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 8486403093894271664182) (lf 44535388872717) (lf 44535388872717)) (node (lf 135255434215590) (lf 7231844327605877866504) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 11879456909) (lf 3473789) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 1116978477548388380) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 7896107289032050409536) (lf 14698569875) (lf 14698569875)) (node (lf 1080995317645164718) (lf 6272568601973985820684) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 12416376981) (lf 900814488306286603) (lf 12416376981) (lf 12416376981)) (node (lf 12953526455) (lf 5100748840) (lf 12953526455) (lf 12953526455)) (node (lf 15101272277) (lf 1117009263874179148) (lf 15101272277) (lf 15101272277)) (node (lf 140754200232120) (lf 7453178241490100633620) (lf 140754200232120) (lf 140754200232120)))) (node (node (node (lf 1597573) (lf 3309863) (lf 7969903251635556663322) (lf 1597573)) (node (lf 14966579351) (lf 1035933474257109003) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 8486403088396713525292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345490649) (lf 999910175803162698) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 80999653353768227677749252) (lf 3227993) (lf 1071953475719970864) (lf 80999653353768227677749252)) (node (lf 3288670247) (lf 1080987063388209163) (lf 3288670247) (lf 3288670247)) (node (lf 6375989319) (lf 9150566945342316298294) (lf 6375989319) (lf 6375989319)) (node (lf 8121000009) (lf 7969741112153366380552) (lf 8121000009) (lf 8121000009))) (node (node (lf 10134659219) (lf 85765799510027) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 1008892084881031196) (lf 62126769446957) (lf 62126769446957)) (node (lf 990909030104334484) (lf 8486457142587358347328) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419117745) (lf 7969687071156861091852) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14564139169) (lf 864791193073483830) (lf 14564139169) (lf 14564139169)) (node (lf 4362575917) (lf 1035933474257109032) (lf 4362575917) (lf 4362575917)) (node (lf 122610379350227) (lf 1117024657037197388) (lf 122610379350227) (lf 122610379350227)) (node (lf 17248821441) (lf 8191048005539336503318) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 936849888300892192) (lf 1409392645)) (node (lf 15100813469) (lf 1035937872303685643) (lf 15100813469) (lf 15100813469)) (node (lf 44535120437257) (lf 9150566939844758159404) (lf 44535120437257) (lf 44535120437257)) (node (lf 6913040483) (lf 5534689829625983565832) (lf 6913040483) (lf 6913040483))) (node (node (lf 385055) (lf 3408225) (lf 1071971072872398928) (lf 385055)) (node (lf 783720904639398026) (lf 774704900767809564) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 53331750363153) (lf 1035933474257109050) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040681643) (lf 999900281473581064) (lf 16040681643) (lf 16040681643))) (node (node (lf 1243039678521843716) (lf 100064886702120) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1466419) (lf 9150593952646429409308) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 8855464081656258527296) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859795) (lf 7453250294686092181516) (lf 1859795) (lf 1859795))) (node (node (lf 120407194820755) (lf 1026920777309929483) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362477601) (lf 126450682921000) (lf 4362477601) (lf 4362477601)) (node (lf 6241869901) (lf 8855419057754612645974) (lf 6241869901) (lf 6241869901)) (node (lf 3293449) (lf 792716002487304214) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3211591) (lf 936838887815823396) (lf 1105927)) (node (lf 15235080355) (lf 981901276059746388) (lf 15235080355) (lf 15235080355)) (node (lf 118761216090248) (lf 1035927976698921014) (lf 118761216090248) (lf 118761216090248)) (node (lf 129757741859012) (lf 7453160220494521352200) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 1695903) (lf 3482023) (lf 7969930299621600002122) (lf 1695903)) (node (lf 97318390243469) (lf 7084324429206577840156) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1080981565829988410) (lf 1728595) (lf 1728595)) (node (lf 1941677) (lf 5682263784414951669772) (lf 1941677) (lf 1941677))) (node (node (lf 47832447049751) (lf 125353386082344) (lf 47832447049751) (lf 47832447049751)) (node (lf 11946721428) (lf 1035922479140667432) (lf 11946721428) (lf 11946721428)) (node (lf 66526963769429) (lf 8486466154184659615816) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 7969903243938975268876) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280076) (lf 5100748811) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6644359235) (lf 1035947767908483112) (lf 6644359235) (lf 6644359235)) (node (lf 53332690034775) (lf 9150612001129799385178) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195157) (lf 999881586957139990) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155655) (lf 3490077) (lf 8781415875692177211418) (lf 155655)) (node (lf 6375612447) (lf 963875882433953856) (lf 6375612447) (lf 6375612447)) (node (lf 125907571875973) (lf 981879282807029804) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332690051105) (lf 936830094205911060) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 352267) (lf 3260753) (lf 8191327237512327004198) (lf 352267)) (node (lf 100617059360931) (lf 1117010364392734806) (lf 100617059360931) (lf 100617059360931)) (node (lf 100344237589254090412032012) (lf 1026920777310109750) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8121016421) (lf 828752500516749320) (lf 8121016421) (lf 8121016421))) (node (node (lf 14026940553) (lf 3383707) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 8043645193033766928412) (lf 11879702699) (lf 11879702699)) (node (lf 48933972254741) (lf 8486403099391829803072) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211025) (lf 7453160222693544607756) (lf 7584211025) (lf 7584211025))) (node (node (lf 14563942551) (lf 954857688062918700) (lf 14563942551) (lf 14563942551)) (node (lf 136902151184567) (lf 123151745237032) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930377) (lf 1026940568519524428) (lf 136904298930377) (lf 136904298930377)) (node (lf 1711431637323710524) (lf 101165002440724) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1597575) (lf 3244331) (lf 8781650062872800903194) (lf 1597575)) (node (lf 53328528777233) (lf 1116998268757737483) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535120453701) (lf 1008900880974053420) (lf 44535120453701) (lf 44535120453701)) (node (lf 141302345490593) (lf 5460866824533992112136) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 95118293049477) (lf 3391835) (lf 8191327243009885143088) (lf 95118293049477)) (node (lf 2751766537) (lf 1035953265466703883) (lf 2751766537) (lf 2751766537)) (node (lf 16040730831) (lf 8855464076158700388406) (lf 16040730831) (lf 16040730831)) (node (lf 8121098281) (lf 765686708141637640) (lf 8121098281) (lf 8121098281))) (node (node (lf 10403111059) (lf 85771235721244) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 8265096193911231774748) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232775721031) (lf 8265105220901695832128) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445818464107209818288) (lf 7453205258689818394636) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 972878685320429716) (lf 900819990360948790) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 4362559535) (lf 954873077803057192) (lf 4362559535) (lf 4362559535)) (node (lf 122610245066955) (lf 8855401042256591503444) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 7231844335302459260950) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 7969903254934091546656) (lf 4630683653)) (node (lf 15101075617) (lf 116557292929100) (lf 15101075617) (lf 15101075617)) (node (lf 5973352521) (lf 9150611975841031946284) (lf 5973352521) (lf 5973352521)) (node (lf 15369789603) (lf 7231790284410349322248) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187979) (lf 3539297) (lf 972885277557702724) (lf 1187979)) (node (lf 24741897609229) (lf 900805692213231644) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085573321) (lf 1008916274136809530) (lf 123709085573321) (lf 123709085573321)) (node (lf 130857723052202) (lf 7969876220142187741192) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 117108525670547) (lf 105562444922920) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959840787) (lf 8855473069064303984668) (lf 3959840787) (lf 3959840787)) (node (lf 9076798002144061571222) (lf 9150666030031676768320) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 991349) (lf 8781442889593360089100) (lf 991349) (lf 991349))) (node (node (lf 981870491076804746) (lf 1035927979182309430) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 141300197695665) (lf 1008922871206674472) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321693) (lf 8855446079352376918102) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 8781442895090918227990) (lf 3244301) (lf 3244301)))) (node (node (node (lf 581639) (lf 3342663) (lf 828755801064947750) (lf 581639)) (node (lf 1351717) (lf 1026937272333533268) (lf 1351717) (lf 1351717)) (node (lf 99739700883462732043010058) (lf 864791189114060854) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129757741613220) (lf 6125012661583527231496) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 1140957193) (lf 3252619) (lf 8781623070961850581072) (lf 1140957193)) (node (lf 792728653582860428) (lf 819740897981153308) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933395) (lf 1117012562409111610) (lf 5704933395) (lf 5704933395)) (node (lf 1957999) (lf 6272559594774731063308) (lf 1957999) (lf 1957999))) (node (node (lf 10256777044239291965446) (lf 126453166161960) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107957927) (lf 864791188308672552) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900403601495457864) (lf 8486511190180933402696) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577650871) (lf 8191291194421656813580) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223397517) (lf 119852807700491) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 1035951066443415592) (lf 14161633475) (lf 14161633475)) (node (lf 6510338079) (lf 8855464099248444571744) (lf 6510338079) (lf 6510338079)) (node (lf 3162391) (lf 7969930271034297679894) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 286739) (lf 3244321) (lf 909828290133966874) (lf 286739)) (node (lf 253975) (lf 981890281211904064) (lf 253975) (lf 253975)) (node (lf 1026930679425286276) (lf 7379562415175108132908) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332287299617) (lf 792721503199559712) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1400971) (lf 3391829) (lf 7969876238833885413418) (lf 1400971)) (node (lf 1035923583015338118) (lf 1035947767908483083) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 8265096208204882935862) (lf 1695823) (lf 1695823)) (node (lf 7584145481) (lf 7969732104954111623176) (lf 7584145481) (lf 7584145481))) (node (node (lf 7674638256168252833928) (lf 3506559) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040452267) (lf 900805692481929244) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400518164) (lf 963875879145537600) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7583965233) (lf 5903651734897633214476) (lf 7583965233) (lf 7583965233))) (node (node (lf 10805747849) (lf 1008900880973791243) (lf 10805747849) (lf 10805747849)) (node (lf 2039993) (lf 136347495383080) (lf 2039993) (lf 2039993)) (node (lf 9150593986187843240136) (lf 1026943867054456908) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 17181802716) (lf 7969876226739257507860) (lf 17181802716) (lf 17181802716)))) (node (node (node (lf 1335443) (lf 3457325) (lf 7674593220167616217120) (lf 1335443)) (node (lf 87046201075363972919820304) (lf 109960491532360) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933703852103) (lf 1116987273641558060) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709622460577) (lf 6272523563778688778248) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 774704907479523466) (lf 3539291) (lf 972885284000301124) (lf 774704907479523466)) (node (lf 32438613270563) (lf 1117018059967332363) (lf 32438613270563) (lf 32438613270563)) (node (lf 1712209) (lf 9150666024534118629430) (lf 1712209) (lf 1712209)) (node (lf 13282196221107966115880) (lf 7231916385199915925512) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 14161240211) (lf 1008892087766876188) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 8412679153700431380508) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 9150548936441364922432) (lf 52232641372183) (lf 52232641372183)) (node (lf 958515) (lf 6272640659568023879692) (lf 958515) (lf 958515))) (node (node (lf 1269787) (lf 954863185889493046) (lf 1269787) (lf 1269787)) (node (lf 532511) (lf 1035937872303685672) (lf 532511) (lf 532511)) (node (lf 999920078253867210) (lf 8486511196778003169364) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3318163) (lf 8781370837496880168982) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 8781623044573571514400) (lf 11074084997)) (node (lf 2885984291) (lf 125353386082380) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013061) (lf 864791188308705334) (lf 119311039013061) (lf 119311039013061)) (node (lf 1859779) (lf 7969660047360073564168) (lf 1859779) (lf 1859779))) (node (node (lf 1695889) (lf 3228009) (lf 936859778536783942) (lf 1695889)) (node (lf 90673421184014633310388236) (lf 981870486713860124) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 132505178546321) (lf 116553870311482) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584194661) (lf 972852292208869384) (lf 7584194661) (lf 7584194661))) (node (node (lf 14295474325) (lf 5100601355) (lf 14295474325) (lf 14295474325)) (node (lf 12282388643) (lf 94561892663336) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 1117002666804346952) (lf 1777753) (lf 1777753)) (node (lf 991351) (lf 972878683977744396) (lf 991351) (lf 991351))) (node (node (lf 18143888236557) (lf 1116992771199516683) (lf 18143888236557) (lf 18143888236557)) (node (lf 140750441873584) (lf 1117009263874179112) (lf 140750441873584) (lf 140750441873584)) (node (lf 15101305051) (lf 9150611998930776129622) (lf 15101305051) (lf 15101305051)) (node (lf 3162383) (lf 1071957876451164182) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3260747) (lf 101166210400294) (lf 1122313)) (node (lf 125905692565667) (lf 1117009264881107028) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198019) (lf 8265006136212335362102) (lf 13893198019) (lf 13893198019)) (node (lf 7449927719) (lf 693629114103578632) (lf 7449927719) (lf 7449927719))) (node (node (lf 2214731785) (lf 3449251) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693858444) (lf 8486322014807327686684) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14430150867) (lf 1117015860944044090) (lf 14430150867) (lf 14430150867)) (node (lf 7584210991) (lf 666609715362562060) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429642899) (lf 136348502523944) (lf 14429642899) (lf 14429642899)) (node (lf 100617327796375) (lf 981884780365135912) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384981) (lf 9150611991234194735176) (lf 14564384981) (lf 14564384981)) (node (lf 141303956299993) (lf 6493929535256949604372) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88521223348365) (lf 126450682773515) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734412161093) (lf 1080989262411497512) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025195679) (lf 8855473108646722584676) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293463) (lf 8781650060673777647638) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 7453367395972985421850) (lf 1106053)) (node (lf 10805829783) (lf 1026926277217255488) (lf 10805829783) (lf 10805829783)) (node (lf 56630687899719) (lf 8412580083304722071596) (lf 56630687899719) (lf 56630687899719)) (node (lf 12986944727638820388896) (lf 999895882152001584) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 42333143965709) (lf 3408215) (lf 936849889374634032) (lf 42333143965709)) (node (lf 26940786663461) (lf 1035951068658057312) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 8412679167994082541622) (lf 7449747535) (lf 7449747535)) (node (lf 6912811049) (lf 7231871349203642138632) (lf 6912811049) (lf 6912811049))) (node (node (lf 1812127763) (lf 123154362793995) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688745) (lf 8486403079600620503068) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330671253) (lf 1035933474257207360) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419363537) (lf 828747003226963980) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14563844233) (lf 1116987273641295883) (lf 14563844233) (lf 14563844233)) (node (lf 11584825526706189451290) (lf 963875879145439272) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12765570287955625000986) (lf 1080989262411497548) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 17249018081) (lf 7969930269934786052116) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 872488965) (lf 3211569) (lf 7674638256163890004000) (lf 872488965)) (node (lf 15100813471) (lf 1008916276754251848) (lf 15100813471) (lf 15100813471)) (node (lf 48933166964745) (lf 8486466138791496826924) (lf 48933166964745) (lf 48933166964745)) (node (lf 9445746397716005191840) (lf 7453115184498247565320) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 385041) (lf 3277151) (lf 130854232637510) (lf 385041)) (node (lf 10994520702000933650442) (lf 1117019159478976523) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 53331750395977) (lf 963875879145439290) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960203) (lf 882806691161735176) (lf 16040960203) (lf 16040960203))) (node (node (lf 46731190509573) (lf 1116978477548142603) (lf 46731190509573) (lf 46731190509573)) (node (lf 1080961229026328720) (lf 8486484144393913319452) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038389123694614) (lf 8855419045659984740416) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 13651122103079349665842) (lf 8781397853597086302220) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 85232590957989897477251082) (lf 981884783653765174) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 450607) (lf 117653516156968) (lf 450607) (lf 450607)) (node (lf 999919527894007962) (lf 8855464092651374805076) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 8191120063133374562326) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 828759099465662500) (lf 13221601413)) (node (lf 12013838499) (lf 136347495530507) (lf 12013838499) (lf 12013838499)) (node (lf 118761216090308) (lf 963870381587251254) (lf 118761216090308) (lf 118761216090308)) (node (lf 6778560549) (lf 6272568599774962565128) (lf 6778560549) (lf 6778560549))) (node (node (lf 1302663) (lf 3285391) (lf 1071971067906097222) (lf 1302663)) (node (lf 97318390292645) (lf 1080949679992406044) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080978823360086160) (lf 1008922871206674490) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7315693613) (lf 7969930263337716285448) (lf 7315693613) (lf 7315693613))) (node (node (lf 10537312389) (lf 117653515862027) (lf 10537312389) (lf 10537312389)) (node (lf 12416491669) (lf 954857684640038952) (lf 12416491669) (lf 12416491669)) (node (lf 53332287348809) (lf 9150539933640156676168) (lf 53332287348809) (lf 53332287348809)) (node (lf 974935) (lf 936825693676290060) (lf 974935) (lf 974935))) (node (node (lf 33537319477261) (lf 105562444922938) (lf 33537319477261) (lf 33537319477261)) (node (lf 1597507) (lf 1080981565829988392) (lf 1597507) (lf 1597507)) (node (lf 15101304989) (lf 8855446081551400173658) (lf 15101304989) (lf 15101304989)) (node (lf 3293455) (lf 8191237156723686408214) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205152082650513412) (lf 3391821) (lf 999900283486847014) (lf 9740205152082650513412)) (node (lf 125905692565637) (lf 981902375839809622) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 9150449851752004452406) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941351) (lf 8191047997842755108872) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5436088337) (lf 3375485) (lf 5436088337) (lf 5436088337)) (node (lf 401455) (lf 954848888547131420) (lf 401455) (lf 401455)) (node (lf 14698602707) (lf 1117019159478976570) (lf 14698602707) (lf 14698602707)) (node (lf 16175194287) (lf 8191020978444014092300) (lf 16175194287) (lf 16175194287))) (node (node (lf 118209782145171) (lf 819749699509993516) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107986675685277846) (lf 1080963973643681832) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 136903762043081) (lf 963886874261880908) (lf 136903762043081) (lf 136903762043081)) (node (lf 140754200477912) (lf 8781325800401094754324) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 990879889489084564) (lf 136348502523962) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97926090784102505085681668) (lf 1117024657037197352) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099679) (lf 999873891919446024) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244315) (lf 7969714100451206758426) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 155653) (lf 3391773) (lf 7674611231267590848538) (lf 155653)) (node (lf 2214846491) (lf 900825483422728203) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 8486322023603420708908) (lf 125908377182403) (lf 125908377182403)) (node (lf 1008928926440472734) (lf 936825696159399948) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1138699) (lf 3178833) (lf 999890383050162214) (lf 1138699)) (node (lf 88859811084653856798556166) (lf 1035945571368353878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162573) (lf 9150485880549023481910) (lf 59928820162573) (lf 59928820162573)) (node (lf 135255904018598) (lf 720650711867850760) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 14026940557) (lf 3506557) (lf 14026940557) (lf 14026940557)) (node (lf 385063) (lf 7379562406379015110684) (lf 385063) (lf 385063)) (node (lf 8043744303020015894674) (lf 8043681241621995257920) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974385) (lf 6493929530858903093260) (lf 1974385) (lf 1974385))) (node (node (lf 14563860629) (lf 94567060308012) (lf 14563860629) (lf 14563860629)) (node (lf 1515703) (lf 116553870164008) (lf 1515703) (lf 1515703)) (node (lf 136903762026697) (lf 1008923970718318668) (lf 136903762026697) (lf 136903762026697)) (node (lf 893021) (lf 7969687075554907602964) (lf 893021) (lf 893021)))) (node (node (node (lf 1138823) (lf 3326247) (lf 7969930273233320935450) (lf 1138823)) (node (lf 1318945) (lf 1080969471201902603) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 9150485875051465343020) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025179297) (lf 999913474338046032) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 81000833945388945089052676) (lf 3277145) (lf 7674755358550294872112) (lf 81000833945388945089052676)) (node (lf 2751782921) (lf 1117015861950873696) (lf 2751782921) (lf 2751782921)) (node (lf 7449731143) (lf 8486511180285328752694) (lf 7449731143) (lf 7449731143)) (node (lf 8120999977) (lf 8191102041038283653128) (lf 8120999977) (lf 8120999977))) (node (node (lf 10403094675) (lf 85771235573788) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 1026906483658948636) (lf 62126769446953) (lf 62126769446953)) (node (lf 990910679573102740) (lf 8855392024062220468288) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1153054011731837136) (lf 8191048000041778364428) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14564139145) (lf 864791188308672523) (lf 14564139145) (lf 14564139145)) (node (lf 4362575901) (lf 1080969471201902632) (lf 4362575901) (lf 4362575901)) (node (lf 122610379350219) (lf 8265105231896812109908) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 6272613643467817746454) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 972878685319921696) (lf 2483134469)) (node (lf 123708011454621) (lf 1035937874786959432) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973286981) (lf 8412724198492798189612) (lf 5973286981) (lf 5973286981)) (node (lf 15504023779) (lf 5903624711100845686792) (lf 15504023779) (lf 15504023779))) (node (node (lf 647199) (lf 3440993) (lf 999917876880851032) (lf 647199)) (node (lf 1417261) (lf 819740897712603164) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 1080969471201902650) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15235375275) (lf 882780298453483528) (lf 15235375275) (lf 15235375275))) (node (node (lf 1220755) (lf 9328607272) (lf 1220755) (lf 1220755)) (node (lf 3959873587) (lf 8486529180390187106332) (lf 3959873587) (lf 3959873587)) (node (lf 135804653068439) (lf 9150611986836148224064) (lf 135804653068439) (lf 135804653068439)) (node (lf 1859763) (lf 7969759128750899150860) (lf 1859763) (lf 1859763))) (node (node (lf 711654513434574986) (lf 1026920779927552054) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 35738221944865) (lf 131948912148520) (lf 35738221944865) (lf 35738221944865)) (node (lf 6241869853) (lf 9150566962934502342742) (lf 6241869853) (lf 6241869853)) (node (lf 3326217) (lf 7674638250666331865110) (lf 3326217) (lf 3326217)))) (node (node (node (lf 73735) (lf 3227975) (lf 972867685371658276) (lf 73735)) (node (lf 12013887651) (lf 981901273039798283) (lf 12013887651) (lf 12013887651)) (node (lf 972891882211803272) (lf 1080963973643714614) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 129757741858980) (lf 7674521149379438624776) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 1695919) (lf 3359091) (lf 8191327257303536304202) (lf 1695919)) (node (lf 130304007577765) (lf 7379472334386467536924) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839167571) (lf 1117010363385823290) (lf 5839167571) (lf 5839167571)) (node (lf 16175177957) (lf 5903624713299868942348) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256632915856606773254) (lf 125351036780555) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12349374612) (lf 1080958476085461032) (lf 12349374612) (lf 12349374612)) (node (lf 66526426865737) (lf 9150548940839411433544) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712130743) (lf 8191264172823892541452) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127663780156267462668) (lf 116553870163979) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13624713411) (lf 1080983764853276712) (lf 13624713411) (lf 13624713411)) (node (lf 6510338139) (lf 8855473103149164445786) (lf 6510338139) (lf 6510338139)) (node (lf 3227925) (lf 1071939182068809750) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3522845) (lf 828759098794573850) (lf 155659)) (node (lf 2080595991) (lf 963875879145439243) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 1008900880973905964) (lf 125908377182341) (lf 125908377182341)) (node (lf 53332690018385) (lf 936831193717538838) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 614411) (lf 3293521) (lf 8781650069469870669862) (lf 614411)) (node (lf 127005875298467) (lf 1117010363385823243) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947084) (lf 1035927976699068470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 6913040457) (lf 738665110377365512) (lf 6913040457) (lf 6913040457))) (node (node (lf 11879587985) (lf 3408255) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 8412580074508629049372) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632900) (lf 8855337980866691924032) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584210993) (lf 7674521151578461880332) (lf 7584210993) (lf 7584210993))) (node (node (lf 12416376969) (lf 954857684640038923) (lf 12416376969) (lf 12416376969)) (node (lf 16711622839) (lf 125351036928040) (lf 16711622839) (lf 16711622839)) (node (lf 15101272265) (lf 1035947767908483148) (lf 15101272265) (lf 15101272265)) (node (lf 2105581) (lf 936849887495585812) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1204363) (lf 3309867) (lf 6125057710773940551712) (lf 1204363)) (node (lf 53330676293661) (lf 1116998270033264704) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964805) (lf 1026915279751970860) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709890961617) (lf 5534653800828964536328) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 6346382602072256233604) (lf 3440987) (lf 8781623053369664536624) (lf 6346382602072256233604)) (node (lf 3288670217) (lf 1035953267949748324) (lf 3288670217) (lf 3288670217)) (node (lf 14966972619) (lf 9150611981338590085174) (lf 14966972619) (lf 14966972619)) (node (lf 7583899689) (lf 7453250292487068925960) (lf 7583899689) (lf 7583899689))) (node (node (lf 12013723795) (lf 954848891969896476) (lf 12013723795) (lf 12013723795)) (node (lf 91882494649641645491159056) (lf 8412670146501176623132) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 52232775720983) (lf 8412679173491640680512) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153054011731607728) (lf 7674566187574735667212) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 972878684649324680) (lf 100060658843659) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 532539) (lf 963880277192015912) (lf 532539) (lf 532539)) (node (lf 122610245066907) (lf 9150548947436481200212) (lf 122610245066907) (lf 122610245066907)) (node (lf 3252619) (lf 720658408449245206) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 7969930276531855818784) (lf 4630814725)) (node (lf 8265006124671624773776) (lf 117656804573260) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933703852041) (lf 8855473077860397006892) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892579) (lf 666607516339306504) (lf 1892579) (lf 1892579))) (node (node (lf 1187975) (lf 3457381) (lf 7969903274725300846660) (lf 1187975)) (node (lf 59926403964965) (lf 85767007567900) (lf 59926403964965) (lf 59926403964965)) (node (lf 132505178595529) (lf 1026930672914726970) (lf 132505178595529) (lf 132505178595529)) (node (lf 129757540335786) (lf 8191237149027105013768) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 14295408787) (lf 109960223064104) (lf 14295408787) (lf 14295408787)) (node (lf 1499315) (lf 9150620974244193681436) (lf 1499315) (lf 1499315)) (node (lf 1108004270019068054) (lf 954873077803089992) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 958565) (lf 882806691430170636) (lf 958565) (lf 958565))) (node (node (lf 981871590588432522) (lf 1080963973643681803) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197695649) (lf 1026937269984591912) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241820749) (lf 9150593984532266614870) (lf 6241820749) (lf 6241820749)) (node (lf 3260685) (lf 101165136658454) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122439) (lf 3162443) (lf 828759099599880230) (lf 1122439)) (node (lf 55528357437477) (lf 1035944471588290644) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175202411205714526218) (lf 7822284278442500816950) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1892455) (lf 6272586614173472079880) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 3375481) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907620) (lf 7084369465202851627036) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107619411) (lf 1026943867054456890) (lf 6107619411) (lf 6107619411)) (node (lf 7584211047) (lf 6493920523659648335884) (lf 7584211047) (lf 7584211047))) (node (node (lf 84023517546408279781031942) (lf 131950455947304) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 900819985864507432) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691900407449987498056) (lf 9150593976835685220424) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1117028512710705334) (lf 8781587004781436207116) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 121506840682651) (lf 123154631229498) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235375299) (lf 1080987063388209192) (lf 15235375299) (lf 15235375299)) (node (lf 6376087639) (lf 9150612004428334268512) (lf 6376087639) (lf 6376087639)) (node (lf 3211543) (lf 8191291199919214952470) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 548883) (lf 3277089) (lf 936849887898239002) (lf 548883)) (node (lf 6375596055) (lf 1008911876090232839) (lf 6375596055) (lf 6375596055)) (node (lf 8412670170696942895236) (lf 864785691555921964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12986944728738600517712) (lf 936836691275677728) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1663115) (lf 3424597) (lf 972870983906541610) (lf 1663115)) (node (lf 1035927981061849222) (lf 1117012562409111559) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 8855392018564662329398) (lf 5436465227) (lf 5436465227)) (node (lf 7584145449) (lf 8191093033839028895752) (lf 7584145449) (lf 7584145449))) (node (node (lf 1204243) (lf 100064886702087) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 7822320292945868685340) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 981890277923455040) (lf 117112149942421) (lf 117112149942421)) (node (lf 13577312605488510795824) (lf 6125012663782550487052) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12416458901) (lf 1026915279751708683) (lf 12416458901) (lf 12416458901)) (node (lf 16711688377) (lf 900825483422728232) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 1080987063388209228) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 936830091722801172) (lf 909407) (lf 909407)))) (node (node (node (lf 1597587) (lf 3506477) (lf 8781397864592202580000) (lf 1597587)) (node (lf 10625756967207516225552) (lf 954873081225707592) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436416071) (lf 8412670155297269645356) (lf 5436416071) (lf 5436416071)) (node (lf 141302345375905) (lf 6493884492663606050824) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 774704907278172292) (lf 3162463) (lf 114361557975110) (lf 774704907278172292)) (node (lf 90067113590792198824411146) (lf 1117018061242564708) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53331750412361) (lf 900825483422728250) (lf 53331750412361) (lf 53331750412361)) (node (lf 13282196226605658472488) (lf 792708305905909768) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 7748434236364146507923) (lf 1035913683047514123) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607889) (lf 9150548916650155622428) (lf 132504104607889) (lf 132504104607889)) (node (lf 65426780905495) (lf 8265123235300205346880) (lf 65426780905495) (lf 65426780905495)) (node (lf 974931) (lf 6494001588452941152268) (lf 974931) (lf 974931))) (node (node (lf 50031738724379) (lf 963870384875814966) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959873583) (lf 1080973869248479272) (lf 3959873583) (lf 3959873583)) (node (lf 999920078253867162) (lf 8855446078252865290324) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3350935) (lf 828753600967917590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 828753601907441700) (lf 13221568645)) (node (lf 2886000675) (lf 126450682920971) (lf 2886000675) (lf 2886000675)) (node (lf 114912455598217) (lf 900819985864540214) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859747) (lf 8191020976244990836744) (lf 1859747) (lf 1859747))) (node (node (lf 1302667) (lf 3309929) (lf 972888576092618822) (lf 1302667)) (node (lf 90673421238059478307651596) (lf 1008892084880736284) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132506252353681) (lf 123151745384506) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584194637) (lf 999873890375745544) (lf 7584194637) (lf 7584194637))) (node (node (lf 1220741) (lf 116557292929064) (lf 1220741) (lf 1220741)) (node (lf 12282388627) (lf 864785690750451752) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 7896161336625625464904) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 882782497476739084) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944730714125) (lf 1116992772475125814) (lf 15944730714125) (lf 15944730714125)) (node (lf 140750441873568) (lf 1008923970718318632) (lf 140750441873568) (lf 140750441873568)) (node (lf 14832853205) (lf 8855473100950141190230) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 882787995034877974) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740061023700435124228) (lf 3293515) (lf 909828290939273254) (lf 9740061023700435124228)) (node (lf 15369281699) (lf 1117009263874179083) (lf 15369281699) (lf 15369281699)) (node (lf 14698537163) (lf 8412580088802280210486) (lf 14698537163) (lf 14698537163)) (node (lf 6912794663) (lf 7453178234893030866952) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288473609) (lf 3506553) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 9150404801462079504412) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1035953265466703930) (lf 14698586323) (lf 14698586323)) (node (lf 13503521126143398363182) (lf 7453151215494289850380) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12282224791) (lf 136347495235595) (lf 12282224791) (lf 12282224791)) (node (lf 135801968320663) (lf 1008906378532012072) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509769) (lf 8855473093253559795784) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956299961) (lf 7231799298206673846292) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 121506840682637) (lf 126453166161978) (lf 121506840682637) (lf 121506840682637)) (node (lf 55530505183301) (lf 1117018059967332392) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025162959) (lf 9150621013826612281444) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326231) (lf 6272613645666841002010) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 936833390257684506) (lf 1138821)) (node (lf 14966595743) (lf 1026926274868150283) (lf 14966595743) (lf 14966595743)) (node (lf 56630687883331) (lf 8486367059599694495788) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025212121) (lf 114357061681222) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 42334217707533) (lf 3424599) (lf 972878686393663536) (lf 42334217707533)) (node (lf 22542605918217) (lf 1035951066443415563) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 9150548930943806783542) (lf 5302214727) (lf 5302214727)) (node (lf 8121098341) (lf 747672309632122888) (lf 8121098341) (lf 8121098341))) (node (node (lf 3422740499) (lf 85770966990876) (lf 3422740499) (lf 3422740499)) (node (lf 62126769446959) (lf 9150485866255372320796) (lf 62126769446959) (lf 62126769446959)) (node (lf 990910679573217476) (lf 1116998268757835840) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141303419363505) (lf 693631313126834188) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14564139157) (lf 100064618299446) (lf 14564139157) (lf 14564139157)) (node (lf 4362575931) (lf 981890277923356712) (lf 4362575931) (lf 4362575931)) (node (lf 12765570287955624935450) (lf 1117018059967332428) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 17249018049) (lf 5903651740395191353366) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1409359877) (lf 3244337) (lf 7969786161343779700768) (lf 1409359877)) (node (lf 123708011454623) (lf 1008916274136809483) (lf 123708011454623) (lf 123708011454623)) (node (lf 4899528713) (lf 8412697176895033917484) (lf 4899528713) (lf 4899528713)) (node (lf 9445746397716005126304) (lf 7674476113383164837896) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 647185) (lf 3318163) (lf 936859785516154954) (lf 647185)) (node (lf 11745468587) (lf 1117019160754192486) (lf 11745468587) (lf 11745468587)) (node (lf 62127843418185) (lf 981890277923356730) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906463915) (lf 101164197134344) (lf 15906463915) (lf 15906463915))) (node (node (lf 1243008891726479364) (lf 94567060045864) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 8855301943827497320592) (lf 8855419025868775440412) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610110882003) (lf 9150566950839874437184) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 828755799320117260) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897410068490) (lf 1008906381149601846) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 450591) (lf 119852807847976) (lf 450591) (lf 450591)) (node (lf 1810525) (lf 9150611997831264501844) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 8781415873493153955862) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 101166076182564) (lf 11074183301)) (node (lf 15235063971) (lf 963886877550231636) (lf 15235063971) (lf 15235063971)) (node (lf 972891882211803272) (lf 981884780365168694) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 107598678076771388835266596) (lf 828744803935240200) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1433735) (lf 3309935) (lf 999917870841004102) (lf 1433735)) (node (lf 97318390292621) (lf 1116978477548240924) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069898670224) (lf 1080980466318344250) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7315497005) (lf 8191291192222633558024) (lf 7315497005) (lf 7315497005))) (node (node (lf 14295474325) (lf 119852807553035) (lf 14295474325) (lf 14295474325)) (node (lf 12349489316) (lf 963864884028997672) (lf 12349489316) (lf 12349489316)) (node (lf 66526963769431) (lf 8043744296414825070664) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 999876089399001100) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129505521677) (lf 109960223064122) (lf 51129505521677) (lf 51129505521677)) (node (lf 4765294659) (lf 1117010363385823272) (lf 4765294659) (lf 4765294659)) (node (lf 14832803997) (lf 9150593986731289870426) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 8781532967083465801750) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740205152083120300038) (lf 3440973) (lf 1071957877524906022) (lf 9740205152083120300038)) (node (lf 15369281669) (lf 1008923973335646294) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921869) (lf 7822320307239519846454) (lf 44535388921869) (lf 44535388921869)) (node (lf 135255904018658) (lf 6051252706886319079432) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 5436219409) (lf 3391869) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 981870486714007580) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 1117024657037197370) (lf 14430134467) (lf 14430134467)) (node (lf 132507192058063) (lf 8781316788803793485836) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7896026205551422750854) (lf 94561892663307) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 1116992771199516712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384969) (lf 1008922871206674508) (lf 14564384969) (lf 14564384969)) (node (lf 140754200477880) (lf 6272586620770541846548) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 990879889489084556) (lf 136347495383051) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 97926681079912863791333380) (lf 819749694074175532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1008928926708973774) (lf 666609718516678668) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277083) (lf 828753601236353050) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 286725) (lf 3440925) (lf 7969759136447480545306) (lf 286725)) (node (lf 2214846487) (lf 105558217064459) (lf 2214846487) (lf 2214846487)) (node (lf 125908377215173) (lf 9150404810258172526636) (lf 125908377215173) (lf 125908377215173)) (node (lf 1004422578034032798) (lf 999876090942701580) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 106507) (lf 3211601) (lf 7969930279830390702118) (lf 106507)) (node (lf 88859811120685952419553286) (lf 1080981567373705302) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928551661581) (lf 954863182198439990) (lf 59928551661581) (lf 59928551661581)) (node (lf 1108016365720846502) (lf 7674566185375712411656) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10805715081) (lf 3539325) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 7822284264148849655836) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 8265042170506912530496) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 7231799293808627335180) (lf 7584211053) (lf 7584211053))) (node (node (lf 10805764233) (lf 94563100622859) (lf 10805764233) (lf 10805764233)) (node (lf 16711622839) (lf 117653516009512) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 1035945568885194828) (lf 14564368585) (lf 14564368585)) (node (lf 892989) (lf 720657308937617428) (lf 892989) (lf 892989)))) (node (node (node (lf 1204359) (lf 3162411) (lf 8191291202118238208026) (lf 1204359)) (node (lf 53328528793629) (lf 1080969473014235200) (lf 53328528793629) (lf 53328528793629)) (node (lf 98531217821735768159698950) (lf 954857684640301100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 141302345490641) (lf 1071971068376105040) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000834017446539126980612) (lf 3342681) (lf 7969930285327948841008) (lf 81000834017446539126980612)) (node (lf 26940786647049) (lf 1117015860944044043) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448523) (lf 9150593966940080570422) (lf 14027448523) (lf 14027448523)) (node (lf 6778593321) (lf 8781397851398063046664) (lf 6778593321) (lf 6778593321))) (node (node (lf 12013707411) (lf 864776894657298443) (lf 12013707411) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 1116978477548535836) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1761367) (lf 9150539929242110165056) (lf 1761367) (lf 1761367)) (node (lf 1153054011731837104) (lf 8781343810401557757964) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 828750302433935496) (lf 864791193341919286) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 4094009373) (lf 1116998268757737512) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 8412679184486756958292) (lf 121510733439179) (lf 121510733439179)) (node (lf 3187075) (lf 6493974572352735019030) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 936836688792567840) (lf 4630618117)) (node (lf 12953329809) (lf 1080973871060746312) (lf 12953329809) (lf 12953329809)) (node (lf 48933166948361) (lf 8486529189186280128556) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876195) (lf 6124985639985762959368) (lf 1876195) (lf 1876195))) (node (node (lf 647215) (lf 3490145) (lf 1071975470918910040) (lf 647215)) (node (lf 26941055131685) (lf 85765799608348) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901283135817486237712) (lf 1116998268757737530) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 130857723248842) (lf 7453367386077380771848) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14295408787) (lf 105562176487464) (lf 14295408787) (lf 14295408787)) (node (lf 3691405347) (lf 8855464061865049227292) (lf 3691405347) (lf 3691405347)) (node (lf 1108007568621101266) (lf 8855473088855513284672) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1728691) (lf 8191120057635816423436) (lf 1728691) (lf 1728691))) (node (node (lf 8043492070650799079562) (lf 1035927978913873974) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1441187618913386528) (lf 136347495530536) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510321749) (lf 8412724221582542372950) (lf 6510321749) (lf 6510321749)) (node (lf 3178765) (lf 7969786155846221561878) (lf 3178765) (lf 3178765)))) (node (node (node (lf 188423) (lf 3260743) (lf 7969903257133114802212) (lf 188423)) (node (lf 15235113123) (lf 1008922873824018516) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1116992771199549494) (lf 1663051) (lf 1663051)) (node (lf 125909249589412) (lf 7969669054559328321544) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 7600842271574581133446) (lf 3391859) (lf 8781623067663315697738) (lf 7600842271574581133446)) (node (lf 130304007577741) (lf 8043555121041219354652) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 1026940568519524410) (lf 6107603027) (lf 6107603027)) (node (lf 16175177901) (lf 6051198665889813790732) (lf 16175177901) (lf 16175177901))) (node (node (lf 10256777031044682629126) (lf 125353654517800) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 1116987273641295912) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 8265123239698251857992) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 8781559983183671934988) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736230924) (lf 116557561364538) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161584323) (lf 1117012562409111592) (lf 14161584323) (lf 14161584323)) (node (lf 6510338135) (lf 9150666044325327929434) (lf 6510338135) (lf 6510338135)) (node (lf 3277077) (lf 7674755344256643710998) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286731) (lf 3178785) (lf 7674638252865355120666) (lf 286731)) (node (lf 253979) (lf 981890277923356679) (lf 253979) (lf 253979)) (node (lf 1026937276696404162) (lf 1026915279751823404) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 53332690018337) (lf 936833392740794394) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1155211) (lf 3342673) (lf 936849888971980842) (lf 1155211)) (node (lf 127005875364007) (lf 1117010364661170262) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939107644646129676) (lf 1116992771199696950) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 6913040425) (lf 7453223270889304653832) (lf 6913040425) (lf 6913040425))) (node (node (lf 14027071633) (lf 3441023) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 8486367050803601473564) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726248130400632852) (lf 9150485886046581620800) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856716849) (lf 8191029985643268849676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14563860617) (lf 963864884028997643) (lf 14563860617) (lf 14563860617)) (node (lf 1581241) (lf 126450682773544) (lf 1581241) (lf 1581241)) (node (lf 16711950553) (lf 1080983764853276748) (lf 16711950553) (lf 16711950553)) (node (lf 2105565) (lf 972878684514615316) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1335435) (lf 3391789) (lf 828753601639006240) (lf 1335435)) (node (lf 10625612834976808796176) (lf 109960223096904) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4899528773) (lf 1035922479140929580) (lf 4899528773) (lf 4899528773)) (node (lf 123709890896033) (lf 5682227753418909384712) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 702640716170477700) (lf 3473755) (lf 107764488126532) (lf 702640716170477700)) (node (lf 1400875) (lf 1080989262411497483) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 8855473083357955145782) (lf 16040714443) (lf 16040714443)) (node (lf 8120770601) (lf 8191120055436793167880) (lf 8120770601) (lf 8120770601))) (node (node (lf 14161207443) (lf 954848892238331932) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 9150539909450900865052) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 8486466149786613104704) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153054011597390000) (lf 8781370831999322030092) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 972878685320429704) (lf 100064886882358) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 4362526767) (lf 1008916274136809512) (lf 4362526767) (lf 4362526767)) (node (lf 122610245001371) (lf 9150566961834990714964) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260675) (lf 7674566193072293806102) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 8781587015776552484896) (lf 9463472261)) (node (lf 1335331) (lf 119852807847947) (lf 1335331) (lf 1335331)) (node (lf 5436416009) (lf 9150620983040286703660) (lf 5436416009) (lf 5436416009)) (node (lf 15504007363) (lf 7453151213295266594824) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302673) (lf 3506533) (lf 7969930296323065118788) (lf 1302673)) (node (lf 26941055082509) (lf 954848888546983964) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353737) (lf 1080973869248479290) (lf 132506252353737) (lf 132506252353737)) (node (lf 130857051963562) (lf 909801896486158344) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10537312389) (lf 109960491499560) (lf 10537312389) (lf 10537312389)) (node (lf 1466531) (lf 9150666010240467468316) (lf 1466531) (lf 1466531)) (node (lf 1108007568621101206) (lf 1008916274136842312) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 958549) (lf 909828289194442764) (lf 958549) (lf 958549))) (node (node (lf 1286173) (lf 1080963975456096310) (lf 1286173) (lf 1286173)) (node (lf 141300197630113) (lf 1035944469373550632) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241820701) (lf 8486529212276024311894) (lf 6241820701) (lf 6241820701)) (node (lf 3293453) (lf 936849887629803542) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1237127) (lf 3195211) (lf 7969786164642314584102) (lf 1237127)) (node (lf 88255274378863047984037892) (lf 1035944469373550603) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175256455500754599946) (lf 7896071254737473241142) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 6913024071) (lf 6493947543058389352456) (lf 6913024071) (lf 6913024071))) (node (node (lf 3288473613) (lf 3408249) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907596) (lf 8043600157037493141532) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839151171) (lf 1035951066443415610) (lf 5839151171) (lf 5839151171)) (node (lf 62129856897071) (lf 828743704692031500) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671546515) (lf 131948911853579) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669479) (lf 100060658843688) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622509781) (lf 8486529204579442917448) (lf 123709622509781) (lf 123709622509781)) (node (lf 2039929) (lf 8781623033578455236620) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 125351036928011) (lf 86322065875085) (lf 86322065875085)) (node (lf 1017928978064244931) (lf 1117015860944044072) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 105784551419033653416149022) (lf 8855473106447699329120) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 8781587010278994346006) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548899) (lf 3326241) (lf 972878684917268506) (lf 548899)) (node (lf 778271) (lf 1008911878707740736) (lf 778271) (lf 778271)) (node (lf 1026937276495052932) (lf 7822284272944942678060) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 12986944728738600517664) (lf 999887086058979360) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 1155085) (lf 3490133) (lf 7969903260431649685546) (lf 1155085)) (node (lf 1035927981531652230) (lf 1117012562409111563) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 9150539923744552026166) (lf 5436465223) (lf 5436465223)) (node (lf 8121016393) (lf 6272640657369000624136) (lf 8121016393) (lf 8121016393))) (node (node (lf 1543675923) (lf 109960223064075) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 7896107269240841109532) (lf 1450033) (lf 1450033)) (node (lf 121510599237829) (lf 1008911876090331200) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192107217) (lf 6272586616372495335436) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14563942549) (lf 1035922479140667403) (lf 14563942549) (lf 14563942549)) (node (lf 3959840795) (lf 105558217064488) (lf 3959840795) (lf 3959840795)) (node (lf 52232909840411) (lf 1117015860944044108) (lf 52232909840411) (lf 52232909840411)) (node (lf 210014640652382) (lf 972858889278636052) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1597603) (lf 3522861) (lf 7674611234566125731872) (lf 1597603)) (node (lf 10805829789) (lf 954873077803057163) (lf 10805829789) (lf 10805829789)) (node (lf 44535120453641) (lf 9150539918246993887276) (lf 44535120453641) (lf 44535120453641)) (node (lf 9445746397716005191888) (lf 7231754255613330292744) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 139275) (lf 3211615) (lf 118759604551750) (lf 139275)) (node (lf 10994466657705893576714) (lf 1080990361923141643) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 62127843434569) (lf 105558217064506) (lf 62127843434569) (lf 62127843434569)) (node (lf 13282196226605524254760) (lf 7674638242969750470664) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 1220629) (lf 1080949679992307723) (lf 1220629) (lf 1220629)) (node (lf 864788446912544912) (lf 8265123215508996046876) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151174) (lf 8412697187890150195264) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811091) (lf 828753600296828940) (lf 811091) (lf 811091))) (node (node (lf 85231410240267290920763402) (lf 963870385144250422) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483383) (lf 1117002666804314152) (lf 483383) (lf 483383)) (node (lf 999920078253801626) (lf 9150593983432754987092) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3482023) (lf 765694404723032086) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 7674593222366639472676) (lf 10000375941)) (node (lf 11208532131) (lf 126453166161996) (lf 11208532131) (lf 11208532131)) (node (lf 119310502109321) (lf 100060658876470) (lf 119310502109321) (lf 119310502109321)) (node (lf 1876069) (lf 5682272789415183171592) (lf 1876069) (lf 1876069))) (node (node (lf 1433739) (lf 3342697) (lf 1071967769371164742) (lf 1433739)) (node (lf 90673421238057828838834188) (lf 1026906483658653724) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1080987069898670280) (lf 125351037075514) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7584194605) (lf 7674755336560062316552) (lf 7584194605) (lf 7584194605))) (node (node (lf 14295408773) (lf 116553870016523) (lf 14295408773) (lf 14295408773)) (node (lf 12416606373) (lf 900814488306286632) (lf 12416606373) (lf 12416606373)) (node (lf 48934106603593) (lf 8265096218100487585864) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147447) (lf 7969876222341210996748) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 105562176487482) (lf 18143888187405) (lf 18143888187405)) (node (lf 140750441808032) (lf 1026938369496236072) (lf 140750441808032) (lf 140750441808032)) (node (lf 14832853149) (lf 9150666042126304673878) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 7674728322658879438870) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205138888510980100) (lf 3342667) (lf 936849888703545382) (lf 9740205138888510980100)) (node (lf 11611185285) (lf 1117009265149542484) (lf 11611185285) (lf 11611185285)) (node (lf 14698504387) (lf 8486367065097252634678) (lf 14698504387) (lf 14698504387)) (node (lf 61029808136231) (lf 7674539163777948139528) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 5435957257) (lf 3187075) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 864776894657544220) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1080989262411497530) (lf 14295916739) (lf 14295916739)) (node (lf 16175194343) (lf 7674512144379207122956) (lf 16175194343) (lf 16175194343))) (node (node (lf 14429708439) (lf 136348770959400) (lf 14429708439) (lf 14429708439)) (node (lf 828762948696850582) (lf 1026920777309929512) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 136904298930391) (lf 9150620998433449492552) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775325369) (lf 675621312663830548) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121506572181645) (lf 131948912001035) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042054213) (lf 1080990361923141672) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025162911) (lf 9150666049822886068324) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162395) (lf 828750302701420570) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 999883785980395546) (lf 1204357)) (node (lf 10671579287) (lf 1026926277485690944) (lf 10671579287) (lf 10671579287)) (node (lf 98530627489893313900199942) (lf 9150449846254446313516) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025212113) (lf 122053643190342) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 42333143932933) (lf 3490135) (lf 936845484885590064) (lf 42333143932933)) (node (lf 2751782949) (lf 1035951068926492768) (lf 2751782949) (lf 2751782949)) (node (lf 6375989323) (lf 8412697182392592056374) (lf 6375989323) (lf 6375989323)) (node (lf 7584129097) (lf 7453232278088559411208) (lf 7584129097) (lf 7584129097))) (node (node (lf 5570224147) (lf 85764591550475) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605737) (lf 954848888547278876) (lf 35737416605737) (lf 35737416605737)) (node (lf 990910679573217428) (lf 8265096213702441074752) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507191877809) (lf 7453178237092054122508) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12416458889) (lf 100059450884107) (lf 12416458889) (lf 12416458889)) (node (lf 4094124077) (lf 1008911876090232872) (lf 4094124077) (lf 4094124077)) (node (lf 12765561280206010400794) (lf 1080990361923141708) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17248952545) (lf 828747003898052630) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483101701) (lf 3309873) (lf 8781442900588476366880) (lf 2483101701)) (node (lf 10805813393) (lf 1026930675263766600) (lf 10805813393) (lf 10805813393)) (node (lf 48933703852101) (lf 8486484153190006341676) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445746397715736690848) (lf 7969624018563054534664) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 385035) (lf 3342687) (lf 972891881070067792) (lf 385035)) (node (lf 11611234467) (lf 1117024657037197323) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192781) (lf 1008911876090232890) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040878283) (lf 936849886690279432) (lf 16040878283) (lf 16040878283))) (node (node (lf 10182981046450943836164) (lf 94560953106443) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1080969475564880016) (lf 9150566931048665137180) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 119311441748119) (lf 9150593972437638709312) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023635) (lf 7231889365801174908940) (lf 2023635) (lf 2023635))) (node (node (lf 120407194837147) (lf 1008906378532012043) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417493144888000542) (lf 123151745384488) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 6510321755) (lf 8855473099850629562452) (lf 6510321755) (lf 6510321755)) (node (lf 3227913) (lf 828759098526138390) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 1071957877390688292) (lf 13221666949)) (node (lf 11476983971) (lf 963886877818667092) (lf 11476983971) (lf 11476983971)) (node (lf 114362699776136) (lf 1008906378532044854) (lf 114362699776136) (lf 114362699776136)) (node (lf 125909316706469) (lf 7231799291609604079624) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695879) (lf 3342703) (lf 1071975465952673862) (lf 1695879)) (node (lf 95119232770189) (lf 6715389547731715719196) (lf 95119232770189) (lf 95119232770189)) (node (lf 8855446076609906933904) (lf 1117009263874179130) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1974509) (lf 8191327221019652587528) (lf 1974509) (lf 1974509))) (node (node (lf 14295408773) (lf 123154362794024) (lf 14295408773) (lf 14295408773)) (node (lf 12349489300) (lf 981879282806915112) (lf 12349489300) (lf 12349489300)) (node (lf 66526426882121) (lf 8265105225299742343240) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986798647) (lf 1071933684510670860) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537050976269) (lf 109955995090955) (lf 33537050976269) (lf 33537050976269)) (node (lf 5033730115) (lf 1008926169741606952) (lf 5033730115) (lf 5033730115)) (node (lf 1008927827197329564) (lf 8486529214475047567450) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3424531) (lf 936831191234428950) (lf 3424531) (lf 3424531)))) (node (node (node (lf 13490004101) (lf 3457357) (lf 7969876236634862157862) (lf 13490004101)) (node (lf 1026915284114751620) (lf 1008923973604081750) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 8265042165009354391606) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108016365720846502) (lf 6125039683181291503624) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9731940489) (lf 3416479) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 1008892084880883740) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 900825483691229248) (lf 14430134419) (lf 14430134419)) (node (lf 16040911055) (lf 5682272791614206427148) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805764245) (lf 864785690750451723) (lf 10805764245) (lf 10805764245)) (node (lf 1107986675685179542) (lf 105557411708968) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16711885015) (lf 1026937269984591948) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315055288) (lf 828747003763834900) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 990878240020267148) (lf 136348770959418) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115941660810297348) (lf 7084369473998944649260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8265145767599913156766) (lf 720652914045222924) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293467) (lf 6494019610548032061466) (lf 3293467) (lf 3293467)))))))
set_option maxRecDepth 524288 in
private def p38392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf0c117525f899e1cba92ec08b238d496e43087baa4b3019404687b3246d495e3fc8862a4ab149c3035253a3ee08d2928c3e108dd206e40d80c8a3170bfc8c5524f90c621be47c886ea49b024c18580e6a37301949264865819246e40b347d381921f4c3eb88f711d61eec432924d80ee002420f524b80e20c34073524988861312923c07d248b473c11a5241841e02249205243921a1e5a411c3691045490608d8369238d48fe069833ea47b195c13f523b8076029a913c0f5093a489a91bc49500ca0f8491b523980ca48de21b8420a46748cc0645235910a131a919c7d70f7e01e2918c63309b11f763ee80c8a45f01940b3522d875208ba915c367052144563089114a4531efc4445227855a10f43d6c0650f5948963e980c8a31f463c142521b86d2486a473c8ff11ce1cea911c3ad16d1316e1d88c5aa44331c41db8cbca43f019414e803f00e9486e182921aa43b1efc41e521b854a208a90cc0f305420be44115217870a0dea90ac0650082112403b521387860cb28c2c0e101b646128cec6110991208e03291c1117a208c1418013000e46728e0c0650f861fcc8e0481b90360a1a908c3ad18b9468e06491a30469483e1db89d8a34f006406491a70f5120b645e882c90bb23ac42e486b909621aa3eac7d5019146a61cc80c9235206da88ac0c9099244543e9520d861e1c92905c03d00ca03cc0e8807724131f8c09e484f909e0f1a903c103066d48168e7822e961b2c341d68b00a407019407580a300ee48063df87caa3ff046c0b242b587320ad28fec5bf09da178c2cd51e780e2479a8fdc08b056947e61d1831f078d211647f8844a3ef46ec40951f587060dea8f9c88f10961f423e7c82d117a1f3a8f8c10305c60cda8dbc08f02060b8c8db51ef84961902427c8f1109d47b61868290a3d715440c58546a3d305fc1ea47b98f72225a8f3c30d230947962708616a3c70e3c1ae51e1921a22ae47f88aa91e323cc47847db8fb603228efc89f1192244a449c8ff112547760a8835ea27b0e3c1ea4827904e44f419347e38fc623e43de51db8956039a8ecc4b10c05475e15b88298192469c41451d591ee209a8e9c6210a99474612a86770511207e475881ea39f204c3dfc8eb0f7d462603482a12311471e03380c9237205b2421c90b108520ee414883b0651462601e80748f9323e43e45107a3120ca2484c78b220e24228dbc059015946d647c8828903746dc40f47b580d2471a3d9c86b01921ed43ee47a79036208c3d387b30f7621a48da51cd8fae03223d6c0c90fa61f5c3d387ad0f7621948dad1b500f1472e06484210fae47264758864a38f095414251c587c214cc21351c382361ec28e0c075000a0592195c32b019120ee47c883aa37f02548dec4a701cd1ec63d880c8a37723ac3f751b98fde46de47587d68f631ec43ec432b8fb60cac41fc7b3107d46d600484208fd723dc3f551b380ce00fc07991b180ea461e06491870f751ff646d87fc8fe3218440747b18f621fc40b25199a332206a8d7c20d02c946b60c9835ea35723dc40d47f991f21fe2430c8f710c146a63fc91a791f21f528d2c80f0461468e8c3880e839302440e451a1819e0cda8cfc7f111b620828cec16500ea466e3f5919991ee1eea8cbc22f027a4656408919391f21f8a8c8c7b31045463e41180c90f661f6a8c6c7cb0f5a1f9409e41cd812207328c5c2550505073609581cca313032441c918791ee1f4a8c2c257052123861c3877c8f6f1edc470511180aa44428c1c091039946062b8877e84c7098413187488f731ee447a517f82f20df28bec23f040145ee11283d8a2f31d7420d8536a2ef0d341af51618f1618648b088fca2eb1d941c3877ea2e71d943ce838b0efd45c63cc877aa2df05e42a6516da26600e28b5c6170e9e139446288950a1d45a612c805904fd459e1c9835ea2cb18548b1c89322c323fc461515f89e615cc8aec5dd02a6147a8adc38f02b20d7a3b8c74b0ee145663b1857f22af1e748aac3910efd22564798894a2a7043c1ec48a9921622a28a8c10d066d2266485889886630cd419880e6a29f16043cd877aa29b1854270c8f111e6231226bc4d701a613828a5c6630f2214728a4c74f0aae1394286514780be10628a2cbb91b061a946bf5141a2823b6c21a8ed2a2871e6c3c15141889610e4768513f903644f647b8838800300240028001092e10cc297841f02ce44ee433913991b61fc289bc21d0c0544d606c80df007144ce12d825d0e9144c63b185fca25f04a4282512d895244ae10e85fea2531e743c151278ec21e02892c3e707d2448e1ac8748916b23dc45a5121819a036c126511f8b161e0a88ec4a909bd446e070824ca23301b40848082a22f218488ac8f71109444e0a28271007118d618787028a9f153c39f85488c5f18d43178792a21f189c30f87928c0302541f2910e8bfb180407185fca22301b408584550105443e2538478a21b09f413a8038a2171664884c78b1152441e48588faa20b097c16151038f1620cc4718902a20304a409981fa8997132c26880e6a1ff23b487ec90b121143ee39f90f98f360e342c7877ea1ef1d0c39f86830cfa0c541484dab9b5636d42ac8dca9b5715742b18daaa1eb1d2c3ab8770a1e713dc27c8038a1e3097c1888298a1df16fc2f184ed0b31122636a85c9091143b625e84c11b2d) (ReplayFast.packedGroup 6 0x1e2932c21d021e4992997c0670a6623e489d816ca65b075c05143bf85f60f0c1df532b808203d4156844900f14ca632686c6a64f176c1005325808210c42109323a4b601da990cf670cee3d6298fc5f909f616ca98ec21f02560712934c70b24d14c6e2c6863f8c7e1e3c31c531981464b0411853178262071298ac17d261e06c429f85b2a40b0f0c1049204a627084c1b48164a62313ec2e985f10b654c3e0be854303614c36092821903d20712985c27f069e0d7a984c0f1008e120c05352b98dc24ae241dc2c704a620ea983c6310f254a1632a9284a60b023c0ff53038bba1e4a8d4c08b060246a2414c08b06020e644145301a3320a1297fc36923fe467c141529380ae4a4a391c1f50e464bf61e787928e4707d43c9862f0e460cfc97dc0e509b90b9e17380b0a5f30f2c3c952d382064b4a90fc251243e466414152f7869a0d7297ac7a107a94bce0e9822ea5e3126446452ef8076110c24192ed80ee4bae90080a4a5d3015c05852e78dbe4b963238662a4db01bc93652e3809e02ba390c7230e421e4a970c30323994b7e07284d8a5bb043426c84db0e4218ba969c05925a54b6e00d80aea5b30e6418087f723aa4b5400982baa5af015c05752d58732083c0db52d385c602c2968c703259f193436652cd8c261312965c3dd083d4b2637c80e6a58f212c41252c5824605f2961c231014a4b063e48810a57f48ec20a52bd850a005c21052bb85f219cc38686f4a573191c36652b78c9a1a0a95ad193027d4ace226861300fa473c11852b18fee06e294dd29b02794abe08c813ca55b120c05252ab8cea3d62954c03b00e94a9e3098230a54b059c8cf8288a547059c00cd13900314a8601b8412a53f44cc13f51f78c1e14b411891f702cd4a760b3929b8fd61f8294cc53302d9469646491a4a46b232491a426f8cb609ba94bc50b027d4a563df8078a52707cc08080aea44b03d42269224a52319d4947c3dd084120ee17b883b056d49d636988d8a4b322142625251820202c2924c7e10279491e8c680a2a4830414058482781160b1c1298826a4770fa41f38748a473016417480b0a45f0844464522780ea466c8d752258e1e126c2635219839e02ba909c7990f05482e47e88c70c29480e08784d8a3a3220447e4e4f86b6393a1bfc39905750dde1bb874106fd1f5e03887d6a38b0194923482785ee209a8c7c069231d206e034881aa3670234913519d893a49623d3c06b0f4d444e10391b29217055488942b581160ad2483c0f72491241624c919c92070bec9094901811a494247fc305248123ee03591d091f3127c8e248f78232482a479c087240523ae103927491c7081c91748df840e486246ec4972471236e043923a80f3019403c407580ca01d203dc06500f501de032807680fb019403e465d8e9a19720dbc089036d0a0e0348282814f021c05342b781160ada0dcc089037106f604481bc884701ac211442180d61082051c087014511b6046846c883f01ac20f442780d6109a212c06b084906ee04481ba851301a4144428580d20a12143c069050d05b6033816c82cf019c0b3416980ce05a20b5c06702d50596033816488d7023423540a5810e0292244c4bf0911144e3a785128a231d3c288450f8e9e143a15dc08b057511be046846e8a1b1d3c28642b981160ae2090c8f302412276479889c91b323fc47d487b91fe21ea417c8ff105d201647f88048f5723ac3d548d391d6234a451c8eb1145206647588188fcb23ac3f248c991ee48923d2c8f70f4921b647b88d890af23dc436485590ae215241bc857106d203642b880c918f232446348b1919222c244fc8c9113d225e464889691032324440480b9192202a43fc8e310fd233647188cc8f5f242c3d7484b9096237a46bc84b11ad22fe42588be914f212c453488f9096223a42fc84b10bd22f645e88dc91ab22f446a48bb91b622ea452c8db1149205646d88148f5323e43d4485b91f2216a3c5c9070f1523f6482878a91f723f43c548e991f61e2a472c9030f151f7e480878a8e7723a439d47af91ca1cea090c7df024100663d780188f571eac00c47a98f5200623d2c7a500314816079806524094a361cc820f06020efa8c5c069231546be08d8067235d4a1e1029286a3db01c48f651818ec6460223cc09508f102d604780b48163023c058429180e20a4214cc07105310a560388294852701c4149429780e20a5a161c09305854416049910482fb01bc0be40af811e02ba056c08f015902ce04780b2810701b404141c78122071a0e2c0910389072e04881caa5171d848b8511980a64462878c07121e14a26409822e904f209c15b5205a40a01d2727ce4f03aa38ea943c089023207440db52478c26113492352858ca600e28c4c03d01ea48248c4483391c620ca941c0f523114a062bd927f8ec61dea93ec2fb01f20f0c19347ef905623ac3f791ff841e01a41b491fea25b18a4896527b8c06181493cc4fb0b7149de08784da909322f44244877909621da3fbc8f70fed49d608b8164a4e700d420b527181220884933526f824a00e2936c21b01cd49ae12b827ea4d319c437a482990520aea662c06d00a6020a3ecccc5076e31e2064c7d90191488e9118b6aa4cf0444932c4a901cd48ae57583b115ed1f9e46d87e68faf019406480650fae23ac3f7922b02c9498e38784c6a4c3)) (q (ReplayFast.packedGroup 6 0x419e3c9859f15761e6c3ce8a9d14464d349c54f6983ca4e2a7abc51b0b3e2aec36886d51e632adc43ec7990f25122e52a863700be0fc409b8a43011a021c5379147082249fc2e683e50dc221f4245848f09764e7454e487d8112023443e8879112a22a48a48513267e2a0c2b08a9326222a7231bca4321f63cc431b84198dc2103e2078023083118de7988a4321f629bc31b8a9d0ac249fc2cf8abb010e3d5c9dc87930f322adc26084d71ed13d5e52190fb14de18dc54e856124fe167c55d808d0f2629543cc84bb09ae438a798ca4321f629bc79883f314a93cc652190fb14de18dc54e8f310ac249fc2cf8abb010e022c7ab909305c21e4c3cc8ab70982135c8674f31948643ec5378637153a158493f859f15760234045906715560fdc79890cd21261af43c987990d3e2ada798d3bb20ce2aac52190fb14de18dc54e89970ac24d440438f3100b61062833ca4321f629bc31b8a9d0ac21b849d2864720ce198c9ddc061148643ec5378637153a1584046808714aa104425d83e51ec649048715067811a021c79890670cd64ee602d93b587ca10429d2c26b26ad18de52190fb14de49fc2cf8abb0f3618dc3c9535b8e8a19a293bc89711f918de52190fb14de49fc046808926b64cfc54993a30b3e2aec3cd80870da229541f9848f10fa22548a486df150617c498886370c76129c93b5369a6d223929cac79b0f254d6e87d8a6f24fe1d3c9d188b10b3e2aec3cd87930da21b8c9d288fca4ff167c55d878f0b7a4d6c54e9359115a295444a83f3229249fc541535b8b7a1e3c2cf8abb011a021c9ca935b126a295425d83f3091621f44418895101a45249a68a83144645563b19154a72b16f40468087115e21fc52a84bb07e6122a87dc089011a021c4b48a9321f61e442de85d914aa2a7425d9389115e21fc246848b0db20fc49728aaaa1f725a4549851f09e64e4c54188ab0bda230c9ca90fb153a16fc30a84bb14a943ee39f859f21f62aea9cac73f0b3e2aec2ad8a9d21f71e6c87d877f13920e549ca49698baa13d428f459f8b3e25a455553b187e2122452a53afa69e29529d6c3f9091d4e4e044808d09c613d42798a93150616862f685a08b3f167c52a535d8dc21e4a2cfc6e10b3e2a749ae85d127254d769ae88ef1156167c54e935911e21d2c9ce87df0f261e8c511839d13e54e1e13c83628b3f1b849d8859ea6ab0e3c1b2459f94aa167c9ae88ef10f622ac9aa8a6f0b8e1b840468087091e1b744cb864726cf09e43325355811202340439355270e4e2454985d50a460fc42038a4314aa12ec245535da6ce290c3a9935d153a159c3b853678ea64d9c9ae8a9d0b3e1d4c3b885630aba29bc5418407275313cc290535d8b3e29549d493af276a4edc53785cd275a4d7449a53b7880e14929aec24326b94ed63a99366a75b4ea49d78a550e964d7412593ad1446202c1d288fd0da24e7636a939ca6bb4ecc9ae8ab6a7671e7c2678640a75f4ea452a87910f1e16f42ed9359126a22bc45988b110fe203448993770aa64eb40468087275e2adc36a848f27630fc497253af8ea6133c392863f0dd617843cb53ad8112021c112824b03c60e9451153a98ea6290c9d48770a7571d0c332866300c20f9c20853a98b3e154c2b2855f14de2a0c2ec93a189e6147a2cfc59f27424e9e53793a38b9a29524b4c6a512d14e862cf815d26fb24d42e88a548b3f04dc044808727421e1c2cf81e527514dd63b5817906f5167e401884327421e1c044808b26ea2a4c04688a926fa167a9d0d3a102a24e169c28934a7434dd454981370e960224046808711d223f4454880b267e07949d1539f874e4ea29bad37527421b7c55b5375a73e4dd454e85d3026e4e9c3c987a314460e949d4c15112694e9e3a588fd1016022404381e5272724d49c989f2a74b4da44cb53a3926a057453753a18dc21a74555539f8da24dd454e85d327324e7655b939b8f3e1e4a9ccc6d514a94e5e32386c6a72b0ec45115393876e27241d68a23271f0e0c9bcc7a3048a0f529bac13726ea05645378563011a021c9bc88ef108a21ec449850f0e724e3c3c39391891a29529c7c08901164dea9bcc15926f229ba9c0d3811526138c27d850f1506224c2f3938d91861852270c4e10ee1452e203914aa6eb4dd40ac8a6ea717054c49a53898bca16729c3c089011a138c27a859f15254e161d089f2a707225c47a8770a7030224046933f09ce22b49bfc8950a1d4dd609b85630ea64dd4449851314aa0fc425f83f9156e4b9c555537d8e724dee1cd89f2a6f3158c9bbc7530ee14dd64778770a6e71e843c9537191862314449936f91e2143c39a8770a6db12fc36a848ca6d7192c3248038a69b172c9a6533f8b824cfa9b4c39f13e54d9e2a98770a6cb05741b153638dbe1e4a9b0c32305a94d7e2e18a54a6bb1aac4b45359811202342de85d30bb24d629adc089011a17742eb935995264cfc53753578c8e19929a7c08d010e4d3a9aac5c914a94d4e16b935184da25a29a7c4bf09194d360448087074a08b40f1534ba3fa4d269a288aca68f08941ea534591e21dc29a1c4a909aa039a9a0c7a30f254cfe273859ea67b01a443491c9232247340078284a677023425088c8a673023c08080e6a58308bc96080a2a66f016c0574fa38426083c10b8fa2a66b1f24431533387c210f4998c42124b6) (q (ReplayFast.packedGroup 6 0x4f3604582f70fb54f2e12b8292a793181406784dca78f493c23753c58c4a18129e1c11109b94f0608683c9066d4efe33b8424a77b046c43253bb811a127c46453b78c1e184c76e53b182060b7405853af821a4eb610e80e6a74f0c2c16d93a584b20b0a9d1c6a30d3a35d2529c6910d2e1a2c6b84a3f80de153a517ca3f145e0fdc5294a3f87f20fcc51f5323a646107a8f0d1e10b351f8e09e87e300ed4e7e2b688a70f894e6608781011ded4e4e01d939188fa02929c5c437084947ee2cb846a8f9f0b2405187cf23f54e16106811b036d4df691484c6a6f748040515369918e23f29afc62909b14a5e0259296a6bb180477a5353888e142c9a98076a6b3045c08d8ee2a6a71f8c09f53518262460a93fc7a90f7921960338864a2d7018401c515784a60b2c8fd51498c9e448e3b48748a1270bdc12982c7056d2bee252867108412aee387832c956f087c095817c95570c3419d45758ade15d42084341820602c219cc34101a20ce254ec4b10c691e263c48a550bce224487e879694df179c9a38a6e9527092c1ea4a8395f60e9465c4a6f8f1215548b54a5589ca15542874a438b1e450a511c8c7122527ce1c991dc93931e741c88782932f17643c949358bb24d02403c7650f0f1e643be463789f616d22cfc1250389122e2cf8abb0f0e424c245879b100e18dc54e448b8f0e27244cb8ab7100e4d444058087152624d404481e3044a22c42458637153a4d649d949c9a6a2202c0438a93126a02240f182251162201c2458637153a4d649d989c8900f4d44463889f112e167c55d8553100e2a742c485910afe290c53749978f0e22c4440880b26a22a4c49a8089011a021c0f18225132e18dc54e93590c8212cc9c84637901618da4cbd3510f0e220493f88078b3e163c55d4787a6a2265c537874f0f0e424c47e4787932e29bc2cf8abb0f0e201c3cc89c9a7322ada403c59f100e2aea31bd351152624d42cf8abb0112021c0f281370c6e232e3a09166900f0e4c3bf89f30eca0edc4e447878b3e2aec8ab878726a22a4c49a859f157602240438807269a078c51182250f3a451a403c55326a2167c55d8807101a225444e88cb0b2215fc521ca431506179c272914926a618524cbc59f1576162489189970916295436c8aab0c8e101c3315123a6a2424c47e884722454d46549937ca247424c044808b0e664dea849ca932709265e54989350da21b845558a550e9a174447e86e3074e265a549d12327161b449ae8aab0e9a4da454e859f15761e6c8498a9326be1b8c47e899707464d42891d38b0da24da454e85db2246424c5498089011a021c44088b1267e29bc9c9851d14aa0fc42e1848ea7174da454e85db0b3e4e5455d535da6d22a742ed859f15761e6c9ae5369a246424c549859f1576022404685bf271222b4457889510fe4da453784e727164e7c55593a30f322adc32393b10cc54e8e2cf8abb09164a043bd8a830e7a155433183f10a194e7e8498a930b7e02340449389115e21fc9b48a6f010e29549cec6d927594e2e36886df275e2ada9b4c08d0112424c54985bf271222bc43f91230bba05749b453818a3a1d0c3315369891602340438525276e0fc45558a550db2123a9a9c5530b3e2aec3ad8537085616445215123a1262a4c2cf8abb2246455e2c78a9ca247154c2cf8abb011202342df85e5271222b44558895113a230c30a85890b2215fc5378a431506139c8a4875b085614da849c1512125433627a851ca127167c55d9093219a2a742e38a6f0b1225a2866d0930b3e2aec8ab93a6a127175c2cf8abb21262adc3cc9362a127175c86690930f25433636890cd224649fe9d78a9ca247433489151578b0225a2891c6d10b3e2aec04680870dc22aac52a848d091e12f41fc8a4314de162c4b450cd8da221fc3708aab0dc61d349b48996a127167c55d879d14460eb44f94f3189621c0a441c4a7020a137231bc59f15764d348ab8a228917167c55d8a430c6e04dc24588830f1a1e6c3cc8a9d156e13047988a6f0b8e15849c090931186224c287851309ca0fdc5418aab0c8e1d8c8918668a127167c55d88830f362a747988a6f0b8e18dc09b8a430ac21e6455b84c1270218542f085e71506419e3b185469e63290c2cf8abb11061e6c54e8799156e13043c7848b0a3a13d4279939315262a0c45585bf0bca156c9c648838c6e04dc5218089011a021c8498a9d110616f493f8a6f0bba175452a8935152612ec9c488af116621fc406848d0f0e0792441c48b0b3e2aec4418a6f0a3a1cfc3bd4883a1262a7444189970916290c2b087930dd21b9c52a84d715562adc1fa84bd219d220e866848b1e6229bc44193529e6343348498a9d0c6e04dc5218f3120ce0fdc9a9c7930dc22aaa866d39f0c6d424e2cf8abb219a265c84983a7074624d49a8ca23048a451e1c883d4a19b290c86690fb8dc61e4a849ca43219a122c2cf8abb21f62aac3a686db110629bc9d183f7228e49dc84948838a3a4e4c45788331105451e2cf8393157543ee521935d219b176493f8a6e9e6349fc2cf8abb0da21b5c7985093a2921dfc3b18a82a0cf1d3c2e385611ed349dc28948838db6021c0459352891718dc52a848b110617449c54f578dca1cba441c63714aa122c7ab851b07e20234043848f110620347b489970dc6419a7b4c1370112021c7b483a72715) (ReplayFast.packedGroup 6 0x647c2869d0d563fec4b34f85871e384400c89770d423fec55a4f7f8ec238463ce877c94270064a0089f9128a3fec5094a7b8f3a16243bf4a138d4227c24edd30100f1006600c89c113fe025404989450d4a4fda4e0c38f0f3a26ee4d9877c936f0e3c3ce8a929367036406b809501261cf43b093f4935f1e841e949ab8cca1d141ae49a194f6179453f497b812a02442eb85b692570e3c3ce93e892431d843be4019876e006248ac3e1234d091606b813b805e0a4209cc4bf2415006600c838f012a02444ea897b073e284c09c89c1027626ec49989b30e9e171c47e889722b226dc1228a550bc204dc2dd874706bd0916509839f0b8e1d3c47e8897011e02442aa84e508d20894287813703f224840e88f7e8277023c048813b12424fec1224469a6d2185a122c13b124227042df897b14260e7c3ce808f012226cc3a789db136e09140ff813724ee2952122c9c1136e178c2ca80d901aa17fc4d980cb006200743c889af048a1dfc2c889ab09b2104425d83f321a1091604a80930e7a1b3209dc1b513b627042df859512f6284c1cf80d901aa02442ff89b723fa178c4588e1111f904e600c89d5071e04e41228921036a3e144bd41398f3a0e3c06c80d5012a02444dd85d3262216dc2dc873f0efe4f141ea4019871e249404a80910e96500c1cf892b13420edc5098921138242444d985cf003226ec2e993110b6e16e44db85e109c61cfc3a187550ab25014474889f21fa14dc3cb86710dd619f44e540199366173c5098915073e1d2c0478085012602440da878b11d22034454933f135e02842348f171dfe07940f182b3027604e400c88eaa12324cc4dd81b51f0b023c04894071e353d4e12583d89e471e8c1c78a92934f1d1413f835c8e771cec44b850c925f1b943c9492ba806023c0488f23125624bc2ee89a6925f3c8c7c2492b93423d4c49785c70ac61d5c1cf874b27e224aa4d0c08f012226827a9c609073e1d2c0478091142624849fe90911366171c47e8897048207f40fc85d7026e4552791d403073e1d2c1c789250b963d4c1db8a1313661e2c4748933101a22a44dd81b523fa26dca06808f012215cca038f22a81b172c2a989af014207940f18137044a06aa9fac6cd0d9e1b7c3814f538b96500c1cf874b071e158ca048f530eae1dc447788d90db64fd27a9c5630b961d2c04780911426271446c936f11de04dc3b88f530eaa1a8c4db857d1355502e37b8726a813025404992b8a80f02844d75405873e1d2c47a88fd21ea284aa01c3b712f53fee04780930dd23feaa00c08f01260ccc9f653ff8f220bba9fec08f01224fee2ee815d03fd0916047809104894fe63b3854ca7ef4ae44f8456f8bb215bc9d053f5876e27129f9d3f312ce1a2c4b553f38d321a9455653f18dba4fbe9a287dea7c7036406a809501224f8c30285b6848b176c12281fca6df171c3a5856311fa1f7c44b936ea2ab143c27389ba9267025404885d51265269e12081fc926713d42dc4925924a269c4998925005a03540be93ef22aa15fc9d953ef8f3a4eca8aac92501aa00b40be893322a94fb637382eea2ab45549d9c3b713a924ce49289330f220edc04a809325721b3432689c50d16272a999c09301b2035c04a93e0a02f12749994ffb84f20bc27fbc8e50f6e1c524f3c6a50d3a25c2499c9e7124a24cc7c2c3b7124124ce4928933030a06447c2818b1fed3e1601680d502fa4f8c7c289249267249449980d5005a05f49f18f85876e26ea499c9251266269e1db93ec92670354016817d134e4e844f3892512661e8c125863b0bc20edc3a5892113660e842e281b509ce3e142cd8565116226ac47e93b3139e1b544d7493381aa00b40be89a72742279c492808f01223fec0c48933076e42447a94933926624bc2b190169ff70354016817d134e4e844f38925076e248484881b51f0b023c0488ffb1f093fde0da8f7f811e02447fb8f1b03ae3dfa9f5d11907b13fee7fd81d71e454f9e12a87a49427025404986db27d5269e9f3817f03061e4c1ea86d102b20354016817d27c6284c0bf81370e96279c49283b7124226cc4d383a10b8a06d427388fd101622c40f0859b045a178431d89c09427284c4dd53e7a7ce4fba509c3b114254fbe49283b713821e8c9f6c3ad134d4f9e01680d5026e05f49f189e7124a05641db8921136626ec2e581b509ce158c2878891115217942cd53e3812a024493c5201807601dc90088da93cf4f8c9f389e6934309044d053eba57227129f4c24107a94f9e04780910f2207f40bf81fe93cf0254049815113ce0d7a848c9b30ac6270280bc0930122405c1cc9090a7c7023c0488189030607e24d0c15103f124964d0892502a22684492808f012207e40c4808f012207fc3c893e306bd4f963b1877ea7c7025404989e78e8a1b324d0c9a127ba4f8c4f3818b07a9279e9ee89e727c7036406b809501261e343d093e1a5a21b2a9efc0d701960cea9bfd37f0fbd4ea693b850c93cf0354016817d13424f744ed89ff011e02444a283d5049605fc4f689e71ea5276e3b1857f0f3a1dfa4d0c9a1071e0ec44ed49e78ace158c4f089e72752101c35289f0a7bb276c1d889a09ea73e3c80b81d51ea54f6e188825f05254f6690a93d7a33605929ead3d304ae47b43b4834d06be05fc1bd53d3861a4f2a9e8c05b01614f3e13282670e91)))) (q (q (ReplayFast.packedGroup 6 0x51b2a45c06d033a3af2a38c697291551b6342856f28da5244259875f154a01b4533856528e2523c840547180da0674a35546d8d0a1d7c552856f08525244533856528e20674a3654718ebe2a94a388697153552460ac856ea91f3b4c85b944586b6523c831508180e2420ca229080a0c7419422690629f33113c22890d88adf01b42b78e4d1f32113c7ca4f998d0a15bc0368e4d1f32037c06d84511f2e18843af8aa50d2e1a8c54d8a9928ca18122b7c43d0add523e14e895ea91b25a430354898056006c722c583082115be0368e4529121d7c2bb8e53085a15bc72554899c8a01b40388e471caa1a14a448aa50cea522e3518a9b28ca2a62a44c06f00da52242bc81a88adf10a4015801b0ade1042a44c6250c5250fe72984331ca139160368e5500de390c7248685287e39140d18e53086614bc728862914f950fe0368e5500de08940d4943f0c4250ec728543f80da512c72a46858852037c066806d0c12130c342943f09b23942a43c867239244e48e6800d02cd50fe304943ea90b10bc76454838c8a1992a40c7430e7a1532a1fc68528de130c3af807100de01b47508e6529023b6c2b385610ab629cc545943f0ed60da44e8548180da130ca3fc19d1d7d51f6437881ca8f70c14411547181be036c86e86050ece50c2342c68528e2130c21e819d08a210a406f80cd09b24362342c43d098610a406f80cd28f51a06342873d0d0151ee26c8f94a8f3081c770547788a210f485b5475a16a51ce21890b0a8e3130c214843d28d951be21490e0a8db438485a44c380da10d4261946b889e3af27fcd46b1ff20754794546b83ae074478e54698fd60592a32c7672849518e3a987968987113c25d875f0986159c52c44c3886a01b476a9463096a130c06f80db1da606740d18e4d1d0a5194a33c5270c095196036806f1cc2081c08b80711d3a0c14432546380da037c06d808d01123b3c73994618b5e180aa2fc02b00361b94209545d8ae61042a2dc3e108d54ef610693bca8b300ac00d8410a8af17543c9545590ca15cc48c5453a8923af2a1dc06d086a39328b1d1630a254cc600b8007266150e6037806d086a3982a19c06d086a3a12890c95f0d362a6a3afc75f287250cc89080df01b615fc3025439a87244841c9942f28a650eca2b54538b224482a1cc3910f3a44843af877d0ec250e4a19945328aa42e2a2bc59113515156038867520f5514e2c88a40a8a31b94331544f808201dc1fe885b0f79513619983d8a897037c06d8604936326c44aa5449886e110c857543d8f76218420f5335a66a02921c5c76507163842a19c06d086a113c76a5121a8664482a1bc4e50a1944868908393218944863af84b300de01b4890895f2866153c4ac855b08c62532890d12107221e743bf87610e824f94a13915b289250dca1e855513614486037806d072606bc0d681512241509e3b28387284d5126038943320f5511e19283c6a64b0f74992544580e201b4219844d1d39510ea2185550ac228e2a21ca3b0aae29f2a20d21d065150c606f80db00de1814a188602a87f01bc279854c936329b414089b0a87b26f41408a9aa873037c06d87630c091d7e1c9875f286601bc2a78071218a42e47e8907b0a5e1e043b08765286f2a044da828112b150ce06f80db00de18143018763286313ec2a6517980da3afa870c0df019a1362846c06d1d85271e4e390850ce242324e3c6750ce643823afc3930afe16242c88553285e50dc3af9179138d1d7ea1b80db01be15fc30285890b22154c85c9433287250ec3af841b286150ee1d88a02a8730ec4510543780e250d63b092b6a86738443a0879d07aa065c8b3543194fa2a0452e85c70c2a230487e86710f2d50be038806f06ed50b6038843d054a4202a15c2db066d415e2eb87929d23415c1528e90a8530a8414e905aa6b71ba413c935b06b9509e038806f069a0df28bcc9a9137a26d48bc89b0a84b01c4a11c6450d0545e62e384e522f2185444c88c0a3731f0443384372371508636186c50cf90efe10483be8f4f1e9c14242698e861d1c134541f8bae0802a0ec3dd085a107aa0dc30705094a5626292951111506642e8870a82f0f9423c5415823207540dc541385fa03bc8e645ad8b5a460aa08c26305211f3e1cc82c9282206dc00280130f9d50463ff87fd105a1f3415a80070145503e2cb81bc8f9f0bdc3e7540d841a046c0b6540780ce08543ed540587da1d22a01c2ff05111cb602f8413082e146423147298e521e3439653fb81fe020a9fbc76b0e914fc627b8412a7d30e148bb45098e6e142432e5277874e49da974c79103fa4ba40fd53b58c8a198a467c881119d4c06332866300c24ed2967c647057a1b2293bc6dd0142239443f8490a3a30d440a683628b3316fc2f28598891317248e88488a4e7100c2058038a34f007c93951558db60e8c136831f05b143462c18968a123016c05a4f85812a024c9674a479d3241c42189072939f0064a00838f139e291c7088f8521a22af434a89769f0b25c455c86991581291e4e7801928020e3c848897115721a6434d8ac11f0a291a848c9cf21224346355869112d542464e79091136625da848c38f0d5a1a5455e8a451f0b164489449cf94260064a008f850ec2273c9d986ab076e250a4e7c3b7139d3e1600c9401071e38447c28ac112e21a947fd8ab09f0b) (q (ReplayFast.packedGroup 6 0x17842f8875f14ce159c539451b832a01b40378e610852149c2b78ed10a363b4c296843f1daa1a147624e5f8086075409f4685826e037c06d948d28b1146e28d85830ade1a12726c1cf03ae02bc71c4e4b83ae4b0a342c4290056006c2088e528adf146c0368195026e10a4015801b0ade160c2088ec514b24b943424e4988fe02922b7c56f00da01bc0d4456f80da01bc73086290c663b542968ed28a3710a406f80cd09b201b475e806f1cc2146c76981a31d0a10a4015801b1da215bc3088e490eee16247298415284a4482724c06d1da23af40378e610a363b4c0d18e850ade184455286af12bd15be036852701be036c3028ed48a3714b42ad855f0ebe2a920cac06d032a146c2b78e491c9606747264e498ade146c0368e489ca701b4728c9b51d8a11047684e4b80da10bc0ce8e4a9c93524475e4e438c62037c066949309b5298e3b3868294b310a406f80cd09b61b943424a2f80de01b472f842b1cc926d621a94848d0b10a4517462780de01b42178e5e8b031d9c2a8456f889215ba2bac2cf014d15be21e851b032a42bc0ce8f908a3706542b7851b087a01b4214802b0036104428c80df019a01bc721943b0a66394426c85750b022a2c35789588a37189c28d8f9500da113c726451b8a3606740ca4627832a10a4a37862d0c4d146e214802b0036146c2084627a43e4c1a28dc06d032a1464724843d1f150f2e3a387410aa1065621480df019a00ac00d83cb032a146c31386850822176426c468580da18e631c8ebd088e42ba31cc43b085a3aea313c51b079610a40368f8f1d8242dca3f84312165146e1e585bd0ade178451f86270ba6176431c8393070a1a1428d85ed14c5146e2b785e1147e0f2c2de86270ba61764214802b0036104431c851b07260e14342835b00e201b4272850f112e23d448c8a5912e60fcc765907f053a418248cc7550ee11a1652e8a79151626d452684e721ea0fcc3dc850c8c730e4c8328a5d0aca2a2a313d46f0329146e0368e531f2e10c47c94195879615bc2f08a3f0d0a3e6c31c81951232189c840851b21b2412430894448a3710a40379443088e11348648fdf0a3614b452e49198bc218e40ca8a3f085201b448c9443087610cc295842d14ba146c76449198bc228fc038806f211610dc8438feb06b614cc834829d12b118e60ca863e879715bc2f08a3f00e201bc03683cb287e1a147cd9063214e128c31c8eb91db6399c75180fd05f214cc48c835b280e3a4c8c88251053651b61b482828c73429c2f08a3f00da10cc295863914fa0654a3650a780da178451f806f1da23b4c730860d0a5a18e453e50638d0a178451f806f214e4204831844d1fbe427c2969470a0c742042f0806f21b242847f0849905420be41ad90630c72065482486111236444a31cc1950c71429e2f08a3f00e201bc21d8437210e3faca3b90a6a87f50fc21e943f00e252542289082a92b50fc0379495293311447f05495879650fca4a949788a24282a4ac2f9287e0a8407a856f042a208aa3bc53328e30a844ac543f80da50fc75e84391d8150fea37856f28e250faa3ac439088a3b12a38c5e1210a1e7c0ca863aa87f01b4a3843cb80da0f2ca1f94719c9a10e4729543f879610f42288f969f3750fc7cd8f97089a3e527cdc43b086e3e6aa1fc06d287e3932a36c60f1d0d0f2e21480df019a01bc03683cb0d0a51dc75e8ec1085a1c8475d84df243e18bc0d74685a92a1a1421d8437217d1a1685b844d21690f2e03683cb276e3e648a043cb8ade1a141e580dd019a1c8419f545f8892114486546858bc210a40ca863b21c21a149dbc43d00da4502845c5e1147e01bc0368e891db6399c308853314f91a167cc86278bc228fc037806d1d0a3b4c9db8e610a5a29f22b7d471087a15bc342946d28e2189c214908b28be111c22690c9292e42d2a2fc429216e436422194972195422e2b7868528da51c484586270852187ca3a844928be432a3dac2ff0f6951d62289470a8bf1e4c90fc0df019a517c26d50b9853a487a842c42901be033426d50658abe155c53946278f461e7c832843d210a189c845c45121b94216a3a909f089a4282832c79f0852037c066807120ca10dc21d90852116136c874508b80de18ac313904d1fd6237e1b488dea10b422c3139086a0cb01c485c9065210a189c84050b9a16e42e4226862721694196a4c845106b64192a4cc2f90542526407a8369243d52660378fe11fc611343138fdea8e351b403694712281525ea3f81950c8152560368ebd1d8210cc75f54718d0a51b4a38842901be033403684db292a10e42228ec528be443aa4ac0cd0852037c26d861f0c4e01b476984290f26517ca4a549380364904a47c6e70f25522e1038234a8ff00ac00d851b082151c60368ed508723b7aa36c6850ade01b4a3694710c420674761547581ba033419f54718ade1a14a369471085201b4a3a842b033a160ca2c8ebaa8eb51b4036947f0add28be5178a4b07ea29aaa38d46d291615baa36c6850ade51c4218844307e251d4310946ca8e31a142b7842928e218840ce858328b251248585471887a51b60ce90b88d0b523ca3686850ade10f43af806d28e20674a48c42f1d7551c655284290a3251c42c95475833a51d2a47d49128da1a143af8aa500da299c2b2948f292652562178ecaa92710a4a2c548f887a) (ReplayFast.packedGroup 6 0x3a6e1ef847b08d53a36075937b00e93a1e09985b123053a0e25694609ccf1e6472fc3930ef9394e2ed879f291d391601e80f500e938fe340867d06ea1d9c0be4a5d84ae0a62517c30d0525189e25b8a670aba297225bc5630ab229f20cac6772835012606f80cd00de10a402484b70c4e28bc21d84371fd6136431384b700920654037806d026e06a42148a2f087601bc21b8feb08623f6490f862e945f01bc03684391ccd189e024843d00da12dc037862728de50e47324627809210f451784b70092146c214921f0c4d28be2148049096e52240378a2f086210dc7eb491b83d602ba45fc1670fda464c0a045c18b82139c28646859126230c30d44c38f2e43fc3b844b78092065448d88bf1cbe1a1425b8435098538f69b4861a898710a472284c2949b18842ca85fe898710a40d1811700e201b476b8ea11d0e12741f082070986059c3fa886b0cea109a261c06d0a4e14cc76e9489289512de3428e5f117e246c0d18195022e012409b842901be0334038806d0056006c722841108f2141c28b85830ae6130c7508e87040e12dc75b8e3f05f203e471e80af03f616bc76e84a30a66515225bc01b08521a140158413117e10442c185730986191c37085171c8a397c48d80dd00da4be425b8e3d23e21992261c0491ca6294452685330985394e0388e52896f006c21486850056037c45f84110ae6160c28384791c8a397c48d81a300920654038806d1c7e12dc729c4bb097a29f4550841b1536392e37b86809c7f010c2ca81171d0e081c0eb813f0fc21fac3fb84b503723b742d78e76896f06540218e5f117e246c0d180f12866081c25b8e4a94b316bc0e346859cbe22fc48d8195009210a406f80cd1c7e394c26c81a30d0a3a0c08b86210b063a3452c851a9d1b081c038806d1d363acc76682f901f214cc25188649d0701b42178e829c6f081c07c88648d0b38dc21480df019a1a1271bc08700da10bc71b4e539cbe394a71fce5f117e38fc7294e8583ae39e607692c09c7f10a406f80cd1c7e1c848424e4581be0334015801b1c8938fe31684d8947f14143a448bf9cbe22fc21c8048917f065409b806f00da06a402493b70852037c0668195009222fc26c4931878e186c4638852917f045c06d80cd00da009c00d86090c5228fc76f8215094614cc25a87f5048622fc49885ef0b2a071c73c81d5015e38fa48dce5f00da012448d84351d7d397e21e80489c8b391426c491b923610a406f80cd246201b40ca81370c6301bc0d6451b8c6218b43c944b5842a14cc0b340499cbe012428d84b50852037c066844f246242d272fc19500de146c0368e43826e06b228dc4b50092146c72f94971cbe390c25a819500923a1409b84291f323a8c22880f501be033403880632106435417c92830f764d7c74690dc9d4700ac00d8e938c0225a42084e8d842a4eea742c06f2931397e0d184b49c8712d402481a328bd38e619183a3078d24e6224844f2191146e21480df03464b747cc44b58092065428d9041096a40e449c842901be0334228844f2092411c342c68509b124e601e8f2901d624e471c87cb01460b147214e4d8a0e1042721c0dd019a390a71ccf2901d601c4818803d0f7e0a9403a493981b6009c0e78e38896b065428d804901b6009c49c81cf096a38e60e28ff8896b0654024851b096a24e60378fad022e01c48c490308a3724e428d44b78c1212da28dce390a3601240ca806f1fbe045c079803d085200ac00d8449285a432403a84110f7a141c95a4e43871e0cda71cc51b032a036c01381cf03a224e40e2901c9273113c024491b832a04dc2b7c06f00da069a28dc51b040e01bc1058fe3032a01b409b946f0c4206a228dc42901be033426c81950ade146c0368137085201bc0d486858c5a390a28dc049032a03cc01e88130f7e01d409b806f00da4c9c28d81a90b1e1abc49c456f8c12012407982310a37036c0e78027032a012425a8ff9038e174c0eb81370852146c90f84491ea9146e037806d0f2618c40d444b5839e033496d404980da0654214806f1d7a398408b851b00923b4c2b78e85040e059c8dd8813096a1a14768862d1c7203b448d4e398c5a1824036806f1cc2081c11881d71237390c71c46858c1201b40378e61040e045c0b391bb1026033400d80fb1c9a08c225ac06d00de39840ca8ebd0a3615bc7428207022e059c8dd88130852438476880fb096e08c40e781d7096a38e225bc611098512d607d806d00de3984103811702ce1fcc41f913900e23a740668063003602b425a8eab0d0a0b7426084b71d6a246c17c80c8896b03ec036806f1cc2081c08b81672376204c0388e9d01b6009c04582ff10ca12d411881c503a239ca342c0cd003602b4162807100da3a7434282dd1d1a3ad414d82f901f20ca2315c1d70c551a16066801b05be02b2315c0ed014915be036804903463b4a1c0c76b0701012603684290056006c02485070a161044762404980da01bc2a9813701b6009c2b786851c72012473981c703d606a2024c06d026e15bc3428e39019a006c057806d00de398408b820d02ce1fb48c987f90d0a38e42a9813701be073c09f81b9009601247628e8d282e3b3c2cb8ed50352033491c80df01b607d43c9862b0c051a16036806f1cc2045c3428e73041a4a7472f468581b6009c8c1456f8aa601bc4b48a5d0a9e))) (q (ReplayFast.packedGroup 6 0x1a745da55038d4a2e92a80c2430c81166e2cd88e8a3bf1d6c8ef8796a9ff1d843cd858b0ef547863ad85ed09da47843cb54fd81a6181a6c9cdb10b9a364aa7dc5dd0a3d369e2ae8da6a61f1d2c98754f98f420cc41ec54f78e26441aa7ac7670e923a8e3278ea2a9e752a401c54f1806e09fa8efd1df0a7151de4499476a9df1a945cd534b8aba4d2aa76c6a117cd49263d29248a9d720bc42654e9a3e61312a73c68b0d4a2faa902c2a124090fde1fc83f71a9d539606488bb0bdd538e1c39126a2e316448b848e18f321d9447054e18ec615ec8b854df8af61e026e1c5e50bce370aa6ec1530b12147aa6dc4ad0bfd536601b8504a9af04dc2a9850ea9ab0c54a0854d381a61812a68c15106c54d2e3aa934aa99f038c26c54cd89fa4432a65c4b10bfd532607184dc9fef0c8c1d18ff6a8ef230c4869476a98f0e3c8ee5165a326218a8b1c38722ed166e454859a8b83458c30a43f387e612ec2b091650b8151de3ad85e728ed53162c889c8a76f179c9db48d5a246016c0ff46b391aa1acaa61c38d0f0136562e68d94a983095c34154bf91b2490aa5ec645286552ee18a8290a973191433353c58eaa4f12a5bc6e529054946372866aa29b45343b8512383f649440ff438182f20e026e6c021006e10426d6c645224535366a685c91aad2eae6d686970d322eaa6d6cd590d5e2f3a6d2cca70ac232126b2cd1f0ace34026aacc930aca31fa2abc5571aca35546d645579b4a37342ab4da59b4a36dc2af8d569b9b15642b28d5e8aaf35b42ab8dcc9b5b36b42ad8d5aa7df1d2c9f754b581a617fa982c091260952ce07280d306754e3609f9195046104e62e48138a1df178c9c690eea387019c8e154b18bce15745119462a95f17740a985870a4952b62c89126a0cf13cc2b89066a957328c1d88d3ca9531da43288748a94f17b42f28dcca94b112c22284392191528e8f28770a9431b949da549f8ece1d22a4ed49d164e17245a1549d8ba2172c6cb549b8b0e147aa4bd4970b92172c59254998ba22b52a4bcd930ba22d02a4ac8bd10d151de3cb94770c29524e36c83f9275152462c88782a91f2354434548d804247b2a44c5e70f2d52162e688e4a41b4834397547f8ec645c29d4c74f2751233e24788cf0cb951de25986eb0e4951c625986eb0e5551be02c80b4a8c3092c31d540587d65012a2fc7990e49371e2ac85631b8d51660888336a8ab133c392544da2060b5aa25c0a111fa22042474b1fa896513458f85c9165551362e585d11af9512e2e685c70b9e2c8aa22c059015d510e59785d11b051a1608280ae8a271a14289484f845a213aa1fc4a7095e1caaa1dcded0aaa374aa1cc3f9286d50ce3b3867ca85b179c23454258ab22cc27a5cf6d0e263d2aa0dc17f0a9d504e357869717e1288e5118614a4df025428e851f07ca49ba524c0491491280e0248a02a61f1d54987538d91564e32a07c10b0105501e27e8038878f0c5c1e3484f909e1dc2a01c17920fd4fee11b80e687db0fb41f2866284cf099c12c8664a6931d4c2b193490b314f2627f8038a78b15649f753bf8c8a4e5a9dbc7590dda1e5a9d1c2910d014e5e3b0867ca28f08e48a353898b22116a6aac55d0ace35522ccc4e70b314dee27f8748a46b03f491a4f9b9f3606ba671c3ad19c54da61d68cf8a6bf08640734e3d845a38f29abc38906ed4d3e369878aa66306ac22b81a6925301244944a35809228d2997c5610aaa340a6b2c5610ac615546b2532d8432093298cc75327dd4c3e2ae93eea52b03dc94a47cf85f61f3a93bc5d124ed4c1e0769318a5ff088c98751f7841647da8d4c20f23514ace07b92b29053083c41451c581ee4712832c04b20c93ae607b8eb8a37303dc8dc52f9810e504a55dc0fd15754bbe07982308f131d6c3c452e389524f2296ec215265d49a62529268a5b70c1497f519d81ee4672830c10d20c115d60228574936b10f44da52cf887a517a962c211281d4b0e25293bea5831a2c9d152ad81e24ab295ac21d27894a76021932c8b4313b42d052838b7e4e2292fc6d5269d48e63cf925ea46303c497742b586020ad2482c0fb1209240e07c890289431284237521f893a240247dc30311f523e603588f891e700ec479506384c2418a74dc4951d353a0e1108e82a3e3088452c462b808618aa8c4c7a12899450637192ce94f70e5453d4aab82122aaa52ac5c714a94486372935685cf041417348eb80ce23aa46dc0eb11b5447e3cd911ea20b1b849cb45ad844216b287fc15127d1435602793faa14f0c44882508b8b7e172452750878cee1e9a842c4b10626039a841c4bf0c29265637186e11329420612b8290a0ff15f42a75069861a0a5a832c50b02811f4e3e9800300224c8a831c36b052941861e4824ca083095c14a50318e8a1a0a7f5c6470dc219921bec74706f93f5e1ee84229f374b140d84f99820a02ca7cbc2c724f91e9e99887a69f2b0954a014a8395060e741d08b069f271a743488cf49f23176428f4ecf8d3e3b3a7c7c69f0d261aa46fa4f8b8ed2191433e4f559eaa1a443558bb29eab2edc34a8d769db73b6c8a04f2982120cfa76dc43d1f313b5e7678d730d562ec2767c6ad0d522fd2764c6890d3e1a746bb4a539ae6294c6b74e8d80763a322d6c1330b593ae6226861309913ade07f92e29d6b096413f4eb389ea16d2751c6510071) (q (ReplayFast.packedGroup 6 0x574608c820503714bb6223847f25d9573e307820b25dd573609591f0a6a700f49a95299842a4a62ae5c3dd085a142c1fd55c988b2042cae3c6212a9d571608284a7015e008c23c55c38c8e1b22759c5d51d65570607a8078ab7f219c89c816689131b542444a0b896e28a43af87630bce282a4cec3ad1339546e08b84f10a71528e23386c6a937012451c535780e201bc9ab54658b8e172c49650838b92420a8fec1b523f9054e2ee81532935509e2c38968a4ff03cc11791cf00ed29e625b85e70bca29e2552c0490bce28e254dc40728a12a662e38563294529f60388a3ba0e6285e299907a937b161cae0495fa4fe01e225bc95f096e2a94a138a3b142e0ec44de4a3b896e2a9402494c5147512de25b951a94cf14cc9914a518dce1e841998726896f2a6c0248a3b0d4a56fc54c8a6728ca1914a2884b714fa0fc452893770b9a54964778aa1912650da54dcaa115361a8454c4a9b95365494ae18aa4aa4b19140389524ab871aac5504a9b95421a5454d55c1880e4332adfc6ab0d4a2a8454c86e52b7b101c9da4a738a4e189c53985551549451e3ce9146a373125c8dc4abb85fa2aea2bbc7630aed565e36f9596a9bb1774a6e457581de15d294ec0ed2539497e2e4925eaa2f175ca8b42738dd209ca866c5d5219943e63b290f88f63019c3d84a938f462a4a391c1050e45521e0339486ab77081cab955b98886010403b5323a37210dc89c88e3002a001499153bd81124ef2adbc05322d956d62be8462ab671d3446c45778aee1deaad8c05f082156be0be835106bd56b62c18f90ab570c3c9d754618b065182769c22d0b96185a343c6c9214e1a1a765d2cf1da63b2a76fd0dd087a3b7aad4c73f0e8204d2ad3c0ff0161569632484050cc51f3e07787ceab37175cacd553faa7e19aaad1c76b0a9956863a2873d06f5567e3fc87bcab3b19ec3a4559baa3e16e498f822101cd35366a685c70b9a353aa53c4a709b136963b4868298fb31f46d2414baa7a052a987c5c9261d09ce32582730cc9377610c91829b8b529c6e28ddcab3313f41f7520b8bce482a9dcc27d2771561e1a69148aa8728d40248563147543be37d958d0e55342e34c8d0a8353020c0d449818b7e43ba0a5d57d2b025664372958702ba4c14aa184f71302052c10055438a461d0cacd414b881a550c13a93b90346052aacdc4f70a4619a427c910c89ef101427b8522ab33280c02483b121fe26a2acbc6f70d914dee3b3937aa24309f48904d979b2e36dc2e48d829b2f171c2e68d96aaf70254abd517d82a245f25fec3b1075a2ff2acad55127ed49e693c85b72b2712a4302461b8b8e186aac8c5c70b923442ac7c0cd01ba0cdaa8bc1c12a2d4fde27d93f6ab070394ac1558d86160c3c364558ba74e1b22ac4d3012209533e18582c2a817033ca674bab8dca502a2b2cbab0ac615946b58699175d561e2ee957ca34303848d0557daafa4482ac2c6e50cc9560e0698336a55b011c9565581848255fe3d0913caafb1b9432393012ad555ee1f28038a87f0f94a1f8478aaf30e3ca9a557797960a046d9557582ce00344645573822e059aa66c6e526e535561f5847898fb35542b38c7ca15742acaaf94ccaae31324ab7c13d2326221aa7ec0cf29f926064c092e6aadb14cc9de556b8c8e55aa855c34d27ed414682883c321553b4e2178ed2a18f43143ca90c698ff06fc2da4c7d98fa31fc2b18c8498471a6461153b9a21a555c9dc556b84ea50a2aadc7692aa21d22aa3c279290554b6a969546a77305241af498193020b14890865f04ea556c9dc9428aad30eb462a555baaaa016c04785dd080a05749e89123019a034c08180390e52070423c955aaacf00f403b55658dba0b62ab1c20710c9488eaa69222a8531b94aae910485370a6c745942920a9558669383ad19bd260602d953d06822602a35c43528d5557e3b5937a930354f4aaa805b011e1b94394872f0f1e26049dc83e5095e4f4435f9417019a19940ae910d0382448aaadc6e50c8e1b34133955c93031b94a9e95550e52016c04789812ab609d432f955d8d9a1bec161555b8cca1d14324864b06c655660a48038aaaf0d3c1a88038a6331d2c98c555186a65542aaac05b2481554e11181aeaa6713eca8f429b853654caaa8c3550071553e25484d8aa9b0ec41db8b7eaa9701244a65549862a0a4a261c753098555162e49544aa8f331c1db8c7aaa8b12ec30d4dc58bce3712aa1c40502a64742aa0c18b06ed47468e88363069e00e2a9fc4110c92199214dc2a705363a62a9ec2792241052e2ee90f30072052c28f553b8bb64e6aa9ccba30d2e2e5211bc20103fe08dc8c1553784f20bca8bfc76b22fd54d60a8836498b70eb462d4da59b4a325a6b2c56318b115866b28d0f1a4e158469f4d659aca15942b18d06a08b42741e19044aa6741b4a148eb08fa701ac3e9553183ea1e4aa97ccb9076e31b2a96c3b1075a319aa95c5db272954a609381290e91549e0968748aa4b1d8434153fb843a181211fc23f27f5548ea8a906d054a3ac2a90cf55176a35d434c8d78aa3f175c2d9551d8c8e4d9e3719366aa37257c34c8a9aaa33251c34c8a209053095441455178a0616d2a8ac2a3055a3a62a89c5f3263554468ea880eaa1f176c9a0550d86160ceaa85c6a516c926060248980aa130b3c74655078d1a37e2a82c6a30d4a) (ReplayFast.packedGroup 6 0x23c7198761006200743cd94ff0ef6105431089a193423aa22d1c57712661d8404a808f0062007404883991c5e39d42d1879b29fe1dec20a86211ce226864da8a328b47024404a857701b2035493d86050b4615fc2a6494f90d658da47cc5771266036401880d50196025400e8091129e49ec302878f2502136420b88f8929f24cc3b08031003a1e6ca7f877b082a188447cc9b513c115de06c80d50c0615dc3034245934e28b4492866d011e024c04882451c8239ec7578399060223e443191b50ff2455c9c28e9503aa0d6c72a48f9812a3b641f0849d0062007421384210a5e10a42178edf1d9a162420a42458ec219b404a8031003a024c04884a30a66091473a8ead07320c0447c8427084a0f742148ec7082a24cc8a79067134123e604880951cea024c756808f1c76218c8da87f922ae4e147278e8e848b19b4047809111f2218c3fc894f048a38bc1cc811b2589253e47c8867227214cc04980911cda046ca0683b7129d091633688f92392128c109806b01b2035c0428091060229148e680ef01e239bc73b82450d021c7c7c34a3388fe28ca522c20d023614ccadf88f8945b1d8406c80d7012a024c017877d0f1a1e6496893a2934f1d8406c80d701960254047801d012600bc1c583870efa1e343cc92d1067e4e5c17789a693ff27fc1c289d5956a27544bb86a1158259a41d88a2c93ff27fc9d989ff156a1da41a6837912ee1a845608a45075a28b2522c01d2bce500493549c58f1a0bba4a7c093012239b472d8eaf11f2495c96249439286253c0488e7301263aac1cc89fe929f1d841c9877d0f1a3e124a1ca451daa2a148a189c50d1e1a3406b80d5005a00bc149894f1d3a53841c6817d12860da473049c5950a035c017896705263a7414083871389450e8a1868f0d1225c28a1cab10d2a259a76acab50d1e25da54fc4fb0b752a16049809501b2035c4d9877d0f1a1e649f04a4581b2035455e8a4507261e048a18763153e181454285e71da929164b58aad0d4e1644522566f8e820d72b36c6e710f959ae2e585c7165959a6a008018accf092c2c9512b8b5e44aab32c86111415106a208424a4b7496cae956638f9218aab30c7bb00e9597e92d807aacbb182426e565b90c2216299ac0f12ba611f499a5659842655cab2bc0f72b71189e3138a8aacab12c433e565389a61cbaae5c04b2b955946371864d0d9130ae61590690e4d593e09291f0a543008495040b580ae02d2b26c34f06b9592e19c95478dd2551ab24c6e90cc956ae25895aaac8f13ec6aa56458c2208cab21c06501ea0bdc0644327ac2e0a9c193516f89e61dac8b754638bca518a9c6c117040e4e32a0cc3df08da50641fe55a7809e569ab20c0592481147602f851cab2f1934acb563f8bba148ab1ec6f7265158ee18282869987330c1db8c76a10f1294843563981d601e2b1bc20901f61f7282dd05b05520a7c836505ba0b60a8c82a52b78e9e173c46c4ce399c634c27c0cf811de53e1e95b87029f033e1c0e98f80ac6358d4b188bf517f61a245fc5635ac6658d45f9869117e158d6345869d17ed58ce34c86a50d5637cab18d6311bee1a546fa56318d1e1a846fc562f8d4e37da09dc13b01cd585e01f9616ac5b0ab403e562b807e01dab14c03b0145589e1c781aeac4b046c0b35623823606e2b10d3cf0585587e25685af282d58763f28142ac3712b4a0b5619840e49fa90ec595038d0c9e90e8326ac2f0a9c03a5615902a08d2b09c6750f4d58462978568ac1f0f8424e8420ac1b00ec03b560b819e038c26d5609907e240ab03c08b01123c5a413ceed1dce209c7755253840e494c0b2560585ee0cb242fc85f0fa1580e371952aabff1e6c32052a781f64a9aafec25f06220a426dccde91b72158c6fa55fba4d6570e1a6838300ba0d7aa6fd33d084252560088017231d5246187923f0c694b3621992cca883525437a539b8dc2570a617c78d05d930ae18a8296984f03d4a208078984323b448c4c15892a131a2bbc79b0aed30063b194de9313555c60a8038930b26144c48b59185630bc6008c330d4a1aac3578c2d18623084a5b94a104ea09f420192732aae30560a2835e980330bc6158c2718023dfc60a4c2f984e0e3c6008c1587623052615cb59185e1a6434d869518663084618839318531e64a484c27abf630cc1c387652c0230c497b8b59184e1a546174c278ed22d64afe8c292bfe30c4b008c330d4a1abc6168c2129421b941f88407184e54942de85c7273630aab00c3870f0d57fe3b4834d130a262435586a10d5a30cc6168c21070e09d43be878d276a36b48bb812924e557f63b48b592bf630cc1c387810efa15ec3cc8c210d5a30c2afdcb590d321aac61795fb1861578e1a695e2abf70e143b4834d130a262435286af185a3084a5094b7080644340b8837aabf305642c38520abef175c43e55f5895a11e2af9c7470e82152a45bc5ef03721fe445b55f18c9a19faaf7c4770b6557b627f854cabd70e0c8bb55e987422362af3c38325ed0f5e19987a107ad5796030957aabc70e149ba55e19186243430a870b0f2d54962ac952526ed577e0399522a37b0864048810f2379577610c81c4a4c703f4931523380ca48caacfc03d0232074407981b92b3e01daaedc2150a5a55caaecc4a32839575e24b852f28395756049831101cd574e24e83e1083d))))) (q (q (q (ReplayFast.packedGroup 6 0x1ad436d9269109621b43ee888524c613242e482290bd215742344cc385fa20e4436926898ff3bbc639c18d032238ac21d8ef898c703cc0c48ee498ab1e5477d4c15831a3bba5fec2e32aa92c6658c8c75076e330258cc3b1075a3182516ccc3076228b258bcbfd17fe0edc6044b15aa5a2c541d689b30762359258ad52f0ac62be663983b7197d2b96079822e957b175c63f4ab987ba2bea55ac2070a5e05aa558c4970c2610cc2644aad8c1e3722542c1170f612a0e8da82b494ff018420b4a6981d64802533c47b1829297e07b844d099248a403b4a57a3e6131a498c3a50b9624c22bbc3a50aed28ce37b95f0943f2194a4389ff802a107a4fcc9f9054a0a7c74549f9a0aa0aac74c49f3a0ee40bc83d8fb520e63a6424c8a668b4b08ec31f43f787ee38d41518e3087ef0a941568f3486871b7c3cc8343221e16941fb877a93cf40b41528e7c93830aac14f8e7e87ef12a42bf83f693670eb449cc3b118bd1e262e385cb159d1e0e30193e301cd1dde1d895688ea31b7cac686fb0e4d16963b184a907ef502c30243438dbe1e641a1877b07ee1e4ca2b85d922610fde3cc83430f060e443cc86df0f2616f439283430ef61d8c3b287770dd60fdc2e9952b1366340c65a8b051a0a06d48f043f78f321b7c3c983430ef61d8c3b287510e7a1d043bb87250dd61cbc2f091312bee169436693a71fd60fdc5418363026e24e468387891a0524e61d2839d15f10fde92188931a9a0fdc49c89b3875a26ca49ccd01265e24e24d9cc55076232d21a1c6df13fe0d0a473c3ad17010d0e36f89b325ca1ddc3cc87250dee1be437585e10afe18142fe945706850fde6a78d690db256ca1a1c5530dbe1e646a688e70eb21e5c48688930686355c6af83f7286d0d0e3ac8797121a224c1a191471273340c67f8d09287234021a1c7590f2e244c463890d1da60d0a473cd59127235441fc8d6e86871d641a195f716310d0e32188e7068657dc58a434389ca0d0a473d5f7162d0d0e3a6889311ce14341a183f913e62c4a1fbc3f71ad126d61d183a515c926ce36f87990e4a1be4906872f0b1e16242bf8605019e279c8a3840f1fd650ac95c49399ad6358c6ac85c709ca51dc28647778f321b7c39789b513f21b7c3cc872f127227044da87770a2e21f23bbc7990dbe24e421a843d0e5e27044d987771d7d26ce3cc86df0e4a1bdc49c8a1f087a10d4397920d136a26cc750867506d21df4b008a2d072a31da516c3ad18c5287e50f8939087a10d47324a1f8f321b7c39787251272270437c82230a86287a513c11b0f961f1c3e691bb0fee20548d7922d036d287e30289ff8c3a21f24dac939136a1e6436f872f127227040d2842f086a42c24e0cedb0212020c02a8439085e10d486749398dbe1e643978939138227e608489f580aa020a4e0c9f5034a27024fad4a5219627c622090d8938342bc22090b492731b7c3cc872f1db624e476884411d8a270443e49e78d7e2786980840e92731b7c3cc872f12721e4c4e0c5171376103c7f593a7257126ee2d2961a93674f4c7f589b30532008401b841493671d943be829320c6008495f409d89e6527a012c83305a9007600e9409004900be017940904fd0076a04801d005e26ec4e789b3013926ee4dd83ad138127564ea85590ac629fa4eaca5f0aba29a24e5c4e50ab2143a4e2d5eb139d0096049959727e600924e0c025143e1a7451349bb804a27c434e89f893670094a008ffb1366259c3558ab09367279c01249a7872630024a5c5910ec20e4c3c049458ba61e4a35bc7410e8a19f209dc03b0d6e58e446b87c481b3023c04993ec813310f449c4025813225dc4e0802501b21d9406b80cb011e024cb008387067e27143be40d9827600943b289c101b2035c0658095003a024c0178337069a58041c3835d0efa577c13f878d05264b447c5413b93822512012c393004a035406c80cb01ae04ec4e089bb01ae032c3cc833f2bbe25164a583ad1289245624e891492ef25dc0499409156a1a3c3508abd2b2e2b0204cd4090131250e7fc8f808aef172c71e4099813215dc4a189d493431d048184943819600744a18799010616444ccc3930f0525ae773865b1de1250e06c80d701aa0094065813b1366032c00e80830b22036406b809501263e1c3bd878d0d9523e630288758ba616e22bbc0990aee1d94065801d01061644a61457781322ad44bb868f157a1da49f48385069a06041bd409d84fe579a04cc09d013215dc5568abd11c22ae4350896a8aef02742bb868f0d1225dc1c587652c02289c1d689f88aef2ad44f8838b075a287a04ec099128621d42bb80d7005e0a6406c809301223a5c735809d0e0659a41cc93dc813b035c0178299012a3a7c24e808f1c62024473580931d2e01ac7538671157a1b2c3c686e30ef6266452b88f9014202748d448f9812239ac08c811b1c8e061472c48758e7a21ce06c80d7012a024c9fa45778cea272c1db89f4848b074c1184031806200742094099928601ac04a808f010a024c04889ff134e24942bb8fa3048a395c7168e5b1cd2398c2cb84a307c211bc1808597073221d44398877105a1ff43ee92c50376026400982b48b4747242104577934e249406c803101aa032c04a808f003a024c0488577126623e42d18e331d5a278493d86050f1e4a0426c84171341278604980951d5a) (ReplayFast.packedGroup 6 0x24778849700f63bdc8888e2a904f14cc212426181c2098414843bf81121ec21bfce2b01e6080c07080db01aa455c77e83bf06fe0aac7738eef04ae42049e9836f06d60d9c33686791de61d2421e918b1df608847719359235e4f643fa91391de221ac3e08e7b00ee140c00488dd08423bdc24e935c86ff0efc71580f304060384032882706ce479c773803f052257f403a824f1dd61eec3df8ef306023a748ea84a31df608841bf8ee2904f38ac0798203104e3b9c01f922700ea3b8c3dd82210fd63bec0b585331de5209e71580f31de610f48c5807d1df61eec11087eb1ac90efe8ab8efd1c5603cc10180e11dda0f0c156832706ce4704424883f077e49f416290a71dd60e6477988271dc6462c1108efa864f38ac15683c305f603cc8408ee7007e0c9c1638eeb21e23bcc33686c3202e3bd28abce2b01e6455c77191e184423152889d113233357f40458eeaa31703cc10180cf01c210f429984a30fa64c8c18482fb06023bdc77e8eed1dd61c7c16d833aa2af0c241018e2b01123bcc33884a5087a1eb48ab82ab04ae3b9a8b5c70d0659455e08d8089040603843eb514f86ce0a428a3d18f1192001cb305143998638aa76cc2f71db23bb288ac25f2bfa38f468450af85f60c2485750d985ee0c0c857ceed1dfa0444255924aa0cf57f477550638a5e059477c820703463b92818c4ad1df534267708d071dca0824084830d003a0d9c03882930cda1da403f8083085234240d5933108b23bc477b8ef307ba125c2108867227246bc0b581651dc614cc08a8efb0072088432796551d5d3426084808308520c346838ee506ce0e240d2833f1df23424888871f1de23bcc77e83dd156a44ec57d4d098e0a341c7728ef71de603ec55a8ab1111e1fd203fceef00aa3bc40d28ef9088a014ca5c896b071201fc68483ad199940b603883730e9248ec09790f30a093fe624a83df08d938d677883dd1c693e8e1f0842090970da48c5882510d614bc7eb46f58cda1bd477b83111dd6022c1868eed062a3bf403382f51192203c07280e10f2a3bec30286090c523b941e182348deb0c44775808b061a3bb418a8efd00ce0bd407e849b0e1e1f7442586f48513084c03383691f0247348e3881f00260a227c0c00d001e4a9279ac2f5061a3ba412a83691dbf0a248cf940c9cd31c3c91a484181163bcc03580e901a6033c06880cb1dbe38ac08581071d5e3bdc7728eed092e1c4c17b82c70552441c1948841111e39a45588ef89dbf3bcc074803f087a0aac03c87bb23aa3b7c8498eec9dbf044477b8e8b021a3b94074808b0602019410488c89d1f04447474ed982223bdc7458ef3021a3b940848e2b040e01940888ef701d210dcb1587bf1d392a0e29385331505094610a820b1dc23b940c382511c553b5624c91149d9b005400b8167233e0a12763c86710d244e48c8816700260a12762c889110a46ecaba4eaf80da04240734eada64e5732755c43708763bdc3108ef89d53073c0e24ea784120bec4644e9d81160c048e6455f9d3a157c74fc1891ddd3a760c88eee9d2f063c0c3855f8abe3a3e77b8e8b892e3bca2afcee502f205d40378ef91d16032c068811102163bb471581b107860db41c4838d1dd20a845d38b9b0aba157c5cf84cb17293a2e0ba806f06ce3be460a8e2b03620db47748ef3017a031c249843b093a129477a8efd012a039c189830f1dd63bb412a82a1050639fe8cc807c9cfb3bbc1b68ee89cf748ec8b54e779dde39ce1b68ee09ce3084c3d94e6f81fa10ac4448e6b8e26299a734c207031e3b82732c7031df9398e60a8ee09cb7034406987029cb310cc6804abb831e3be2128ce4100d63bb407e82a7007e01e43dd88612356396477482f904a22aec1418efd06ce12c42578efb1dea4eecae982150422149c7708ab71dc539667208eed01fa0a9c01f80790f8620fc3dd88611cb219b472d8efd096212bc77d8ef52ba614cc2958ee11cc3062c77c4e5b9dda0a9c07e82fd0e1e4f6c19482c71dd5396691b8ef5095e08a477e49db84be095c77b849700d60b146838ee501f60bc43c8820113b52a0e0be8ee093b7097c775808b049e00cc4ed8301038a1f545418ee284c3095c13083629caf3bac7738eed05d60b1c1548b609cab50748888ef09c9f03dc03c4e4781fa1c4c2644e41886e10cc71581a11df1276e104821313b538f61b68eee9c6b19c4778896b085e2beca4786b09c6352340414e2d80f60a941558ee91ad342047734d65a35e3b8a6acc0690fba463c43b801708dd355e101820b040e3bec77084a90c42150c3024d4d850e206c8d580032cc1341e0cf8eee9a0b0c1c33b84a501fa1c3c55d8e2b1dde06940cf8ef91dca2ac444688bd917a1bd20cac677094a472440f8421002e0652680cef9198706947774abb81fa0c1c1508437210d276e77081871dc9234e1048ee490db000c00789da9047208c77045e9a58e0a12234d3db1dd508a617e80fd092e01ac21a8cc304522aec1568e2b1dde067c772820908d22bec00887dd109649a2234c2fd08d108a611482ad1c563bbc0cf83c31dc908a6338843505fa125c114842108d321a445e926884530bf407e8671086a125c0358011045210948e484688453004417e80fd092e01ac114846987664732114c0110e1e0bf407e8cc306520e8c3388435092e01ac6fe88d30d62)) (q (ReplayFast.packedGroup 6 0x3bdc962849d1de94b1638184d50d7e1d242a28604a54b1b0c7754c55804e00b400380e9077e039c2558ef68477009c01680071dfa08ec07483bf01ce3bdc2548c5484773bf49348ef31dde0bfc774867700d204ac7718089052e083c8e687bf23920634639823b1c550bfe71e92a4852f0bd4019829705fe0a42961cef70222042c7768e2b087a58b217fc3091dfa3bcc14b80c7022a00b4003836706aa4b0c33686790dfe4364aaf812f0a063b843038efb25324b743fa8ef510d61b0c4138eeb086a0bfc77b52c3852e0bd40198292a54b00cc148529182da44ecae95281886e3964715527da5ba3b8286cc6792b390bfe86c82ff1dd13a7e74f8ee4a4f7082c76a4edf860e14cc33b8edea4d31294779525784261efc03383bf1d3a3bac3dd886102c2003400a88c9060a0bec7748eed24d238ac92b93daa4d3097c68495fc88d3084c03383bf24c649a43dd87bf10c21fac0b280151de6125c46e8e9d0cda11a2934c3bf089e01da931c2130012001401f81651dce1fd49e9886b24af19b446e8ef2a487126c18491cca46b0a84ae052279de619c4913522d8dda2412913cef307ba125c2148421239222243858904a3b70c3c8ed520181e601da883c825235621ac3dd8421001201ea71ac303056d20f641e8d009bfb022c1639106907b042c2548ef31a0e3b940368007003a10e407392011dda03e471a831506263ba47758209078637f433a87b51042207c40a883d046a5814304870509bd38d6776810b1de63bf43869111198a3b9c1548e34a40301b4254810b000e00740738ef324960c3c77486750d0237f45d95143a90e107a732c00705ea0bf47578eec9bfb0a7c1518ee722323bb2358d1911f290f1e44784c4877f03dc07d83c6800f001c7794297860a3ba211dc07700121082003c23b1dd20a5c7708305000e3bdc10d8ee501f60efc7158437092e37f433b86b11df937f615287a68d63001c77b82971dc2086c77280fb043e3b8c044820304763ba4034830504463bec1df8e2b086e3b5438280e301c219b438143bf852e3b841df818f0d6123fe21592ca8d63001c77b82971dc2086c77282231df6184477c863f086614ac0bb8d5e877f001c77b8497052e3b8410f8ee30112080c11d8ee900d2086c77280fb060a47348e482231df6038c07084291daa1c1447f8ef90a561094961866d1cc90a5e0038ef7092e08ec77482030d623b9407d82970a663bec1108ee326b20c141b483be91ff10a422b92911de10a5e0038ef70d623b9424b80fb264638ac14b8d008d63001c77b849704763ba46838219043a38ac7718efb01ee14cc47f4297800e3bdc24b823b1dd214bc14b8ee51a0e08647158ee301ee23fa14bc52f000e3bdc219849701f6184c8a187f510d6223c453842515620986348856c800f08ec77480cf000e38ac6838ee5052e0a7c7778ee7034a33140c68ef904c23b8477988672272450a14bc0071c56341c77286b11df20a5c3fa8dfd1dc23bcc8a1c23b1dd20da455a4dfd800e235e60a8e2a8d63001c8a14297800e38ac11d8ee9222216940038e2b052e3bb443582612232235c778896b088a1ac4382960a84c3001c715823b1dd210a422c84551df23bcc77886751fae14ac29782611df50a5e0038e2b1a0e3b9411d8ee904060a8c17c80f9052e10a422c84551df23bcc778867507ba537c6fe84a3104a3bec4358223084614bc77045a58cea3bca14bc23b1dd20a8c0038e2b019e44446628ef112d6582c9288bb1085e3bca130c2231dc1001e11d8ee9054a16940798ee5043608647708ee306d2098496d9139000e1f0414b51c18e3e137a2d2c5a504763ba415282031de619d421e830529bd45ae32686c30cfd169611d8ee9054a02f42d291579df6128c7794e558f7601f22d2c23b1dd2080c2d24dfd818e08ec774867509460a1c77d822306d23b826b2c6c31de91696111947b1dc10f2607c80f5078f3b946838e2a86ff0bf48b542eb81ea585a14bc07b087a3bca130c21b04323594770423b847638f4130423b852e3b841bf823a852f330c1e4423b852e08ec8ab42cd8f2a3bf211dcee504323b8c14b80e301c2036c06a8dfd04ae097c7738eeb073208ec11f823917162b1c5bf85cb074a079c406880b0f16214c1668b53078e0baa1e4cd071df23b8413083671dca0a5c779852f156a1fb43f987f50ff2212443583c91df6153c251860f1caa16945ea43c984c20d9c6838ee5052e08849ac83c904be455a1e4c2211dc63bac1cc928d25aa2e1c11685f717150a5e14b8ee1182a0f2214bd1c1052d47863fa886b08490a5e07082910042033c1e480830852341c77295fd1dd6022c12b8ee704063bcc14b82a91dde3bb40d28ef90a5e478477b80fb092e0c0450f51e181c20a44afe82570e3e2aac37182f0852f3bcc07082910042033c1e4808308520a5c33682031dfa129477781a51df214bc21288672272059c8f09358a3830e14777518b86763bb21e4ce2b019e038415582ad1dce3bbc776908127960db4770837f1dca0f249e0833f05b6565a8abcef322ae038414881751dc2462c2998efb043a3b94661837ea317038414881751dc20d9c149866d040605ac3fa913910d61f046618e2b087a01ec0048422a2af03841498ef305220d9c33682031df210e40ba8ee10a5e05ac3fa913910d61f042118fd7084a) (q (ReplayFast.packedGroup 6 0x45405c83bf07923bdc776886d061e0c2c0b68efd1dd61fcc33b86b08b03058c0998ee9025e3b8414b811506263bac109836924b90a2633b828882c704cc77482cd1df63bcc0978ee1000e149c2978ef902c60efc1e482ff1dee3bb4072862110da0c3c18585ff1dfa3bac33b8f9528fa16020b1cef3025e3b842978ef90a4e04cc77482cd1df606547718115004e00b433c820702c63b94683862511f238ac46b8efd1dea19dc1f087ff24ca3bdc46e88672272418c77747ff81ca4ad233cc12f1dc2149c0998ee906d219e40978ee1052e04543d882cd1df606547718027005a001c0468ef5095a16bca7e80e68cf30b3477d81951dc6001c0728679011a3bd43ebc5af0c0d19e609786791dc104ce09982cd1df60c44775808b052e0c3477683c9025e3b8403382130fba21dc2c080e5022a001c92a88648b0306547718ef30b2a16bc90f8ef4826716041668efb05fe06547718133026204bc7708297022a00cc3eb8e2b1a0e3b9410387ff1dfa43641aa829906ce1ec23ffcef3025e00cc1488d0904523bb23ebc12f1dc20b3477d82ff052e045401987ff04261f5a47cc4b12569235e256912a8fff0b3477d81951dc600d40468ef50f5b12b437ac5af08f116061668efb05fe06547718ef3025e3b8414b8115004e00b401980071dee49942548ee501ce081c0858e2b0b02149c2978ef90c4217fc2d78ef5011a1f5a2c0c2cd1df606547718ef3025e3b8414b811510ca1f4c04684311dea3bc42d7860085ff009c016800701d20efc07384a91ded0b363ff8ee90066160416683c91dda0c3417f866d05250b367798115025e3b842c082150a660a5c8e38355059916063ff8ee90f5a3bb41e48367025e3b8410a85e1032a3b8c0998033052a0a442c086f48fff04bc770836911ae3bb477988f91dfa19dc3ff812f1dc208542998297022a0bfc7c091c68fff3bcc0978ee1022a0c2c77583690ffe4a6247cc8d71dda04bc77082151de614cc14b8115061e315447c48d7825e3b8410a8ef30a660a5c08a83c911ae3bf447cc35510c9235e1e4812f1dc208547798533052e207633b82a305050d56045808d1aca3baa141d33d292a109a0dec4a32ad906560ca83551dfa0a0c774812f1dc208340448ef3052e0454013802d000e0c3c62a81bd01ce044477b849706d21ec20dec3551dfa04bc770820d01123bcc0338297092612bc25884ab0fba3bd477d8ef710d60f842999281083d06560978ee105063ba41b48eed032a0f241418ee911ae3bcc0978ee1004e00b40038493092e039c77b810b273238ac46f8ee4832b0f241aa8efd05063ba409781b32b523b841068ef3052e045400380e506263bac1b48399032a235c0de84a3092e165477d8ef70c0e476427f91d286ab0a0c774812f1dc20d5477683c911f10d5648080e51de60a0c7748677025e3b841068115000e0c2c77582551e6a0e641b48edf0a4e14bc47d83551df63be440e83bf0ff23bdc52681bc92033bcc1418ee90cee04bc770890106d20bfa480c12f1dc20a0c77488f986d20d5647c8ef285ff3bcc0978ee1022a009c016800701d20efc0738ef70952129c77d92dd1de90a0e01982ff05060f245178eec850706cc17f835500660a0c46b43559de604bc013802d0066001c24984a509463bf477d83150532039c1aa81350a0613fca7e48f9894a235e0978ee10112083433cc115052e1ec217fc1b31de604bc7708027005a001c46b831518aa0bfc249849701ce3bdc9cc92c30222042c77287bb1dda1fac8d78367064d0bfe09781b311ae0c5462a86791dc208340448ef300ce0a5c08a8035003e009c0168033000e032489c82ff2532503477d85270962181c281955b0521235ead486b70cfa1d0c09a486d825e3b8401680070222492c1b48ee890531824302481b854a21b440d47ffa33e3e523d6c30d05ff00cc8a7428386ce0a520cac7ff109220b43fd881f04aa0da415a8283063e4a32097cef3025e065477e830f1dda0c5477482ff02563b8c1898eeb073209541e482971dde06347158c7300fa1eec8ea82ba85ff0a8446b41958f5a04bc0ca8eed061a3ba4034812b1dc60bfc044829724d21f5460a8eef18c638aa3d6c12b1dc604bc0ca8eed06163bac1cc830d1dd2095414b92c4832b3bcc0ca8ee90792305471584a5055a3bbc0958ee305fe022414b803306da0a543368c730f590656151926907920bfc034812b1dc6022414b91cd1de631fc0ca42ff8256083c771423b854a01f2097c2ff1dd201a40958ee301120a5c107823b18aa04bc24984b1095e1f747798efb1dea21dc2cb8900825f08ec62a812b1dc6083c17f8ee9011204bc0968297005a001c414866d1de6455c9638eeb11f21b0c77d8ef50946165c6ac52c7852e09541cc87b5103a4b168da82baa2af001c15182a51dda3abc71548f98d821b0c3a4876711f24b42414c02d004e001c073823b18aa04ac77182ff1dd204bc096915710524b1477a482984764b1c7798c5502563b8c0448297041e0bfc7748069025a04bc0168027000e039c8ab87dd10ee0f84034800708de165496887490d8220a2968c5450c0d4b1e11d8c5502563b8c0448297041e0bfc7748069025a04bc0168027000e039c8ab87dd10ee3bec9638ef50b2e11bc1f08ef2a58f3b8c962c0690d8620a64148eeaa2af455c0038ef3092e) (ReplayFast.packedGroup 6 0xb1c774867510d2034406980e90212042c8ab8eed1dee207c17c8497086a23e6436947929bd21a677982c71dd219d403f8efd003a341c772806d000e21a41aa8eed02c60c3c4698ef701ce3bd424b843509620f8477d8421222e24121aacee900fe3bf400e806d000e0a8c47c80e709560d5477b48f985463bcc33a807f1dfa341c77283131dd61ed489f890290d33bcc1638ee90cea01fc77e801d1a0e3b9403680070e0a20f4776871305463bdc255911101ce3bc4189842f1dd6330c1e18ef91746212c47c83d0907b3bcc03f8efd003a341c772806d000e058c18788d3067e3bdc0738ef507820efc24b843509620f8477d842104161844b0a8866858f3bcc03f8efd003a341c772806d000e0c549ed95492796082477580211dce0b1c0738083095610a477b89db107a1c14389918a907b341c772807f1dfa12ac77b84b11df618441df849301163bcc03584c91daa222c17b88151dda08d41e09582858f022c779806b01d204240858eed1dee0bdc16382a9092e53da03fc07f0bff19c4779407f80fe3bdc77984a522223bc421783dd084221a48c885ff107a3ba418388fb021601b400382871f2a0a8c14f8eeb1dda3b9c926830b05b6133419d483d92d6122c2ff8ef3094a01fc77b91111de210bc1ee842110d6042c035801d1a0e3b9400393db1dd60c0c10487dd07923bb4925830d27a61334149883d04e60cea4b5cef3094a01fc77b91111de210bc1ee8421239201ac375801d1a0e3b94036812f000e1a044b5805304ae00e4327867d1c7e1da477091e72bfa081c7768eeb07923a724b5c6eb0d0217fc77984a500fe3bdc8888ef1085e0f7421091c9021601ac6838ee500da001c77394b9107a4454aea8eed099a0f2438682a912de0824480c2fd239920f603f8ef7222225ac77385ff1de61294778842f07ba108443191b5021600740038eeb1cae094c925830d099a0cec1628e348bff01fc77b8ef322223bc42178cc31df2042c662896b107a3bec2958eef031a153c6b194b91ac101fe680807f09163bcc21a870b077e1294035801d1a0e3b945588889111e4724210842507c2149c295852f1dea3bec77085ff095a39943ee407f9de608a47768109086a1c2c1df84a50dd600746838ee5000e1a04925807f12023bc422b8ef9156222248e48421084a0f8429590311de9240677986eb0d0201fc00e800704523bb4084924b086a1c2c1df8d071dca208c91391c91df622242568a671de901fe1148eed0212020c03f8e3091f70da473148f9831a3b8246fce9702f9207e17c8497086a19d472388892392207c95e48ddac122232424c497040e10cc29788490022287a424c4331091234e257830f1d5d17fe77280070416081477d8ee3095a3ab42d785fe90db341c772861315752126103852f2285208e24b842b251d1bd66838ee5092e12c477d8e590c22391a1aacef31dd20be41df84931a0a3bf425784b11dea3bec94083550cea537a1aac20b042a3b947708d0706aa38ac37a95d28fff082c7724251862e3bf42588efb00d60efc249825704be3b9c77582f704a21c4c6fe46b1800e11a4925467995ca3aa47714469a0d2044477b82979dde0d9c1b684691dc1062606893cb1dce1f0c41f86791dc20db40c488d3052d19e63dd80d127963b9c3e1883f0fd6084c14b836702d614bc779429781d2034414b90f11d163bac9cc8f971dc9160601f80e9240201e477282a7021a3bb21d9cee10426208a1bfc0f31d3d0d562958e60859b3bcc0798ee51dc20b342978ef9064f068c77742cd9dc200741e48eed077e3bdc003807305fe3bcc21e80bd017202ec1668efb24ce12a40388ee922ae19d47668ec708410b36770807305fe3bcc21e80bd01720c9c166882700e219d47744327887a219c43591390f8a05ac25a8367000a38b217fce2b07923bb405e830f061a0c2c77e8ee91dd619cc15287b51de610f488342cd800e03a41df8ef7003a0f2477691db1dfa039c77984a705120f8477a429780ca43c452e8eeb1dce022c180803f23610a2621e8afa832b001c03887c3107e1eec032801d01ce492c18a8eed1dfa0f24156933b07660dfa0b6d6090f85058e08891da82673b94715816302663bb438f80bd018e01c477480dd019a124c1b490b91dce0cec172910f09b9058e00e800702c60c3c933413380e204ca0b1cee51c563bb405e80c511be3ba41e1816306ce05b43049253046a001440987bf1de610f4900416d86ce3b941e180c50926001c302860302da149c771816b0fe621249468eeb0d824fdc1b58eee82c738ac0b1832682db3a0c77a849d1de5058e18a813391be3ba2097c0351de60654771812f0926128c24e86791df504be0ca8ee3025e3b8414b8115004e00b400382cd1df6058c0b682891dfa0d5425880e702663bdc9cc92711dca38dc7764133826616047724133826605b41668efb05fe3bcc6838e411c561ac437ac86b0f8a01f2358cef31c820a2477e82cd1df6058c25881951dc600d4ae986798dea3bd2099c2891dfa04cc77482cd1df6009c01685811dca341cad58e2b05423bb22c0c16d05123bf41aa82cd1df60bfc0b1812f1dc20a5c08a9562851305b41668efb02c604bc77081331dd20bfc14b82891de505b60b181331dd23bcc0978ee1052e05b42c082891df905b6072816302663ba4779812f1dc2)))) (q (q (ReplayFast.packedGroup 6 0x1fc71588611dde31cc0c890812ba63be47738ef5054e585c0c4866d084a129477e884125490656251886100f203a403f8e2b00ca1094213843700224e643ff88c882d304bc003817d1cfa3bcc33a81691dda0be403f8e2b05423bcc097800702fa157c03c80e918fe1e9a0b4cef3025e001c0be855f06ce05a4774867500f203a403f8e2b060a0434772820902223bdc21b881a82d304bc0038e3d02f901e6779812f000e01e4062816904a2149c2af817c80f30654774867500f20be403f8e2b05420f2409780070f4e10ec77c828304520d9c1438ee102fa150c0c587ff1df50a1e141807f1c5601e40ca8ee905420be433a83c90f4e10ec77c8207064e3b92114c1951dd208a477b867500fe38ac03c82a105f20a1c8d587bb104a21ac14183c90f4e10ec77c80750012355c2138ee50a4e062c77082151df60aee25492b485070654774867500f20be403f8e2b05420f24097800702d20944293817d06ce3532128c16900de0a0c24e84a31dea094477d428380f2065477482f900fe38ac15083c90cea0a0a128c2291dee12a403f8e2b000e46fc12884291d561362128c079032a3ba417c807f1c560a841e490871dfa0c4c33a8eeb0f6a20948d5886b0f76108c004923482d308a477b8079032a3ba417c807f1c560a841e48ee11dde094433682bb1dfa10f41aa84a31df604cc16682a106d258ec41091ab22721eec0b4800524690b3629781a31df10aee03f8e2b00f206547748ee104523bdc17c82a10792001c84384a5103a10ec29385331df23bec310959284a301e40ca8ee905f201fc71582a1079201941288efd0cee1294245914684a301e40ca8ee905f201fc71582a1079219d421e91b31dea1b0c7758e7f0f6908a603c81951dd20be403f8e2b05420f2421b84972c25065612883151dfa01e40ca8ef704523bca0cac25100f201fc7158195055a0bd418a8efd06223bac21480e5079201fc71582cd1caa022c1e4807f1c56019400391d510ae23247538217041e3b941dc8efb1dc618a430182bb1d06165400b84a11de90b3618a92691df9065612883111dd60c5477e8079079201fc71582ad0e1a065441d8ee6858f4cac778419580f2094418a8efd0e1a01fc71582ad062201c40978257032a57947788449176a565c2ff8bb2832b095c03c807f1c560944188831505ea039406b8071025e3bd40ca932b1de2018401c83e90d9d0946038800704a23bdc8df8ef51de6094477b8071000e0b1c77d84a9003a039a163c2511dee01c403c807f1c56001c00e80e709563bf433882fd042e46ca128c07100f201fc7158007003a0ab422780e7058e3bcc1148efd04a212c425782991df63bd41b382171cee14cc94895d3000a21ac3e2823a858f3bcc336807f1c56113c03c83c904523bf42578ef5246e21ac3e2962c80f301e477642a9abfa479c178423b886e393a03cc07f1c5604bc003801d047619b419682a91dd21ac49e982c71dce00fc7798671087a3bf403c84af09621eec77a8efb10c2574c77785331ce62a0a154c5a5047708ec03f8e2b00e23ba4152806f059a0c141d9423b803a01fc715812f000e08ec15282ab1dd23b9c777924b23ce095c1b7836d09260dac1668e7b1de24c94779423b84760bfc34082ff04763bf400e807f1c56001c9258ef30d6e10f41838ef7094e12a477a8efb07c20a2443587c50552479c773803f00f50aa603f8e2b07c20a2443587c5087a00743b482a900f50c1e03f8e2b087a007409783bf060e3b9c8f382570ed239ec7788823008221ac3e28e4e85ff007403f8e2b05fe3ba435893d31dce0b1c779830780fe38ac21e803f092604bc003901700f23bd43dd84ad10c23bec21288271cee2a0a17fc23b1dfa007403f8e2b000e0c1c1bf80e705fe3bcc252835486ff0c1c03f8e2b09260b1c7798355887a1e9a163c07f1c560dfc166423b803a01fc715800702c60c3c77b80e7077e113c2578ef31dea48dc43587c5058e0cb480b803f1dce4f4c11d8ee8865b01fc71582a505563ba49e98ee6858f001c00e81631dee01fc71584af1dea3bcc91b886b0f8a12c477d844f077e08ec774867b00ee0aa603f8e2b025e0014020803f1de23b9c8f382571cf60d9c1b9927c847701fc11d8e2a80ff001c036801d00fe3bf4163866d05520cb4776830f107a1bf4073432d85520b1c3368ef300fe3bf400e8d071dca01b4097800707920cb477b84ab2222039c77882f5062a0c4c21783dd1dd23bac66182a3011609543da82091df2463c412884b10d63b84211852711bd0cb615482c70cda3bcc03f8efd003a01b40038497086a1c4c1aa831501ce12bc37a8ef511120f842d142a9858e19b4779807f1dfa0074036812f01a204240858eed1dee125c21a881f1dd219ec19682a91dce3bbc029908104ae0dac01c90d91cf60f6c1f58ef108423bd48e48e6e865b0424776810b1dee1c4c7798435092e341c772832d1dc221b435a432d82123bb40858ef70e263bcc21a84971a0e3b9419686b591ba391a196c2c702163bdc0848eed01d219b47798d071dca0bec1038435092e01ac196886111920044210432d840e1c4c21a849710722214468832d0652131c35a83c50dba4c3ca438424903f3bcc0858ef7086a125c0848eed01d2034c06882c70cda00746838ee522ae0be447c881e858f3bcc00e8d071dca) (q (ReplayFast.packedGroup 6 0x104a55cc42f15710df639f837c94bb514c85a49db8f3a276a498ca5d073515c61168930830715c40c191809a131b9c9814d078f420cd437296529a0b479448c4d018ec24efca11948319870c54840489989ca1d542b185c70ee22a6447788ed11ea224c44c88c7139650dc29c951b0c2a012c103813d01f61f949444c7f89ea054a639c15708121482637c74f26fd166e2e281b50b35318e1f893b498ab1764a3042f98f420be260ac4ab23812b961c2898902aa45da571d59b08ea039c2fd8abc95c30e9c05085d122060b6255dc7632c8e1d22541c6cd0d8e0c4c3814a5d8116475a529c633240529361cc906a93cf0e1c97b49db872227061ae87410efd13cead381a6830713cc9d081830a9925be1a690aa92d7125c263485f808e0fec42f80a4922b01ac29f4195832a19fa480c55d1231098e2aa826291f7115c20748f98f424d8a46fc4972645237610382308e331c7438c879291af235c571839d15c1235e1d1839f15ed23461d383a1182121b63a78f6890d307140e582210b65212e08080b2817b15a445088a310c2204c20f80c5017a08c2420c4a30c1e14ac20f96650ad120f643187bd083e02f403b483b8a16050a41cc4a708f1209e2238825ab9e473c9004821a54e465494b481f82324d4a40ec49f23f5206e11d849728791fbe0468914856b09543f782b48fff04a4a0347b5869a561ca7947a78dce515a37ac27923a11b3e09281c68d0b015c34246b5824a08640e346b18a06140488646798f3e4d8a2ffd5570e9116962be854c8b47316c63745818d9a157e257941680ff01fc7c7855f0d461a5c6f9455f9f1e37dc32b8f8f2a0d14fe55c84a50f65143637392e885570e849f7429f853e279c15586111d210aae82c82a51d290a7e4e082ab053e3a943088ea089431b7cb1e94212b2d11a62c887650f01108e37d92c887d3570caf34361869a0e140aa836087930e1497b43bf8c9e19f21c0c34d07010ece1a695e707060f4c1ea93d506f10dfe1d2839d15f90db604a84ad27590d563c683d2865b370c6ed43278ed20dea188c22129b50c1e39f874706f50bfeaa486c885f30ccc1e942cd8dce136a163c57327410a9e1a88149270d0a861d386dd28950a5e1d386dd01421744a2642878d4633b2142c7e5027d0a0e2ac826389ca0fe42e6850c84bf007c0a49122845309dc0af8362832b1d1439e83788313126410b88c882d303e448041338f1e0802097c30f0e3e0cf2063c0fb25e1030e18691e72bd60cda03fca5325823b246bc407980b655ea00bc703095e1b32003c00706ce05a477480171dc204bc03c807f23ce3b9c76c906680ff04cc7764007825e062403c81111dee05a47748007002e3b8403f8e2b025e031c06180e924c601d43dd925728d1001e03c80d301a2032c00391571dd1001e0978079019601fc715800705f642bc7768ef7052e06520c4c2fb1dd904ce17d812f825e3bcc00b8ee100f201fc24b84a509463bdc9cc8efd02663bea097c0171dc201e4074807f1c56084c097921b1dd104be00b8ee100fe38ac03c81891dda0434772812f23ce3b9c889819580fe38ac8f382ab1dcd0626097807f1c56062415382a1032a3b9c12b8ee8831301e4074807f1c56005c7708213031251ec7744189825e01fc7158189007e3b9c12b8079032303441484189802e3b84109807f1c56019403c80e9236204bc00b8ee100f203440458003001e3bac0c48ee704b206540c887bb235651b48408ee8832b01e4068807f1c560a841488ee8832301e4074807f00ea38aa0c4c12f002e3b8403f8e2b054e06247748369128106268cc812f802e3b84109807901d2033403f8e2b025e0d9c0b48ee90322022c046800d1dd63bd412f81951de2579477381891dee04441144189825e022c775825f011a3bd403c80cd2bca3b9c0068367002e3b8410980e900fe38ac0c4822984523bb2128c62511ad08a60b2919b2c2d06560c8800d00060d9c00b8ee1042601e4074807f1c56065477681111dee110c9eb8076832b064400680171dc2084c1b380171dc251a403f8e2b0f764caa0c8c367002e3b84109807901d201fc7158065119247343dd880f237606540c48191058e3bb20cac0171dc2084c03c807f1c5604bc0038ef7273204447728eed235e0f0c33c4191802e3b84109807f1c5601e407480cd019604bc0c48eed1dde0dac1b781911dce00fc153844f2465064612b8e7a831301fc14b8e2a82d3005c770821300f203a403f921b1c55005e00b81911dd1005e779818910c201e400b81111dee05a4293807f1c5610dc24b8675084906460c4886100f2005c0888ef702d2149c03f8e2b08d219b47798e8f2715062603c801702d201fc71581891dd211a43b381911df214fc13191ed031239f20c8c16900f201fc715801703123ba423487670f76044477b80e9019a032c097844d0b0256e47738ef123ce095c1b98e7a83131eec03f8e2b054a01e400b81111dee03a403f8e2b1de610dc03e40179de63bb40c48ee905f201fc71582a102d2149c0c887bb10c246ac0ca8675050a005c211419583221eec77681891dd20be40b4852700fe38ac21d8ef90cea150c0ca8efa832301fc7158eed03123ba4150807901d231fc03e41899de605a40bc8eed00f203a4068807f1c5606243dd96171ad106260b481791dda149c03c80e901a2) (ReplayFast.packedGroup 6 0x426c08680c320ee4c4c3f691930fce04f21b4cf8d1ea2010c7e787e3214e4e9483b80e106d2330c80a81d5022e4a6c8d74cc383fe4c5c1af47e39ea23e3423881ff211e1f8c3f3c1d5202a5774098835e8fc70b240778f8d00863f3c08b9246815b07fc02c8ee1015911c67c68fcf208607fc8bb836508e23d4472190bf1986069a238c04303ae1f9a0ffcf8d039e45dc0ff836520861f8c7e784711ea2010c3f3c0ed0fcd11c63f18fcf08e20d940ff8f8d198606aa3f1c1ff0fc632e677281f88fc707fc821820906be0d9423887470e8245dc77090d5031e054c85f87e3202a07ec3c785db07aa1dfcad382df05c6423c84d83990786331c65c8cbe8fc710a403681cd043e2adc0f88527216a151c03585f10b5e17e43c190bd05ea0234ae9849d2392569c8e682e301f2426a238c35f06a20d9412d81ff208645dc0e78f8d1d7e00f407982090fc61f9c7e78ee7124a07342eb820100b23b84aab808f03e2073497f90c1156e42d4251852720863afc07981bf262a579423890b101ce10c417a87d28fcf082408b813d232e1f841e187eb1dbd1f8e7c68ebf007a01bc02487e283ff07fc3f34ee19f1a0344081810101fe426c8218ebf007a3b840e7917706be1d1c3a09411240a41da770c10120863e3407f8ebf007a040c84d80e91dd23f3c98e9015023207441028ee09dd304048218f8d01fe3afc01e8103213603a406782071f1a045c1af9317202a0744770c3c3232d1f8e75f81cf0fce1f8c0799042998704dc8bb90d51d92045c22b90b1216a012c09e87e110c21fac55c90c32626330c83b4ec9839e3ada721ceb70aa6058472141ff9f1a073c8bb836506be061c7e781171d923d440ff8043058a04f43f087e50fd61f2c05180ef1dbf426c8f38ede9d93068485f81871f9e045c0338107198a10a41a8825b00a6073c036808f03d600e480a83db2b4e0b7c8478ec92162579485e90b50a5e574c89d8d589d93022402590650fc21fdc3d28ee904aa41da722c4311d911f9e75f87e71f1a00f41af835106ca096c8bb81cf00de3b9c55b81eb0316149c7a890bf1c8a398c3dd87bd10c2464c41d90b12bca3b8485e47e79f1a3afc01e9177039e3f3c08b87e7027a40543f087eb0fee3ba48ff90769dd357f496a908e8fcf3e3401e81cf022e04f43f387c103d63d447718e629dcf45dc492806f1f1a405408c8089007a01941af835106ca096c0e7813d0fc23b9c07480eb01ea3d4484d805905c6030c9d3803920ee423c1ed93e69dcf3e3401e81cf202a046409e87e70f8201dc771c43d21691f8e75f8f8d1f9e045c3f14ee1aba642d20ffc35f06a20d9477181ff1dce3e347a8804304b61d140e781171dd2410c10080ed040e175c770919726a2426c1e091a09dd30244029806d039e09fc939824128a23b8419c909a83ff3d447c681f903fe061c3c8878f1f9e073c1208ee12136454490683389dc73d441b281cf1f1a3ba477181f9030e3f3a774cf511f1a073c1b28ee31dcf3f3c0c38ee5a83e0732771d11921363b8608b80ef008604f43f087e50fd61f2c05182c9211e429c76fd31320ed39ee1b2835f06a210a40a1850704f23e3476f8ebf031e42fc2858e7a9dbf0d7c1b283510852050c2838279216a10c473dc40f2161391621d90b482873e3416284291cf63afc01e8e45028605040e7811702323f3c98e90149c8b0b142148e7b1d7e00f43f287e70f961f0476f90431c8a3d4407580a3039e0754aee90149c8b0b142148e7b1d7e0b8c84d82ad1c893b7e3f387c10fca1f2c16284291cf63afc01e80f3253a01d47a882e3055a426a73dd0d51d563d44821929d03ae010cb0e87ca82531d241af81291cf53b6604582f723993b5608884de9d9b1e443c695009d934b2c020965e9d8f022c0438f409d5f39dc92795d284f71ba413d827324e519fe3a087450cfd312e7578d9d0dba312a757c6db0db230ca4c2c6db0db22612756c6d511d10fce2f283f29d57041c6624ea996361a645654ea5895e11e213dc27b0cc53a86380932884f74dac13d866a9d2f3a5c4094e9f9aaa153274ace9524553a5e8dd8d589d2b0eb474a4e899d1206347d84e95876e2bb2681c0eb255132e62b18cb89993332481d870d209d3326389870b207d0c165e086d317890c06182830120d5152627d8637263a152214cd0f105320c549cd48698e8215322dcc8690b71055e68183ad1991051e0a381570071091610282448b4b1d9c2d24e91840a567a413c041104d212607d88489d1f081c0b54ab181f62ac2745c75b291139fe04596429cfb03d4b1647cf841e1f3a73bc49d28b539ce23d8ff898e7161c6394c158222305262ac7a318a91e9e3d087a688d30e3423448ff892e23fa1dfc767077d39be16f91689ccb014c93548d3812a234a097c111025d398e075960c9cc300ecb1c4e598ae645ba72bc52b2bb139560e895d09c9f01c4aea46b583d21ad2720c6e125c938fe36f963c9c7b021cb0341cd843e073271bc105266d38c603695b69c5b068caa04e2b8e9e4f1239dc74f0e7537f636f955c9be71b5c7fb48cf8db2233a1f9c5c707e5376e36f90ee9ad317249b6435386a652a26b3c6a3282535766ae85e71acd359608093369237040448d43118b5e0c426b0c05d22d9091607682449ab30834b124d57859258a23edc06704261f6a6a6c05b07ca))) (q (ReplayFast.packedGroup 6 0x116c4148199028a05442cf8ce30072084c1ed86851dce20ec48a8fb2907738f47e98cdd1dca3f0a414c257018614fc0368e6b23ce1ecc029829101ae223445e82f52bfa19ec3368329085201cc0d58393192a330c104882919ba3fc47ee8f7b0a160f0c6928d270d562e62414cfc71f823dcc414804b10c6464c764883a99bb03e41e1870d144a54b46988d250ab23b7a661c209198532560d58e891f4e3dc47d98fab0e1a142c64a8d2507523372661ccc31f663ef47888fcb1ef6010c0eb82c9078639e2661ceef1dce24547768fd51f863edc7bb8f090786012c0eb8cc29ddb3bb477283dd1f813bbe04580871e053bb6252806b1dca05a4004801507ba1f947838f7503ae04f248acfa51f5a3eac04589149dcf3b9c7d380ef1e013b9e07c80ed1e093b9603584a523953b7e7f089151fb119ee18a867b1c864202735c25703360694738432984ae0ca422c819b034a39ac738c35f27d252ec35b4e6b84ae28bcaa487288653030c12b805300da39ac194948128a249ac73895e3208139c644694330e3e0362194c2571ce214fc8f38291062a0ca229fc7691c850ca60618e71294239ac35b832900a649ac52886e704ae4a2c26684cf085201cc03680d9026a22f4afe829105de038417a8eb70c0a477429f8ede9dc3142c4204edf962a3a22738c0c304ae014c517904127b60e1487f95a11a573adca2893ed24d514fe69582090a7e1e547dd4d2b9fca3fc47e58ff30a56183c1e18d2a8a7f14fc3ca8fe28a7f022c03587951f923f6c07c853e9cd7030c22d4e43869a485a6d5d04103024fa2522c50b00960ffa4a7c3c31f7d22f687995f88a071d24280c5030a0122362d284fd27911406280803890eb158c5e843eb87d6561a414cfcb1f862ae47e040c3a222095c0618a2f20824f6caa484690e524e6cb1846078d322e92195c3c3065516e62ac856317a9030e06182a98ed221d49f48359242d04d63b482570cfa193c57240c3803a014c12b806d05220c5409a95e51d464e5c0614135917a095c148831510ea04d2061c25705220c5435b88bd065257f4029926b10ea115c03690f727f2479c336801d05523b7c01c83db23ce095c02987b32bfa49ac8888291062a1ca407280e110ea020400e8457085201b401c84010186054496b81c527fe181c2dc8605105233247728dab215242948078a45213d20a6774894320a2438c812859706590aa602987b3058a4444394845700da43dc9fc82f501ca0384336801d026a00e41ed840105511ece1c783d08653067c8d642a9905210a472187b31286182430381c5039e0ca44468fa7055240e2446c0fb0992222444591c9102a108495382071f850ca641480fd1c8e223441f83291dce2c6209ac6b701c201b487b8457028a04d48d3815312d2072245ec25705220c54afe939a9053125c24d849521ad1ece3d99053209640f48248fb1093602347d180fd00d639c23d9c7b3093620a47f48fe1011a3e8c035894e9053126c07d8067040e20a48509095117a4f32414c067105239ac84b4829840e019c07d808b1d3a49ecb1b91c9111e3e8c264882921c91ece07d8ff12132437c873820900ce022c24b87b31f45390e66487130e16390c8564edf828a030a721c7130e163f2c42490a290eb095c0c08ede8c0f4c6c43a860696d755345b54ce3a24e11a482042a98a5e338a061ce4301863b8422b911104ae01b413c93e923ce0a4482090f7062a169439486b706be459c0cf8faf209a411c664852f1ba22f6c3528dd681873b8488880c3070a0aa2775cbfb16ce0c8c5d340c38102030cad38ee108ae4444afe8eeb033e0aa2775d0371e5a06ac81d82c9071e2c5a721cee108ae095c1128eeb1cca197c3308e432bfa0a4418a86c89dd74fa412b95fd0522410418a96509b570f0c774870d1fde43ac86d852f1b553ba66a195031a953b9e352952c9dcb3f7c7dc8fc51fde01ac57d808b041212948e481689dc3095c76fc18d22ee0d7c1489041062a1ada73dc04303aa4e42735c08d129e3e8a734c49b0e1e1322721c385035536ae1e18b9b1a661aac6984cc3859239e2193d3d303020c9a57bc6471d422a0a28ac515225d09262e494988227092408949439b5637c46eb85551b81106e20d89428fcf1b8c32a82bf0d91084e109820f04123e723f1c5030269110607e84411cd51f3e04990848c6f0224917454b8a5a35620c8c191010511c60e185fb0c6d0da602a8416856b13ec2a542558dbe1c9a0ffd4430b9e173459340ad893639a2034cf8d03fe0aa498e901500de45dc1b2835f124a096c1a880ad213646dc9d391e71ea2423c83b804303aa095403482b507b600e403090b107ba42d215ac11901124922056c3651f1a07fc154931d202a046404482fb041e0ad40568f510086075407787cf211e429c9d29077062601a4861813d0fc2232425290b4856b0d940ff82a91f1a39ec98e9015041e0c5c08c82b51d7e061c82183d103a203e41e18af7232e0e64021908f05be3d4215ac119007a03d447b807720861ef48c9813d03aa3d440809444855307fc23882a9020251141b242a986ca3e347a8804308e23f3c08b81ff06d20b141af83512bba40540ea82a9213603bc92342a988e207fc1b4835f06a2577480a9177058a3f3c17282db0552423c15a907686d33e347a8804308e23f3c08b81ff06d2) (q (ReplayFast.packedGroup 6 0x27c457f8a8716d6037c06d806d004e065c0d1835f038a1d1c30285b514f23b0a172c8bd01ba033400d92fd079e0b9419d892f26152a1e57f89f10c4e01b445e838f1d81189e5398626931727c457f80df01b6181411288bd00de01b44c5838f034d262e11289f118ca0674846898b1516262c038806d22f2548c3558721150d319645e806f00da589a630c5cb2299280e03783ca86fb22f4038806f07120df450149f198c2319445e838f25fa27c2632c8bd00e201b41c7952298c322f406e80cd0f1a1b7c371833b071e0f4a606c3a10b352dae45e838f13ad2da637186c895ff2bfc580c38f11792bfe2c68a7a93af22f4037806d0482275a555c58f14f722f4037806d049606ba536ca73286d29ae24b841e9473165423c4a2f8b2a06e24cec15d0a4922f64ce8385117928a62ae8d049443161c50fd15d0e8e4d9250dc0b900ed282e8cd8d58940701bc2be95a28c63161c0ac8630933b50bc45ec8bd076226724f8c06f00da15f40d749d782a2069a4e7c20b0461262e037806d1cba14cc75e492994da262c345827914d51ee62b78137009201bc03681af02a2154c2bc89291472173c48c87b9139527162e79524928f275c82e48bd938a22f406e80cd00e201b44a3833f2a4527164a389cf144201c44e288bd00da548cac795470d4a286a4ebc67720bd273e3369519138b280c5148799117a447c505877c9347056486848bd870a268c1db89d68f230e7c1d08ae889e71b442794517938a22f48ad83510e8e27c40ac9355071e145c2918061007213dc9854517938a0a1c0ac915b0e8e1d043a289f126aa1e442ea85170cc609fc01189ce9427284c50f8df50d4e35da50fc69b0d1e35ca509cbb717ea1a345fc49cf89e611e425780e505861b224e2c159071e4d548ad874114f60a1c2c3827905f2064235bc7450e821d1c34194d50d6d22f60ac89c4850f05641c791770c62273c143463180da18c2143c15926aa456c3a3852100c20e3c1a8874114f627c445e8039080a0a1c0c849dd80c24c2a279c6c70d9a0c4cb10428780c20be413f4143871e2a4c8ad874702b2050c29187910e8a198c8ad8747028657e43a08a7b09e6084c35186af1719050e1c7815922ee284c8ad874114f64d541a8874713e20184143827913ba10040a184f399f22e4c3538cd082870e3c0ac935513e245dc8ad87470e820d445098061050e277420082790286084e5c086a51999050e109838f02b24d544f8917722b61d1c3a083511426018414389dd080209e4283856709e61d5c3b888f5118e1a8c66b84bb2a8a050c112918909ad13ce3518c60850f05649aa806104260e3c8bb8a1322b61d041a8874713e213cc14389dd807201244ee428782b24d5403083f122b61d0453d8401080a335c1438c0f199a33e425d8b010e9649da4eec0391c6201bc4ee8587035913ce0ac935513e2018491e428782b20e3c8bb85dd22be448c1208201156e13ca109c9f1042605649aa838f22b61d1c1a884b722ee284c0308039080a33b445e8ccb0e8229ec3518cf284270e3c8ad874702b212dc8bb8a130e8229ec67988bd1996084c9ad828684270e3c25b815926aa456c3a39177142622f46658a1f04260d443c88039247a56946764a1f84fa09dc030805919aa33b4606963f07ea2bfc0508f4c917b31cc4c48401117927c61a7915a8ef7101c2c2877b0f1a1e3c9c045258bba14924a7c73d0e7e16148a549258c96095c332491588fa236a446c051010516ae048935e85530d8404141918322541476b8d710d5e2fca0c8c1911af258bc5fd41919d9e3b5c3508bb68187095c02980c30322020c06882a9279510be21789f0877f433c21a90ca86e7437421a90e8864f0dcc0bc850320590a467ad90d308fe43220d2ca1f0022450a0c6c5af23050586043808d1e3d04d604491c281b316ac2568d5481ab47840b340c381b203540d280c30332223467181351c82399209ac2792c6103660d28257018603548208199031a0584ad0815127b628bc0298d2a81ab01b41df80d901aa038484086f702690366029829124d60efc37381a501860544040888d01b2116c2668e4f24963adc17740d9834a014c148926b03320efc1ac80d701b20c9c84043bf831a058429f81a5033222340c98ce323ce0f441df4291834a030c0cc888d03264ed4a5082790f1a2aac1ec82912942338c1df488d8336069233dc4a5084906960d2867a90771fb442d83fc90530c7c1928c508d0b1d343a78dbc814f125423e84c523e6029a303c70b01f249ea18ac6e724710a460c681610a7d084e8798522834b084c12b80c3033e06340b0805300da06941c2838f0726479c148918501ae039444688bd062a181ca5084cf0c0a54b43428b190d4a2daa342cc5b162a26cc2f390508c0f084c1c28393071e0efe1df952d0c0e1aac5b54607875a0ec43558b68877f1f641d683b118c90ca61ee8ee4862b030c10981a508b506f604481bc8427095c738418d84ae014c0368213030206346d5835f025a0d3414889251312038418a83bf02f9084e12b8329042628bc820954908d21a140c981991fa60f4441486071f7d20a64a78fa88d0b084c33dd3e92081181e3868d470c0e352a109c67b0426067c0c986b706bd084e036805304ae030c29f829101ae223445e82f501c257f48f3867b1cd619b419484290f66) (ReplayFast.packedGroup 6 0x161c4b48bc517ca1b644d445a58b4a02722fac3ad172116962ae87550b961a9434e874b0ee2271447786592bd22e4225bc09d0d4a1a7487f8ada851f179c44c409d8ede58c43b7809d129a06440bc801d0b4a1d0ca018da50bee17d414780e7096e0204ada4a798dba2b824a6c94d013a0e24549494d94f258d43558bd714fa1aac87f809d0ede1d2c0c8894d0f4600741c4824b0b1a2f0436a81950c762f8427685ed181a2e3231dc5d30c8218ec2f984b6832b0a3c0ca83d086f31da41bc4a8b8b1a13d486890cd06a62a062008146832b1da4187819494e70f8477249d7851a369204ed0ff01391c1e2f3874b0e0d1ffe2e485c71afd1c4628087b48e0f578446c87110e0e52c204ec7ff14e6145c53c89d7161a0d3404e49d78d2235041d68f92813b1da4326809d0e9213d44eb47ff95021ffc5398a8b0d5657ac09b8b61179a2e341cf86d726dd2a2eb358cf7168e36ec62487530ac60aac543c6dd1b351ffe5408a73003a0d34af383e92bd658d44a682710ed219343ff850313ad2a0653c8a7d8d5629ee5d083ad171929e667b83ad1a85275e53c86ab171a2f5c4eb8be094f333dc6e889d71bc113861a693e9070a13841ae4a739bd61aac5f4494d968e1aac56b47ff8ffe527a27ec4fd129929061098a4094db174c9a0421394da0edc1094a6d99021a945b64a4b88ee1b1a524cd5d0bca17b46af4a41990a0edc6684a35abfa1a02501c7a31ea527ee13589f3826e4d524f8c6ff0e02039a3bbc77718d21ddc1db8cb493bb01841e749d7836a4d2a4e8c385136126d634c8d6e936305648bb49a989da30322c1c0d1223509362c1824c93170bdc835498980420b0a4b9c271079d25be2ee815d05ca14947c8806127e125b66b5855d1ac50d5e1ab89dc864f040c059401b80360c9a3e7c01b0f9d16ae00d85aa8a07006c28145018036140228bc01b0a2d258e00d8d608253006c09441478036051a13dc01b04f5256600d8ae292ab006c57246f580361bd2358c01b0d610db600d836c8fff006c3ff495180363a8a4a6c01b29e917fe00d85fe8f6b006c3da44238036108a49ec01b237d01e600d8078925b006caf241638036058a494c01b2ab5247600d936a8f07006c3c14917803646f2485c01b131122f600d95aa847f006c11f4869803655ea418c01b2b291ee600d93b88f13006c4b7475f8036555a39ac01b2aa11a1e00d94f88c63006c9374627803649ca2b7c01b2499144e00d93ae89d7006c99c44e980364d0a198c01b0661138600d890a8997006c88640e78036039a25bc01b099500e600d8038879f006c87943bd803643da1bec9b5160a0e9c609433da7521cd49f742d98c9a1a1a152d17529ae458a143c5e10b35050e352868b1765037601994d8819b5634081833c80e3006c28095ef007101be00d928480db21dc23740498036056caac402b8f3e515200dc8bd00360e4400d8aab0056164445e915900361d7c55284b68057006c89488bc80530f741fd402789ca31ba00dc02712e622f41c7801b050e29ec25b806d004e25542b1802900e2438476d4029917a0a1c1c789d714f612dca32806d08c612cc037401b8056009c45e80dd019a154c1c789d700922bfc318857d096e51944aa8959123a13943aa801b00520cec06fc2790dd226aa014c8bd00560c5c01383330dca24f44a889ab074e1b74050826b05b24d14418401b917a0e3c4eb8027123a1d2c015801b0052258c34e896d066624f413f83a70db64d5409b937e80e3009c4a6402b804e552c45e838f004e00ac4b98071096e12cc4eb86310f1225542b1806f0afa25643aa84e10bce1852037c06f00da11840d681af07e204dc112851280e32bfc024402b80da0124015858d08c500ae036804908c622f41c780490afa009c4ac804900e20fc42a984b7004e22f44eb85870f1225545368893118600ac4a880db12da179c84140db8f423d5a015c02b0036105a038c04900da117a031c74710d10126aa58027804e29240248071004e22f41258a3516021ee2024c071004e22f4037806d096e01242938a730b26240451a88ef0b8e1394449850f026e0e3c0d64049804e526c0388027117a012406d84b72a8622f41c790f511de224c3ab8a350b8e012448b806f00c6037c28784e309d613a40a185e1229a2a64261849b01f60eec1de924310ca472420f8fcc8287012403785510ece1a6452040df946a04dc2b7822515321784501835e80e3009c45e804900e2036e9ab89a880e322f41db8142804f22f49ab80db117a0e3c1be857d125a009c3c78aff096e037c30283d5032e0d7c3a0874500e2179c152407180e21a643418a80854b22f41c7807100da41ec1528ec286fb22f41c7863115fe0f3c313837d125224b64e883b713f524a657f88bd071e18c41e7862706fa01bc83f84b70ac622f41c789d7125a0334038801b28621d043b391e3136202bc5258f37014224a21e7c8bd071e01c40369079054a3b02013cb010c62009a172c15d26ca1d1c28f402795fe036c0388b6b13e2189c01383cf055a0a941729061034641ba172c07100da27e4a919079032e0b921e7c8bd071e009c4f88c6501b62bfc06f8605054a01c481780f320e601bc7da806d13e629f483d84531516128c83886992649009e01389f115fe12dc45e80df01b601b4302838f1d023b0c308898a804f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d543ab8c9a98ab06c409181ae984705641b14c1b8ab23262609c0c30d01303e1c782f896af05141b14a7b96ae29ea545cdc715152ec63a2834f06a22e8e3139450968f2d1c5c6868b171d2d1e352869919e91ffe3ff8d92968b2d141d38c4691af235c34586a517452c065d8876f168e2c02606c59f06bd2c06a738b0088031024200875e964b2c9464485cd19252c962e485c7190d056e1ae836502b61d7a2e7c0490ebe0d7a27bc241227910363b784f70d4a1032124c249177e172c566440d881a45142e88b2c881b173c2e68b24847b08f420649af87f249da39bc159284d1ba600d92230d4a2c621ded4c107791a5e1c789ae8cbb1cdc32e44f78dd2173c34b437d8ece508a176c37d05d90b962ee815d09ee0b9428f84f9099530265d283a917212fde00d8b18813302647284beba8d63b8c75f42c7828e0b1a5d7c6b706b92eb61218ecd2aaa4c9a5c0c3a1073e2b0a5abc39d0746303a595c76f0d4629024a6c6b723c50cc63d0833107a5084e10986af0d46253458dc3b716ed0cc61ea8239066124260cb819d07a921d609195a0861b4f6c186470780b2017410046f5847e08022dcc5cb0e0d04a62e489091d15027604e8db50b92360204ec5c71b29006e04e86e1025202741e4827d04ea006c2dc801d0d0600d44aa4129813a1b8404e86450cc61da41e48275069a00741c281288dd32ee42e88ace8d2f1734566464b8dd254da31ec699189918c6318863d0d222e045f5463d90ea2fb2318c6ab0d3237bc2b18dbe861b0a4c18682ec8be7034497d45b98b721dbc7aa8bb50d3235d22dcc6af0d521a5c5fb45658b7218c2261c01d06d72bfc1e4428789563e2a0a6d3c322a6137200dc09d00363fac72084030ac9006e00d809d0dca007459585d92b4a0a1c0a68273028e1bd20a6c01b0f3e0274372836b0e4a1bac906872f003a2cacad285d9029a454431e86410bc2154c261440d8be618f2143c01f081a0a1c604436b803602740a584b30dca2cacad285d9003a0dac58d83f10cc61d0c32581470a452c6e3a58b1b1d522eb493b8c2316ad2eb65d486991aa10a1ead2801d0cc61d0c39e828686d71b94ad2801d0ed25284a5b864500c20daa595cb2b013a09e4595809d0dca19ac332953f0e8a017c9c34b2baafa027258dc74b0d5e1a5c5b18ad924ee2f0a1b0c5630ab2361200dc09d06c2006a17fd3db05fd1a0e00e8b1a86c31b9400e838506c209f413a868328a2100c4854361870a19941b086829637189c48e86629543101ca574a818df2505a4b6c69919dd1a0e00e95a102e224722b2c01d15fd0e26061942282eb5094595401b803602740a5838902ea2a048b786830ea61dc447a88c70aca25b460d45659cb21592540c7530aa615cc3b8856511ea306c463896d92da1a646b58d6315422c6a4b6cacb175a2a845d746838d062a0434c896c95032eb42ae8bae8d07159c34145658ea61abc34b868315022f6456c85e718c105d61c2817486fb51141774175813a0074609817102ea247413e836082eb45dc04e86e50cca1dbc00d8389181a304c13c834d28a237340ba81790aca00740c0817f02520dd41be9523208a54e21bec6e50cca09ac98085652b06181486383170ea6052c3a5871f1db64ae41be8c1b055e315434c8d6b109e2c6a62acb5715960a5c5d44c1b9a162e52609c76f013a006c1c486e5181a052cad094510cca37341bb82930186160c0d74c0d8b260d349ba414dabce57ac0a684ca95031abc34b868309762f0a1c4c01b013a2a041c487a123d257aa540c3892bce09d45408376981300743358665081a247257fc27512a92a862f38ed2950355249e98afe8d071abc34b8bea80371dbc04e86e5294252dcaf180610c8a1da400e801b2b4a0dae341828d1541006e03086450ed200746e684112756164ca1180c31b5a449400d836b035929ee60d839f1981193e2c389691502433204ec64f013a29ec34586a5171e0eb45d14a7b94f61a646a083ad19e92f961d68ba0968f158c5a38db897631a2c35294e71703158c5e748d79a821a645d046fd91ae1bf41d083a718112dae01b802304fd2d1e34c8bcc96032c045f4409d813a0e243d082f90706579caf58b0d87aa57ec582c17f06ed2c0634c8de8936b00dc16141439ace050c6b389b517612bfe3d083550e4d2b960d581af00a2503a4a6c94d17012b8e1a691f49467565c37b8a3314a2429a570c5c70b9a2efa555c0cf29a525ce36f86f70e4908a61148972954b13d43a44aa1879e24a254cc4cd09a6039a549caa112192a2e6d38db08c632f242ae8bca8a3b1474318464f8c9e1bdc04e464f8ed21a04327867c94fb0d7c0c2837a8c9f0a3400e864f12a925363518b8c8dfb0e9446b463b8092080228ec51d0a3d12de3a985bf0bca4532143c9630a45065637e8680813b578c3b79631013a1a7425b86a50ede06445ed894d0f461a9434e801d07121634125938f032a18ec56d8b91178a2f941d086d90ba213b41438bd10ab2524a143cb91271e2b6c1d0874b050e31524a6c76f013a1a7477486a517b6064425b874b003a43fc56d8a7d17a22a2c0ac8be5172217b44a64a7d89ca1a7435290ff15b6173c2ac83a529262f124d4c12503951696258830f01cd12de3b78191096e0274352869d0e962fb45ed85a517a2161c0ac8b9112d225342f18be4929b) (ReplayFast.packedGroup 6 0x254662b83ad18d5148e439852288373a543bb85a3083628b206bc06f01ae024c365486d92f614042da46b9846e02c406791828a1325445438df6897b239443693a9119a142206bc06f0d821ae406b84bc953f194c3c845a38b460edc62d8cba885f0e9457443bfa94a10bc1df43ef88ee0fba543c6d30db2368a519d52f075a0ec462c479da1da1e724eac5890a3e1e3c3bf49ab874e0e8c58849518daa1b4c6ce48738e8621cc1e748d18b9636223c8c6df1bfa1b1a36dc9d514ee2aa42aa8a8e8d2f4e9c6b046398586005a2fcc2152031153658283d0897b194c36591350e050f6623a931e85db0fe46e0406980d21b5c36a86d3185901a60348a87189101a636c86db186100be1c7802f00d2014c0418eab19b901a6671802f805e43fc034402f80d20e3c9bc8069071e0bb417c802f04f254d2017c02f22b2145c26b8a9e8683056c13882770b9d0bb60348241071e0f4400c8069071e0bb43dc802302a254d40d3834119710bb61768069071e18e2176c2ed2b0201a2176c069298e0f64176835906ae1d041c78e111aad0f66abc80699e4601a21d9cf8513b90cd63c888d116050bb6a598ed480d301a4af1802e80d300bc8ac8335071e01a41ec952080d30e3c1d98069066a00bc1768645129a01741ac827504f24f7c27e42ed8a2e2904207833509ae342a034c33509ae0e3c1768365097a4104a918069146512f61c782ed07671adc1af42ed866a0bb41c783b32082548c26b8beb14650f6626b8bea87670e3c017835d0e8e1d040c889ab0f1a0ecc1ec42ed866a135c1c7802f028a05545d78359097a024c065801905da09e43c68a4107b2065c76d44bd8ece2544a6084fc8767065c0bf854c80d312f40344335805e45643d0802f066a1dac1d943358d2e1e841c783d50a2e0cd40178c0d0bf22eca606cc0d06be1d1c3a091ea981b05fc0cb854e8d2f1a5c1c7833300320cc25d9c5df125e2a7e520840f01310cd634b8335071e00bca058bb309b2553c25385170bbe303454f4bbfa70e09e43a2964897671c8426b4a49874e0284ab2441580c2105251acecb259e51d2519cbb717661a445da49dd8c9a13f24edc6df0e5d13f69bd84fd007122fe08b88be897b12f425d84c1178912f65f684bd177d18e612083d0806318e420780312542057450f89dd0a3d1e766bc8d53097e35b231cc5dd081d00be28b802e88631bdc51a959685b31bdc16c437384da29e2036c06d0fb90cb65248e9884974f4c1e942478c7210c206fc0df0ce619d485d40dfa0e619c483e402f805e037c3d0838f1a85037e017838f19c61e741c78cd700a633143c787a30196042c55585930aae064413a890b006a01c44ed8373065a1aa46e2402f81be00bc8f18d511fd61d045198142805f037c125814502aa0e3c36f8d5d048e08e417c8d2b005e108a6aed57f01bd34ae36580931d6a01bcac440df81be34ac7f581909a57037c6a84a49a0e610dc83b4017802e1b2206fc38f01bd276e52490c481bf24246af9667047234ac02e81451aba037c13a8e4113b64ae4882831386260b0a6afc7b312124e9c6af81909ac31b2c31a80170ca644d26afc6470dc24c0495c4d5d92120642365c6c90d9602540374d5781322902155c6d7055535461c8966f1c21092e1c787a106be1d04733913d0472092c2c98d2a9a87335c6714d2ba2ee34aa6a0c0ed23450b2e82a8f37059641aa3cec38f0f390d5607280d306760d52695d5af03591056a78841489db0e842764d0b871e2972682d1e707a5338e1b280510326020c66ec1090f65276e49683e504ea10523cec79d13b6335e75593ea99a700f401d800698a703cc11a49db93b6066c1b243bd8e861cfc1de45ed9ba617b46f14a5d94ba314ca398ebe865b370c1964431886242ca637c4bb1b450cb66e585ed0659314ea24842b1d752cde08784dc92131e741c791291c221d04484835e88633b0421890b694df13945378c6e964717242e185d1166d2bb62e285c316452bae5758c5295bf2b7c576461b8ac6186a668d0d51d31303698b8c0c999b35f42ae8d7a998703dc03b4c998b92334a49bc2791ff64d6c1ae840308161d7a153caa3269a24da13dcffb054e09ea575c3a5073a2baa56fc3a507462b7a632cc651641284e0758c98847b174c11e41438286284a660c0f11cf52ffe07e8e68965303ac6ab493381f62ffa46fc0fb1651193e07988de85cb4ff417245159266193a1f3c3e70a29058604481608d0b1d2c34245818b021b2265ac0652361257e032895e83071d8c0c147ef80d61fba150c5d10541326e0338ec4815b0bf40564a27841e289a64cc04725d922de10888b692b313ec4ac481b886e206a64ac0f91d4d031e10580c697ff125c9664b29841659123dcc7b902b505d60ba85630aba2ca2576caed074e2ffa629cc5307422bb2648d23b00be105a644c38f01bd3116151909c97032e0456383a716a518f631e86910d562d8a61acb910d4a33da5a0cb41074e3112596cc35074e2cb2570cae1179617245dc4c8586fa52eca5e4c818d6e531a639c151071e531c1209355069e0d4413e86830f1a0f521a0c2e3068118f631e8b648b372f6c3528dd089db13b42f6859a96972d2c34886ab15b131a63d191ee983731a460d8c9298d3158c2ae8c9098cb16fc5914b4b95b61a645a54c61803632ac3528b7a8eaf)) (q (ReplayFast.packedGroup 6 0x5ee324876b0e6a05ec01c4a038dc2543a4edc6c10d8650a24d7c25705fd261617c95fa929f47a41bb48d78dc611dc2fd807091a32b741d08b928f3b1b7c21187248da74d1ca1644bd8e9a12f22dfc74d0da616fa3aeca931d1516fe3ae86ed0bce52fa2c0c79d1be231bc6bc4409964610221b0c3611999102650185bf11a10f3eb2d802882a71b8ca578c7f02a610243a18581079d1d161f58e3e8d47594436686ff1aa919a62e68d1e8bf72a0c36345f984925604124876f0cae27ccb1840718bae545c038459b8b3617e47cf459b841a08447e844fd90ae4962268c3b71721092632b824914821a7434586a516de2f0c5e2831507622e5a18ac6f72b2e1e8436f93a70e4d092636c869d0d161a8c352824909a255345754249862a2904124827104ee145c3b786a50d3a00742fd937711de224c607963117a219344a7828309fa166a2fdc76f16022e8c4a78d5c84931a945c0802f0a2e1a9435186d90d3a1a2c5408a4116d60c541248a7f0d4a1a7436c876f2632154c5808ba3175e116c5b28bd1096626ba282c6f714a10c5618a869d0d161a8c3528bc5175213cc5e143158db20c5434e868b0d461a94268876f0bf614142798ee9074a2b6a2fdc8d7074a2b6218aca4104d600bc34e89850d3a1a94345831515b61d2c3348a79062e1d1218ac02f0f461d2c267831512e6276c2fd8ad9062e29e2157c467055e1b32520c3c9148203747f58b18958f1aac5c64515975e2c02288c3f90a210d4e27a83530a2929061e48a40925319344944a4194822b2c3528ac69597037452086a515920e845bf4a418d4a03745208aa5972e0ec45b74a418db21a7434586a301ba3fac268c4d107622902540cadb15b22b2c2798baf15aa4c3c5684a4198c22db45bc84f3175e2dd49878b7089a31dbc46b8ee9172a2ebc2798b9b261e2e7a1b9c32106e505de0bb84d090db175c4364a03964631924a7c34d0d6d2536370894c8b7f16fc576423d8f4608f23bdc94f0ef516e63ad85b882731b5409c49f3a1fe32024d7c74f135d1bd698286f486af0d641ab496f81f649ea2dbcc73005d0b96172896e80e316dc0384135841a04d24a6c0e515ed037606e8feb0ede579c1c7894d05f258c24c2c3150f2331841db8c348e8b0e3c50146fda8c651c425b431586660c52365c6e312690376af380dc8cd319a434e950a8cd32d843558c488bf72d843458b6289a317ec83f411389a2020408945b7812202542db40dd80321dbc9aa815101b905ee0bd837a814f03c405346678dd6528a239c6470dc21b34540939a881b05e40d5428b8516005a1b1c5d1091d0d461168cfe836305cc3b641ad836206b410d817c869f27c4365419d8f3e251206ec0dd1fd6067435286990d560d3c1a88baf076e32aa1a8c3b719510d3e5a38baf19ed06760ce868b0d3a0d3c1db8b79175e31821a7cb47175e2e420cecb1b1719057e4c2836281bb057c06e819d2a5a0cd43428c4b03fe23f444b834f26aa3c8c09b8c5b076e32746478c9704c6329a1a7c1ff19f2337c6728cd907f213944f9851085b3174c2da419d8a2e067206ec0dd06a20d3c3a2819d005e189c333419daa5a057e0af935501ba0d3c6a18feb0e8a1adc1c796310f2211cc198415f81ba3fac16c87470e821d140ce86fd081a057a282c431032113ce36f86f70055067628284f300d20674acb4505930a0d8c34c8d070dba311a1b1cb610dba2f0216ccfeb01ba1d043a381592b5a0d8c520814305b21abc3518d2a85b31b4416c806886c71d1c66b419dabfa45aa06ecb5701ba478ca9640dd984603747f5840d23c63fac21886fd00d2057e2d18e2b146505569cd910505860394a0b40dd86c61db406e81551fd60d743b68c91033a0664230814282ab057c0378aa481bb308c28283630eda58c40aa806f01b914161b1876d02b219a206ec7490a0a0374a0287909abf033ca644581857e1602414c8291dd519a637086470cd1357637183b29aaf064c2314d518dca48e2685c0cf296920a64148d4b1052342a6a1c14502aa00e2169c32105a5097e2eb81c104bd34ae5c68b6117822fa45eb839f261d0f8e1f18ee498af53b46f3430598ae0c145f945778aa615da685c321183d33a61408ce89a0f1a646cc4ce38daa1b4c68c4ac7873a0e9456343058daa0c12427c31f109d2c9e5c98cfd0d4233e22e1cce3167e170c5934ce38ba217146c8466b86661b9c01782791a0e192c99b866a852b0a54820964c986330c464b4cdda87636f2618cc311939335e20095f898af1b641824c3384ea247235cc6b916ca1b745e24c318aaa329a5d1c56517de2f742aa8bd2923b24745d14b43864229e259acb43165e155459a48d5986230cc36a8c508d731b5c36a8b58846f08dc35c88d4947f315c58883a1198d19a651f866899772d342e88da098b7374c6de8a551bd90bb61768da287df0fbc01c4c59986e360c0508b2e98af0e941ce8b028ae312fc2b84c318dba1b5c6d1423b807e08ea616c405028d28fe91d8a3e9497108c36443ef8a020fba365c6cb012601bc5258038950712c45414c0d897e15da35cc05b0d712ece2e68cda95f31b643c549b393662be25d7c6f713571934a19442f9356307c4d5842e960b175c9a84a9f806e2a7a574c1c30b69035e32a80d6950f554c7cd497b8c9a3a849d286cc92a325441db83b1196d) (q (ReplayFast.packedGroup 6 0x21c07485bd0bba0ab465a45dd821e40bc105907b0c422aaa2dec10f205e16f4105820720f617562a18fb48b7b41cc252811120da0bf40858e99020a3cdc01d808701d232d40858e9902220ab483645a7924a52ea2c4c885101e03d43098235064a3ae2239c7991241027604e8589163e43fc2398b24813b16f404e8ae10d56169a2dec5a70b7a53343ff85c1803617e22d3cd9712562c7a2ccc3911efd11ce1d484728b1356443348d1688e711cc5d98cd488e7171c64c43d78daa30321b9c4731c8102d667d80b5075a352213dc02f04f619aa18bc74d06e5079e2f285990cce52fa05accfb016a0edc65840b5a1fe579c05a82792c6202d41c182f8816b579c13595eb026e2fe41c18cbb1b4233ec5a683a1189e02d40508e03168637e43d080a10dba1e2c53c880d062e45ec0f341e183c2079411280a107ae313a2a4c0532b2d0c161829318872b0e54a56454581e64692292cf8513e114760178776833f3aac0c9819f06c9140e3df8e62899f14ac26744d38bce288c74544cf885a395c43388a50ad912860ea8119011201ac25282fd01921ff451c81b888e3022c97044378e16131a206c8110ff2204c8dd811b1ab206e429383f78b2a17f21f6c597116d0f9e0299584876717ec2d9419d82b206744ea43719fd6390403086e104ea1adc1d9436f872626c21b5c57f08190d6e3b1857f0f010cde0178d0d075a333a163c7611ccd099e1a687690c8a0e1c97b877d04ea09f46d6878d0a06198c1f3916283871e643934157805e055a0d8c5db0cf106763a39166828f10dc12b40db812a1b940b783ed01b611e47208feb01ca034c07184af08e61e7439482db0f420cda06dc6e502de06c439486bf0cca1bdc4d786e502de06c439486bf0cca514403083ed0dee3d5c3cc809501b6070c0ce84f51d6609d42ff84cb028e1db42a295a8833b070c06d86e507da05bc0d887290d7e12bc37d86f7033a0254372866528a201842088f570f321e3c35885ff099616d43b684710a821e0c040846283871b940b781b10e521afc332809507da2bfa06dc16f03621ca437283ed0d7e199406d809515fd036e0ce816f03623d5c3c7879901b6052c39486e50dee1afc33294510b6213a43b693011d0615cc2a440db82de06c439486e507da1afc332819d1d06036c04a82672a2e070c211827928de02049118b171d2a0fdc050895084cf1b94265866484af334c03b41b19fd64e9c0d885a90e324e6a0d8c6e50c8e199432381b082eb05d459a41b182de095c38e86e507da25cca2b93010e32169ca288061012a099c01985ff176206c414ccd432b5106c6091835f06e20e4c0d84267812a132a12bc6e50c8e562a0cec16f0dca1e7c39284af0d7e51440ce941684ab1b940ce416f812a1b9425386471c823fac12a941707ca05bc267879f09aa27843a88eb3127a070c265416f9c820f9404a836b012a129c3238feb1c82505c1f2806102de1ac42ff416f84ce134c3238e411fd6129ca0b82550e7e095c13a8e4b0e7e114c2539417012a24b414c85b50f1e1d4454c816f0a9e56a43b6835b24250a660e1812b1532153c3a887990ed9095e8f38257053224b45d595970f1e2ba472742678dca39047f584a7282e095432389e115d6480c26c84f51d66042c274826704ae24b4092812b21020dbc0d342678dca129c72094170c8e27842ea826709424e6a133c2c70dca390404a83e504ce2552163c6e51c82129c3238feb282e278427a82551d6613a472585d5058e1db42c482750a390b1e7f582750dca191c72084a7282e27841f285d5012a0b1a274c749226604c449642559c823fac030809507ca191c12a84e92b26036429285410bfd13a63cf875109d114962538e41282e1b94323852513c225a472086e50c8e14944f089bb0942390404a86470dca1b241338c2c8a4b09542538e41282e16bc7f5806107ca0fc432380d90bc212cc04a86e508a62a6c26784d31532564c2118a4b0ea20b048a0947f10621e8449680530a4a1514a934525963e57b4ad48137146626cc58a85c089f303cc03e42559c8226ec12a84a18e3624ba12ac0e11fd6191c37286c904f24e9211fc06b011a12748e642378bba25a4a7d852509f208da0d1c4a10ed210c2029c6f91d6a016402e8053274e429c12a87a1026608fc0d18e2d2a46488a11fc6f91d6a014c0308461047d1be637c823f0126096472086272ad6097c30046f984b24e9c4ed8728847f08fc3cf8254847f1d7411f86fb06161ca211fc75d04aa1e3c0a58eb50e0e1e8404991510e521be411f475d84aa1e3c0a58eb50e0e480c07293a484ab096416193a70df6095230bd2b9129a4e9229bce131096380220ec4e50eb2171c2f385551d161d748ef890d121e244c449889d118e295429b8617009623ac20e883a97531d3ca424b9f84da2df25c8c243264d0ba6b2082e9221d2dd60778ed885174f6c14582fe91cf00bc4738b9496e3125423d890692d710ac4b549ff8fd6218429984a313fe12d25b6c04100ee595c079903296cb15f455b4b5781c2033c19f4b47857a0bc2591c0e5247d2bdea02847895db033c98b4aeb81a24b7a56ec06500d63af256cc4ab0e051e2683984a320f505ee8bb805d04ea05ec3c44ad59596354a568cba7075a2e4a565cb1d184a2a4e18f8a78950709e497b4a81895a180a528c58522e5) (ReplayFast.packedGroup 6 0x14f60c08fb483bb03fc79b8107205e18ac7c480e9019e02940ee81cf098f074c2ca84a18d9e3ff20ddc107205e03fc79b810f20ee120c499888923922174aeb95cb1f6a06047c44111a0e6120479b81bb094241c4035810f20ee125c2418107205e04248368087192a1f1c08844a18376041c817810920da120479b8087021e41dc839849700d6014c07480d300aa115c263847d20ea0f94b0d87ad082216547fe8519040a3e2472a84a10ffa41f406486c31315131e0dd810920da120479b810f20ee41cc24b843501d214f482a85750fa2223c38984c68a7b06ec2408f3720e6014c29e8107205e043c83b8497086a03a45558609098a221c3e481108a7b115c02a85410a7a48ec3a4865f082506ee2408f37021e41dc839849700a6034c06880cb1d3200a4817851320da02b406580d300a603448398481005240bc289906d1d323cdc21a87ff00a6120479b810f20ee11f483a848320e20f943d68ffd01b2032c06980d120e600a4817851320da125c03592b50a82150c3a48fb50d7e083497c907c80533cdc74c803b021e41dc24b8553086a03a43c185eb0f961fec40988711112398c3dd802920e206ec262824508fa1a1e7fe8669ac3e41d20ddc087021e41dc24b806b01d21824685859503ba11f483a85af1ffa074c102822f03760eac46441dd81d2033c31580a51cee1c92014ce630f7a216c3dd88610076125c2419231261223fc31584c70052076c0ee86d7004d120621a80ff02063a648368e7d01fe0404817810320da1f0c41f84812a46240a2f5c5270a86193c7da45e58a4e574a240c10320da043c3899076878b0f0c64a83d1140904a607f8e99008241cc1ee83f1020240bc081906d021e41dc24b843501d2034c06780cb1c32117ca91932b0e260cdc40d87c50e521a1c44786eb172a25ac72383c5090204a221bc49b086d11ae3048aaa815b10d4087907701d21ddc389937c80a7014c83980cf01a2034c087907720f6184481784eb1e6e041c74c803b021a41b421a846b20ea02b425f8483103a41c483e941705fa17941568c268bcb41dc241907120da0b3c16480a120aa41ac030825900e2548c3948ada815b11ac83a80cf01a2034c08790770c2240bc2758f37010e041c74c8065021a41b421a85e5059241ac361907d0bd602b22f2c0cf01a2034c08790770c2240bc2758f37020e3a64086906d086a236c3ff87ca88d7043c83b8611205e043483680cf01a2034c2758f37020e3a6424c843507c211f42f289150f961f1c8e488572ba6178c23545e5821e41dc23e843501d211b443888570f7e22147308321098d014e83d907300a63cdc3ae902f020e04342f2866920e917960838e99021a41b42f2810f20ee126421a80e9103a131444387c90d62236a40ec10d20da041c74c810f20ee126421a84830d8641c4835881d0a07140c415481d85920bdc03582b72126093c82a892d0ffe2dd410882151ffa04ac7da47ff8f7e1dda3cec17f1f691d76043806b021e41dc24c843501d2082c3ae896f239a1e0c74c81090e2641b23aec5e5021e41dc24c84350f3a3a64084906d05ee41ac3ae8889110e472443786c320ea0f8423e95d3103a11ac2998ffd0b2a07347da479d8bca043c83b8499086a03a43c18889098a11f483a866b8d860c022f2d07d0bca41b40848e99021a40bc0358435021e41dc33586f3120a22243c1c4350a0519ae74c902f010e043c83b8435018e181e3dd8e628bcb021c035810f20ee10d417e870f17fe25bc444902f0f7e041c2f24053a0e601ac83d8435021e41dc081810120da40bc3359075011a014c83e82fd0c0d014e83a810320da03fc74c810f20ee41ec21a878300a641c23c1c499008211eca8a929480a741d40468101205e082c081906d01fe3a64035810f20ee10d4029906b05ee46743c1896e80a7016c83a810320da03fc74c8435021e41dc065879d04760b7c12c90911d6a014ca918713176a100c2e7423b9d320a6c11d90548f3b043c83b8499086a03a43dd87c510c2223c91b84c90f0719b43828e5a8cd7040c836810f20ee126421a8e47020240bc07f8e99021e41dc21a80e90eda040c83682fd05ee19ac83e4777855a39823b6c065111222143df80c7000601da3aec435021e391c83b46699d3200ec836810f20ee126421a80d108fa029c94a82c5059219a414d444b889641e2392cf890e3b17fc83a4435821e41dc21a90728e331f5410386fb831e3ed2088c62b03363e22087c111020a042c8368f371d32043c1568d028b7b3a6421e9072821f043c81782090b7919a69d2906a8bff073c0e98ffd024a29622dec11120da041479b810b1d321ef43e486690bfe1efc032810f205e03a462a85bd20d63b645948789039e074c8f88ffc8b7b16f4361907c8df329a4358c2c90cd71b0c8354669a0ea41cc3dd810b1d3201940828f37010e043c817811120da127464a46678c1e41ea2ffc10f205e08242ff459f8b3e3ff22ffd0730f8220543dd87eb02163a64032810f205e041479b811120da03a42ff849d0f1241d431086670a4e150c7da8d591d063ff2333c62106223ff41e192f28bff1eec0438c948bcb398c74c45dd8b5e07322dec11120da042c74c8065020a3cdc01d8087021e40bc83984a50b7a41e421d9201192a1eea2ded073094a044483682fd02163a640828f370076)))) (q (q (ReplayFast.packedGroup 6 0x20c74c412988760432089cd591ff9043e21d852f021b496c7314109a77a3ed2083c193205d040e18784af24d9029e16280a6820303c452b80a481d3062c7da40a38936126483e88bd20f50116241885e805311f426240098012120479b4009805241ec004902f0416043c83b8611093210d407480a3098a222c40a823102023e24004902f008a033c0e781d30941028e08790770906028c8384101821e41dc014907b001240bc3088499086a03a402181d701fe41c405194e90149028e022810f20ee034c23e81008013002406980cf01a213ac0868f3720da17ac05187cb019e034406984eb1e6e041c74c8045021e41dc984891520e20406a0b90748147033c06880d309d63cdc08387831d310116004804501463ff40808f3703aa3e240e9902f021a041c01487470b6a1e3c16c8eb30e8205fc1ac8197053641e4af9877f1745040601480090e8e028c2dd8ffd008a032c080902f03a23e2402b84770ebd028e0048045039e2bb2022c0451e6e028c817810d20da041c74c8435022623ca07fc48329d24ab2051c02920f6082c08790770c22011479b80e9046200a483d820b021e41dc3088087093210d4074880f102e223c262879508fa41f483a86c30602232403cc06b20e501160879077005241ec24c843501d203fc08181011d3241b481780650c220f441e182fb11be203c1e2818926362862014c435021e41dc289902f041200a483880451d322db402087bd0f9201e4956810880f301e479b8029025241c203cc02920e210d40878513008a3a645b687bb10ae028c817800920ee033c0e980791ffa41d409881c70b2a3a6a022c0a30a2640bc00480cf01fe3cdc0968044821349fc79b8103078641b2051c1cf005241c4087907701463a6491881291e6d028e0e78045805241c4289902f0412043c83b80e9021203fc8368f37255a1f3440a92608053144c8178435021e41dc07480291d32042407f906d1e6e011483c845720e601ac24b81bb03363e24021811301460f143e341bb8012033c0dd404580523a6407f8f370012144c81780cf008a06ee0e7812d83a64c5c7fe404580523a6407f8f370a2640bc104810f20ee4a9c40b888f025a01141f2907320ea11f4499412d821e41dc289902f0412184c0148e9901fe3cdc084906d02264c1a093c47d07ca41d2022c0ff1e6e00243a087470196011402190551f12049c71840298a2601cc0968029035d01e60eb81ba80a73a447fe40298a2640bc0968fb5040e01cc0328009021e41dc0749073092e00a4081906d04661efc76c906b04ca014c046808920ea3ff40988078846701cc0048435021e41dc0748077047600f4119405380e6144c81790730052040c836810f20ee125c0968fb5040e019402983c3192a203c2358c52825b002402980cf025a0d340be45138b1241c406580d301a2144c83680cf09d63cdc0838e9900121d043a38435021e41dc73187bb23aa15d423e907507ca1eb47fe811311e607547c4812700be00e44b1826520aa424c83545eb858a0b3c164905520d6096c1614589819e034406984eb1e6e043c83b84830196144c83681071d3215d621a8a69022700243a0874701a20b1416481128a073a64b2b87bb09fb218447f907287331ad42ca85af1d3641d2029c10f20ee014c15cc49720e5044eb10906a80a7149c21a810f20ee034c06880cb00a63cdc089902f020e144c74c906d05f60ae41078ffd20e6398c3dd886114d6574c1ed82f78f5a41d215cce9900ca021c21a80e91192181a119c3591f11044e293843501d2089410482331d32042483683d105f6044c83c854320e606947da411384663a64084906d07860bec10480531e6e10d408790770c26021c6a08a1502262802119c20900a63cdc0438527086a043c83b80e900ca00ec08890790c2602b490087bb0f821fac4648815075e0914977816b1ffa073c0b6d31d1f69014e21a810f20ee03a407f810302023a64836902f078608240889079238a014c05641118bd641ca056c613248a4802029c00300ca082464a85888013002474c80531e6e0404817810f20ee040c83684352a461c4c0b68e7c80a70ae406580d300a60344119902f0a2641b40048e99022241e421a810f20ee398c53487c50592223c835922520fa1b0c056849520e90ae606580d300a60344119902f0a2641b40048e99010e019421a810f20ee03a423e848320ea41c41f287ad1ffa0ae483e849b05fa398c3dd820f11910ae6029810f20ee11f483a848320e20f943d68ffd0196034c0688233205e144c83680091d3210d4361906b05ee0b241cc8503057108ce0048e990076044483c8053086a043c83b861324021ef43e087c50f92205444782451ffa08cc83884fd08fa19a227ec435021e41dc07480cf0c5602942628f89092a1c72119c0091d32044483c803b086a48043e2888f0f7a1f2408790770c26014c0678483255a2dc43158724837717fc7c440c9a0ea165424a84fd1d35002683980ff1e6e021c083902f021241b4088907900a6043c83b80e9037641c4004847d20ea0f94b0d87ad0b2a3ff40e98205019239540dc8f8903bb046c29e40c9892e01ac30988010ffa1fdc44780c9101e2ac418e82328013043c83b8497020e40bc07f8f37022241e402984351266222444391c910de1f243158f8903ba002420f85418a5e) (q (ReplayFast.packedGroup 6 0x3ed40c08e9901ee031c817820b2b9e4acc40987bf1cc658ac79b905525a6548a063c79d00fb02b40e79077093200fc83c860d022210a410a852d025a3a6403e87eb018e059c8178005104904b605681cf20ee04442149073025a041a056d077093200fc83c860d022202b4817817f1f6a031c0e3807d8a5a10a403e40c78a5a08543f588b50a9617bc7fe85950d6901f607b84990c1a1eec44288a100fa1324355856c815b41dc01f8111015a41e47da852d0c1a178421490730a9e27fc5ea88a10ada22143558904815b082c83b80fb007e41e430680c920e20444214800903023a6403280ff120a1c1499b8f37010e00ec73180ad0f760f0419f80c681ff082c07d888911161db43df88151cc601f4b158c531e6e0c6482a91b720d9032601f907920ee044421480c920f6183424c81f7205e03fc7da81811d32595c41387c5039e223c08f890681ff082c07d84990c1a14b407f8ffd0236152c8fb87f5039e223c08f84c481ff03fc08f84c51112326c8dd83bb02d503fe0e781ef01fe3cda0fbd077019241ec24c803f20f218340bf8fb50a5a07dc10a8ffd0d6a16542f7819311723a643df965683ef032483d803f20f241dc0bf8fb50a9644e43e09657038f064c74c40c9819240bc0c9803f019240bc0bf8fb520ee3a64b2b87bb0fd6215c1cc8ffd1ab2149c1ac40c987e200fc08880c91f6a060422e40c9a0ee00fc83c861301f6044421481f7023e0d1c7fe8125044247c406481c6868f07dc1a39077007e41e43098245078b3cdc1c0c00925ad0d1e83b803f20f2204c8e4823babae41ca0fbc20720ee00fc83c81cf254e20443e492ad1e6e07bc2068ffc807f41cc0cb902f030a3ed4103819b1d32019483b80fb022215f42148159013a386424b864f0a6614c483d81f700be08ec7fe808906a21f2c3fd91cd05f641b401f8f370076074c47980a5090a49fcb1193930746442a01fc19b1d32065c81781851f6a081c83b80fb022215f4327853320f607dc02f823b1ffa0224214811b07e214c429a85910aa6056470c82b509f21eec43087eb235e0e0482a803f068e41d41f28feb0e590d1e04e83e12c1e257c33783470e761ebc6108bd2870305448db43519d321efc731807d1e6e548c15ad2d313f108ee74c8065022210a4188822120ea08ec3df8e6300fa3cdca9189f903de46da11dc01d092e0024444823f05ea039c258907d086e11c417e847d20d641b49d88f3683ef066c22f8110825b03ec30889ff101e237208fc00909064b5c79b4111856a144c15a819b1d3204b48388111023e11240fb411f825a41c400492d71e6e120c08f907683ef04440178d4f06a22c4a088c2b503363a64088812d20e2073c1c0907703ee48c479b41f78476073c112800903de07dc7fe83ff0112081419b819b01f6002474c80650082595c93f87bb0f820f0440a82310972232419fc2f5063a0cfc8364381844a044415a800903363a640798381078a07dc26b83ff8a1a21f21e2c12d20e20ad40cd8e990082073c79b811f014a1f2c3df8a471cc50e060969071056a066c74c8041039e07bc79b811f014a1f2c1a1c7bf2429047e004847f28162bac49e907482230ad4096907102b2164c0cb819b205e3a6408f870502220ad40cd8342822301040798527001201dc3dd87c510c2223c08890772a9e41cc3c492ca82230444482907a823f04b483882b502b2066c74c8041032e40bc07981851f6a164c2938553013a04dc1a180770f761ef43f5885b1d1e238c00a811f0322195c1ff850f09ae225c83b88f521ea16021a1c12d148d0ad60ac82b520f2155c01783810ac20ec463e42b5825a41c400482b5068617ac83b888d06b317f42ca8e992cae1eec42b8e9b20ea12b49fd95530c090d0e15a812d20e2002429393e50f32447483b83c50a050ad63b7800920f60d0c9f287630f320ad44468e98856b41ec83c82b50c1a135c83b42b5a0f241ec293812d20e20104223846b205e15b40bf88a11f6a0ad43f5835888d7183c9cf920086871dbc83c812d20e211ac1a1902e88d7064c0bf8e991f6a111c2968156868704b4838860f099e41ca096c00900be41cc235834320f2181c83d852b0259181e1a1815908d641e42ab90730bd641dc21981570a8214bc74c8fb501ee05fc111902f150e18143098765095a12c451e877f20ea41f43cc83e1066e1bb437982091dc917ae254959327f6088c572434383363a640ac846b032e40bc0c28fb50b2641cc2f59077065a193c299907b06860cdc389870b20da41f4a1a8a9c8bd70024aa7907b0b1314cc21e815688d741cc0ac80090a4e11ac0cd8e992b62103c1f29075032e06148178fb50c9e41dc26b814b25ae3cdc2bac43d0219144e0cb902e88d7149c83c846b1d3241cc21d8159001256c41f290750252574c79b886725264cdc0f78815205e073c7fe95cf040a41ec9538481aa9e41da235c05f0012020a21ac7f12ba504b60ab843b02590f3e4fa81ae878b002444643c383023a621accd590d6a3ff217bc17f205d0b6673187c10f8a205444782d90a5614bc83d8fb502fe40bc309824512663ff423e82f685b346e40949139114a41d42b486130c1a40bc83d87ad1ffa05fc6ac8fb484cb23fc0238483079d08ee221819b1d3108ce382801d20e60024073842305ea41f406f84a5288106eeb32856a825b) (ReplayFast.packedGroup 6 0x204c40b87bf111e41cc0358497234a00fc74c832d09f258ac264831b20aa4b4c836403fa0ee41cc24b803b1e6e07cc81780050c12073c07d819b20f210cc0c6403b800a073c304803f20e2011c74c803b205e032483b832d015b03ac73180ad0f8241ec40a89ce819300ec81780471d3200fc8388005019241e428c84530832146a064c0eb039e1824839843b1cc603243e0403b808e00fc83881cf000a07a47fe879d041a00ec314863320f641e42a587ed0ff2588c2ca85970c0241d201dce990c1200ec83b4107841a1fac3fb88c9235e0ed49c2403b841a00ec075844f0052398c23e87bb0f8a41d43fb888f2c461654a0b855f092641f438584c8808f041c0969077000a011c0cd9079039e18248398433092e063629e8175840e2374297807d101d04b601f90710012066c22a818103260f3a023c0ed048640ba01fc03f01d603b40838e98807f001401f9079008e3ed40cd81cf0c123a6491890770c6640bc46e81138686204a023c113007f00fc7da8047078604467fe80050c12111c73187c1102a091417b4047807e3ed409181cf043e07a48179073085a011c23f907503023a64413818d20f5011e02380290785032640a8209046100fe096800526f2073c0648867007e41ca064c1cf000a182489c88151ab223747fe81e9205d00fe1ee842d008e1824aeb8e57083e574c83b907b018a129483a862920fa40bc98382c5025e1ac483640299cc603ac975400582a2002496b8029000a129c01f907102b2027409b8e191e6e032474c819b030241e48398fb50a5e064c817811120aa196c0ba9251242629046ce8bf51ba637b45a4848720b6591c11681d303b623f438f93f91a8a202c06f81e082eb129c00484dc822300240148005094e1374088802901923a64839819b20f205640c08fb50a5e00fc83883dd000a10a4382921302ea2e8c2a78e831ffa35643f987f5107e21ac57d907d0e3e41b4481810682eb00a40648e9920e6066c83c81811f6a14bc0c9902f032e41b438f81751826037c83d854f1559065e0648e9903023ed40c9902f1e6e03b4088819b20f210a40ba820720e614bc83d878913fe183c0d2880f063208d20bac0c91d32064c817802903360444909907320f205640c08fb50a5e3cdc00284a7007e10a47208e4b04662c0405a82210d1e3ff40e98b48819304442148f371cc61eec43080730052001425380090192548c26e803f20e200a438f907d02772ae483940c980e63cdc0148005094e00fc83881110852056409b80091c32032402e813b0cae19640ba8a69058a3ad413f906b04ba0b2483684dd0dbe1c7c3644175894e12cc1fc84dd17962b3c0508b5b05f22e642bb8460827710a40759071094e12cc04e800902ea121c26e870525ce04ec56b8be9179a158c9b8861b03b64dba0bac429289e05be1ee9072819310a479b800920aa196c26e8a410e0a04ea002c0050192044e0c29078819300140c0803f0aa6118408840059f6a41d4064800520f1032601f9071022210a40cd8e9920e61274064810d2ba6391479b88672a4627e489c8113236d0326014811120e612740cd8e9900ce023401f90710852149c299907b095203240e7816727f640ba0b3c4a900820074033800901e6081cb0c92150f761fdc46482f501ce0eac11093851ff9032601484a9022241cc24e803f20e2066c74c8041011a10a4004816f0f762184b0780df032e40bc64a906d0e3e1372002cfb5025a3ed483a803f20e2044421480c920e6574c43188670f9244e46ac8ffd000a073c0f481ef205e3cdc02380ed1c910016088842920e6574c43391391ab23ff401f9071032640bc1038ab502ce0d9c002817508fe3adc79b4175822210a4ae98867114a218c42d803f20e20f7c75783fd0b2a0924367856d0442199a064c5531f6a41d401f9071022210a474c8041019205bc3dd87eb1ab23ff498681ae82df3a6403d8e632a4627e48db8f36819300fc8388041022210a40e78a131e6e07cc0f7902f1ffa282c900403f80520444214815900be114c22a90791d3241cc01f8fb50a5e032483a810d2ba63cdc4338e372272044e0f7811281930024064403f8052017c0ac8009007e03261f284a709ba05bc20b403f822200a40bf902f20e6115474c845320f210a483a80c9043e05d40e781ef007e3cdc83d810d038f12a4a334175843e38dc79b810d0a4e14acac9907a819341d40ac8111005205fc817907308aa3a64229907908523ff40648e371e6e04340e985270a5605d483d8469150d03260048111005200740bf902f1ffa08148399075093a115474c80f308a641e421481cf007e41ec254822301ce0bd4a3387d2807f14ac21a95ce805300fc83c811120ee00a43098d57205d00a683b802902fe3ed415c803f20f20324096c52f20e50326014907301920834096416b88fa3cda096d30d1ff9032601f907920ee0444214800100fa1eec0648cc31d3103260c98029807e41e483b8111085240bc07d8029030241cc7da852f092e212410382f500fa203c442948b1562391c1e08705018f3ca4836407d90c21fac20f801502cd00a683b902f01f601f483d80c920e200fc08884291d3205441c08f371cc602b40d787c50446223c2ff9075092a00a2056c0fb1cc61ef43e087c9102a4e4c122868680fb00fc83c9077022210a405681cf00fa))) (q (ReplayFast.packedGroup 6 0x182426c842908a601dc74890710f761efc4c088610fd605a46ac92cb1f6a088c3c441819ffa129c002800908b2572426c907b0c5a044479b804f03f602ba092c0051f12074408c9079024a4a5c74c812d20e105a600484a7000a3e243fd928702d241b42b78a4c82d30814004893d02ea41f48398205011201ac252816882eb0c3c0b5c11320d904b61f2805508aa3a4a092c0051f120814953907701e6207c838860120e6165421d8e90823f1654300411b844a00142a981aa822703e493040ef894e18240048113205e18cc10c85ab05ea085c83c8087012a046c077906d02c61e5483e411b8a56128c03591cd29ca47242ca8e570c0241c2089c087094601ac0028f890012082c07681d7234a08c417a8813127a46ec10f8fb50a6655ca088c0051f12010c04384a300d6182408c821103aa031c83c8633205e03b41229307234a204416282f50ff206e49438595056220e44da906a818f00147c48119094614ac45b85950c0241c4051ce5722ca4a5a02bcfb5022e12d2026c52b0a661bec83c4047800a3e24111821d04423ed48178ffd03a22372020c1a11d3100feb2b922916e100160029072807701049004005808e41e40269071085a00ec00492d71e6e001483a847f007e3ed40c08e991426398c09487bb0a56215c0bf907b1cee40bc11184c6807f001483a849d001200ec96b8f37009a41c423f804720f210b429792cb1d5e219c2ca91391ab226a47fe4005801200ec96b8f37007e41dc0239079000a18240518fb50a5e015c3c48629205e031cb278ffc818f3a5c12240a3808e41e40269071085a00ec0c08e991cc61eec4308e5720f6573408840578076011c83c804d20e210b400286090a5e4b2c4339139117635647fe812523e241ec10a85ef0b2a072a01fc04720f20134838842d007600143048497023e03c401f84c51d3222240c091c92bae3ed2026c04720f200ec00286090012015c99b85d31e6e41cc051804d20ea18044dd855f20ee41ec31f878920fa03c429586b502fe3ff42cd8fb5037a046c03e80d5110a1bbc26440a3a0e6011c83c84330876032483b404d8076002499b8f37000a011c83c8609093a0f840268e9903023ed40c9852f205e107c10380ed10ce521c89c8815156a0ebca45404d893a00ec0048057266e3cdc0239079000a398c09487c50a56223c83d804d0c3e41da02bc04720f200ec002860920e6015c83b8e371e6e028c83a80c702263a6473181290f8214ac297881520f63ed43148223205e09142cf4113818e41cc0519075093a00ec02b90771c6e3cdc0239079000a182422a818103263ed4817852f01da05d40ab81d32622153c2fb84a0818f41cc02b9077008e41e421d80c88147015c83b9073008e41e48888e990876011c02b907722223a641f28095007638dc79b907300be41e473187bb0f821fac40a88a50146141c20b8feb0996048c0928fb51ffa14bc6ac40a3808e41e401d80050c1258442b48fb50a56048c0bf907b23e2044a02bd073008e41e401d8009092e10cc02b8889110a1efc96b8f371cc63a640c081931f6a40bc297820700f9015e83980570146011c25980c708c656c2089cffd048a40ba063d073008e41e4219849709660014304818103263ed4634902f0c8214bc424820701f62ac43cf82f500fa203ca45831d018d028e02390790866125c01d800907ca41d40518889009a3a640c9902f266e05ac499404d800a182407b804d02d61312051c04720f210cc01d91c90f7e574c2a08e991cc60f1202bd073008e41e42198497007600143048009014600d41f29075266e3cdc078847d00ae131474c8889022647242f240a38a0e41cc05181131d32011c83c8433009a0b6479b41138a0e41cc02390790866125c25980050c1215040ab85691142228c43088891c8e574c212906d20ea037c469855f0326544a051c50720e6011c83c84330966001430485270ad2228443095d320ea028c2f895f48147506c31f4057808e41e42268e630f8a223c3e0881501d600ec0028609098a126424d849520f641f483a91f1012a1be47fe906d048a028c817404d801200ec96b404783363a648398047009a41dc1968497007e41c428c803f20e203dc01d80050c12002499b95b11e6e0f9473190750f8a11f41e3404d808e41cc002819b1d32188483d81850af216247da40478b1a001201fc03b000a182408f96572452241a01dc0050c12073c01d8f3703e607bc8178ffd040a00fc838804720ee03ec11888130f7e595c74c804d033641e2026c00500763cdc01f9071008e41dc0f9902f03de3ff41028609039e03ec11888130f7e595c74c91c920e6150447f4047807e41c401d8f3703e640bc0f78ffd040a00140e78609008e3a6407981130461011e839803f20e20f740cd907900d600ec79b81f3205e07bc7fe82050112015c0e78005001202c402382e705c64ec4887905520d641ec02682531cae218c0ee87a8808f0b14304906d01f208c440991c91032395c83d82e9221e4154170804d20d6416c129826e807f00ec79b81f3205e07bc7fe820500ae073c002803f008e03268888e98808f41cc30480f30462204c40a87bf008e4154b1582eb087641b483c82e70a35011eaaa8bfd05be0ba4836906b0f1239fa01fc03b1e6e07cc81781ef1ffa081404481cf000a182483b80fb0462) (q (ReplayFast.packedGroup 6 0x1bb433d4053a0f201d483b8e99089a12640028f89007a01dc3dd87eb2bb63ed404a80650012505c2ca896900a6039c17a86371ffa04ac231840f1b9a24b47f54053800a3e2410d821f00a640ba03ac5e120f200147c48e99007a0024253807509b2137421480770f76218483987890a5608cc212820301be19ac3e94075a0f200147c48e99007a024403a87bb10c222d405280a7808a41c2052c60920f218042ca85e120e61e2429582170bdd0246a9189f925a641cc79b80ef02223ff202ac861008b395c8394029a4b601da00ad2af1ff9002e0028f8920ee036400a804502323ff4048805500c2029474c800b20da548c22787131d1a2b6c5da82c52616100c3dc400b814a0cb40528e99002a015403080051f12011408c8ffd0122045c7da800b022a41dc0788043001200a4731847d0f7e41d41f288690f5a096483d906b093202b4817810320fa085c23840a5802a015403080051f12011408b8fb502323ff410f80d920ee010c0048083030e10a422b902f20f2184c052870b0e2641f483688d3061e41d4053833a814b41dc00a800900aa018402280051f12045c7da808320e6125c22b9079030e40bc214804303b6049c080405581b2025c004905500aa0b1416582cf2a1a41b202ad077000a3e240218015014a015402281171f6a0024041818708ae40bc83c861304124c1a052c0d902123a640028f89008a045c7da81191ffa41dc04b88f3089a41e40c58cb92639011683b80051f12010c0229079027a029474c92091cc50426162809700120774a8682ca814b41dc00a804520f2029409e80051f12010c8398109027e1f843f487f7114e051c83d852b0c1a15a20a3c3e5000a3e243d6961b1ffa16541079414821341dc8398015008a41e405283e5012a00242838369021214ac297907b1f6a12b411186e10c8e039cac6906d0e26076c0c3902e821341dc07880d9008a029400a83e520e6125c02a8507082204240028097028e1c2c389907d20da157c469830f1e5205dc11e8239283e2cc20a3d07720e6125c0229079027a03c40028f89008655c2084d0790012184c3068555205e41ec1b687ad05ea3ff40c38108827b10cc83940a5808a41e400a907701e200147c48043001241d423e80a50f961f9409f813d1d32051c21489f4828f00147c4804320ee41e483a847d01e202943e8888f092a13142aa933520e504f62268028808b011474c907701e200147c48043012e41cc9048146808b005483b80f1000a3e2402a8457034240bc0c78fb5008a41d41f281e1031204f20f0c0431c9a4e3209ec0d920ee03c4304861120f60c447fe813d097612fc19b413d800a3e240218a2701490116078804308fa46340524015a0ee00147c4804320e248c49568e990f961f9400a843f0089005683b9071255a1f2c3f292311d3200147c48043002a011683c813d000a3e2408b86fa802b4ab43e587e501e2142c94b80150089036683b80f1000a3e2402181e120f20364838843f0a164ab402287cb002a0a1206cc1e120f21c1483b80f1000a3e24021809720e610cc24b810108fa41d41f281db205e07a44dd87ad01b2586c7fe851f0b2a07cc74c81b7028d07ce1f280db06d107a683b9073092e41e4219870520f6183452f84c91d3222144ff81871f69076e24b80051f12010c219810108fa41d407886131562222c40a8231048a082c0ed41e1a0e61c1483b80051f12010c24b81e120e2120c215810083c30784004845713e90786382907701e200147c480431d3248c4838832d1cc600a43dd87c508fa223c83a818920e6125c264860903c241ec188961b1ffa16540db41e1920a27fc074902e83bb3a6482a906d053654220dec009266e02541f2834127a106261f28527012a002404381bd0852115c22990731d322b7483b80f71cc6125c3dd8861083e109400a80df03ba12bc7da854320f602b4817818924d906f60de9077094e072e0398a53205d06f60e58e990ae606f20e5c0f1039641cc24b80051f12010c1f2852700ee1eec430841f002a07747da854320f602b40f0902e815b00147c481d70c2202b20f0c52707ca41cc0e580f1000a3e240218077092e1eec430841f002a0774074418985ea06220eed1b92272356425a81db9ffa1eb483d41bd87ca06f20e5c3e5096641cc2148433065a41e402a945c837b015420841b7800a3e240ea81190f761fdc10781b8834b00147c48ffd03aa3a64075803d00ca0464044800920e248c440f907720f2129c31984dd20e6291c1ee88f31cc61eec43087f70f4a0a24127820f20fa06dc35f871b05661d44161906a832f3ed40b58225031b3ed400281ab20e6572450b41818012553c51d416b800a3e2408b81d700864a6cadd4073a0e6129c004818100e63a6422c95c909b6136483d80ef1e6e013c0588e531d6d01ce0c09073000a3e2403980f3031a1eec3e08861102a05ac0e781d71e6e571471b85af148e41ec0b6c9ff02d905ae2538009032e41c40d284dd157241f438f820902d5069630486210462082c83d4197894e00241f284530f5a136483d8609139d063607980051f1200f4839843d00ed06068398225000a3e247fe811903a208140c08e99007a03cc0c6881310221efc3fc80770372047c523418d844a41cc0c08e9901e600147c4803d1ffa08140e88553094e12cc23380090462) (ReplayFast.packedGroup 6 0x3adc0e7804f00e641dc24b806b012e010481780fb000a3e241888ffd0112046410291a920d61b0c9d8907d20da0c24387832a80eb01cc83b8075012e010481780051f120254304831111ee3ff204ac07320ee014c83896570f82205424b806b012e010481780fb012a00147c48009008e039c17a80a30fae3ff2051c089040a07442a24097808240bc039907701f6014c83880051f1241ec105861100f608c40e781d11d6e3ff474c84432cae1eec0b6907280f741cc029907110261efcb2b8e99239241ec02688fe80eb014c838842b20e501ce020902f00b301cc0224041800a3e2402990710096011400480751e6e0104253863314a61374839842908b201ac74c805901c20bd404b907d0d02037c55c84a509164c9405c807a812f0254211407b9d32472443591cd0f8a03d403d82b520d901660228041094e294c214907300a641c404a80051f1200241b6891724da41ec3c48ffd1f6a14cc08c80590969010683b9073008a03a424b80450082028c0299071012e3a64b2b87bb0fd61efc07b8065001212d483d862506220db47fe82f5011208348e640a3800a3e2408b80e8812f0684022404180a641c402280970f76595c02040978a4e014c27e907080eb01140d08075012e3a640758e990a4e014c8388045000a3e248398a4704ae1eec43087eb259603143c495730ba901d602980450342291c002804500a63e2403a8ffd03aa068474c88f3058a069203ac087008a00147c4818b1f6a045c128907b042a028c48b82f520e61e24299807510c9028e022818b1f6a094483d80051f12045c029907120ee41cc2158497012312d429980598fea21ac9654053808a00147c481bd1e6e0624839805320ee002c07881d703aa40bc7fe81a11d320cb412b87bb03163ed44ff825120f5014e02284a708a6072a022c0451e6e014c0278009015e016483d907920e600147c480911ffa04640228f37039e028c0de907080a7016483d80911ffa011479b907908ce002474c8053015a03d4079907720da40bc25392d320e610ec05281cf03ea031c390965c814b14ac0028f891c6e2904838850b0376395a02cc4ad000a3e240488ffd0232011479b9079001202948388059016602c4ad381cf00463a6494b881f08f21f8405c8595256101660028f89014a41c402584ad01223ff408c8089008a3cdc83c8009058a029c011804f00b211e474c90550b2a01942238e91205e0db417a82bd20d6094c15b882b02de1eaa053c0a520e200147c480911ffa04640228f3720f2002405781cf252e1f84053902f03ea02f206ac1871d31029e0028f8920f202447fe8119252e1f94102882120ee029c111811a817b073c7fe8005001207ec1b682bd25b241aa052c045037a3cda048c09120f616bc11080a5039e0722052c0a520ee41e4048907b095a16bca0b9071000a3e2405e8fb5022e4a5c3f08861047502f604885dd20f502460529077008a3cdc83c8467000a3e2430680ad01b203bc0f5902f041602f407d82311026203c40b91bb111e576c7da821f025604f44828091012a002406a80e681df011479b8467014a41dc75b80ac81b3011479b8467014a41dc76480ad9d3203dc02940a5808a3cdc2338009014a41ec05685a901b2073c75b8f991d32014c07a80f320da40bc37192fd0c5e4cb206cc0ad0b62011479b80a520f641e406c8abd04323adc71b902f1d32209c83840d9815a16a400289690012011479b80a520f6129c83c84671f1224f406c8eb71f3238dca228e9900a641c452080f50a162cbc83686e3272a59b49e140d9815a011479b80a520f641e404a846703d6545c817820b017a035474c80f300a5035617a804f2b4e00e416282bd049e1f9c83582b72a2205d205ec60f000a3e241ed83e520e241cc285842d0a5602f2056c0451e6e029483d84a720f200147c495c5282e11e40f5907120e60f6c817850b085a2102052c5af04421eb401a9182808b41e40028f89012e010c052902f01da075c022800b20f602b47fe85af0c0241c428580d51f6a4e343048e8281ab57349938e82815b0294817804520f600147c481d7001641e408c82050236088c05387e5252e049483888110c021fe451740a7902605a2052d079000a3e240538e9901d641cc21d8e63014a3ff40ea881f036e002c08f9070814b029c74c907920e610ec73187c1114a1ef442d87bb10c2119c052907b000a3e242d780ad0c0244b483885270a160f747eb856b0d162912056c467014e029483d85af1d3241e4839843b095a03ac83b800b039e573489b80ad1f69029e83c800520e60354838812d20ee10cc05340d5a0e641e40c38fb50a5e00147c4850b085a099483983dd000a3e2428582250086386408b852f01aa0364a0e80c5117d0366285804310c6219c42d9193114a0fec94b85690b92121c0ef916081ab576c89d8e56814f41cc83c80051f1241dc00580f1039e07547fe81871f6a02b406a907b0c1a029a06ac5af095a44da056c0051f121824053907b0b5e47c401a95f4814f14bc08b8497042a27fc06a888511420984264404588ce02940028f8920f203b410581d70c1e002c118812d102641c48e48044814b3a64075805280eb03ac0204053a0f241d40028f891d3200f403a9077089a183424c807714be1eec430809100a6029a048c86120ea12bc839907d0a56))))) (q (q (q (ReplayFast.packedGroup 6 0x11c0229071008241d4021849f041602340398f3700ea015474c80650686473203ac0f319a101ce0298047008a41c402090750086127c105808d000a3e24076847f00e6025202ac05321aa3cdc0c7819680a741e402988a1000a3e24021804520e2142c30780550ad210b483940558a5641ca029c04520e201540214047808e014c74c9073009b01340214053808a41c4021907301760bd40209075093e4c9433682fb20da037c38f8ad8808f02ec0028f89008a41c4025804120ea011c74c9073148e00a2023c04120ea011483883df008600147c48047085211648398ee120f1011e0238fb5008a41c402185e1008200147c4805302323ff40e6931d20e654cc0ab842d00b1014e18080471f6a0bec836809300a60c2483e4059831e41e2029c04120ea010c24f80051f12058c60a821f0c123ff40e883ec808f011483880051f12010cadd80471d3205ac79b90d5000a3e2408b804120ea127c214809120e5011e89c87c10176011490a9070808b011488885bc808b0114023907900b2014c02090750086127c10580051f1200f407980770f761f044308857102a08c483983e12ba6178c2374059808600147c48fb500b23a6401e80f300ee1eec4ff907280b3011c83c8453044a065c79b8e37031a055c2b9857911f6052c26b4047808a010c10580051f12183c064803d2402473c9774045800a3e240e781d71c6e3cda021c04120ea010c24e9072808701140218047089641da023c04520f2010c2288e99008e44448384047808a41e42228043808641f4104804520f241ec0209075011a00147c4800900ea3a6401e80f3240202943de87c105f60c043e4881520da1f3c02c804704423cdc3098ffd05ba41dc0e8881f2aaa41c203ac04320fa011483d8225000a0024047807900ea0c0404b87ce811f41ec0228225000a03ec07680f920ee3cdc836808f02c6025e11181aa80eb010c83e8209008a41e40209075011a00243ea88c90f92203c02c8f37009e4864104804120ea02343ea87c91192203c02c8f37239a21748d28113254e18248369077182a115403a907080b308240028f8903ae002c94e8113045e0b1483683c1025d010e104804120ea02340028f890612016483880971e6e010c076800b01460324052c0650149028e0229079087241ca04bc05920e2011483d8009012e10a422590770952028caaa4097861208240209075011a00147c480971d32019401e80f3014b461c900409780b241c4184804520f241ec004907300d6025c83b84a92aaa1154051c2cd221e136204bc209008241d4046800901f6184c8d2807b839e4cda02cc079008241d4046804520f20824184803b1d3200147c4805900f63cdc076847f012b598c3ea407b8852435202cc04520f2016407680f91e6e41b403a885910c204ea03ac04120ea0f7c0028f89148a196c969905480b3010483a808d04120c2401d8e9907be00147c4850b009647343ea933b0fca21748da880f07f611fc79b804f1d6e569c0e782c502264a5c8368013276238d4835403b80ca111c07991870075011683d804500b201ec0058075065901ee83d80450012571a03ad0d51e6d016683d80450012571c0028f8920f601d474c803d01e601dc3dd87f70fd61efc02c804120ea41cc24e806b011a002c79b805b012a3ed408b820702ca232403d82211ffa0ed49434095a0f601640058f3700b641cc0028f8900ea3a6401e80f300ee1eec3df8223041201ee047804120ea1274035808d0012232417a82fb01ce41b4258907d08e24ec4835407580b2011400489f4801700147c481d70015016600480590952011404a84d880b3010483a9073093a0f84022807520e2025402c88870f7a01ec210806b044a023483b8b6d01f6299c74c87190e0a19b417a86ef1e6241f204ad071008241d4839849d000a3e24304862120ee03ec23d803f098a3a64443888b0f9220543158f371d6e073c0c788dd1f6901ee03a8045008241d4839849d10c6472444480590c12188483b80fb08f6131202cc04120ea0024240886f00b101d6839804120ea001403d8f88808b41cc0209075000a3e2421480750b1a011403dc5270a86574c04a8fb480eb10a4020907520e60f8424e806b000a3e24004845308ae41dc74c80fb007a01dc1a887bb0ff621843f5842101be082474e906b0f9e08841118ffd1f6a04640e892872c320ea40b240458852010483a9073093a01ac04680051f12002483880450952116474c80f3242a00743dd820911920bd4073822104463ff47da81d102cd01661fb8e9a808b41c4020907520ee11ec07d842920e601147fe822100b225ac4448887239221bc4118e9b01be1654a654059803a0024389870b20da169483e4045808241d483b847b01f600147c4804b093a07440058f3700b2011482a865b283101660e88119009655ba022c04120ea11ec004896b088210dc382906d20fa0c3c171833a8083011479b8041205e00147c481d700b2002a039c06700ca3ed4029c18f1d310116020902f00a641c4039907701f6011424984ad095e41cc83d807b20fa10ac10586110462073c75b8e99264a03fc916404580e641dc020902f00a641c402280051f12025c03a85270a8641cc7da849708564b2c04ad13b2b7501d68398097008a01d474c95a7012a188c30e90fa812b01d474c95a7058a) (ReplayFast.packedGroup 6 0x1a246774091971601f41c387650f0e33c44f689a704ce1a54677407d812a024c051809119de238403e40a399e2332c3568b8a812f0e4ca9a409599e6332c3578b8a812733b466586a717150246665869b1715023e679808f19da54747f586e112f61aac06d8cf0811f1a9467940818726067203ec6e51a0101ee37593be80f30eb46a540778056136a026c04d180d01d63238a9a80e72884520405b880e390202cc31302a9015e39e8e5e80574484015405380a62eda02ac5d10dba1f7a029cd53184a2c7468780a1063e3804565402b80561b943cf872f09aa191c3318d510cf2176c2e985d9266e50fc208864b153d00ae02986470dca198c02a802b04aa157a02ac0530dca191c331879f132e2782029c6470dca1b349d38fea809f0a744a3404d973e32b2005cfeb04ea002c3138460804f1d6c2f384e50aaa1d3ca168027241623f4a5f820901f6227c24d8309150a14e2025c3f11c81011e1408000808b0184209858514fd010e3b294c280834f8c388403f8eca1e041a6876514f900f614a8000805b00b46da803d1b6e1aac5e5403d979600b46da803d1a3e1a542cc8db2805b00f468f802d1b6200fc2e08db6807f00b46d88bcb007a347c2cc868f1b6500b601e8d1f0f421b9401f838b19261664abb8c2b005900fe01f94b7007a0c5468f403f979636dc34c8db2807b0eb466d402d87220002014cfeb003a05ea005cfeb2812390420184cb01860df4720865f0cc2002c22b8035005a00cc0b9907f2bda17ec3d68741095a505c6a187e280130e3c0044015a11219d486d400b9c82115c01a802d006605cc040907f2bda0a6411087ad08464412004c035005a00cc48540059b821a545e94001801640bc0008187001640bc00090731d32001421d818b20f100160028f89007a00240e7803f008241d483983e1001640bc086883d1e6e464c0f58014801300fc0009073001640bc0209075000a3e240049077030e3a64196803d01ee00a2004c03f001640bc000804120ea41cc0028f890012061c74c818b20f204a421d8f372ba638dc4339071114a142c2b59445148100fe005902f0002086c8398527008e41e4295907b009e012c839804720f20004005902f0086061c74c843b000a3e2401e821b0a4e010483a849d01ee00fc03b85550f7a464c022817d022a0502022d073008e41e4000800b205e010c0c38e99087600147c4803d01ee01dc3dd87bd0f92215c022907102e20134005902f0002086c839804120ea00147c48cc108fa3ff490e8e76809f41cc02390790a5641ec021800b205e00040209075093a182431490770866035401fc00b205e010483a80051f1200f407b803f00ee41c43e2888f098a11f4026cd651e6d011e005902f03160002021c00b205e00040c580430a4e0014026801f008e06b2026c527001640bc000821b008e05f4019802d006a173a023c00522ed010e005902f030e0006839800b205e3ed402180010a5e068483c40018002010483a907307c2127402387ed10de11b2023cfb5000a59647c440439f6a41cc0209075000a3e2474c803d008616f402395d280873a640008fb520e6002c81785270a6614bc83d9079043a189402195930659010e0028f89007a010483a907307c21274021907701ee01dc3dd885708d9012eac99076808b010483a96570f76215c739404380160aec8174001800a3e247da8117008241d4839849d001640bc0009077008641c423f8f37008a3a64523809120f6087431481c700964b2c023c86710d644e43e28a1b2ae501160028f89022e010483a849d001640bc0278eb7123606840e78ffd20f20834216852f252e01f43f040439f6a000483b9073001640bc00480431e6e011474c8455009a41ec10a8046809b18a4aa74047801640bc0228e99034241e429780051f12010483a95730fea21ac21c95d2808b010483a8045021e41e2022c04120ea002c81784530c6606042ba40439f6a000483b804120ea41cc24e800b205e00147c48e372aaa07ac0fa8ffd041a010c83691111d3200f407a804520f2114c3198a5309ae12acb3686810296050a022c43b0a5e01dc03e87ba808738dc02d82e70e4500060028f89022e010483a907307c201ac005902f011a002423e847b1e6e41c402d8d6527a2246c0e78ffd041a010c07b80fd1d3241b40d082dd05c641e483590550a5e000412992a2808708340028f89022e41cc005902f008241d402187ed23761fe411f81b905ea165c83d821d09d612c483e82fd060641b416e906a8087083425980051f12010483a9073093a01ac005902f011a55cc297907903423a64196803d00ee041c3dd400b800a3e2400480430416011483b800b01f6184479b804720e24cdc0e78231102646ec8398057008a41dc839804d065a10cc02c404d808241d41f087bf2392011483b80fb000a3e24535804d2ace3a62023c047008a002c79b804320ee18440209075007e3342023d073085201140058f37008641dc105804120ea00241f0805320e2011c83c852b14d6219c40a807b254d014e020907507c2010c02290770c2203ec24f847b007e131474c8889009a47245354047885201140058f37008641dc30880fb0416002422b8351102601ec11840458086082c0209075000a3e2402290710096011c02980550852116474c907301e601dc3df823e80ab)) (q (ReplayFast.packedGroup 6 0x3f44cd80ff0b96023404387a704f629d4559868507f20d8c43f810191ca0e844fe40ff94b61b64a8e8ab281fb03f436e8a5a81fb0e9c2e58089010e022c28b8a750e9e1e2c406883703ca27ec16b40fb9c8606148bb40f9a8024cca07bc0f50cae2caa07ac0fb01ea03dc2fc80f918d60edc65b40f98bf203e4a9740f581ea092207bc5f901ee53bc07dc24901f603d607e80f5049103f69fe815281f703dc35280fb06c22eec48c88ef11261a9404e874b01fa0e7446c8659286e2ee207ec6a5170503ee352809d0e961b6407d80f9005a240447788d9073a2e1207dcbc90db202741fc8b87073a0cf41d48c1a81f31d541418559270503de34580f701f20ec43528b7881f31a2c2fc86a50d3a2dfc1db8c77175e31e207bcbaf01dd03d60ae8587046d03ceafe867f29a103c61a695e7070657ec8bf40ef8d3a1a9404940ed97ee028e00d8248813f19d485b409b806e01ee3718655057e01b63648ea50d9901ae787852f1eb9019e2aa90c480cb0e7c051403b8b32592a009c3a10b96179c3ad86090e0a031403d86d5097e03b437686f10de6019409c84ed2bd223a447e83b722c215542ad83b9075a226c421880b110208ac92f80670076135c00981b3072e074c09a809b1ad2138c277846708de16ec43b87dd14c2283c54a8a511371004e2f385cb00f61b5425f86090eb60e8407686f10de6019409c83b722c20ee4474884311fa2204115925f0e0a1bb42ad880b00ce57a444d85550aa613b40e780131ad212440f2846707e20ca41ef8137150a14ec7f1846f09c64c7443b85210b7629843ee40138bce172c03d86d5097e18243ad83a101da1bc4379806502720edc8b083b911d2210c47e88810456497c38286ed0ab6202c03395e911360eb43ef81cf013e0284742801300d601b404d85291fc64c7480f409b8a760f8c3d7406d8bce04e42ad86f30dda1d6c39c83490a760ca43f7848880d713c41a5812080770e840e7803b0142074c813931d1fda004e3ed87b1105a004c08e82b7073500ee2488f6b00763adc76e4067839e149c9718aab00ce1814256806b03a612441f8803b06520a4475b8ed080d701ac036931d204229cc80e406d9fce29cc7ef406b8a5e1ec480e81150389019e1d08221044601ac7d08067150a1ec40f28013023a0284498406b839e07440e981351ef24b5c7864065874201ec36a84bf01da1bcc37886090a4e1c1403285fd25c6165404d822b044e01ac302822104460edc70781351c1901ae2568e211c3a023403583e100d9026e293860900ca17f42ca807b0e0a4b8c39883a10daa12fc07686f30de21bb43ad85e70b96186470a88c3118a4fec402887b113a12b492f83b71c4238741dc806b07c211bc4388877239246ec3ee84210136156c8d7853880cb0e8403d86d5097e03b437986f10dda18242f385cb0e0a389426b842900ca385c30c8b371186129c4558e1f1c4647f41f093c72c1d019630484d7085208ac1138065094e387c71183e1011a3b92032c4d7085213749e1810b020a386c6fd8e0700ca398c3df92f881db031438285cb0bce1d6c29386091d1652fc269891112261d342ad87b7118e1c5430c80ed1c5238942f984ab0e061374336810b1bf639f415686b30f8503b60e792e31556389c25886050442383c0e881d31c164b5c702407b81da0eb403d40ed81da03bc07980f1076e0e54646859122e503c607780ed08d22542077c3a10b9603c41d680ee81e303c42cc80ec81df346467f8ce30e9a13042ad920a80f703b42e580ef01e203d467f84c10ab601ec26940f58b3203c2077c0ed01e603bca6283ad1a3503be07680ef01ea0eb41ca8a0681df1dec1db83ad190e0e2c68840ed8742031452d80ed01de03cc05a80f500b6360a07ac3a10b96179c3ad855501ea230c48686150f2e1c241db802681eb224c95b94370da2318a077c3a1018a0eb40178d1c81db0e840628a5b0b96179c38286091b3a14243a685bf01da0edc27680b51186323c6c880271b060d4c6a9858101dd03ce1d085cb08521bb49db85bf121a22ac8fe80c501e603d46c88d9d137a360a07ac4290dda172c1d085bf276e243407988ab23fa531407a83ad1a2103d63bd87371b1503ce1db841c81e303c41d6802f19fd03c634983ad005e346a077c55b0c2903b63a692748137026c11581e281d709c417940e984f2279a01fc387007d039e69286a11731037e3528b988127024c2688b7a8127024c5fd838b0bea2e92049c01b16f63024049802f0bf2016c5f9409381ce073c5e8809317da037c5ed85e707822262073cb7b12e209241d88bf3174a0e3c7f5827501ce00ba06fc97101be2e94017838f2bc617e45f98feb04ea039e13e890b0806390206fc3b100362dea047c6f7011d03661c4948281af0e341b540d58dc62d1a064c5cd0a2102f61d180bc818f19444eb40c58aba16e205ec6d726c102ee13e8c328173193406b40939e462e9404990f900362fea059c393138102be06d8e3e811f19343cc86df12e6023c39340ad8096029e14b82af0541029620193b481471b5c47e40958dbe191c1f3905706e5024e1d88b7a811f5634a2c407d971601f40474055874e015203ec07d197e1664677839117160e2c62f8091852a011a047ccf3011e25b203ec93900fa006c679407d80fa0e1c04894ad19da0e1c3b2878719e2) (q (ReplayFast.packedGroup 6 0x1c4c0894007895e38f4044808b0d7654c47fa81170c22183c8029007020a164426c4003800600940088161039a001c04680871eca005c3b1854f0aa215ec27f91831bba502c7958f610c22045a00bc025010e023400881610006073478580071eca00842998f588023001c00180250022022c0438e3d039a3c0c7a380991d8e14cc01040118d861b8c0038003004a021c00881cd0132008400b806b022e422c03d88c10c2a12cc055945f0225005e01080870f2a3d7c2998f108023001c0128089010e3c943ca8f26800f000c0128089010e44c400380cf01c6088410e822302c207e47898eff1e3a17f42938e9f0af6066ca538e2f0c9e3c82003c003004a2a04898816123064d442d680330e92180c043808d01ca12c4326800709150036043808b071a3cf2003d32105263ce2001c5d72cda00940548115000607f4088810d02c2022404384bf08ea2cdc7904003811a0034012808700063cac9868017006e001a001c5d72cda08940e08025001a000c00b400d9d06001a001c4fb0bae080404680870b663d3c0cc8e3b011a021c795808501163d0c15f86e30006012432995988007149c008800d00060304046808700be02e42fd866d1eb2109c433886b22721f144718f0b0a863d8c21d9200806f16bc043808d011600947a182bd0bae0f6437a4007802e13ec3b181c1037e04642eb966d004a073c04280872a6611dc0388959006e035415e91411c62258c53f80070afe02da00bc017155601c606980d10382009404280ff2a3e11dc37185d72cda1bd40a7807101d60afc3f38635021e0bc207fc0250bae02140468087011616c47a182bf0a02053c37a4021941a0eb44f44017804a06fc37185d72cda021400b802102361d0c2d886c70a4a122c17f80fe8237021401285d72cda005c37181bf029e00dc08d8b690d8e0af423a86f482371b8c043808b0c9a122c08d82f105de3b1c7a493d30cee3cca08dc64d0916023404386c51ece19c47ac40378dc60234043808b0a4a00dc7a186c1076500de37184750d8618d417740178dc607040df80b9006e00e407582bf0fce56342928016806f1b8c0e080b9037e00dc1a788d6823313d4a6e410f8ec2258a012c0250dce57dc3cc8d09013a045c03d8891021e293c50889eb14ca0e743a788e90db25474548410f8f32043c4ec8a09076e139c15289a4821f0eb41d889e313ca267c1f9876522e2277a012c025023102ae046808700f621e40874025804a045c2eb80ab022602a408d84bf0219046e044808d0116408480282dd0d86403c38690288157220c6af92788153276487f8045876e2692012c0250f1a1e64022811b037e070405480ab01721b1c36682bf0f9e01c208dc0250f3204660468087022e01ec43c8113021f35a4087407b80f62844084c3ad13d501ee4548089011a4a0a022c07b004a3a0c3cc878d03d607bc05580452a2e16c403884750172096c8998abb0eca1dd43b98ab70355011608b802500f654740f581ef03e202a40558045143a026e1d689ee813307343b183cb0aa22bdc0718e86808b073404d82df0f32220c3c6804509161d8432686a32ca213a437f870101324e240d440998f321de47c380c3034d0116135866d013221cc291851f07ca011204cd08b021e02340438643119e0fe43448a7080f7045c04280251d061e643c680ab013201ec3cc888307ca4e2204cc0252a3a3a0c3cc88830f1a07ac6a68119006e00d432984772306046c361939721aa0c3404c810882371e645ab8c2e823302140128e830f321e34055807b823230bc03d8071164611e203dc0a900f61f9c0df84750a4a18d208cc1eb03e202ac15f82dd0d8a00e488081310e921d943b0877521e2416c9114117943204561d6807c82272894088c3ad13ed043e503810d875a278a084c29f11cd00960f890fa8047580c02380230b1e54ac36882e5004a042408695a7146904360a88b9082130424207402382a254ac2c58bad02a254ac2ed80230486080205bc0b7001a021c0458e331e8a4d4c79f40238b16073c05b800d0112022cad3802303d6043435e8f7d200e400c9a98e6c8047162c2ed95ff010a4904b2080230726056a086c0b7001a022404690231cea3e0c9a9901a82131e6c33083932cde1df2012c087011628144c188e7146e28c41d1831f004a2ea2083c9d902070ec44cf40bd817a53ac71c4047808e26dc081893b020e266c4ba8a5b02121b7c3708abf062e2aca084c1071336011c52d86dd020624ec2e883a7011202349a08a6d0bb22a5c53a933f0e9e4422083c0470d961b8c53a8107108e27f4081893b008e1e8c044808701160e841cd834513a629b41c192f72bd626a41e991b705b63c5a083c0470f46022404688b1267e251454b4103808e041c9bc40fd876e27f2023c90913fa023404480fd008e242454b851714ea4cfc4568895076e274caf595e3026e29545464047954e0e442cc838b052a25842458047137d03f648480fc8203021c33986751ebe1b0c76340ff811a021c9558f3881fb03f449d85d7154e0234043802f14b6172447c8abf1ad2220407f8ab3154229d43a78101133601944fe4101821200ba07fc0fd1276175c47c8abf0d4225d207ecaa701fa266c07f802f14b6040c55f81011566042649b8107870627f41db89d2820302340438d6910fe172c3a681008207) (ReplayFast.packedGroup 6 0x340078015000e00bc0198037155e273437090f514da2a8c02d856314e100ce00a8007005e02144b28feb0c8e09d413e8009006500de35580028067189c1f74015806e001a006c007001a005401980378b82000a019c00313de0edc00d89c2804b000c557800f0bf1008601580750bbd005600188ef11e2006ca8e88ab108a20bc001874b0112023400a89f712fa1e84372802b00fa4a0c4f59057124601544f140159fd609ac00a83b712f10056044808701160e7c1cd82d7068a1b744d6400d800e003c00185f9001a270c1db89ee801b547400185f9002a26540068991130e023404488ef11564cfc4c6887b24be24d44c9400d91de21ec0064015800617e4477887b105e0234043808b0dae0084135801505ae25941d3891f140625846b489528043037400140178ed254a41f58038801b29b40068992802b021c04582d2801f006c0014007800e289400186ab1291001e007879f000e249c2ed93628023006c07b400f8006003c50e80f7000e43fc493400f800e249c04286471fd654740a5827504fa0f9c48e825f06e5001e003897f000654744a486a51439001e00181cf148209ac503874b01160a5a001c0470006005400b80470022000c4bf83a7000e022404390f9071a28642e5802103c60794112813701ae28344ec8013001d00860018047000e0dbc504874f1016005c87c8a190b960e34008897f13b20194007c8071449000e008800f0042000c1d889408043005c1d28089010e022c18f8021004a0b543c281e31016214c8fc4021804209ac0018017000e08b401b8033075201f2019c007004209ac0194037937e00ce3cd858f01650096419885123f1008600b831f074a021c04582d1106a202c9a68003000e0e4c1d88a43137d000e00880070006011c044876500421c141918339070e0d34806931d06f50086010826b13ce001a010c017074a001c001808701160084049831f05a220d440590f9054d00864708006802300940088047022d004600380470022008407480148043004400b8021075a001c3cd90fb0bb22792010c0210b8a0e940158047011202343a7933f11520eb44f18ead0225008601081088023005c01080111522011c0108a11074a001c3cd90fb0bb2293c0228a648023001c3cd80170022017c01b809b074a1714044808d010e1d3436c8045006623a447e880d115222040f1859d091a123c87d82250bc212cc1fa85d9263628da01bc047011202340438a1d00921b6499f83f9006e22ba02fc5c5000e1e6c0238089011a021c2d088af10fe43ec2ec805f143a4e74504405f875a0ec487c899e8093001c3cd8047141228342ec8182804b005c023802507420e944ec40258b960084003804701120234043802514224a0c459880d03ca04dc8b18014804b011c010934d00f6200a010c025008e012451280210006249c503925f0daa21e443f884313b2172c044808b07420e6c39988e48093011c0018025124e1b8c003879928ae282450389d907420114a9e8a1c808b023404386d907f22ea401bc87f06c500960108017074a172c9a6880d075a278c01989ef075a0094a9e89f680671d3457c40258042005c9a683ad101221fc04680871ad2278a011c74d269d00863718007008e008c0108a1880471b8c00383ad00fa00863cd8944802f000c0238923075a249a008c10d008e281a003c9fd008e0eb451540038006001c87f89d2800f03f4001c047004600441c380110006022404680871e9e001c809401180220052001c003002a000c008c3ad020d003e1d6897c8007003c0018e830eca0214044808722c605241c3834d13ce3c6ca0284cb1cdd003e0018e830112022c008800f002b01144ec401180063a0c1d681030112022c007c38d2001003692f8986800f07bc8b14003800e000c0f7801122c6003a001c0030022003400740118762483a007c9a5075a267a001c0030d86429c0078681138e122a007c7950d8a1af400186c3000e045c00781f103d6004400b8793019a0054308860f21d61de486140159992044a007c007002a045c3618087001e3db4306857f1edd003e0038015010e000c08b800f0d7a1b0c01080331e5d008636180870c1e3dbc2bd805f09ad00560438003022e003c35e86c3002a382401284b3006e3cbc30580490042017e0478101091501262f3898f1be6283201bc0030d7a045c00a8025006707b448b887d0be5009636180871eda18343088f6f1e5e07b410c879310fa3a1c3b98021279e533c7a540158006045c36286bd0d86429c0f881eb0022005c3c980cd00423324308860f21d61dcc8b58015091500862f38a88801f1b0c8538f3b03d6004481a86112111001e00386c3000e000c04480870d7a1b140078f25205600448138017019a4044387811280231b1444192410f321d444c4400f800e1af400190a70022003c1859458801f003c0e18882801f003c06080bf0112021c78a8f271e324aec33982a30bd1004600386c50d7a000c044808700223c84814801702260334386900e802f1e643958ddb240d004600386c50d7a000c00b81170112021c308801102261cac6ed920722a23c4a00bc799022e044c008c611097e261c5038087011602f2003c08901164024003808b01121e5480540078112022c8048e3d00061afc0038799110640143cc878d1c7a022404580cd1ffe)))) (q (q (ReplayFast.packedGroup 6 0x1a245f14023801e01140118393223d008e007879926c600842ef4015801e0b1c007804529fe10242cc801500862c845de8d151b1e362411680228087003c02294ff0e9a026404d8ad301262f7c1eb85530086022204dc00f01321a840078045076211a465040998b322e743508d3a801f007c0078de317ce026469e809b0d1e02d42828c568137003c6c8801f1bc62f9c59f8c430d1e0c5c05a81a31bcd026600783ad19d5011603b800f008a007c6f186a717cd01161c980770132026c34f809308e6011204fc6a700ed026e03b86a70133007c0178d37000e02361d88c9e803f5474007801f011a02646218b3f17ce379c02d83211b5e1d3c6c88a7904d63faa04cc08d003e531404c8469011d02660468099173a1a544a58d38813302341d683b108d23172046c02f000e007c046808f99420ec469d408d805e01dc04686ad1739023600380770d5a0222045c3b1242102261d88b72810f0ec45ce401f801e015c00f8007005e52aa00fc00f00ae016c01585df0dca33ac1d693731a79003e00f8a4104d6021c3a5801b0492003c3558de11882363c59e86e100dd003e00d800e803f290413580870e96006c12486df0862007c5f08ad316be2ef4037c6470159007e12486990d5e377c03b801f00dd021e00d951d04922f8434c8ddf0d5610c46f0406f9fd609ac32386e12a3a1d2ca2883f1034601bc5698b5f014e2ef2037c74b0d3230fc59d8d391526363200ac37f010e0e845c48cbd00de33ac1c580150b3233a462e406f810e0e845c4806f0d4a339a043c37f00de2b4c5858b39010e1a9459f408795a60e2c00a859915de0a0459d406faa3a01bc57383a1181501be1cf83a715f9007e3d0801e802f1b4407c95e704e20e0caf583e905f2005c037828b06ee1534091832f0d2d01be43a806e802f57ac1f495e70c9a1da400b8ae30d9a05fc9d387b2810b0d9c1248367163102065458cdc80ff0edc4e88c7a80f709b45494023a88e21540114077800e1472032d51d000e00bc218806480eb0f9c1b9406b84e609e45df86650c92350a032c06b00ca1d2c37286471c820fc47f5826b029601d45648b55014e2e5a03ace4107e23fac13586990e96191c0a586e5183a01c658780a71a3501ae0328e4107e23fac135800700d60ec40038753029600ac56f869919062bcc6028ca50ace213a035c74b0c8e052c37283b116a22b140538b6e80cb001c02b952c80c3036cab5405780ae00841c98c292af9015e3cc805726cd00460088d2f075a3382008c909016a00442e08dce802300446e4802b1baa02d43558bd88023145c0088dcf016a18243a58da9013a158ca8e8c3b26ee23c4670839f0fbe1b746c34011816a1824008405d80c201746904061aa5e01840138d2280bb0174073406180ba349434a8b9880bb0184693805d1a461a645cc406180ba348c5cc88e1006631b202ec05d058e349c01580df1a410176163805d1a4252dc13594a107e2349ca8e8c170c8a1b943a58549160e029c688405d8022349a029c6d527dd009e00383850039000e0018026803b3904201801d08161cd43b48645018e4bdc33086832a520d7a003c34d070a0d74030805d008609ac87f8385000e00bc00d819115060ce4a37805280c301841c289d100ba010c13590ff000e239c017801b0286343c6ad8a830e9e2b52030c05d008609ac87f800711ce00bc4e8801b1a1e356c3a78ad500bf00743a284e080bb01741c280fa80bb01741c2834d06be1da43b2876b070a001c473802f03360564a91859300be0ce413c807e80bf1da43b2805e80bb001c3b587690eca43fc1c2802f01860dd49e580d101c201742c9952100bf00ac0a1405d82b209340d34007870a01740308007048e297497b93e900be056406880e509be2384af1859280bf06141bb853f279501769f48061000e091c52e90f925ee017428d805f00561b9c38b926b0d02050a02fd0f925ee01740a28061000e091c0c2806514ba017c0c8828700d50196065805f060e1ed2003c061000e45dc0cd83be80c30f24032834d00c24fa40ac92bf0eca1da40a1406580ca05e41c2834d00e2130c202923b0eca0dd4000835f030a006c02f80b50aae027a038c34d0ed248ec261406b80ee1362032c38506ee390c3b487650ed643fc1a6802f06ba27449e580c301a203945f580650b0618bc1668661082901961c281af0b26017e00d80b50d261a6c0a1802b0125001e085800680ab033c8ee8b0522f9012622f81a108b5008604081591195007e010892e8013007c0044047817609f400440458d4e1a345f1403d9bbe53fc6ec403784e20a3415f826880670a04012c393007900561c885990079003e5b983b7171100361e6863a800f331415440038006006c0068103000d00361d68007800e000c2e08015001a000c007843109161a644b24015801a00cc0128006801b000c00d8003001a00cc01b80930d32122c3228015139a43d43578e410dc20cdc203840314e201b42ac95fd06fa2a2201bc045005600540068003011a25744b093772692159c4ab807511cd00ce0038003001a00cc00d86ab0ee21a4424580030bf200bc4b2837100b6256c2ac895680671d4c0014015800e00bc00a8033006e0116001800701ba1a6418a848a806f000c3a58085011625944a9951d1fd602ec49f826b04be0a5c48f40338006) (q (ReplayFast.packedGroup 6 0x5474013863c807b00c4a8e8027002e00e4022803d0d56313201ec045007a00c401380391fd609ac3a5805307622c3c53c8d1a80a7009c00b86ab195d01160308030807b00e40188feb04d6547432386e1004e005c3a5803d28a20fc402980451809014e18f8070808b0ec460e403d807a31341928c1c807b0c7c1908d4680731a6400b4031802e1a640468027195202140188017181e58ca018c08d0062525c01380170d3258cc6238d99168a1b7498c806500e900c600b8f230071009e013801b042600c4279803c80732904135808d0e9602140228c0319162a4c5784031803600c401c804b8c9a26ac53186b7077a436201cc01b14821adca684031804e006c109803100e600e4013806d009500c601c808d004e006c3b7809d01024ddc477889300b601b4034805307824c640188039004e006c02d806d00d2008c029c08d0ede020404e875700a501b618a854901d9016e013808d00361dbc040809d0eae290402d95970dee03ca02dc0dd0072009c046806900a729ec9f7404b804e00f600b86ab0f2100e601c803d004e14141db806c807b0234013801b0072141400b86ab195500e637480278dc200cc7f5951d014a4ed401e951d00660244a0486e1014a3fac13a803904be1d7c01389dd276a0fc4ade80091466168c4e28e94808300243134031811a2d045968041074e00c461c4041811a0a3c59940318b96179c51481d91395008e27b94c7048255e43c787470e821c1c94f40178046005c02d80328047005c0328033011a259c2c38030802f0254304808d013a005c0258ad7171a2f3404a85630ea61dc447690fd011a0104029931902be008c5f24053812a1d4c3b888ed21fa02341ce839f1742008c5b04041811a2f0404a87530ee223d446380330c12024c02984bf21060eb41cf8691096e17842f38ba116c22fc40078bd701ba09c43b385d72a2e13ec13b886d0aa2151c0208b6480970254304809d2a3a021c5c28b530ac60224037804a8113021c04a8b852a3a2d4c00b809907462dfc1478b87012a158c9bb88f5118e3fac13a80910c122e0c0448093097e420c34884b70bc2028c5c74089aa3a0222043c0170132547404a809b073a0e7c5ad8b550ac60a3c5ae8b59010e02240494087a6ee23d44638feb04ea024404a8609097e420c34884b70bc2021c051c00f2a2e32142eb804081370184a8e80950c12027435c931921fe15941b886308133547404a8609013a2b3c5c08ac30ac6012c36e8acc802f02340e7801717020e84a8e8b8c802f0254304809d011a005c5c68b852a3a158c98c8b5300df1b745c14017812a182404e808d0132024c037856301364c641d68ba102be005c58d409b8132024c030cfeb2a3a0182037c08d0e962f343728feb2a3a09ac5ad806f1771026604a808d013602645e68feb018a09d45e4801b1909026638280950c1202742b18305012a158c3828609013a0264025c04b0679026e04a8609013a02343488bf1179e021c3a985630555026636a808d1782547435c4095811a006c04a809917420ec45bb409980360254a8e809916aa0ec45a840999c823fac13586470dc25474019874b07e2016455280a715920ec456240958066002404a8feb04ea50243138e40812b02347918be8812309f47f5408fa29224a2046c0ef014643fc0d880f680db30d434e8ac680b3100c32394090dc209d4265825f00b201b2045c0611fd5021ea8e8b6280eb1a9428a8a8a80cb145c07640458492021463a401399f2004caf1804480274da46a28075195a57ac1c180130bda003c67c90ff169226a40da90191e4617f2009c087002601d46564013a6d23514af583832bce022c00987a30496253a009d3691a8a57acaf383831ba601940098b4881174da46a295e707060d340328b49011629b41bc86e32bf5022e9b48d452bce0e0caf58dd3002733e46f680131bee1e844c2894e810f01d4af18cac80eb0edc67c406786ce024405a406580ca33e2018c15d133a287ca7d8237006210041144065a1fe01161db8cac802334cc0198b9b00ca30640228d2d1fd609ac3a586e10c8e1aac72086991a2634c41f88011014e1524584406580665474696804580361a7434580f51a6213cc0084033800e00ca021c5a3136628b42f189c6807b1b8432380748067084c03b86af0d52019404940238f420ccc37386fd002b415c007c015001e008c9104015805e00544d38015007a53fc007858b139234e43cd9175173a00cc638403d801e00542fe803d1a5234d42f3802107261644033805c807b531400a400f801e43fc0454015811a01140118043058a003c043803d0029010e021808f011a54746734043875a02340218045010e34dc5ce80af0d3234e2047c08d010e003c01e8c3c811b021c02180230dbe003ca9d80f6810f008c0468b73008a021a046c0430d56008c0478045808a010c01185f881131e8404a4045808a547432386e11c823fac017840300eb01b402c82c12749011600780452b023782022cbe10d56010e0078ceb076e43fc651403d8c8e01d2011d0ff001d007e1fc865d019100560468d36801f003c022801f002a2f8459c8d8b0046327c01e80331bbd00f62cc83b11a6d008e5f0838b11c234dc6f08325004619b4a71803d0aa615c2011c8e11bc22f8434a8dde802b0054011804301261a3c6f240438d42) (ReplayFast.packedGroup 6 0x1640018f230131004e00880092bce0d341c1800d0016004cafd868906f202d2004c00d002e002c0048685003201bc0198039009a2d0c0554019876e0052004c01b016a0044006800b0e0a00bc00c86b7071e0024791835d04ea132c31380a50f1a0d541ea814d0091006e0058695002a0edc01c401780220e3cabc824102a213dc09992d307a1005600880150b6e00340118010802b01c43a7800d001601940308081010a0c5c34a8b43002602d4135806a801b0054033801500b600c4005802b001a004404595e72bd609e409b80132bc601642728689019202d444b88fd13e603aa00ac00b002a551c03d4015816a00540098689001500566448010801b002c3a78685020a00c2005c011001a1e84045801b002a002c00b8365026e007c01880991746039c02c401f802200bc60795e700320d745d880130d6e009a00bc00d00360054008802f181e007c00c8035002e09d413e890a802f003400d8015005a002c04e80110f42303c0458685002e014c04c80590da60e7c0304017801a006c00a801f0016005c05c8037010d005e00887a1003e34146078019002d00de00680110036005401686850f420274607808b0da613dc06d402d8022303c00f80190f42341400580f51746005e00b81950661007e0088c0f007a00440178c0f001657ac09b804500221e8404580bf018a1b6c07380c08017004401780090afa007c00580292cd1007e008802f0afa007c9aa91e300c605fc97a401f8022303c0788019005e15f40048b6b003e1d1c3a083571c621194008802d005d007e0088c0f01e20064017801f005b1334198401f802200bc1af857d25ea064c0088463005d0036006801f01460e8403a401fa1fe01b200dc38f0021003600d80a70b9a1d3c05e8011011623f444b800d002a0224036801f0026098cb1880bb07d200da00fc06d001a004413c95e6802b3c8c008400d80220034135802c801b0044016801b014e1d3c048801f0dc2191c00680ad01450036048801f04fa09d4008801b014e17343a7808b008202d43ac86e10c8e23a445480bd1406022406a863903ce03ec068801501f21ee4058800c80831b8401780bd29064ed413a8040803f024c008801b0e9e022c05385cd11fa225c47288cd0026038413684bd2c62007c09b8f232bd6250c0259354805b579c0364011802200b403c8074805b032c0818047005a01a2023c103018e0044045805d01ca02dc02f804700e609e403dc6a1002501ce1db83c90135017e023808d01ae1a5405a805f04d609b4009806b8dc2520a02fc74f0f1620dc52480a880bb0044066800701da0e141d68695016a00740744037869a023c01b89dc805700c42e6805a80070edc001401180220174009802b016e018434780b50762017c039405d8dce01aa015c01102120eb432b8011005603fc71f95970ed25082015c3b70135009e34780b4802303b4081801100261a14013802b0152023403483f90d1e03f4150402b820600ac016c3ad00c900ae045810301c6031c008868501da004c083878b106e0eb40509154804f02bc04a805d00f6009a008c10301c603b4045802b0022025402e802701e600b418f807d045a14dc19391a11c0641846ff4011820603b404580dd0056038c069809b0166000c1c280290021037601580e30e9e041c03ec0c711b221341d691f900ca08b403e40d386ce0332045c0dd01a6022c06f40dd81de303c64480dc81df0404085808480d703bc03541018202042e36c8109aa3a004a083c3ad0101041634a95470169040e87f80cc82030eb4054406d80da0edc03a40a18102028404240ff816a004c3478047181e58c207ec4671c7e02d2007c5b5001d03ee23b800e81f3175c007401f8db2007a01dc0570075039e2e38a6e8007171c00140d5aad6185a063c0e701aa268c06340f7816e0ec40394077897601da033c039076e018200bc01700cd004e00b801280ff005c03f40f5802e30c2079c01718b101e600b8078809b005c02640ef802e25da002c017000902d600b80b481db005c56840eb802e2342074c017164d039e00b85c281cb005c51f40e3802e10ba070c01705d9037e00b88d481bb005c28440db802e0cd206bc0171051035600b81fe81a7005c62540cd802e54b2065c0172ac1031e00b949c818b005c55440c1802e2a3a05fc01714ed02f600b8ac08177005c6eb40b9802e327205bc017198d02ce00b8d3e815f005c6c140ab802e323a054c0171a39029e00b8da28147005c5a7409b802e31ea04cc01717dd025600b8c368123005c628408d802e307a044c0171be1021e00b8ca6810b005c66c4081802e304203ac01719f901ce00b8c6680e3005c66f406f802e301a036c017196501a600b8b1080cb005c5814061802e2e4a02dc017178d016600b8bdc80a7005c5b34047802e2e9a01cc01716f900ce00b8af48063005c5e94027802e2cba00dcdc1002f005ca8e8031011a43fc58c80270ede006c3d09630803700c400d808d21fe2c6200dc4f70061005e019801b002e00cc013808d00720edc67a403380623fac01980591c81005e0138017011a1a646544031803600c2022c27512aa00d601a80bb16d500f6af395eb0f422c32018c0170d3200f40188feb281200cc0238027002e01143558d9e808b01140188feb04d6191c370874b015a009c5a540458062))) (q (ReplayFast.packedGroup 3 0x32003c0030012015c9118339162e001c758400d8006002402b800b1366135c75f807712a100269118b19013e000c00494ad1459002e5218002800f0c8418f87d8800b001400190d5000e025c0a8819f198a01540fc400780064354003802f06b6002c00687410f0206841b280c3198a033c98b89a1083500368b380028017000c1ad8a43005e001c02881450336020c4cc92130f02449c0678aab0f1e1cfc72d8295038a010c007400996321a3c91140058726000e00483ad000600144e880f680130014001807f016d001628b80038012004401783830026007405a8015001a005c06d800b0e0a022c34a80050052) (q (ReplayFast.packedGroup 2 0xc01f80032446002400080050ec2248401d86450f1a548c2d3867c800b000c00080070012015c9118a2d000a0ce4a488279009e0092002d22300020a54a91400180060084519800900ae488c00589b3000a24dc600800d0b220ce42d182950aaa3114000400d80061d84490878d01b1001e0048007126e) (ReplayFast.packedGroup 0 0xc1c980031212)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38392 : (runProg 6 (evenMask 217) (s38392,get4 s38392 0) p38392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h31 h52 h63 h64 h76 h84 h90 h93 h94 h99 h102 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38392 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3449,(R Z7333 u28 28),(R u1 Z3 1)⟩,⟨(R Z704 u94 94),Z4421,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1740,(R Z5211 u102 102),Z1740,Z1740⟩,⟨(R Z2450 u127 127),Z6057,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u76 Z185 76),Z3677,(R Z7613 u99 99),(R u76 Z185 76)⟩,⟨Z926,Z4602,Z926,Z926⟩,⟨Z1936,Z5448,Z1936,Z1936⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6783 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3876,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z4973 u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u121 Z2126 121),Z5588,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2864 117),Z6902,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u76 Z574 76),Z4206,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1393 u95 95),(R (R Z5103 u84 84) u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2280,(R Z5714 u102 102),Z2280,Z2280⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7061 u99 99),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3503,Z7383,(R u65 Z22 65)⟩,⟨(R u71 Z746 71),Z4450,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1788,(R Z5247 u102 102),Z1788,Z1788⟩,⟨Z2485,Z6653,Z2485,Z2485⟩⟩,⟨⟨Z267,Z3725,(R Z7714 u99 99),Z267⟩,⟨Z976,Z4662,Z976,Z976⟩,⟨(R u7 Z1993 7),Z5485,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u52 Z2679 52),Z6813,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z410,Z4064,Z410,Z410⟩,⟨Z1195,(R Z5004 u102 102),Z1195,Z1195⟩,⟨(R Z2186 u122 122),Z5611,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2920,Z6927,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z590 76),(R Z4316 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u62 Z1510 62),(R Z5121 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2321 u61 61),(R Z5745 u102 102),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3305 126),Z7183,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3551,(R (R Z7446 u28 28) u99 99),(R u1 Z39 1)⟩,⟨(R u76 Z796 76),Z4494,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u52 Z1830 52),Z5289,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2506,Z6728,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z310 7),Z3758,(R Z7760 u28 28),(R u7 Z310 7)⟩,⟨(R u117 Z1062 117),Z4724,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2047,(R Z5515 u93 93),Z2047,Z2047⟩,⟨(R u117 Z2758 117),(R Z6844 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R Z4131 u84 84),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R Z1234 u84 84),Z5036,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2221,Z5638,Z2221,Z2221⟩,⟨(R u121 Z2957 121),(R Z6975 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,Z4344,Z632,Z632⟩,⟨Z1606,(R (R Z5142 u84 84) u102 102),Z1606,Z1606⟩,⟨(R u62 Z2354 62),Z5786,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3355,Z7240,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,Z7542,(R u65 Z71 65)⟩,⟨(R u65 Z851 65),Z4557,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z5425 u93 93),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z2605,(R Z6757 u99 99),Z2605,Z2605⟩⟩,⟨⟨(R u71 Z330 71),Z3829,(R Z7831 u99 99),(R u71 Z330 71)⟩,⟨Z1112,(R Z4923 u93 93),Z1112,Z1112⟩,⟨(R Z2082 u102 102),(R Z5554 u93 93),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6884,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z493,(R Z4163 u84 84),Z493,Z493⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5067 u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2253,Z5674,Z2253,Z2253⟩,⟨(R u121 Z3046 121),Z7022,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z675,(R Z4376 u93 93),Z675,Z675⟩,⟨(R u1 Z1672 1),(R Z5166 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,Z5825,Z2401,Z2401⟩,⟨Z3412,(R Z7274 u99 99),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3455,Z7340,(R u1 Z7 1)⟩,⟨(R u31 (R u7 Z713 7) 31),Z4431,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1753,(R Z5222 u93 93),Z1753,Z1753⟩,⟨Z2454,Z6097,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3691,Z7626,(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z4611,Z943,Z943⟩,⟨Z1945,(R Z5457 u102 102),Z1945,Z1945⟩,⟨(R u52 Z2667 52),Z6789,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z366 71),Z3880,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z4982,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2145,Z5592,Z2145,Z2145⟩,⟨Z2881,(R Z6910 u99 99),Z2881,Z2881⟩⟩,⟨⟨(R u76 Z578 76),(R Z4212 u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1426 76),(R (R Z5107 u84 84) u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2284 76),(R Z5725 u102 102),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u62 Z3193 62),(R Z7097 u28 28),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3519,Z7391,(R u65 Z26 65)⟩,⟨Z768,Z4462,Z768,Z768⟩,⟨Z1818,(R Z5259 u102 102),Z1818,Z1818⟩,⟨Z2489,Z6705,Z2489,Z2489⟩⟩,⟨⟨Z287,Z3733,Z7724,Z287⟩,⟨(R u52 Z983 52),Z4668,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u71 Z2012 71),Z5494,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u52 Z2683 52),Z6821,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4074,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1205,Z5012,Z1205,Z1205⟩,⟨Z2191,Z5617,Z2191,Z2191⟩,⟨(R Z2927 u116 116),(R Z6939 u99 99),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u76 Z594 76),Z4322,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u31 Z1554 31),(R (R Z5127 u84 84) u102 102),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2330,Z5756,Z2330,Z2330⟩,⟨Z3319,(R Z7192 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3611,(R Z7470 u99 99),(R u1 Z43 1)⟩,⟨(R u76 Z802 76),Z4506,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u52 Z1834 52),Z5300,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2541 121),(R Z6738 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3763,(R Z7798 u99 99),(R u7 Z317 7)⟩,⟨Z1079,(R Z4908 u84 84),Z1079,Z1079⟩,⟨Z2055,(R Z5523 u93 93),Z2055,Z2055⟩,⟨(R (R u117 Z2767 117) u125 125),Z6858,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4139 u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u57 Z1253 57),Z5045,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2237 u99 99),Z5645,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6981,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z649 u93 93),Z4351,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1649,(R Z5148 u84 84),Z1649,Z1649⟩,⟨(R u62 Z2362 62),Z5797,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3373,Z7245,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3649,Z7557,(R u7 (R u1 Z100 1) 7)⟩,⟨Z859,Z4564,Z859,Z859⟩,⟨Z1876,Z5431,Z1876,Z1876⟩,⟨(R Z2611 u122 122),Z6761,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z334,Z3840,Z7843,Z334⟩,⟨Z1121,Z4935,Z1121,Z1121⟩,⟨(R u57 Z2091 57),(R Z5561 u93 93),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z2816 126),Z6888,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4171 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u31 Z1358 31),(R (R Z5088 u84 84) u93 93),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R Z2264 u12 12),Z5687,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u121 Z3059 121),Z7027,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z679,(R Z4387 u93 93),Z679,Z679⟩,⟨(R u65 Z1695 65),(R Z5172 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2408,Z5838,Z2408,Z2408⟩,⟨Z3420,Z7279,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3470,Z7350,(R u1 Z14 1)⟩,⟨(R u7 Z720 7),Z4439,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u102 102),(R Z5233 u93 93),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2463,Z6281,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3707,(R Z7648 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z964 u84 84),Z4627,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1950,Z5464,Z1950,Z1950⟩,⟨(R u52 Z2671 52),Z6801,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z370 71),Z3884,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),Z4989,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2161,(R Z5598 u102 102),Z2161,Z2161⟩,⟨(R u52 Z2890 52),Z6916,(R u52 Z2890 52),(R u52 Z2890 52)⟩⟩,⟨⟨(R u76 Z582 76),Z4223,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u90 Z1433 90),(R (R Z5112 u84 84) u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u76 Z2288 76),(R Z5730 u102 102),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u126 Z3207 126),(R Z7145 u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3530,(R Z7416 u99 99),(R u65 Z30 65)⟩,⟨(R Z780 u12 12),(R Z4471 u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1822,(R Z5265 u102 102),Z1822,Z1822⟩,⟨Z2497,Z6718,Z2497,Z2497⟩⟩,⟨⟨(R Z296 u102 102),Z3739,(R Z7743 u28 28),(R Z296 u102 102)⟩,⟨Z1025,Z4684,Z1025,Z1025⟩,⟨(R u71 Z2023 71),Z5501,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u52 Z2689 52),(R Z6829 u28 28),(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u65 Z430 65),Z4086,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1217,Z5022,Z1217,Z1217⟩,⟨Z2204,Z5622,Z2204,Z2204⟩,⟨(R u57 Z2936 57),Z6955,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z598 76),Z4330,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R Z5132 u84 84),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2339,Z5768,Z2339,Z2339⟩,⟨Z3324,Z7198,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,Z7483,(R u65 Z63 65)⟩,⟨(R u1 Z814 1),(R Z4526 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1838 52),Z5310,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2548 121),Z6743,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3793,Z7809,(R u71 Z321 71)⟩,⟨Z1097,(R Z4912 u84 84),Z1097,Z1097⟩,⟨Z2074,(R Z5530 u93 93),Z2074,Z2074⟩,⟨Z2772,(R Z6864 u99 99),Z2772,Z2772⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4146 u84 84) u102 102),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5058 u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2241 u99 99),(R Z5658 u102 102),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3018,(R Z6996 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z653,Z4362,Z653,Z653⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5154 u84 84),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u62 Z2368 62),Z5804,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3380,(R Z7254 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3665,(R Z7589 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u90 Z895 90),Z4579,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1908,Z5435,Z1908,Z1908⟩,⟨(R u52 Z2619 52),Z6771,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z338 7),Z3860,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),Z4960,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2099 57),(R Z5569 u93 93),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u63 Z2833 63),Z6893,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4180 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1377,(R Z5093 u84 84),Z1377,Z1377⟩,⟨Z2271,Z5695,Z2271,Z2271⟩,⟨(R (R Z3094 u28 28) u64 64),Z7038,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z687,(R Z4400 u93 93),Z687,Z687⟩,⟨Z1712,(R Z5178 u84 84),Z1712,Z1712⟩,⟨Z2428,Z5850,Z2428,Z2428⟩,⟨Z3427,Z7289,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R Z7359 u28 28),(R u1 Z18 1)⟩,⟨(R u71 Z733 71),Z4443,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1764 u102 102),Z5238,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2478 u64 64),(R Z6409 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z261,Z3716,Z7684,Z261⟩,⟨Z969,Z4650,Z969,Z969⟩,⟨(R u7 Z1986 7),Z5474,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u52 Z2675 52),(R Z6808 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u1 Z392 1),Z3939,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1187,Z4996,Z1187,Z1187⟩,⟨Z2177,(R Z5602 u102 102),Z2177,Z2177⟩,⟨Z2908,Z6921,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z586 76),Z4236,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u31 Z1461 31),(R Z5117 u84 84),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2316 u61 61),(R Z5738 u102 102),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3301 126),(R Z7155 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R Z7437 u99 99),(R u65 Z34 65)⟩,⟨(R u76 Z790 76),Z4478,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u52 Z1826 52),Z5279,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2502,(R Z6724 u99 99),Z2502,Z2502⟩⟩,⟨⟨(R u7 Z304 7),Z3753,(R (R Z7751 u28 28) u99 99),(R u7 Z304 7)⟩,⟨(R Z1047 u53 53),Z4700,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z2038,(R Z5511 u93 93),Z2038,Z2038⟩,⟨(R u117 Z2746 117),Z6835,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨Z447,Z4114,Z447,Z447⟩,⟨(R Z1230 u84 84),Z5030,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2212,Z5627,Z2212,Z2212⟩,⟨(R u57 Z2947 57),Z6965,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z621,Z4337,Z621,Z621⟩,⟨(R u63 (R u31 Z1569 31) 63),(R (R Z5138 u84 84) u102 102),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R Z2346 u125 125),Z5774,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3337,Z7233,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,Z7498,(R u65 Z67 65)⟩,⟨(R u65 Z843 65),(R Z4546 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1862,(R Z5421 u93 93),Z1862,Z1862⟩,⟨(R u52 Z2572 52),Z6751,(R u52 Z2572 52),(R u52 Z2572 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3818,(R Z7823 u99 99),(R u71 Z326 71)⟩,⟨Z1102,(R Z4916 u84 84),Z1102,Z1102⟩,⟨(R Z2078 u102 102),(R (R Z5540 u93 93) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 Z2789 62),Z6871,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4154 u84 84),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u90 Z1322 90),(R (R Z5062 u84 84) u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2245,Z5667,Z2245,Z2245⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7016 u99 99),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z664,(R Z4371 u93 93),Z664,Z664⟩,⟨(R Z1658 u94 94),(R Z5160 u84 84),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2386 126),Z5817,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,Z7268,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z164,Z3671,(R Z7593 u28 28),Z164⟩,⟨(R u90 Z908 90),Z4590,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1919 u102 102),Z5440,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2652,Z6775,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z342 7),Z3868,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z4967 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z5575 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u117 Z2854 117),Z6897,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u76 Z529 76),Z4195,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1389 u95 95),(R Z5097 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u76 Z2275 76),Z5705,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3116,Z7048,Z3116,Z3116⟩⟩,⟨⟨(R Z699 u94 94),(R Z4412 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1729,(R Z5185 u84 84),Z1729,Z1729⟩,⟨Z2438,Z5866,Z2438,Z2438⟩,⟨Z3443,(R Z7300 u99 99),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3451,Z7335,(R u1 Z4 1)⟩,⟨Z705,Z4422,Z705,Z705⟩,⟨Z1741,Z5216,Z1741,Z1741⟩,⟨(R Z2451 u127 127),(R Z6061 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3679,(R Z7614 u99 99),(R Z190 u84 84)⟩,⟨Z938,Z4603,Z938,Z938⟩,⟨Z1937,Z5449,Z1937,Z1937⟩,⟨(R (R Z2663 u99 99) u116 116),Z6785,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3877,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R Z4977 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),Z5589,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2876 u127 127),Z6905,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u76 Z575 76),Z4207,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u90 Z1421 90),(R (R (R Z5104 u84 84) u93 93) u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u76 Z2281 76),(R Z5715 u102 102),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R Z3123 u116 116) u122 122),Z7062,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3505,Z7384,(R u65 Z23 65)⟩,⟨(R u71 Z749 71),Z4451,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1789,Z5253,Z1789,Z1789⟩,⟨Z2486,Z6661,Z2486,Z2486⟩⟩,⟨⟨Z268,Z3727,(R Z7717 u99 99),Z268⟩,⟨(R u52 Z977 52),Z4663,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u7 Z1995 7),Z5486,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u52 Z2680 52),Z6814,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4067 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,(R Z5005 u102 102),Z1197,Z1197⟩,⟨(R Z2187 u122 122),Z5612,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2924,Z6928,Z2924,Z2924⟩⟩,⟨⟨(R u76 Z591 76),Z4318,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u62 Z1515 62),(R Z5122 u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2322,(R Z5750 u102 102),Z2322,Z2322⟩,⟨(R u126 Z3306 126),Z7185,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z7448 u28 28),(R u1 Z40 1)⟩,⟨(R u76 Z797 76),Z4495,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1831,Z5290,Z1831,Z1831⟩,⟨(R u57 Z2509 57),Z6731,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3759,(R Z7762 u28 28),(R u7 Z314 7)⟩,⟨(R Z1070 u93 93),(R Z4904 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2048,(R Z5516 u93 93),Z2048,Z2048⟩,⟨(R u117 Z2761 117),(R Z6845 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R (R Z466 u12 12) u26 26),(R Z4132 u84 84),(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨Z1235,Z5040,Z1235,Z1235⟩,⟨Z2222,Z5640,Z2222,Z2222⟩,⟨(R u121 Z2961 121),Z6976,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z638,Z4347,Z638,Z638⟩,⟨(R u31 Z1614 31),(R (R Z5143 u84 84) u102 102),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u62 Z2356 62),Z5793,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3357,(R Z7241 u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R Z7547 u99 99),Z88⟩,⟨(R u65 Z853 65),Z4558,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z5426 u93 93),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6758,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z3830,Z7833,(R u71 Z331 71)⟩,⟨Z1114,Z4924,Z1114,Z1114⟩,⟨Z2083,(R Z5556 u93 93),Z2083,Z2083⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6885,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z512,(R Z4166 u84 84),Z512,Z512⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5068 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2254,Z5675,Z2254,Z2254⟩,⟨(R u121 Z3047 121),Z7023,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z676,(R (R Z4379 u93 93) u102 102),Z676,Z676⟩,⟨(R u1 Z1675 1),(R Z5167 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2402,Z5826,Z2402,Z2402⟩,⟨Z3413,(R Z7275 u99 99),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3456,Z7342,(R u1 Z9 1)⟩,⟨(R u7 Z714 7),Z4434,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1754,(R Z5227 u93 93),Z1754,Z1754⟩,⟨Z2458,Z6149,Z2458,Z2458⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3692,Z7627,(R u7 (R u1 Z206 1) 7)⟩,⟨Z954,Z4614,Z954,Z954⟩,⟨Z1946,(R Z5458 u102 102),Z1946,Z1946⟩,⟨(R u52 Z2668 52),(R Z6796 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z367 71),Z3881,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),Z4983,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2151,Z5593,Z2151,Z2151⟩,⟨(R u52 Z2884 52),Z6911,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z579 76),Z4214,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1427,(R (R Z5108 u84 84) u93 93),Z1427,Z1427⟩,⟨Z2285,(R Z5726 u102 102),Z2285,Z2285⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7130 u28 28) u99 99),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3521,Z7396,(R u65 Z27 65)⟩,⟨Z773,Z4463,Z773,Z773⟩,⟨Z1819,(R Z5261 u102 102),Z1819,Z1819⟩,⟨Z2490,Z6713,Z2490,Z2490⟩⟩,⟨⟨Z290,Z3735,Z7727,Z290⟩,⟨(R u52 Z986 52),Z4675,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u71 Z2013 71),Z5496,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u52 Z2684 52),(R Z6822 u99 99),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4080 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1206,Z5014,Z1206,Z1206⟩,⟨Z2194,Z5618,Z2194,Z2194⟩,⟨Z2928,Z6940,Z2928,Z2928⟩⟩,⟨⟨(R u76 Z595 76),Z4324,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u31 Z1555 31),(R Z5128 u84 84),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2332,Z5758,Z2332,Z2332⟩,⟨Z3321,Z7194,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,Z7475,(R u1 Z44 1)⟩,⟨(R u76 Z803 76),(R Z4514 u102 102),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u52 Z1835 52),Z5301,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u121 Z2542 121),Z6740,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3764,(R Z7799 u99 99),(R u71 Z318 71)⟩,⟨Z1082,(R Z4909 u84 84),Z1082,Z1082⟩,⟨Z2061,(R Z5525 u93 93),Z2061,Z2061⟩,⟨(R (R u117 Z2769 117) u125 125),Z6859,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z473,(R Z4140 u84 84),Z473,Z473⟩,⟨(R u57 Z1254 57),Z5048,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2238,Z5650,Z2238,Z2238⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6991,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z650 u93 93),Z4352,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1650,(R Z5150 u84 84),Z1650,Z1650⟩,⟨(R u62 Z2364 62),Z5799,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,Z7247,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3651,(R Z7568 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z864,Z4566,Z864,Z864⟩,⟨Z1893,(R Z5432 u102 102),Z1893,Z1893⟩,⟨(R (R Z2612 u116 116) u122 122),Z6766,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z3854,Z7845,(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),(R Z4952 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2093 57),(R Z5564 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2825,Z6889,Z2825,Z2825⟩⟩,⟨⟨(R Z518 u12 12),(R Z4172 u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1369,(R Z5089 u84 84),Z1369,Z1369⟩,⟨(R Z2266 u12 12),Z5688,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u121 Z3060 121),Z7028,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z680,(R Z4391 u93 93),Z680,Z680⟩,⟨(R u65 Z1703 65),(R Z5173 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2411 63),Z5840,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3422,Z7283,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3471,(R Z7356 u28 28),(R u1 Z15 1)⟩,⟨(R u31 (R u7 Z722 7) 31),Z4440,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1761 u102 102),Z5235,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2472,Z6305,Z2472,Z2472⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3708,Z7663,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z966 u84 84),Z4631,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,Z5466,Z1977,Z1977⟩,⟨(R u52 Z2672 52),Z6802,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z386,Z3885,Z386,Z386⟩,⟨(R u71 Z1171 71),(R Z4991 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2162,(R Z5599 u102 102),Z2162,Z2162⟩,⟨(R u52 Z2897 52),Z6917,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z583 76),Z4227,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5113 u84 84) u93 93),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2289,(R Z5732 u102 102),Z2289,Z2289⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7148,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3531,Z7418,(R u65 Z31 65)⟩,⟨Z782,(R Z4472 u102 102),Z782,Z782⟩,⟨Z1823,(R Z5266 u102 102),Z1823,Z1823⟩,⟨Z2498,Z6719,Z2498,Z2498⟩⟩,⟨⟨(R Z297 u102 102),Z3741,(R Z7744 u28 28),(R Z297 u102 102)⟩,⟨Z1028,Z4687,Z1028,Z1028⟩,⟨Z2030,Z5506,Z2030,Z2030⟩,⟨(R u52 Z2690 52),Z6831,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u65 Z431 65),Z4096,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,Z5023,Z1223,Z1223⟩,⟨Z2207,Z5623,Z2207,Z2207⟩,⟨(R u57 Z2937 57),Z6959,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z599,Z4332,Z599,Z599⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5133 u84 84),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R Z2342 u125 125),Z5769,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3326,Z7201,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,Z7485,(R u65 Z64 65)⟩,⟨(R u1 Z817 1),(R Z4530 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1855,(R Z5418 u93 93),Z1855,Z1855⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6744,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3795,(R Z7818 u99 99),(R u71 Z322 71)⟩,⟨Z1099,(R Z4913 u84 84),Z1099,Z1099⟩,⟨Z2075,(R (R Z5532 u93 93) u102 102),Z2075,Z2075⟩,⟨(R u62 Z2783 62),(R Z6865 u99 99),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4147 u84 84) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1276 121),(R (R Z5059 u84 84) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R Z5661 u102 102),Z2242,Z2242⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6997 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z654,Z4363,Z654,Z654⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5155 u84 84),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨(R u126 Z2377 126),Z5805,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3382,(R Z7256 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3666,(R (R Z7590 u28 28) u99 99),Z141⟩,⟨Z897,Z4582,Z897,Z897⟩,⟨(R u117 Z1909 117),Z5436,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u52 Z2620 52),(R Z6772 u99 99),(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z339 7),Z3861,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),Z4961,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2112 121),(R Z5570 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 Z2834 63),(R Z6894 u99 99),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4182 u84 84),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1381,(R Z5094 u84 84),Z1381,Z1381⟩,⟨(R u76 Z2272 76),Z5696,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3103,Z7042,Z3103,Z3103⟩⟩,⟨⟨Z689,(R Z4403 u93 93),Z689,Z689⟩,⟨Z1723,(R Z5180 u84 84),Z1723,Z1723⟩,⟨Z2431,Z5854,Z2431,Z2431⟩,⟨Z3428,Z7291,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,Z7371,(R u65 Z19 65)⟩,⟨(R u71 Z736 71),Z4446,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1773,Z5241,Z1773,Z1773⟩,⟨(R Z2480 u64 64),Z6521,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z262,Z3718,(R Z7692 u28 28),Z262⟩,⟨Z971,Z4654,Z971,Z971⟩,⟨(R u7 Z1987 7),Z5475,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u52 Z2676 52),Z6810,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R u1 Z398 1),Z3947,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1189,Z4997,Z1189,Z1189⟩,⟨Z2180,(R Z5603 u102 102),Z2180,Z2180⟩,⟨Z2912,(R Z6922 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z587 76),Z4247,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1472 u61 61),(R Z5118 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2318 u61 61),(R Z5740 u102 102),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3302 126),Z7163,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,Z7439,(R u1 Z36 1)⟩,⟨(R u76 Z791 76),Z4486,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1827,Z5280,Z1827,Z1827⟩,⟨Z2503,Z6725,Z2503,Z2503⟩⟩,⟨⟨(R u7 Z305 7),Z3754,(R (R Z7753 u28 28) u99 99),(R u7 Z305 7)⟩,⟨(R Z1049 u53 53),Z4703,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2041,(R Z5512 u93 93),Z2041,Z2041⟩,⟨(R u117 Z2748 117),(R Z6840 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z458,Z4115,Z458,Z458⟩,⟨(R Z1231 u84 84),Z5031,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2215,Z5629,Z2215,Z2215⟩,⟨(R (R u57 Z2948 57) u61 61),Z6970,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z623,Z4340,Z623,Z623⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R Z5139 u84 84) u102 102),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R Z2347 u125 125),Z5776,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,Z7235,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R Z7512 u28 28),(R u65 Z68 65)⟩,⟨(R u65 Z845 65),(R Z4547 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z5422 u93 93),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u52 Z2576 52),Z6752,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 Z327 71),Z3823,(R Z7826 u99 99),(R u71 Z327 71)⟩,⟨Z1103,(R Z4918 u84 84),Z1103,Z1103⟩,⟨(R Z2079 u102 102),(R Z5544 u93 93),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u62 Z2790 62),Z6874,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4155 u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u90 Z1328 90),(R Z5063 u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2247,Z5670,Z2247,Z2247⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7017 u99 99),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z666,(R Z4372 u93 93),Z666,Z666⟩,⟨Z1659,(R Z5162 u84 84),Z1659,Z1659⟩,⟨(R u126 Z2390 126),Z5820,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3388,Z7269,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3672,(R Z7594 u28 28),(R Z165 u12 12)⟩,⟨Z909,Z4592,Z909,Z909⟩,⟨Z1925,Z5441,Z1925,Z1925⟩,⟨Z2657,Z6776,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z343 7),Z3873,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z4969 u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u121 Z2121 121),(R Z5579 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2855 117),Z6898,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z535,Z4196,Z535,Z535⟩,⟨(R Z1390 u95 95),(R Z5099 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2276,(R Z5708 u102 102),Z2276,Z2276⟩,⟨(R (R Z3118 u116 116) u122 122),Z7052,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4414 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1734,(R Z5190 u84 84),Z1734,Z1734⟩,⟨Z2440,Z6017,Z2440,Z2440⟩,⟨Z3445,Z7303,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3452,Z7338,(R u1 Z5 1)⟩,⟨(R u7 Z707 7),Z4423,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,Z5217,Z1746,Z1746⟩,⟨(R Z2452 u127 127),Z6081,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z194,Z3689,(R Z7615 u99 99),Z194⟩,⟨Z940,Z4604,Z940,Z940⟩,⟨Z1940,Z5452,Z1940,Z1940⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6786 u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3878,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z4979,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2131,Z5590,Z2131,Z2131⟩,⟨Z2878,Z6906,Z2878,Z2878⟩⟩,⟨⟨(R u76 Z576 76),(R Z4210 u102 102),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5105 u84 84) u93 93),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2282,(R Z5718 u102 102),Z2282,Z2282⟩,⟨(R u62 Z3191 62),Z7064,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3506,Z7388,(R u65 Z24 65)⟩,⟨Z758,Z4459,Z758,Z758⟩,⟨Z1790,Z5256,Z1790,Z1790⟩,⟨Z2487,Z6677,Z2487,Z2487⟩⟩,⟨⟨Z269,Z3729,Z7718,Z269⟩,⟨(R u52 Z980 52),Z4666,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R u7 Z1996 7),Z5489,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u52 Z2681 52),Z6815,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4068 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1200,(R Z5006 u102 102),Z1200,Z1200⟩,⟨(R Z2188 u122 122),Z5614,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2925 u116 116),Z6929,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u76 Z592 76),Z4319,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u62 Z1516 62),(R Z5124 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2323,Z5754,Z2323,Z2323⟩,⟨Z3317,Z7190,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R Z7449 u28 28),(R u1 Z41 1)⟩,⟨Z800,Z4496,Z800,Z800⟩,⟨(R u52 Z1832 52),Z5292,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u121 Z2535 121),Z6733,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3760,(R Z7763 u28 28),(R u7 Z315 7)⟩,⟨Z1076,(R Z4906 u84 84),Z1076,Z1076⟩,⟨Z2052,(R Z5518 u93 93),Z2052,Z2052⟩,⟨(R u117 Z2764 117),(R Z6856 u99 99),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z4136 u84 84) u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u57 Z1248 57),Z5042,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2234,Z5641,Z2234,Z2234⟩,⟨(R u121 Z2962 121),Z6978,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z646 u93 93),Z4348,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1620,(R (R Z5145 u84 84) u102 102),Z1620,Z1620⟩,⟨(R u62 Z2358 62),Z5794,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3359,Z7243,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3645,(R Z7548 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),Z4559,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1870 u116 116),(R Z5428 u93 93),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6759,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z3833,Z7837,(R u71 Z332 71)⟩,⟨Z1115,Z4925,Z1115,Z1115⟩,⟨(R u57 Z2086 57),(R Z5557 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2809 126),Z6886,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4167 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5070 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2256,Z5678,Z2256,Z2256⟩,⟨(R u121 Z3048 121),Z7024,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z677,(R Z4383 u93 93),Z677,Z677⟩,⟨(R u65 Z1692 65),(R Z5169 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2404 63),Z5829,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3415,(R Z7277 u99 99),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,(R Z7343 u28 28),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),Z4435,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R Z5228 u93 93),Z1758,Z1758⟩,⟨Z2459,Z6213,Z2459,Z2459⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3694,Z7631,(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,Z4615,Z958,Z958⟩,⟨Z1948,(R Z5459 u102 102),Z1948,Z1948⟩,⟨(R u52 Z2669 52),(R Z6799 u99 99),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z368 71),Z3882,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),Z4985,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2157,Z5595,Z2157,Z2157⟩,⟨(R u52 Z2885 52),Z6912,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z580 76),Z4215,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1430 76),(R (R Z5109 u84 84) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2286 76),(R Z5727 u102 102),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z3201 126),(R Z7132 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3524,Z7398,(R u65 Z28 65)⟩,⟨Z774,Z4464,Z774,Z774⟩,⟨Z1820,(R Z5262 u102 102),Z1820,Z1820⟩,⟨Z2491,Z6714,Z2491,Z2491⟩⟩,⟨⟨Z294,Z3737,Z7729,Z294⟩,⟨(R u52 Z989 52),Z4676,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u71 Z2018 71),Z5497,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u52 Z2685 52),Z6823,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R u65 Z427 65),Z4082,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1207,Z5015,Z1207,Z1207⟩,⟨Z2196,Z5619,Z2196,Z2196⟩,⟨(R Z2929 u116 116),Z6941,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4327 u102 102),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5129 u84 84),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2334,Z5759,Z2334,Z2334⟩,⟨Z3322,(R Z7195 u99 99),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,Z7479,(R u1 Z45 1)⟩,⟨Z808,(R Z4518 u102 102),Z808,Z808⟩,⟨Z1836,Z5304,Z1836,Z1836⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6741 u99 99),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3780,Z7804,(R u71 Z319 71)⟩,⟨Z1083,(R (R Z4910 u84 84) u102 102),Z1083,Z1083⟩,⟨Z2062,(R Z5526 u93 93),Z2062,Z2062⟩,⟨(R (R u117 Z2770 117) u125 125),Z6860,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4142 u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5049,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2239 u99 99),(R Z5653 u102 102),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6993 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z651 u93 93),Z4359,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1651,(R Z5151 u84 84),Z1651,Z1651⟩,⟨(R u62 Z2365 62),Z5800,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3376,(R (R Z7250 u28 28) u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3661,(R Z7578 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z877,Z4570,Z877,Z877⟩,⟨(R Z1894 u53 53),Z5433,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2613,Z6767,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z3858,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),Z4953,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2095 57),(R Z5566 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z2830 63),Z6890,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z519,(R Z4178 u84 84),Z519,Z519⟩,⟨Z1375,(R Z5090 u84 84),Z1375,Z1375⟩,⟨(R Z2267 u12 12),Z5691,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3069 u127 127),Z7030,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z682,(R Z4396 u93 93),Z682,Z682⟩,⟨(R u65 Z1704 65),(R Z5175 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2413 63),Z5841,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3424,Z7284,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,(R Z7357 u28 28),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),Z4441,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1762,(R Z5236 u102 102),Z1762,Z1762⟩,⟨(R Z2475 u64 64),Z6329,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3710,(R Z7669 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z967 u84 84),Z4641,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),Z5470,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u52 Z2673 52),Z6803,(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z387,Z3914,Z387,Z387⟩,⟨(R u71 Z1174 71),Z4992,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,(R Z5600 u102 102),Z2171,Z2171⟩,⟨(R Z2902 u64 64),Z6919,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u76 Z584 76),Z4231,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u76 Z1439 76),(R Z5115 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2295,(R Z5735 u102 102),Z2295,Z2295⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7153 u99 99),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3533,Z7422,(R u65 Z32 65)⟩,⟨(R Z783 u12 12),Z4474,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u52 Z1824 52),Z5271,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2500,Z6720,Z2500,Z2500⟩⟩,⟨⟨(R Z298 u102 102),Z3750,(R (R Z7749 u28 28) u99 99),(R Z298 u102 102)⟩,⟨Z1044,Z4688,Z1044,Z1044⟩,⟨Z2035,(R Z5509 u93 93),Z2035,Z2035⟩,⟨(R u52 Z2691 52),(R Z6832 u99 99),(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨Z436,Z4103,Z436,Z436⟩,⟨Z1228,Z5027,Z1228,Z1228⟩,⟨Z2209,Z5625,Z2209,Z2209⟩,⟨(R u57 Z2940 57),Z6960,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z609,Z4334,Z609,Z609⟩,⟨(R u31 Z1564 31),(R Z5135 u84 84),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2344 u125 125),Z5771,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3328,(R Z7217 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R Z7491 u28 28),(R u65 Z65 65)⟩,⟨(R u1 Z823 1),(R Z4535 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1857,(R Z5419 u93 93),Z1857,Z1857⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6745,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3799,(R Z7819 u99 99),(R u71 Z324 71)⟩,⟨Z1100,(R Z4914 u84 84),Z1100,Z1100⟩,⟨Z2076,(R (R Z5535 u93 93) u102 102),Z2076,Z2076⟩,⟨(R u62 Z2786 62),(R Z6866 u99 99),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4150 u84 84),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u121 Z1277 121),(R Z5060 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,Z5663,Z2243,Z2243⟩,⟨(R u57 Z3021 57),(R Z7009 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z657,Z4364,Z657,Z657⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5158 u84 84),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨(R u126 Z2380 126),Z5808,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3384,(R Z7265 u99 99),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3668,(R Z7591 u28 28),(R Z162 u12 12)⟩,⟨(R u90 Z899 90),Z4583,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1911 117),Z5437,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u52 Z2623 52),Z6773,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z340 7),Z3863,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z4964,Z1129,Z1129⟩,⟨(R u121 Z2115 121),(R Z5572 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2848 u53 53),Z6895,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4183 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1387,(R Z5095 u84 84),Z1387,Z1387⟩,⟨Z2273,Z5699,Z2273,Z2273⟩,⟨Z3104,Z7045,Z3104,Z3104⟩⟩,⟨⟨Z693,(R Z4404 u93 93),Z693,Z693⟩,⟨Z1724,(R Z5181 u84 84),Z1724,Z1724⟩,⟨Z2432,Z5855,Z2432,Z2432⟩,⟨Z3430,Z7295,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z7378 u99 99),(R u65 Z20 65)⟩,⟨(R u71 Z740 71),Z4447,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1779,Z5242,Z1779,Z1779⟩,⟨Z2481,(R Z6633 u99 99),Z2481,Z2481⟩⟩,⟨⟨Z263,Z3719,(R Z7693 u28 28),Z263⟩,⟨Z973,Z4655,Z973,Z973⟩,⟨(R u7 Z1990 7),Z5479,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u52 Z2677 52),(R Z6811 u99 99),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4050 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1191,Z5000,Z1191,Z1191⟩,⟨(R Z2183 u122 122),(R Z5606 u102 102),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2913,(R Z6925 u99 99),Z2913,Z2913⟩⟩,⟨⟨(R u76 Z588 76),(R Z4314 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u62 Z1504 62),(R Z5119 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2319 u61 61),(R Z5741 u102 102),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3303 126),Z7173,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3547,Z7440,(R u1 Z37 1)⟩,⟨Z794,Z4487,Z794,Z794⟩,⟨(R u52 Z1828 52),Z5286,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2504,Z6726,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z306 7),Z3756,(R Z7754 u28 28),(R u7 Z306 7)⟩,⟨(R u117 Z1053 117),Z4704,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2042,(R Z5513 u93 93),Z2042,Z2042⟩,⟨(R u117 Z2755 117),(R (R Z6841 u28 28) u99 99),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z4122 u84 84),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1232,Z5033,Z1232,Z1232⟩,⟨Z2216,Z5630,Z2216,Z2216⟩,⟨(R u121 Z2955 121),(R Z6972 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z625,Z4342,Z625,Z625⟩,⟨(R u63 (R u31 Z1572 31) 63),(R (R Z5140 u84 84) u102 102),(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨Z2348,Z5777,Z2348,Z2348⟩,⟨Z3352,Z7237,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R (R Z7524 u28 28) u99 99),(R u65 Z69 65)⟩,⟨(R u65 Z847 65),Z4554,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1866 u99 99),(R Z5423 u93 93),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2585,(R Z6754 u28 28),Z2585,Z2585⟩⟩,⟨⟨(R u71 Z328 71),Z3824,(R Z7827 u99 99),(R u71 Z328 71)⟩,⟨Z1105,(R Z4919 u84 84),Z1105,Z1105⟩,⟨(R Z2080 u102 102),(R Z5548 u93 93),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u62 Z2792 62),Z6875,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4159 u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5064 u84 84),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2248,Z5672,Z2248,Z2248⟩,⟨(R u57 Z3032 57),(R Z7019 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z667,(R Z4374 u93 93),Z667,Z667⟩,⟨(R u1 Z1663 1),(R Z5163 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2393 126),Z5821,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3390,Z7271,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3674,(R Z7596 u28 28),(R Z166 u12 12)⟩,⟨(R u90 Z910 90),Z4594,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1928,Z5444,Z1928,Z1928⟩,⟨(R (R Z2660 u99 99) u116 116),Z6779,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3874,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R Z4971 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),(R Z5584 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2857,Z6900,Z2857,Z2857⟩⟩,⟨⟨Z545,(R Z4199 u93 93),Z545,Z545⟩,⟨Z1391,(R Z5100 u84 84),Z1391,Z1391⟩,⟨(R u76 Z2277 76),(R Z5710 u102 102),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R Z3119 u116 116) u122 122),Z7056,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4415 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1735,(R Z5208 u93 93),Z1735,Z1735⟩,⟨(R Z2448 u127 127),Z6029,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3446,(R Z7322 u28 28),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3454,Z7339,(R u1 Z6 1)⟩,⟨(R u7 Z710 7),(R Z4427 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1752,Z5220,Z1752,Z1752⟩,⟨(R Z2453 u127 127),Z6089,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3690,Z7623,(R u7 (R u1 Z195 1) 7)⟩,⟨Z942,Z4610,Z942,Z942⟩,⟨Z1943,(R Z5454 u102 102),Z1943,Z1943⟩,⟨(R Z2665 u99 99),Z6788,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z365 71),Z3879,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),Z4981,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z5591,Z2136,Z2136⟩,⟨(R u52 Z2879 52),Z6909,(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4211 u102 102),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u90 Z1424 90),(R (R Z5106 u84 84) u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u76 Z2283 76),(R Z5720 u102 102),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u62 Z3192 62),(R Z7075 u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3517,Z7389,(R u65 Z25 65)⟩,⟨Z762,Z4460,Z762,Z762⟩,⟨Z1791,(R Z5258 u102 102),Z1791,Z1791⟩,⟨Z2488,Z6685,Z2488,Z2488⟩⟩,⟨⟨Z270,Z3732,Z7723,Z270⟩,⟨Z982,Z4667,Z982,Z982⟩,⟨(R u71 Z2007 71),Z5492,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u52 Z2682 52),Z6817,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u65 Z421 65),Z4071,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1203,(R Z5010 u102 102),Z1203,Z1203⟩,⟨Z2189,Z5615,Z2189,Z2189⟩,⟨(R Z2926 u116 116),Z6931,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u76 Z593 76),Z4320,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u62 Z1520 62),(R Z5125 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2326,Z5755,Z2326,Z2326⟩,⟨Z3318,Z7191,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R Z7469 u99 99),(R u1 Z42 1)⟩,⟨(R u76 Z801 76),Z4504,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1833,Z5298,Z1833,Z1833⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6735,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3762,(R Z7765 u28 28),(R u7 Z316 7)⟩,⟨Z1077,(R (R Z4907 u84 84) u93 93),Z1077,Z1077⟩,⟨Z2053,(R Z5519 u93 93),Z2053,Z2053⟩,⟨(R (R u117 Z2766 117) u125 125),Z6857,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4138 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1250 57),Z5044,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2236 u99 99),Z5644,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u121 Z2963 121),Z6979,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z647,Z4350,Z647,Z647⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5146 u84 84) u102 102),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2360 62),Z5796,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3372,Z7244,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3647,Z7553,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z856 65),Z4562,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5429 u93 93),Z1871,Z1871⟩,⟨(R (R Z2610 u116 116) u122 122),Z6760,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z3835,Z7839,(R u71 Z333 71)⟩,⟨Z1118,Z4929,Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R Z5560 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2813 126),Z6887,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4168 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,(R Z5071 u84 84),Z1341,Z1341⟩,⟨Z2259,Z5680,Z2259,Z2259⟩,⟨(R u121 Z3058 121),Z7026,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z678,(R Z4384 u93 93),Z678,Z678⟩,⟨(R u65 Z1694 65),(R Z5170 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2407 63),Z5835,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3417,Z7278,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3469,Z7348,(R u1 Z13 1)⟩,⟨(R u31 (R u7 Z719 7) 31),Z4437,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R Z1759 u102 102),(R Z5229 u93 93),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2461,Z6273,Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3696,(R Z7647 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z961,Z4616,Z961,Z961⟩,⟨Z1949,(R Z5462 u102 102),Z1949,Z1949⟩,⟨(R u52 Z2670 52),Z6800,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u71 Z369 71),Z3883,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z4986,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2159,Z5596,Z2159,Z2159⟩,⟨Z2888,Z6914,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z581 76),Z4219,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5110 u84 84) u93 93),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u76 Z2287 76),(R Z5729 u102 102),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3202 126),(R Z7133 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3528,(R Z7413 u28 28),(R u65 Z29 65)⟩,⟨(R Z779 u12 12),(R Z4470 u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u52 Z1821 52),(R Z5263 u102 102),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2495,Z6715,Z2495,Z2495⟩⟩,⟨⟨(R Z295 u102 102),Z3738,(R (R Z7741 u28 28) u99 99),(R Z295 u102 102)⟩,⟨Z1023,Z4683,Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z5500,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u52 Z2686 52),Z6826,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u65 Z428 65),Z4084,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,Z5019,Z1210,Z1210⟩,⟨Z2198,Z5620,Z2198,Z2198⟩,⟨(R Z2930 u116 116),Z6945,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4328 u102 102),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u31 Z1558 31),(R Z5131 u84 84),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2336,Z5766,Z2336,Z2336⟩,⟨Z3323,Z7197,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,Z7482,(R u65 Z62 65)⟩,⟨Z811,(R Z4523 u102 102),Z811,Z811⟩,⟨(R u52 Z1837 52),Z5305,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2547 121),Z6742,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3782,Z7808,(R u71 Z320 71)⟩,⟨Z1088,(R Z4911 u84 84),Z1088,Z1088⟩,⟨Z2073,(R Z5529 u93 93),Z2073,Z2073⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6863 u99 99),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4144 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5054,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2240 u99 99),(R Z5656 u102 102),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6995 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z652,Z4360,Z652,Z652⟩,⟨Z1652,(R Z5152 u84 84),Z1652,Z1652⟩,⟨(R u62 Z2367 62),Z5802,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3378,(R Z7252 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3663,Z7584,(R u71 (R u65 Z125 65) 71)⟩,⟨Z887,Z4571,Z887,Z887⟩,⟨(R Z1897 u53 53),Z5434,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u52 Z2616 52),Z6768,(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨(R u7 Z337 7),Z3859,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),Z4958,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2097 57),(R Z5567 u93 93),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2832,(R Z6891 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u76 Z520 76),(R Z4179 u84 84),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1376,(R (R Z5091 u84 84) u102 102),Z1376,Z1376⟩,⟨Z2269,Z5693,Z2269,Z2269⟩,⟨Z3071,Z7033,Z3071,Z3071⟩⟩,⟨⟨Z683,(R Z4399 u93 93),Z683,Z683⟩,⟨(R Z1706 u99 99),(R Z5176 u84 84),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2423,Z5844,Z2423,Z2423⟩,⟨Z3425,Z7286,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3475,(R Z7358 u28 28),(R u1 Z17 1)⟩,⟨(R u31 (R u7 Z725 7) 31),Z4442,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1763 u102 102),Z5237,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2477 u64 64),Z6337,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z247,Z3713,Z7674,Z247⟩,⟨(R Z968 u84 84),Z4643,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),Z5471,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u52 Z2674 52),Z6806,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u1 Z389 1),Z3927,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z4993,Z1182,Z1182⟩,⟨Z2173,(R Z5601 u102 102),Z2173,Z2173⟩,⟨Z2907,Z6920,Z2907,Z2907⟩⟩,⟨⟨(R u76 Z585 76),Z4235,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u31 Z1459 31),(R (R Z5116 u84 84) u102 102),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2310,(R Z5736 u102 102),Z2310,Z2310⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7154 u99 99),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3534,Z7429,(R u65 Z33 65)⟩,⟨(R u76 Z785 76),Z4475,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1825,Z5275,Z1825,Z1825⟩,⟨Z2501,Z6723,Z2501,Z2501⟩⟩,⟨⟨(R u7 Z302 7),Z3752,(R (R Z7750 u28 28) u99 99),(R u7 Z302 7)⟩,⟨(R Z1046 u53 53),Z4699,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z2036,(R (R Z5510 u93 93) u102 102),Z2036,Z2036⟩,⟨(R u52 Z2692 52),Z6834,(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨Z440,Z4111,Z440,Z440⟩,⟨(R Z1229 u84 84),Z5029,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2210,Z5626,Z2210,Z2210⟩,⟨(R u57 Z2945 57),(R Z6961 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z620,Z4336,Z620,Z620⟩,⟨(R u63 (R u31 Z1566 31) 63),(R Z5136 u84 84),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2345 u125 125),Z5772,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3335,(R Z7231 u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,Z7496,(R u65 Z66 65)⟩,⟨(R u65 Z840 65),(R Z4536 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1859,(R (R Z5420 u93 93) u102 102),Z1859,Z1859⟩,⟨Z2560,Z6748,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z325 71),Z3800,(R Z7822 u99 99),(R u71 Z325 71)⟩,⟨Z1101,(R Z4915 u84 84),Z1101,Z1101⟩,⟨(R Z2077 u102 102),(R (R Z5536 u93 93) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u62 Z2787 62),Z6869,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4151 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u90 Z1316 90),(R Z5061 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2244,Z5665,Z2244,Z2244⟩,⟨(R u57 Z3022 57),Z7012,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z663,(R Z4370 u93 93),Z663,Z663⟩,⟨(R (R Z1656 u94 94) u95 95),(R Z5159 u84 84),(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨(R u126 Z2384 126),Z5814,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3385,Z7267,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3670,(R Z7592 u28 28),(R Z163 u12 12)⟩,⟨(R u90 Z907 90),Z4584,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u117 Z1914 117),Z5438,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2632,Z6774,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z341 7),Z3866,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z4966 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),(R Z5574 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u117 Z2852 117),Z6896,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u76 Z526 76),(R Z4184 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1388 u95 95),(R Z5096 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2274,Z5700,Z2274,Z2274⟩,⟨Z3107,(R Z7046 u99 99),Z3107,Z3107⟩⟩,⟨⟨Z696,(R Z4411 u93 93),Z696,Z696⟩,⟨Z1726,(R Z5184 u84 84),Z1726,Z1726⟩,⟨Z2434,Z5860,Z2434,Z2434⟩,⟨Z3441,(R Z7297 u28 28),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,(R Z7380 u99 99),(R u65 Z21 65)⟩,⟨(R u71 Z742 71),Z4448,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1787,Z5245,Z1787,Z1787⟩,⟨Z2482,(R Z6641 u99 99),Z2482,Z2482⟩⟩,⟨⟨Z265,Z3722,(R Z7713 u99 99),Z265⟩,⟨(R u52 Z974 52),Z4656,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u7 Z1992 7),Z5482,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u52 Z2678 52),Z6812,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4051 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1193,(R Z5002 u102 102),Z1193,Z1193⟩,⟨(R Z2185 u122 122),Z5610,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2914,Z6926,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z589 76),(R Z4315 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u62 Z1509 62),(R Z5120 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2320 u61 61),(R Z5744 u102 102),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3304 126),(R Z7178 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3550,Z7443,(R u1 Z38 1)⟩,⟨(R u76 Z795 76),Z4490,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1829,Z5287,Z1829,Z1829⟩,⟨Z2505,Z6727,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z309 7),Z3757,(R Z7759 u28 28),(R u7 Z309 7)⟩,⟨(R u117 Z1056 117),Z4723,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2044,(R Z5514 u93 93),Z2044,Z2044⟩,⟨(R u117 Z2757 117),(R Z6843 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4123 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1233 u84 84),Z5034,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2219,Z5636,Z2219,Z2219⟩,⟨(R u121 Z2956 121),Z6974,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z629,Z4343,Z629,Z629⟩,⟨(R u31 Z1574 31),(R (R Z5141 u84 84) u102 102),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u62 Z2351 62),Z5780,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3353,(R Z7238 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R Z7530 u28 28),(R u65 Z70 65)⟩,⟨(R u65 Z849 65),Z4556,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5424 u93 93),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2596,Z6756,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z329 71),Z3825,(R Z7829 u99 99),(R u71 Z329 71)⟩,⟨Z1108,Z4922,Z1108,Z1108⟩,⟨Z2081,(R Z5549 u93 93),Z2081,Z2081⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6878,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4162 u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5065 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2250,Z5673,Z2250,Z2250⟩,⟨(R u57 Z3033 57),(R Z7021 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z669,(R Z4375 u93 93),Z669,Z669⟩,⟨(R u1 Z1666 1),(R Z5165 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2396 u102 102),Z5823,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3405,(R Z7273 u99 99),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3675,Z7608,(R u76 Z182 76)⟩,⟨(R Z913 u84 84),Z4596,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1931,Z5447,Z1931,Z1931⟩,⟨(R Z2661 u116 116),Z6780,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3875,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z4972 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),(R Z5587 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2863 117),Z6901,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z573 76),Z4203,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1392 u95 95),(R (R Z5102 u84 84) u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u76 Z2278 76),(R Z5711 u102 102),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3120 u122 122),(R Z7058 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4416 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1736,Z5209,Z1736,Z1736⟩,⟨Z2449,Z6041,Z2449,Z2449⟩,⟨Z3447,Z7332,Z3447,Z3447⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38392 ok38392)
