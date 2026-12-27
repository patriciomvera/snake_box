import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s35853 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309887) (lf 972886383511928902) (lf 90117)) (node (lf 2214846487) (lf 8855139800492854706200) (lf 2214846487) (lf 2214846487)) (node (lf 17114341567) (lf 9372026953419035902006) (lf 17114341567) (lf 17114341567)) (node (lf 1013430876934635680) (lf 101164465848332) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 12013854883) (lf 8855211860285916020764) (lf 12013854883) (lf 12013854883)) (node (lf 5973254153) (lf 9372063002007264231514) (lf 5973254153) (lf 5973254153)) (node (lf 129207851638955) (lf 7969885233938512265236) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879587985) (lf 1116978478823964700) (lf 11879587985) (lf 11879587985)) (node (lf 3020251149) (lf 8633895976193365557292) (lf 3020251149) (lf 3020251149)) (node (lf 48933972369429) (lf 8781343808202534502408) (lf 48933972369429) (lf 48933972369429)) (node (lf 811059) (lf 7969903249436533407766) (lf 811059) (lf 811059))) (node (node (lf 10330573015638421454868) (lf 954868679756480523) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12282388627) (lf 1116998268757737524) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275482) (lf 114358336946184) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227913) (lf 972865487422292000) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3375437) (lf 936857586895470654) (lf 1204359)) (node (lf 12819095703) (lf 981868287690702872) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 9371900858127027437632) (lf 35738356162593) (lf 35738356162593)) (node (lf 15839543492) (lf 5903633724897170210836) (lf 15839543492) (lf 15839543492))) (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (node (lf 1368103) (lf 8043600157037493141532) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 5460866824533992112136) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 69826572574823) (lf 7969687076654419230742) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161207443) (lf 1035922481624170540) (lf 14161207443) (lf 14161207443)) (node (lf 3288719403) (lf 1035922479140929580) (lf 3288719403) (lf 3288719403)) (node (lf 990910679573102740) (lf 6494001586253917896712) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 7986798647) (lf 936839992293244954) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307817394313) (lf 128649974611979) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015777091751) (lf 1144030862041055284) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853149) (lf 7305577262904345001996) (lf 14832853149) (lf 14832853149)) (node (lf 3227925) (lf 7969786164642314584102) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3211615) (lf 936859786455629894) (lf 2483134469)) (node (lf 106113677910173) (lf 9371810764144247308312) (lf 106113677910173) (lf 106113677910173)) (node (lf 5570617411) (lf 9371999937318829768768) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526567) (lf 828750302298767380) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 864774700667502616) (lf 647199) (lf 647199)) (node (lf 12416589991) (lf 9150539909450900865052) (lf 12416589991) (lf 12416589991)) (node (lf 7449862223) (lf 7231790284410349322248) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058031) (lf 6272640665065582018582) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235077) (lf 9328754740) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040452267) (lf 8486511174787770613804) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621060294) (lf 7305703361494888349704) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 136905775325369) (lf 936859783502839834) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120407194837147) (lf 1053962166686400523) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639129) (lf 1080992560946430004) (lf 12416639129) (lf 12416639129)) (node (lf 17114603743) (lf 6493947545257412608012) (lf 17114603743) (lf 17114603743)) (node (lf 3211553) (lf 891803992664358950) (lf 3211553) (lf 3211553)))) (node (node (node (lf 73735) (lf 3359083) (lf 122059750178910) (lf 73735)) (node (lf 8265006124671624773784) (lf 9150593950447406153752) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5167947781) (lf 1117024657037197388) (lf 5167947781) (lf 5167947781)) (node (lf 1621361844068098150) (lf 936842190913880084) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1695919) (lf 774704907143184412) (lf 1695919) (lf 1695919)) (node (lf 90068884478223274941366282) (lf 819749693805723692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069898670224) (lf 7453160220494521352200) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974385) (lf 792716004769005590) (lf 1974385) (lf 1974385))) (node (node (lf 12282175639) (lf 136347495333899) (lf 12282175639) (lf 12282175639)) (node (lf 132504104607919) (lf 100060658843700) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120901657) (lf 936856483759947784) (lf 8120901657) (lf 8120901657)) (node (lf 140204243271870) (lf 114361558630432) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88521223397525) (lf 1117019160485757030) (lf 88521223397525) (lf 88521223397525)) (node (lf 104465551409306) (lf 9150539923744552026166) (lf 104465551409306) (lf 104465551409306)) (node (lf 193520556818464) (lf 936839991353720844) (lf 193520556818464) (lf 193520556818464)) (node (lf 3309867) (lf 101166881767472) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286731) (lf 3506497) (lf 114362766786634) (lf 286731)) (node (lf 4228112411) (lf 7084324427007554584600) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117023) (lf 1008911876090331200) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892579) (lf 891789699013197836) (lf 1892579) (lf 1892579))) (node (node (lf 1269899) (lf 3539315) (lf 1269899) (lf 1269899)) (node (lf 8338730055520019054755) (lf 864776894657495068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477237858288320520) (lf 8855491120846208843872) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 1062978719843958954) (lf 7969903248337021779988) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1204243) (lf 864785690750451723) (lf 1204243) (lf 1204243)) (node (lf 97318390292621) (lf 864785691555921964) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531270608053633044) (lf 7305631303900850290696) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023635) (lf 1071971070590697494) (lf 2023635) (lf 2023635))) (node (node (lf 101715094462613) (lf 1035933474257109003) (lf 101715094462613) (lf 101715094462613)) (node (lf 1387137825643986964) (lf 123151745384500) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610379350219) (lf 999873891047030792) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195149) (lf 7969759141945038684196) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3490125) (lf 1071971073275052094) (lf 1335435)) (node (lf 1318945) (lf 1080947480969248792) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 8855419045659984740416) (lf 106115691389089) (lf 106115691389089)) (node (lf 15839297700) (lf 6493929535256949604372) (lf 15839297700) (lf 15839297700))) (node (node (lf 774698310208405636) (lf 3473791) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 10847144912193109417990) (lf 8043645193033766928412) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336231399437) (lf 6051162634893771505672) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833871) (lf 7305631311597431685142) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1220629) (lf 1080958476085461003) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 1144008871808434220) (lf 3154468903) (lf 3154468903)) (node (lf 14967054535) (lf 936839991085285384) (lf 14967054535) (lf 14967054535)) (node (lf 16712130743) (lf 7453250302382673575962) (lf 16712130743) (lf 16712130743))) (node (node (lf 7969714099905612644488) (lf 981901273039798283) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642841239) (lf 1080983764853276724) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008927827197329564) (lf 8191020978444014092300) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277079) (lf 909828290939273254) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 999913479773864006) (lf 4630814725)) (node (lf 88521223381137) (lf 8043735262827291246616) (lf 88521223381137) (lf 88521223381137)) (node (lf 13624713411) (lf 1053958868151468108) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 7969714097152671875092) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 954846693215076376) (lf 1187975) (lf 1187975)) (node (lf 11879620745) (lf 8855419025868775440412) (lf 11879620745) (lf 11879620745)) (node (lf 16040730831) (lf 7969660047360073564168) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994831) (lf 936839992024809494) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 954848893111279762) (lf 119856096297012) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1450033) (lf 9371954890327439704108) (lf 1450033) (lf 1450033)) (node (lf 1108007568620961942) (lf 792708308187611144) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 136905708208312) (lf 1071971070859132954) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14698143899) (lf 1144034160575987723) (lf 14698143899) (lf 14698143899)) (node (lf 16711688377) (lf 1144046255204073524) (lf 16711688377) (lf 16711688377)) (node (lf 14967070927) (lf 936833394283855884) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 114360350212134) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122439) (lf 3506539) (lf 1122439) (lf 1122439)) (node (lf 1335331) (lf 9150638986443679940632) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 9150593983432754987092) (lf 1630279) (lf 1630279)) (node (lf 58830516477995) (lf 792714905257377812) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 2214731789) (lf 864776894657298443) (lf 2214731789) (lf 2214731789)) (node (lf 11745468587) (lf 981879282806980652) (lf 11745468587) (lf 11745468587)) (node (lf 6107603027) (lf 675614717875765256) (lf 6107603027) (lf 6107603027)) (node (lf 202317723664432) (lf 101165136936982) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 6715326495144419672198) (lf 864791193341919286) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751766673) (lf 1035927976698888244) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564368537) (lf 8781532959386884407304) (lf 14564368537) (lf 14564368537)) (node (lf 3162371) (lf 936853186835628064) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 1117021358502264843) (lf 121506572230805) (lf 121506572230805)) (node (lf 434221) (lf 8855419040162426601526) (lf 434221) (lf 434221)) (node (lf 123710025212065) (lf 7453250294686092181516) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309873) (lf 7969885249331675054128) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 118761215950936) (lf 548899)) (node (lf 6375858207) (lf 8633850929201975492632) (lf 6375858207) (lf 6375858207)) (node (lf 17114325167) (lf 1116998268757835840) (lf 17114325167) (lf 17114325167)) (node (lf 15772475619) (lf 8191264172823892541452) (lf 15772475619) (lf 15772475619))) (node (node (lf 42334217707533) (lf 3424633) (lf 42334217707533) (lf 42334217707533)) (node (lf 1315079680977813508) (lf 1008892084880834588) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 58829979623499) (lf 8855491124144743727206) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726061) (lf 114359142252564) (lf 15906726061) (lf 15906726061))) (node (node (lf 5570224147) (lf 94567328743468) (lf 5570224147) (lf 5570224147)) (node (lf 130304007577741) (lf 8486367059599694495788) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510599237829) (lf 6272631650169745866760) (lf 121510599237829) (lf 121510599237829)) (node (lf 1728691) (lf 7453205266386399789082) (lf 1728691) (lf 1728691))) (node (node (lf 101715094462601) (lf 1053947875249963072) (lf 101715094462601) (lf 101715094462601)) (node (lf 34638307581975) (lf 136347495530548) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 5903624713299868942348) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 936853187104063524) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3473749) (lf 891820485338775620) (lf 1597603)) (node (lf 53330676293661) (lf 7822239225953552613400) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624272048) (lf 8855446067257749012544) (lf 106115624272048) (lf 106115624272048)) (node (lf 57731273252903) (lf 675621314945531924) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253969) (lf 702645113813434392) (lf 253969) (lf 253969)) (node (lf 15503515811) (lf 8855301932278463594524) (lf 15503515811) (lf 15503515811)) (node (lf 1495237412451287052) (lf 7305541231908302716936) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361578709332567638062) (lf 6125057705276382412822) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46732801187861) (lf 1144008872412823596) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468967) (lf 8855392013067104190508) (lf 7449468967) (lf 7449468967)) (node (lf 14564253847) (lf 7231889363602151653384) (lf 14564253847) (lf 14564253847)) (node (lf 2023655) (lf 7453277323980437848090) (lf 2023655) (lf 2023655))) (node (node (lf 7969822190145161560200) (lf 1035944469373550603) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9076653869361651925158) (lf 1053965465221333044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701903) (lf 6124994649384040972300) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522841) (lf 101166210678822) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 999907975907491910) (lf 13221568645)) (node (lf 123705863938193) (lf 8855392002071987912728) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161600707) (lf 1053962166686400588) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 6272631656766815633428) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302667) (lf 1008889885857349643) (lf 1302667) (lf 1302667)) (node (lf 101166882275492) (lf 8855446047466539712540) (lf 101166882275492) (lf 101166882275492)) (node (lf 14966972615) (lf 5903633718300100444168) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452495) (lf 936842191048097814) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1237015) (lf 126453166161972) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 9371981911925203976236) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769429) (lf 909828288926007304) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089087) (lf 7305658338692754096160) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236565) (lf 1117015861950873696) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819259563) (lf 8043645207327418089526) (lf 12819259563) (lf 12819259563)) (node (lf 140202699612319) (lf 7305631306099873546252) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 7969786166841337839658) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 3422871587) (lf 6715389547731715719196) (lf 3422871587) (lf 3422871587)) (node (lf 1035941177349128326) (lf 9150666041026793046100) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630361895557480490) (lf 972878684514615316) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3288604689) (lf 954848892238331932) (lf 3288604689) (lf 3288604689)) (node (lf 15771984035) (lf 1080958476085526572) (lf 15771984035) (lf 15771984035)) (node (lf 14295916739) (lf 6272586614173472079880) (lf 14295916739) (lf 14295916739)) (node (lf 132507124990128) (lf 7969876227838769135638) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 48929945346069) (lf 1053942375476805639) (lf 48929945346069) (lf 48929945346069)) (node (lf 16174817457) (lf 1144014369366392884) (lf 16174817457) (lf 16174817457)) (node (lf 136904298930389) (lf 8191246156226359771144) (lf 136904298930389) (lf 136904298930389)) (node (lf 3318163) (lf 8781532972581023940640) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 1144050653250650123) (lf 121506572181645) (lf 121506572181645)) (node (lf 69823350956087) (lf 9150593966940080570422) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709890961617) (lf 7453277316283856453644) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473717) (lf 972891880533196848) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 118759604682840) (lf 1204357)) (node (lf 14966595743) (lf 819738698689445912) (lf 14966595743) (lf 14966595743)) (node (lf 9371810785588483047582) (lf 8486457142587358347328) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15772442787) (lf 1071971069919608844) (lf 15772442787) (lf 15772442787))) (node (node (lf 81000834017446539126980612) (lf 3539321) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11611185285) (lf 1116978477548339228) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385788735498) (lf 9372063008604333998182) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1071938082557460500) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 1008900883591462956) (lf 12013707411) (lf 12013707411)) (node (lf 1062946280693907596) (lf 9371810775139363586092) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 990910679573217476) (lf 7969732104954111623176) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147495) (lf 6272640667264605274138) (lf 8121147495) (lf 8121147495))) (node (node (lf 101715631349909) (lf 1144019866924613643) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437512784544503578646) (lf 1035944469373550644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 990912328639266970) (lf 6493920523659648335884) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293455) (lf 828755801064947750) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 114362363478084) (lf 1409359877)) (node (lf 87046201075363972919820304) (lf 8486367048604578218008) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1597507) (lf 9150620994035402981440) (lf 1597507) (lf 1597507)) (node (lf 65427854647335) (lf 828747003763834900) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385035) (lf 83571943833624) (lf 385035) (lf 385035)) (node (lf 8486322024707295297670) (lf 8043735265026314502172) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 5903624711100845686792) (lf 6375989323) (lf 6375989323)) (node (lf 132507192090831) (lf 7453223278585886048278) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108257235091) (lf 100064886702132) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 8634058105779951190060) (lf 12819243183) (lf 12819243183)) (node (lf 16577716423) (lf 7969759126551875895304) (lf 16577716423) (lf 16577716423)) (node (lf 1693419988264484952) (lf 101165405372442) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10404368998033204142090) (lf 1117009265149542484) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9076653868811560468630) (lf 1053968763756265524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321435) (lf 936831195260567564) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 882796793409601574) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074183301) (lf 3424615) (lf 972888577166475338) (lf 11074183301)) (node (lf 123708011454617) (lf 8486484142194890063896) (lf 123708011454617) (lf 123708011454617)) (node (lf 8338874188302428700867) (lf 1080990361923141708) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642343) (lf 8781388850795878055956) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433735) (lf 1116976279532273688) (lf 1433735) (lf 1433735)) (node (lf 101166882259080) (lf 9150620974244193681436) (lf 101166882259080) (lf 101166882259080)) (node (lf 132506252353681) (lf 6493929528659879837704) (lf 132506252353681) (lf 132506252353681)) (node (lf 8855513644349823500462) (lf 7305703369191469744150) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10256632915856606773254) (lf 128652189450292) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106114751783085) (lf 9150666019036560490540) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526426865689) (lf 101164197412872) (lf 66526426865689) (lf 66526426865689)) (node (lf 1720444884563509310) (lf 7305703374689027883040) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214830101) (lf 1053968763756265483) (lf 2214830101) (lf 2214830101)) (node (lf 12752142506) (lf 1144014369366573110) (lf 12752142506) (lf 12752142506)) (node (lf 1843297) (lf 6272640659568023879692) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 101166479114282) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10268844169) (lf 3441009) (lf 10268844169) (lf 10268844169)) (node (lf 11476967587) (lf 8043555121041219354652) (lf 11476967587) (lf 11476967587)) (node (lf 7047159879) (lf 8855473103149164445786) (lf 7047159879) (lf 7047159879)) (node (lf 130307900137643) (lf 7305793440084505690132) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14026940557) (lf 1035913683047514123) (lf 14026940557) (lf 14026940557)) (node (lf 3288703019) (lf 819749695282135084) (lf 3288703019) (lf 3288703019)) (node (lf 1728659) (lf 7453178234893030866952) (lf 1728659) (lf 1728659)) (node (lf 974947) (lf 7969885235038023893014) (lf 974947) (lf 974947))) (node (node (lf 18143619751945) (lf 1116992772475125814) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466419) (lf 1008911876090232884) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 7969903241739952013320) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 909815092638990368) (lf 3547567) (lf 3547567))) (node (node (lf 990878240020267148) (lf 6715317487938654404632) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11732696719070564040734) (lf 9371981917422762115126) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1013431976714764496) (lf 891813890684928012) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424567) (lf 114362364133444) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 999907981276201030) (lf 155653)) (node (lf 4228128799) (lf 9150287705672744402968) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372719) (lf 9372062982216054931510) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859683) (lf 7453340366678639755276) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 3391859) (lf 352267) (lf 352267)) (node (lf 15235080355) (lf 9150359765465805717532) (lf 15235080355) (lf 15235080355)) (node (lf 7046995977) (lf 8855473106447699329120) (lf 7046995977) (lf 7046995977)) (node (lf 1071986469458690250) (lf 8191246162823429537812) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14027071633) (lf 94561490010123) (lf 14027071633) (lf 14027071633)) (node (lf 26941055082509) (lf 8855256905078282829868) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 6493974564656153624584) (lf 48933972254741) (lf 48933972254741)) (node (lf 679987) (lf 972891878788366358) (lf 679987) (lf 679987))) (node (node (lf 10330573015638421438472) (lf 954868683447631936) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1466531) (lf 1144019866924613684) (lf 1466531) (lf 1466531)) (node (lf 1558297154224209946) (lf 1071971069651173384) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260681) (lf 999887085186564128) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3391821) (lf 972891881472720958) (lf 1335431)) (node (lf 14966579351) (lf 1008889885857579032) (lf 14966579351) (lf 14966579351)) (node (lf 4362477601) (lf 8265123235300205346880) (lf 4362477601) (lf 4362477601)) (node (lf 15839543460) (lf 6051207677487115059220) (lf 15839543460) (lf 15839543460))) (node (node (lf 95118293049477) (lf 3383707) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239724199971) (lf 9150404801462079504412) (lf 30239724199971) (lf 30239724199971)) (node (lf 1053962173398212746) (lf 5534653800828964536328) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 69826572574799) (lf 693636812966674454) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013756563) (lf 1053936877918584843) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 1053936877918847020) (lf 3288719399) (lf 3288719399)) (node (lf 14967054547) (lf 828753600028393480) (lf 14967054547) (lf 14967054547)) (node (lf 17114800375) (lf 7969741122048971030554) (lf 17114800375) (lf 17114800375))) (node (node (lf 119309428072601) (lf 136347495530507) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015777091735) (lf 1008926169741606964) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305045) (lf 7453151215494289850380) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 855785095410728998) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3277151) (lf 7969903275824812474438) (lf 4630618117)) (node (lf 123705863954589) (lf 1080947480969445400) (lf 123705863954589) (lf 123705863954589)) (node (lf 6644359235) (lf 9150666030031676768320) (lf 6644359235) (lf 6644359235)) (node (lf 127008828350631) (lf 7305631310497920057364) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 83571944030232) (lf 647215) (lf 647215)) (node (lf 11879637129) (lf 9371900838335818137628) (lf 11879637129) (lf 11879637129)) (node (lf 14027448523) (lf 7305577260705321746440) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735759) (lf 6494001593950499291158) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525670533) (lf 116553870114827) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819226791) (lf 8634085127377715462188) (lf 12819226791) (lf 12819226791)) (node (lf 999917878626533526) (lf 7453277314084833198088) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 16712122584) (lf 972891879056801818) (lf 16712122584) (lf 16712122584))) (node (node (lf 10537361555) (lf 1080983764853276683) (lf 10537361555) (lf 10537361555)) (node (lf 16711622839) (lf 1117021358502264884) (lf 16711622839) (lf 16711622839)) (node (lf 15101321375) (lf 828747003226963980) (lf 15101321375) (lf 15101321375)) (node (lf 3244321) (lf 936859784308146214) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3391851) (lf 1071978771064406110) (lf 188423)) (node (lf 8265006124671624773776) (lf 9371954879332323426328) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14295802051) (lf 1144050653250650188) (lf 14295802051) (lf 14295802051)) (node (lf 1925227) (lf 765693307493105684) (lf 1925227) (lf 1925227))) (node (node (lf 7600842271574581133446) (lf 85765396856843) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 10994736874783114616842) (lf 864785690750517292) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1080987069898670224) (lf 936831194992132104) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856913457) (lf 8781442895090918227990) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10671546515) (lf 136348770959412) (lf 10671546515) (lf 10671546515)) (node (lf 12953460909) (lf 954863182198259764) (lf 12953460909) (lf 12953460909)) (node (lf 12691900407449987481624) (lf 7969876220142187741192) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 140204243140798) (lf 972878685319921696) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 88521223397517) (lf 1117019160754192486) (lf 88521223397517) (lf 88521223397517)) (node (lf 532533) (lf 9371900852629469298742) (lf 532533) (lf 532533)) (node (lf 193520556769312) (lf 747674510937079820) (lf 193520556769312) (lf 193520556769312)) (node (lf 3178801) (lf 936856486444302384) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 972888582535184458) (lf 548875)) (node (lf 6375596059) (lf 774702703892070424) (lf 6375596059) (lf 6375596059)) (node (lf 12819292335) (lf 1035933474257207360) (lf 12819292335) (lf 12819292335)) (node (lf 1925347) (lf 8781541968785162420236) (lf 1925347) (lf 1925347))) (node (node (lf 1400971) (lf 3252619) (lf 1400971) (lf 1400971)) (node (lf 1351717) (lf 85767007666204) (lf 1351717) (lf 1351717)) (node (lf 1477237858288304136) (lf 9150639026026098540640) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 1071985919098699946) (lf 909808495569223700) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1543675923) (lf 864785695783780396) (lf 1543675923) (lf 1543675923)) (node (lf 95119232770189) (lf 7822284272944942678060) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522401300) (lf 936836692550352904) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023603) (lf 999881587628425238) (lf 2023603) (lf 2023603))) (node (node (lf 88520954929289) (lf 1035933476740448320) (lf 88520954929289) (lf 88520954929289)) (node (lf 1499191) (lf 126450682921012) (lf 1499191) (lf 1499191)) (node (lf 122610379350171) (lf 1071931485487693832) (lf 122610379350171) (lf 122610379350171)) (node (lf 3244301) (lf 765702103586127908) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3375445) (lf 936857587298123844) (lf 1597579)) (node (lf 18143888220177) (lf 1116976278525083672) (lf 18143888220177) (lf 18143888220177)) (node (lf 106115691323553) (lf 9150566950839874437184) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 828744804740546580) (lf 1892455) (lf 1892455))) (node (node (lf 774704907479523466) (lf 3506559) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 88859811120685952352403462) (lf 8265006121918684200988) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 182524098199620) (lf 6124949611188743929864) (lf 182524098199620) (lf 182524098199620)) (node (lf 69826438324271) (lf 936836693489877014) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004497941) (lf 1080958477897957420) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 8043735273822407524396) (lf 4228243499) (lf 4228243499)) (node (lf 16577716441) (lf 747672311913824264) (lf 16577716441) (lf 16577716441)) (node (lf 17114783975) (lf 936842191316533274) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969822190145161576596) (lf 1008922873824018516) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 100617327796375) (lf 1117012562409111604) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 666609717644263436) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 114361558679590) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 114362497695814) (lf 9463472261)) (node (lf 106113677893785) (lf 8265096191712208519192) (lf 106113677893785) (lf 106113677893785)) (node (lf 14161584323) (lf 1080980466318344268) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 8191075026037589147668) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 981868290710913048) (lf 1302673) (lf 1302673)) (node (lf 12416491657) (lf 9150566931048665137180) (lf 12416491657) (lf 12416491657)) (node (lf 13893198023) (lf 8191020976244990836744) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994799) (lf 8781397859094644441110) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 954846693886673028) (lf 123154362794036) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737416622125) (lf 8634112148975479734316) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108007568218308758) (lf 8781442887394336833544) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 16711876792) (lf 7305649331493499338784) (lf 16711876792) (lf 16711876792))) (node (node (lf 14698111123) (lf 1035951068658057312) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184537) (lf 1144050653250650164) (lf 136902151184537) (lf 136902151184537)) (node (lf 17114587355) (lf 693631315408535564) (lf 17114587355) (lf 17114587355)) (node (lf 3227941) (lf 1071971071664439334) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3162479) (lf 1237127) (lf 1237127)) (node (lf 2617548835) (lf 9150666008041444212760) (lf 2617548835) (lf 2617548835)) (node (lf 12027736546106338197510) (lf 9371954912317672259668) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630363545429098570) (lf 8781442893991406600212) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 3288473613) (lf 864776899690758172) (lf 3288473613) (lf 3288473613)) (node (lf 11611234467) (lf 1008900880973856812) (lf 11611234467) (lf 11611234467)) (node (lf 5704933395) (lf 8781325793804024987656) (lf 5704933395) (lf 5704933395)) (node (lf 132507191877809) (lf 936853186164539414) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 100060658843659) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 1053942375476805684) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950553) (lf 7453376393276635529224) (lf 16711950553) (lf 16711950553)) (node (lf 3195139) (lf 7305793446681575456800) (lf 3195139) (lf 3195139))) (node (node (lf 121506572230797) (lf 1117021359777448042) (lf 121506572230797) (lf 121506572230797)) (node (lf 434205) (lf 9371927874227233570870) (lf 434205) (lf 434205)) (node (lf 123710025179345) (lf 936842190377009164) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326257) (lf 891809490222497840) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 122059750834270) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 8855211858086892765208) (lf 10805829787) (lf 10805829787)) (node (lf 17114325151) (lf 1144019866924712000) (lf 17114325151) (lf 17114325151)) (node (lf 15504007363) (lf 909804097522712588) (lf 15504007363) (lf 15504007363))) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611185315) (lf 1035913683047710748) (lf 11611185315) (lf 11611185315)) (node (lf 58829979639883) (lf 9150639029324633423974) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974509) (lf 1071971070456479764) (lf 1974509) (lf 1974509))) (node (node (lf 5570256915) (lf 981879282806915079) (lf 5570256915) (lf 5570256915)) (node (lf 130303739076749) (lf 8633941012189639344172) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237781) (lf 6493992579054663139336) (lf 121510599237781) (lf 121510599237781)) (node (lf 135255098540210) (lf 720660609754202138) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 119307280507017) (lf 1080969471201902603) (lf 119307280507017) (lf 119307280507017)) (node (lf 65424633159703) (lf 139646433067060) (lf 65424633159703) (lf 65424633159703)) (node (lf 999920078253867210) (lf 6051198665889813790732) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211535) (lf 891802893152731172) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3490133) (lf 936859786321412164) (lf 7158066364012550996100)) (node (lf 53330676293657) (lf 7822284261949826400280) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115624272032) (lf 9150593972437638709312) (lf 106115624272032) (lf 106115624272032)) (node (lf 61029808365639) (lf 8781325800401094754324) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 385041) (lf 702645106632753163) (lf 385041) (lf 385041)) (node (lf 12282355879) (lf 9150449837458353291292) (lf 12282355879) (lf 12282355879)) (node (lf 182524098150412) (lf 7453115184498247565320) (lf 182524098150412) (lf 182524098150412)) (node (lf 110621361578709332299202606) (lf 6272631657866327261206) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 83417800140907063963435012) (lf 1144008871808172043) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449600047) (lf 9150539918246993887276) (lf 7449600047) (lf 7449600047)) (node (lf 16577667223) (lf 7305676339897124077576) (lf 16577667223) (lf 16577667223)) (node (lf 16577781943) (lf 936845489851465754) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 1080980466318344203) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 1080987063388209204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701855) (lf 6272568601973985820684) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162395) (lf 1071957877524906022) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 972891882278027338) (lf 10000375941)) (node (lf 123708011454621) (lf 9150539907251877609496) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235342531) (lf 1080983764853276748) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 6493992585651732906004) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433739) (lf 1035911486239457304) (lf 1433739) (lf 1433739)) (node (lf 96768164659336) (lf 9150593952646429409308) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040714439) (lf 6051207670890045292552) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452463) (lf 7969759134248457289750) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84022336846697872777953286) (lf 128649974415367) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91882494649641645491191824) (lf 8855491092258906521644) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287332377) (lf 114361558433800) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826438225983) (lf 7969741125347505913888) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236557) (lf 1117015860944044043) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819259547) (lf 8265006136212335362102) (lf 12819259547) (lf 12819259547)) (node (lf 17114587343) (lf 7453205258689818394636) (lf 17114587343) (lf 17114587343)) (node (lf 3260711) (lf 792726999885283370) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1677860873) (lf 3342703) (lf 1677860873) (lf 1677860873)) (node (lf 6644097059) (lf 7084324429206577840156) (lf 6644097059) (lf 6644097059)) (node (lf 5973270597) (lf 9372062998708729348180) (lf 5973270597) (lf 5973270597)) (node (lf 13355938164155175485482) (lf 101165002719252) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 9731940489) (lf 981870486713761803) (lf 9731940489) (lf 9731940489)) (node (lf 8633859947400709554314) (lf 1116987273641361452) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916691) (lf 6493947543058389352456) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367919390896) (lf 882787997316579350) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 18143619768329) (lf 1053942375476805643) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686353) (lf 105558217064500) (lf 16174686353) (lf 16174686353)) (node (lf 123709622493337) (lf 891787499989942280) (lf 123709622493337) (lf 123709622493337)) (node (lf 3449251) (lf 936857584882204704) (lf 3449251) (lf 3449251))) (node (node (lf 720662262378037388) (lf 1144050654123114616) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11732417495893667069982) (lf 9371954895824997842998) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123709890961569) (lf 936845488911941644) (lf 123709890961569) (lf 123709890961569)) (node (lf 3506485) (lf 1071971072335527984) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 122058139566174) (lf 1335429)) (node (lf 10671579287) (lf 864774695634239512) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 8634031095177303195712) (lf 1581121) (lf 1581121)) (node (lf 15906660549) (lf 972854492306014220) (lf 15906660549) (lf 15906660549))) (node (node (lf 81000834017453136398098442) (lf 3187075) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1417381) (lf 1144000075715215388) (lf 1417381) (lf 1417381)) (node (lf 129207314800843) (lf 9150666053121420951658) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929895) (lf 6272586621870053474326) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161191059) (lf 1008900880973791243) (lf 14161191059) (lf 14161191059)) (node (lf 1062944631225090188) (lf 954857684640301100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 990910679573217428) (lf 738665112659066888) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121147447) (lf 828753601236353050) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280490633) (lf 116553870311435) (lf 119307280490633) (lf 119307280490633)) (node (lf 11437512780695877238806) (lf 1053958868151468084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999919527894007962) (lf 828743704692031500) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326223) (lf 828759099599880230) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 8191327254005001420868) (lf 2483101701)) (node (lf 87046201075363972919787536) (lf 8633941001194523066392) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4765294659) (lf 9371981922920320254016) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 7305604288900155785236) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647179) (lf 83572212269080) (lf 647179) (lf 647179)) (node (lf 11879637157) (lf 8265096193911231774748) (lf 11879637157) (lf 11879637157)) (node (lf 7449731147) (lf 6124985639985762959368) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090799) (lf 936838892513165334) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525670547) (lf 105557411659787) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 8855419034664868462636) (lf 16040468655) (lf 16040468655)) (node (lf 14966907031) (lf 765686710423339016) (lf 14966907031) (lf 14966907031)) (node (lf 206716307161192) (lf 936853186432974874) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10404368996933625331722) (lf 1144030862041055243) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 12953526455) (lf 1080990361923141684) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862875) (lf 8781325796003048243212) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293467) (lf 8781532975879558823974) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221666949) (lf 3457383) (lf 999917878491463768) (lf 13221666949)) (node (lf 123708011454609) (lf 9150566928849641881624) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 1117019159478976588) (lf 1613893) (lf 1613893)) (node (lf 7584161895) (lf 828753600833699860) (lf 7584161895) (lf 7584161895))) (node (node (lf 1695879) (lf 1116976278524854283) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 9150638988642703196188) (lf 1400875) (lf 1400875)) (node (lf 131956429430990) (lf 828744803935240200) (lf 131956429430990) (lf 131956429430990)) (node (lf 9372026984762365821102) (lf 7453277321781414592534) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 100615582834835) (lf 131948911951883) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 9372026947921477763116) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120967257) (lf 7305766411889671651336) (lf 8120967257) (lf 8120967257)) (node (lf 140204310388927) (lf 936845490254118944) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214830093) (lf 1053968765970890854) (lf 2214830093) (lf 2214830093)) (node (lf 12752142490) (lf 8265096208204882935862) (lf 12752142490) (lf 12752142490)) (node (lf 53332690018337) (lf 828753600296828940) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195179) (lf 972891880130543658) (lf 3195179) (lf 3195179)))) (node (node (node (lf 684626317392527492) (lf 3457393) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12013838499) (lf 8264916049926136627228) (lf 12013838499) (lf 12013838499)) (node (lf 5973270537) (lf 9150621008329054142554) (lf 5973270537) (lf 5973270537)) (node (lf 131407411962059) (lf 936856484565254164) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805715081) (lf 1080949681804935196) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131661) (lf 7822239236948668891180) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 936833394015420424) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 8191246163922941165590) (lf 974931) (lf 974931))) (node (node (lf 48930482233365) (lf 1144014369366392839) (lf 48930482233365) (lf 48930482233365)) (node (lf 3691421747) (lf 1035933474257109044) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 909801898499457032) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 999913477223727136) (lf 3383707) (lf 3383707))) (node (node (lf 990879889489035404) (lf 7084252369413516525592) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953575607) (lf 8855491097756464660534) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976714764448) (lf 909828289194442764) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522871) (lf 107764488405060) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 108864000032838) (lf 286725)) (node (lf 6375612447) (lf 9371648634557661675544) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117047) (lf 954868679756578880) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181492323) (lf 7453376395475658784780) (lf 7181492323) (lf 7181492323))) (node (node (lf 614411) (lf 3424627) (lf 614411) (lf 614411)) (node (lf 12013887651) (lf 9371720694350722990108) (lf 12013887651) (lf 12013887651)) (node (lf 7047159817) (lf 9150621011627589025888) (lf 7047159817) (lf 7047159817)) (node (lf 1071986469458690218) (lf 891794097059708948) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14027202705) (lf 94567328546860) (lf 14027202705) (lf 14027202705)) (node (lf 3288702989) (lf 9150404810258172526636) (lf 3288702989) (lf 3288702989)) (node (lf 1531272257522516036) (lf 828750301493461000) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1666396739890462770) (lf 999913476552638486) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88520954929301) (lf 981890277923356683) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466515) (lf 116553870311476) (lf 1466515) (lf 1466515)) (node (lf 1558295504352788506) (lf 8191327221019652587528) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 828753601907441700) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3440973) (lf 999913479236993086) (lf 1597575)) (node (lf 14966841503) (lf 1035911484024455192) (lf 14966841503) (lf 14966841503)) (node (lf 1441187619047604256) (lf 8486484164185122619456) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15168209060) (lf 6124994653782087483412) (lf 15168209060) (lf 15168209060))) (node (node (lf 6346382602072256233604) (lf 3408255) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10846928735012479320070) (lf 864776895462899740) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053962173196812426) (lf 5682227753418909384712) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 69826572574767) (lf 8781343815899115896854) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161240211) (lf 1053936880133685292) (lf 14161240211) (lf 14161240211)) (node (lf 4228259887) (lf 1080958476085723180) (lf 4228259887) (lf 4228259887)) (node (lf 14564352199) (lf 7305658325498614562824) (lf 14564352199) (lf 14564352199)) (node (lf 16712130791) (lf 8781397861293667696666) (lf 16712130791) (lf 16712130791))) (node (node (lf 119309428007049) (lf 136348770959436) (lf 119309428007049) (lf 119309428007049)) (node (lf 101717107859607) (lf 1035947767908483124) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 936830095748923404) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 882806693175001126) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 909835983359918150) (lf 2483200005)) (node (lf 123705863954585) (lf 1116976278525280280) (lf 123705863954585) (lf 123705863954585)) (node (lf 5570650179) (lf 9372062987713613070400) (lf 5570650179) (lf 5570650179)) (node (lf 135805726941383) (lf 7453205263087864905748) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 83567984181259) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416508041) (lf 8486484144393913319452) (lf 12416508041) (lf 12416508041)) (node (lf 14027448519) (lf 7453151213295266594824) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735727) (lf 828753600967917590) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 702645114753925252) (lf 116557561364532) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16040452263) (lf 8855446056262632734764) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568621060246) (lf 936845488643506184) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 16712122552) (lf 999913476821073946) (lf 16712122552) (lf 16712122552))) (node (node (lf 120407060603027) (lf 1117012562409111563) (lf 120407060603027) (lf 120407060603027)) (node (lf 136901614297241) (lf 1144042956669141044) (lf 136901614297241) (lf 136901614297241)) (node (lf 140202833862863) (lf 7305604284502109274124) (lf 140202833862863) (lf 140202833862863)) (node (lf 3277089) (lf 7969903258232626429990) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (node (lf 8265006124671624741008) (lf 8855473066865280729112) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14295801989) (lf 8634085149367948017748) (lf 14295801989) (lf 14295801989)) (node (lf 61030076801099) (lf 8781415872393642328084) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187857) (lf 85771235524636) (lf 1187857) (lf 1187857)) (node (lf 10994736873683535806474) (lf 94563100688428) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131956429430928) (lf 7969669054559328321544) (lf 131956429430928) (lf 131956429430928)) (node (lf 202317723713640) (lf 114361558548502) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 12282159251) (lf 139646432870411) (lf 12282159251) (lf 12282159251)) (node (lf 11879686289) (lf 981884780365135924) (lf 11879686289) (lf 11879686289)) (node (lf 15101272277) (lf 8191237149027105013768) (lf 15101272277) (lf 15101272277)) (node (lf 140203706269886) (lf 101165808025632) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 121506840682651) (lf 1144040757645852683) (lf 121506840682651) (lf 121506840682651)) (node (lf 532525) (lf 8265123229802647207990) (lf 532525) (lf 532525)) (node (lf 123710025212121) (lf 8781397853597086302220) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211569) (lf 882802290967740464) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 999910180299456586) (lf 286739)) (node (lf 4228112407) (lf 7822194189957278826520) (lf 4228112407) (lf 4228112407)) (node (lf 12819292319) (lf 1053947873035124800) (lf 12819292319) (lf 12819292319)) (node (lf 1859779) (lf 936859782563315724) (lf 1859779) (lf 1859779))) (node (node (lf 1663115) (lf 3375481) (lf 1663115) (lf 1663115)) (node (lf 10773132750418740527108) (lf 954848888547082268) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663051) (lf 9372026976508780085344) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 972891878654148628) (lf 16175177963) (lf 16175177963))) (node (node (lf 1812111379) (lf 94567060308012) (lf 1812111379) (lf 1812111379)) (node (lf 130303739125901) (lf 8043645201829859950636) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530437) (lf 7969714090555602108424) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 828750302701420570) (lf 1859795) (lf 1859795))) (node (node (lf 101715631349911) (lf 1053947873035026439) (lf 101715631349911) (lf 101715631349911)) (node (lf 34638307680279) (lf 128649974612020) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510733373595) (lf 5534689831825006821388) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260685) (lf 7969786163542802956324) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3391829) (lf 7969885260326791331908) (lf 1335443)) (node (lf 35736342732825) (lf 1143997876691959832) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288670369) (lf 9371927879724791709760) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029942616135) (lf 936831195797438484) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 774704907278172292) (lf 83571943604235) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745419427) (lf 8486367050803601473564) (lf 11745419427) (lf 11745419427)) (node (lf 1495237412451287052) (lf 6272523563778688778248) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361578709332567834670) (lf 7969714098252183502870) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46731190542357) (lf 1116987273641295883) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 8265096202707324796972) (lf 7449468971) (lf 7449468971)) (node (lf 14967054487) (lf 8781397851398063046664) (lf 14967054487) (lf 14967054487)) (node (lf 2089207) (lf 7969759136447480545306) (lf 2089207) (lf 2089207))) (node (node (lf 7969822186296669536392) (lf 1008922874092453972) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 135802505322647) (lf 1144034160575987764) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 8781316788803793485836) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 972878685722574886) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 8191327255104513048646) (lf 10000343173)) (node (lf 123705863938201) (lf 8486457120597125791768) (lf 123705863938201) (lf 123705863938201)) (node (lf 15235326147) (lf 1117009263874179148) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 720657311219318804) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433745) (lf 981868287690473483) (lf 1433745) (lf 1433745)) (node (lf 12416589961) (lf 8486511165991677591580) (lf 12416589961) (lf 12416589961)) (node (lf 14966972619) (lf 666607518621007880) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485263) (lf 6494019608349008805910) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 954848892909928580) (lf 123154631229492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 62126769446957) (lf 8855473077860397006892) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777753) (lf 882806691161735176) (lf 1777753) (lf 1777753)) (node (lf 1941725) (lf 738678306798600224) (lf 1941725) (lf 1941725))) (node (node (lf 8043492070650799079562) (lf 1035951066443415563) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622809) (lf 864791189114060854) (lf 16711622809) (lf 16711622809)) (node (lf 14967070879) (lf 8781343810401557757964) (lf 14967070879) (lf 14967070879)) (node (lf 3162407) (lf 8781623047872106397734) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1368199) (lf 3244399) (lf 1368199) (lf 1368199)) (node (lf 2885984291) (lf 9372062965723380514840) (lf 2885984291) (lf 2885984291)) (node (lf 15503777987) (lf 8855473099850629562452) (lf 15503777987) (lf 15503777987)) (node (lf 1630363545429098538) (lf 891813891221798932) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731785) (lf 85767007469579) (lf 2214731785) (lf 2214731785)) (node (lf 15772000427) (lf 1035922479140732972) (lf 15772000427) (lf 15772000427)) (node (lf 1745107) (lf 6051225685288554807304) (lf 1745107) (lf 1745107)) (node (lf 132507057660081) (lf 7305793441184017317910) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143619768341) (lf 981884780365135883) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030833297) (lf 1080963973643681844) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272217) (lf 936857583271591944) (lf 15101272217) (lf 15101272217)) (node (lf 3252619) (lf 936856485370560544) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 1117024657037197323) (lf 88521223348365) (lf 88521223348365)) (node (lf 368669) (lf 8634085132875273601078) (lf 368669) (lf 368669)) (node (lf 123710025179297) (lf 7969759128750899150860) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375413) (lf 936859784979234864) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 13960151144) (lf 1106053)) (node (lf 10805829783) (lf 9150359763266782461976) (lf 10805829783) (lf 10805829783)) (node (lf 140200551833775) (lf 8043735284817523802176) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504007331) (lf 8781559983183671934988) (lf 15504007331) (lf 15504007331))) (node (node (lf 80999653353768227677749252) (lf 3473785) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351843) (lf 1053928081825628188) (lf 1351843) (lf 1351843)) (node (lf 99739700883462732043010058) (lf 9150666050922397696102) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177901) (lf 972858890352525332) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 981879285827190828) (lf 10134659219) (lf 10134659219)) (node (lf 792728653582860428) (lf 8855301941074556616748) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307415701) (lf 7305649318299359805448) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 6125057707475405668378) (lf 2023543) (lf 2023543))) (node (node (lf 119309428007063) (lf 1116998268757737483) (lf 119309428007063) (lf 119309428007063)) (node (lf 11437260579116744491030) (lf 981901273039798324) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 999920078253867162) (lf 6124985642184786214924) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244303) (lf 972891879727890468) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3227993) (lf 972891881875374148) (lf 1089541)) (node (lf 87045020344130017658339344) (lf 8043645190834743672856) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115624206496) (lf 8634112159970596012096) (lf 106115624206496) (lf 106115624206496)) (node (lf 61029808365607) (lf 6051225691885624573972) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 647185) (lf 702645114081869848) (lf 647185) (lf 647185)) (node (lf 15503581351) (lf 9371810766343270563868) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 936825697433911304) (lf 1695823) (lf 1695823)) (node (lf 132507192090855) (lf 6493992586751244533782) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 83418980732527781374738436) (lf 1144008872681259052) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 9371900847131911159852) (lf 11879702699) (lf 11879702699)) (node (lf 14967005383) (lf 7453250292487068925960) (lf 14967005383) (lf 14967005383)) (node (lf 2023607) (lf 7969786158045244817434) (lf 2023607) (lf 2023607))) (node (node (lf 10404098780955983101962) (lf 1117009264881107028) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076626847213796245654) (lf 1117015860944044084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913153249393756454942) (lf 6493929530858903093260) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195163) (lf 936853187238281254) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 999913480042299466) (lf 11074117765)) (node (lf 106113677861009) (lf 9371900836136794882072) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161633475) (lf 1117012562409111628) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 936838892378947604) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695883) (lf 1053925882802143243) (lf 1695883) (lf 1695883)) (node (lf 101166211170440) (lf 9371954881531346681884) (lf 101166211170440) (lf 101166211170440)) (node (lf 16040845519) (lf 6124994647185017716744) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017742) (lf 765694407004733462) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10256524826167014998022) (lf 128651921014836) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11216124835161333678096) (lf 9150638997438796218412) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8120901717) (lf 972878683709308936) (lf 8120901717) (lf 8120901717)) (node (lf 1720444884563640414) (lf 7305676353091263610912) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 15944730714125) (lf 1117015862219309152) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819194011) (lf 8633941017687197483062) (lf 12819194011) (lf 12819194011)) (node (lf 17114587295) (lf 7969732107153134878732) (lf 17114587295) (lf 17114587295)) (node (lf 3309863) (lf 891813892698193962) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3375473) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6644129827) (lf 774704902915325980) (lf 6644129827) (lf 6644129827)) (node (lf 7047012421) (lf 8855446081551400173658) (lf 7047012421) (lf 7047012421)) (node (lf 131407546245347) (lf 1071957876316946452) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 10805715085) (lf 1008892087498440732) (lf 10805715085) (lf 10805715085)) (node (lf 1417261) (lf 1144008871808237612) (lf 1417261) (lf 1417261)) (node (lf 1794259) (lf 828747002958528520) (lf 1794259) (lf 1794259)) (node (lf 132507124760752) (lf 8781532967083465801750) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 48930482233367) (lf 1080963973643681803) (lf 48930482233367) (lf 48930482233367)) (node (lf 132504104607889) (lf 954868679756480564) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930329) (lf 8781541966586139164680) (lf 136904298930329) (lf 136904298930329)) (node (lf 3482023) (lf 7969885240535582031904) (lf 3482023) (lf 3482023))) (node (node (lf 990879889489084564) (lf 6346382606463792283672) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11732696719620923834398) (lf 8855473083357955145782) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 123709890896033) (lf 7969786150348663422988) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359031) (lf 891820490707484740) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 130854232637544) (lf 1597573)) (node (lf 12819095707) (lf 83567984410648) (lf 12819095707) (lf 12819095707)) (node (lf 4362592305) (lf 8855392024062220468288) (lf 4362592305) (lf 4362592305)) (node (lf 15235326117) (lf 1071933684510949388) (lf 15235326117) (lf 15235326117))) (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1351813) (lf 7084369465202851627036) (lf 1351813) (lf 1351813)) (node (lf 129207314768067) (lf 9372063010803357253738) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574827) (lf 7453178242589612261398) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403111059) (lf 1008900883859898412) (lf 10403111059) (lf 10403111059)) (node (lf 1062946280693858444) (lf 981879282807177260) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 972894631594852500) (lf 8781388844198808289288) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523800679) (lf 7231871359099246788634) (lf 8523800679) (lf 8523800679))) (node (node (lf 119309428007061) (lf 119852807847947) (lf 119309428007061) (lf 119309428007061)) (node (lf 11437512784544503480342) (lf 1080980466318344244) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101305051) (lf 7010429357724455305228) (lf 15101305051) (lf 15101305051)) (node (lf 3178773) (lf 7231916401692590342182) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 972885278631592004) (lf 4630585349)) (node (lf 87046201075363972785569808) (lf 8855301930079440338968) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 5033730115) (lf 8855491103254022799424) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 7453178241490100633620) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385031) (lf 864774700399067160) (lf 385031) (lf 385031)) (node (lf 12416508069) (lf 8486457122796149047324) (lf 12416508069) (lf 12416508069)) (node (lf 6375989319) (lf 6272559592575707807752) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 7969732112650693017622) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 86321931657349) (lf 105562444922932) (lf 86321931657349) (lf 86321931657349)) (node (lf 11745452199) (lf 9150566939844758159404) (lf 11745452199) (lf 11745452199)) (node (lf 16577716375) (lf 8781415865796572561416) (lf 16577716375) (lf 16577716375)) (node (lf 206716307161176) (lf 936856484967907354) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10404368998033136959498) (lf 1008926169741606923) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288719513) (lf 1117019159478976564) (lf 106115288719513) (lf 106115288719513)) (node (lf 123710025195679) (lf 6125012663782550487052) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440925) (lf 936857585284857894) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221798021) (lf 3228009) (lf 118761215295576) (lf 13221798021)) (node (lf 7084274890716363292816) (lf 8486511163792654336024) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 5167947843) (lf 1144040757645852748) (lf 5167947843) (lf 5167947843)) (node (lf 8121032807) (lf 936839991890591764) (lf 8121032807) (lf 8121032807))) (node (node (lf 1433759) (lf 1116976279800709144) (lf 1433759) (lf 1433759)) (node (lf 58826892337187) (lf 9150666010240467468316) (lf 58826892337187) (lf 58826892337187)) (node (lf 123159329751184) (lf 7231799291609604079624) (lf 123159329751184) (lf 123159329751184)) (node (lf 9372026984762097385646) (lf 936845489583030294) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893331) (lf 131950724382772) (lf 10268893331) (lf 10268893331)) (node (lf 12953460911) (lf 9372062976718496792620) (lf 12953460911) (lf 12953460911)) (node (lf 6510288921) (lf 936853185225015304) (lf 6510288921) (lf 6510288921)) (node (lf 140203773386943) (lf 792721502327144480) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1946329101) (lf 1080990363466727526) (lf 1946329101) (lf 1946329101)) (node (lf 12752076954) (lf 8634031089679745056822) (lf 12752076954) (lf 12752076954)) (node (lf 193520556818520) (lf 7305658327697637818380) (lf 193520556818520) (lf 193520556818520)) (node (lf 3244331) (lf 891813893100847152) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 15235063971) (lf 8486276978811053899804) (lf 15235063971) (lf 15235063971)) (node (lf 7047012361) (lf 9150639022727563657306) (lf 7047012361) (lf 7047012361)) (node (lf 131407411962027) (lf 882786897804951572) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879456905) (lf 1116978478555529244) (lf 11879456905) (lf 11879456905)) (node (lf 3020251173) (lf 8043600165833586163756) (lf 3020251173) (lf 3020251173)) (node (lf 14698569875) (lf 7969687068957837836296) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 891795196571336726) (lf 974899) (lf 974899))) (node (node (lf 48929945329673) (lf 1144014369366392843) (lf 48929945329673) (lf 48929945329673)) (node (lf 1499315) (lf 1053947873035026484) (lf 1499315) (lf 1499315)) (node (lf 50033349713947) (lf 972891877848842248) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 114359947558944) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 8043483061248158040088) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 9371999931821271629878) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714698912) (lf 114361558466572) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244351) (lf 909835988728627270) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 155659) (lf 3440961) (lf 1071965575314260038) (lf 155659)) (node (lf 2080595991) (lf 774702702281457688) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117039) (lf 981890277923455040) (lf 140200686117039) (lf 140200686117039)) (node (lf 6913024035) (lf 936857583540027404) (lf 6913024035) (lf 6913024035))) (node (node (lf 1155211) (lf 3506547) (lf 1155211) (lf 1155211)) (node (lf 15235113123) (lf 819740897712701468) (lf 15235113123) (lf 15235113123)) (node (lf 1477237858288320580) (lf 9371981940512506298464) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 1071986469458493610) (lf 936859783100186644) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7674638256168252833928) (lf 819749693805658123) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292645) (lf 9371765739143089799212) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522515988) (lf 7231844327605877866504) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023651) (lf 114359276470294) (lf 2023651) (lf 2023651))) (node (node (lf 84122774184073) (lf 1008911876090232843) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557072917) (lf 119852807847988) (lf 3557072917) (lf 3557072917)) (node (lf 12765570287405265141786) (lf 972852293282758664) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178765) (lf 936842191987621924) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3457357) (lf 114361960824894) (lf 1204363)) (node (lf 8191210140627843104918) (lf 1053925882802372632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691389105) (lf 8634058116775067467840) (lf 106115691389105) (lf 106115691389105)) (node (lf 129757540286628) (lf 6272568606372032331796) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 702640716170477700) (lf 3441023) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 10847144907794593103878) (lf 7822284264148849655836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478159274122) (lf 5903588682303826657288) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438324327) (lf 828750302432985110) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7748434236364146507923) (lf 1080958477629521964) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 1116987273641558060) (lf 7449485359) (lf 7449485359)) (node (lf 14564352151) (lf 7453232278088559411208) (lf 14564352151) (lf 14564352151)) (node (lf 2040055) (lf 7231889373497756303386) (lf 2040055) (lf 2040055))) (node (node (lf 6789122479188201341064) (lf 139646433067019) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802102669463) (lf 1053962166686400564) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832803997) (lf 7969660049559096819724) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 891813892429758502) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 3342687) (lf 972891882009591878) (lf 4630683653)) (node (lf 123708011454623) (lf 1143997876692156440) (lf 123708011454623) (lf 123708011454623)) (node (lf 13356277955) (lf 1008922871206674508) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 936836693355659284) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 954846692946640920) (lf 1187979) (lf 1187979)) (node (lf 12416589989) (lf 8634058096983858167836) (lf 12416589989) (lf 12416589989)) (node (lf 14966989007) (lf 936830095480487944) (lf 14966989007) (lf 14966989007)) (node (lf 140203773485287) (lf 7453232285785140805654) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7822122132367603810436) (lf 119852807651339) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 9150593961442522431532) (lf 16040583343) (lf 16040583343)) (node (lf 1108004269683425430) (lf 7969786148149640167432) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 136905708208312) (lf 114359544905754) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 14698127515) (lf 1117012563684425818) (lf 14698127515) (lf 14698127515)) (node (lf 12953526425) (lf 1117024657037197364) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862815) (lf 7453178237092054122508) (lf 140202833862815) (lf 140202833862815)) (node (lf 3293473) (lf 972891879862108198) (lf 3293473) (lf 3293473)))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (node (lf 8265006124671490523280) (lf 9150620972045170425880) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 116561454579844) (lf 8855446078252865290324) (lf 116561454579844) (lf 116561454579844)) (node (lf 61030076604459) (lf 936845489448812564) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1140957193) (lf 819740897712504843) (lf 1140957193) (lf 1140957193)) (node (lf 10994736874783047434250) (lf 954857684640104492) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 8191029983444245594120) (lf 1728595) (lf 1728595)) (node (lf 1657386792662138928) (lf 972878684648833046) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 12282224791) (lf 864791188308672523) (lf 12282224791) (lf 12282224791)) (node (lf 16174686381) (lf 1008906378532012084) (lf 16174686381) (lf 16174686381)) (node (lf 16711885013) (lf 882780300735184904) (lf 16711885013) (lf 16711885013)) (node (lf 1148553160883421374) (lf 7305766425083811184672) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 86322065875085) (lf 1080992560946429963) (lf 86322065875085) (lf 86322065875085)) (node (lf 532509) (lf 8634058111277509328950) (lf 532509) (lf 532509)) (node (lf 123710025212113) (lf 7305676342096147333132) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244337) (lf 936857585955946544) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 111063023288394) (lf 548883)) (node (lf 6375596055) (lf 8264916047727113371672) (lf 6375596055) (lf 6375596055)) (node (lf 17114325175) (lf 1080969471202000960) (lf 17114325175) (lf 17114325175)) (node (lf 1859747) (lf 7969903243938975268876) (lf 1859747) (lf 1859747))) (node (node (lf 1155085) (lf 3408249) (lf 1155085) (lf 1155085)) (node (lf 1315075282931302404) (lf 981870486713958428) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 58829174317131) (lf 9372063005305799114848) (lf 58829174317131) (lf 58829174317131)) (node (lf 1941739) (lf 999913476418420756) (lf 1941739) (lf 1941739))) (node (node (lf 1812127763) (lf 94563100622859) (lf 1812127763) (lf 1812127763)) (node (lf 97318390243469) (lf 8265006130714777223212) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 720650714149552136) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 7305631313796454940698) (lf 1859763) (lf 1859763))) (node (node (lf 119307817394327) (lf 1053947873035026443) (lf 119307817394327) (lf 119307817394327)) (node (lf 30239992635415) (lf 131948912148532) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 5682263784414951669772) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293453) (lf 792723701350400036) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3424597) (lf 8191246189211708604484) (lf 1597587)) (node (lf 53328528777241) (lf 7084369463003828371480) (lf 53328528777241) (lf 53328528777241)) (node (lf 869299194036617376) (lf 8634085138372831739968) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029942616103) (lf 7969669061156398088212) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 139275) (lf 100064618266635) (lf 139275) (lf 139275)) (node (lf 12282290339) (lf 8633941003393546321948) (lf 12282290339) (lf 12282290339)) (node (lf 182524098199564) (lf 6493884492663606050824) (lf 182524098199564) (lf 182524098199564)) (node (lf 110620845065368920025317422) (lf 720658410730946582) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801155093) (lf 1116987274916986924) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 8634031084182186917932) (lf 4228243495) (lf 4228243495)) (node (lf 16577667271) (lf 6494019600652427411464) (lf 16577667271) (lf 16577667271)) (node (lf 17114783927) (lf 7231916395095520575514) (lf 17114783927) (lf 17114783927))) (node (node (lf 7969822190145161576584) (lf 1035944471588290644) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 7010591510958326464662) (lf 1035951066443415604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690034719) (lf 6051207673089068548108) (lf 53332690034719) (lf 53332690034719)) (node (lf 3424537) (lf 999900283486847014) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 972886378143219782) (lf 11074084997)) (node (lf 106113677893777) (lf 8634031073187070640152) (lf 106113677893777) (lf 106113677893777)) (node (lf 13624729795) (lf 1144030862041055308) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 8781370836397368541204) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695889) (lf 1008889888475185176) (lf 1695889) (lf 1695889)) (node (lf 828759099600830600) (lf 8634085118581622439964) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16040714443) (lf 5682272789415183171592) (lf 16040714443) (lf 16040714443)) (node (lf 140203773485231) (lf 7305676347593705472022) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954848893111279748) (lf 126450682724363) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11215908654132681342992) (lf 9150620983040286703660) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510288981) (lf 891813890416492552) (lf 6510288981) (lf 6510288981)) (node (lf 1933532) (lf 828753601639006240) (lf 1933532) (lf 1933532))) (node (node (lf 1286173) (lf 1080987063388209163) (lf 1286173) (lf 1286173)) (node (lf 1116998273120780440) (lf 7822284278442500816950) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 140202699612367) (lf 828750301761896460) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211559) (lf 936845490925207594) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 2886000675) (lf 774704901304713244) (lf 2886000675) (lf 2886000675)) (node (lf 15503843527) (lf 9150639019429028773972) (lf 15503843527) (lf 15503843527)) (node (lf 1630363545428901930) (lf 114361558532116) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473609) (lf 954848888546885643) (lf 3288473609) (lf 3288473609)) (node (lf 15772016811) (lf 1053936877918650412) (lf 15772016811) (lf 15772016811)) (node (lf 14698586323) (lf 6125012661583527231496) (lf 14698586323) (lf 14698586323)) (node (lf 132507124990160) (lf 936856484699471894) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 13745439023113) (lf 1035927979182309430) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953460881) (lf 1116992771199516724) (lf 12953460881) (lf 12953460881)) (node (lf 16711884953) (lf 7969885227341442498568) (lf 16711884953) (lf 16711884953)) (node (lf 3260675) (lf 882793494874718240) (lf 3260675) (lf 3260675))) (node (node (lf 121506840682637) (lf 1144046255204073483) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564735) (lf 8855446061760190873654) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 765688909446594572) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391797) (lf 8781560002974881234992) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 130855843856494) (lf 1138821)) (node (lf 12819112095) (lf 9371720692151699734552) (lf 12819112095) (lf 12819112095)) (node (lf 140200551833759) (lf 8265096213702441074752) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772442819) (lf 972891878117277708) (lf 15772442819) (lf 15772442819))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611185315) (lf 1080949679992504348) (lf 11611185315) (lf 11611185315)) (node (lf 99740291179273090748661770) (lf 9372026979807314968678) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941677) (lf 999880488116797460) (lf 1941677) (lf 1941677))) (node (node (lf 10403094675) (lf 981879286095626284) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693907620) (lf 9150449846254446313516) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330671253) (lf 7453223270889304653832) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523817079) (lf 7453223280784909303834) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520954912905) (lf 1116998270033264704) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437512784544503578662) (lf 1008922871206674484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253801626) (lf 6272559594774731063308) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260687) (lf 114360215994404) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3359067) (lf 999913479639646276) (lf 872488965)) (node (lf 87046200935750735069642768) (lf 8265006119719660945432) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115221553312) (lf 8855473088855513284672) (lf 106115221553312) (lf 106115221553312)) (node (lf 61029808136231) (lf 6272586620770541846548) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253963) (lf 83566373568519) (lf 253963) (lf 253963)) (node (lf 15503646887) (lf 1116978477548535836) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 5534689829625983565832) (lf 5302214727) (lf 5302214727)) (node (lf 140203907735787) (lf 7305649325995941199894) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 86321931657363) (lf 100059182432267) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702695) (lf 8265123224305089069100) (lf 11879702695) (lf 11879702695)) (node (lf 14967005335) (lf 936842190108573704) (lf 14967005335) (lf 14967005335)) (node (lf 2039929) (lf 972878684917268506) (lf 2039929) (lf 2039929))) (node (node (lf 85232590831888008332066826) (lf 1117009263874179083) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651826838) (lf 1144037459110920244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913288357382577569822) (lf 7453160222693544607756) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244315) (lf 7453367402570055188518) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221601413) (lf 3408231) (lf 114362766131274) (lf 13221601413)) (node (lf 123705863905425) (lf 8265123213309972791320) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235375299) (lf 1117015860944044108) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 738671709728833556) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 1080947482513244184) (lf 1302663) (lf 1302663)) (node (lf 101166882275464) (lf 8855473069064303984668) (lf 101166882275464) (lf 101166882275464)) (node (lf 132506252353743) (lf 6272568599774962565128) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017710) (lf 7231916392896497319958) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10256632915856673923078) (lf 128649974415371) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11879702701) (lf 9371999926323713490988) (lf 11879702701) (lf 11879702701)) (node (lf 5973385241) (lf 999900281473581064) (lf 5973385241) (lf 5973385241)) (node (lf 1720444884563640382) (lf 765699904562872352) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143888187405) (lf 1144037459715145824) (lf 18143888187405) (lf 18143888187405)) (node (lf 12013887643) (lf 1080963973643862070) (lf 12013887643) (lf 12013887643)) (node (lf 9371954918371161129118) (lf 738667311682322444) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326247) (lf 999900283755282474) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10268778629) (lf 3408241) (lf 10268778629) (lf 10268778629)) (node (lf 11208532131) (lf 7822194192156302082076) (lf 11208532131) (lf 11208532131)) (node (lf 4765294601) (lf 9150593986731289870426) (lf 4765294601) (lf 4765294601)) (node (lf 131407546245291) (lf 936853186030321684) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11879456909) (lf 1008892084880637963) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131685) (lf 7084369473998944649260) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728707) (lf 7305604282303086018568) (lf 1728707) (lf 1728707)) (node (lf 132506990543024) (lf 936857584211116054) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 48929945346057) (lf 1116992771199516683) (lf 48929945346057) (lf 48929945346057)) (node (lf 8855301943827497320592) (lf 981890277923356724) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1117015867454554264) (lf 936859782294880264) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3514795) (lf 891800694129475616) (lf 3514795) (lf 3514795))) (node (node (lf 990879889489084556) (lf 702645108243398680) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 96114251527134608588390430) (lf 9150620988537844842550) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 123709622460577) (lf 792710507210866700) (lf 123709622460577) (lf 123709622460577)) (node (lf 3408183) (lf 909834889216999492) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3195211) (lf 936856487383826494) (lf 1138823)) (node (lf 14966579355) (lf 954846689523826712) (lf 14966579355) (lf 14966579355)) (node (lf 4362592289) (lf 9150539929242110165056) (lf 4362592289) (lf 4362592289)) (node (lf 15906414757) (lf 5682272796012252938260) (lf 15906414757) (lf 15906414757))) (node (node (lf 95117487743109) (lf 3416479) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611185285) (lf 7822239228152575868956) (lf 11611185285) (lf 11611185285)) (node (lf 981897982089117834) (lf 9372063014101892137072) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856929871) (lf 936833394954944534) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013723795) (lf 1035922479140667403) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 1008900880974053420) (lf 1433647) (lf 1433647)) (node (lf 990909030104334484) (lf 6272640657369000624136) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8523800631) (lf 7453232287984164061210) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715631349897) (lf 126450682920971) (lf 101715631349897) (lf 101715631349897)) (node (lf 101717107957911) (lf 1117009263874179124) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853205) (lf 7231790286609372577804) (lf 14832853205) (lf 14832853205)) (node (lf 3195157) (lf 936845490656772134) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 999906876395864132) (lf 1409392645)) (node (lf 88521357631641) (lf 9150449835259330035736) (lf 88521357631641) (lf 88521357631641)) (node (lf 5033746499) (lf 9150639008433912496192) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 936833394820726804) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 864774695634010123) (lf 385055) (lf 385055)) (node (lf 11208532105) (lf 8855392004271011168284) (lf 11208532105) (lf 11208532105)) (node (lf 7449731143) (lf 828743704423596040) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058063) (lf 738672809240461334) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117108525703317) (lf 5100699659) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 9371927868729675431980) (lf 12819226795) (lf 12819226795)) (node (lf 16577519767) (lf 7231916385199915925512) (lf 16577519767) (lf 16577519767)) (node (lf 206716307046488) (lf 936857584479551514) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10671595675) (lf 1035947767908483083) (lf 10671595675) (lf 10671595675)) (node (lf 136902151184567) (lf 1144040757645852724) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321423) (lf 6272586616372495335436) (lf 15101321423) (lf 15101321423)) (node (lf 3178785) (lf 7969885243834116915238) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1105927) (lf 3342697) (lf 1071975472529522776) (lf 1105927)) (node (lf 8264866511433774596240) (lf 8855446045267516456984) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5704884293) (lf 1117021358502264908) (lf 5704884293) (lf 5704884293)) (node (lf 8121098345) (lf 6494019607249497178132) (lf 8121098345) (lf 8121098345))) (node (node (lf 1695903) (lf 1143997877296545816) (lf 1695903) (lf 1695903)) (node (lf 10994466657705893576714) (lf 9372062967922403770396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 131955422773392) (lf 7305586267904576503816) (lf 131955422773392) (lf 131955422773392)) (node (lf 9372022478413690945710) (lf 7969786155846221561878) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671562903) (lf 136348502523956) (lf 10671562903) (lf 10671562903)) (node (lf 16174686383) (lf 864791188308672564) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769369) (lf 7305793433487435923464) (lf 66526963769369) (lf 66526963769369)) (node (lf 140204243271902) (lf 891813892027105312) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10477894764999764770828) (lf 1080990363735162982) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11946770586) (lf 8855392018564662329398) (lf 11946770586) (lf 11946770586)) (node (lf 1585320401457315872) (lf 7453232280287582666764) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260715) (lf 999900284157935664) (lf 3260715) (lf 3260715)))) (node (node (node (lf 106507) (lf 3506545) (lf 106507) (lf 106507)) (node (lf 11476983971) (lf 8633850931400998748188) (lf 11476983971) (lf 11476983971)) (node (lf 7047159877) (lf 9150666044325327929434) (lf 7047159877) (lf 7047159877)) (node (lf 131407411765419) (lf 936857584076898324) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14026940553) (lf 1116978477548142603) (lf 14026940553) (lf 14026940553)) (node (lf 24741897609229) (lf 8264961094718503436332) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 693629116385280008) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 936859783234404374) (lf 811091) (lf 811091))) (node (node (lf 48930482233353) (lf 105558217064459) (lf 48930482233353) (lf 48930482233353)) (node (lf 12282388643) (lf 1080969471201902644) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224275530) (lf 999913475613114376) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211529) (lf 1071971071261786144) (lf 3211529) (lf 3211529))) (node (node (lf 2214846491) (lf 8486204919017992585240) (lf 2214846491) (lf 2214846491)) (node (lf 12953575583) (lf 9150666024534118629430) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976446263456) (lf 999900281742016524) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277119) (lf 114362498351174) (lf 3277119) (lf 3277119)))))))
set_option maxRecDepth 524288 in
private def p35853 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x129215cc06d05710bce04582f288e301bc238416980d605a2052c087014902ae04380aa824b022409241cd811207328b0c18922c147163928742a3870144848506580da41928e0c347228944ee0358215031a05a2884d13b00e9061610a806b030a44228dfc081021a07440da51bd8c2e00ca3d3c0ef0f4d46ee07a80a7810e029a8dcc06b042a062c0b451b7a36e074c0e88da2a36f374c0ea8e44a2430c940788421069d1f6e89087daa2b70824032839122b546d60b590f5809601a487a51b3804200bc23851b18bee138a8d7c5f30e9d46b610c85ed04bd46ae08184e2a353446c3fe51598bae43f627a859890031a4418c47b9a2b21ee23e8c84510010fe6197820921fa0fe43e8888b0ff9469e3c387b391361eca3eac32301d643f417d87d4a34b01fc0758303008202528d1c10b02da054a8d0c089043e46428cfc21501c54676028907aa3370d0436f42a780ca0a9a8ccc0fb00f701a403d51978cb6430a3cbc069232d03163cb80c4a32f15b403d5195820a464e26280e2a32304148c7c4c701c544ce8998098a31b0d74071518b86be038a8c4c0830ed9215e4418856a2ab10fc8aa47e98fd203128c3c10523054616406881f913a207a8c1c08b066a038a251c08d09450db61b680e2a303040412f517f83a622d2253c08d094d45f6036833701c5441e1c89106a2f70e443b651798f021f723cdc79b018945de3a983f8a2eb01840b98154a2ab199c24c47918f22031287fd0ff054d220e44f88830e091f5604a91550fa945c60309170a2e71e043f35171807601d28b7c17301da0c8c883516d80c243da8b5c6490a9545a62108354a20f018489388450faa0a940068005220d449e03087850f56449a3f4c7e90551459e030817302ad1ffe43787fea2cb446c3db47e1908a1f828b1c33b0dbd458608a9140902b200c40a5133a26603123c9c7930189444e06291130369457e19d86eea27744ec11a515d8f021e2a8adc10f02a50b7e04182dea2b321bc3ef51578fc24556422878ea2a71c5c8a8c5ad0ff544e604380f7061e44e2875c4e90ab243aa3bbc7771065453e27285dea29b1c5c39d4839913e20e2448c89311211e663cc80c4905b227c416514b8ada17ea8a4c3bb0861451e129843490f703d443d48a19146228487151458992038a8a1c4d50bad44be079912ea28301ac11083a302d11f6644d87d8a27f222c3e8513b8f861e0644587808f4f019489d476d80c61db23cac1030bee09923b6c0c50f2a1db43d38158a27b1f6c8908350a27700e403a4789913a1e2287cd0f906a144e602a80a4a26f22743ed47e98fd21f4289ac253086d44ae032912aa2671e4444d8786a26303ac1818350a25f021c02580a4a25b1e54062480f9116203a895c26f054d44a621f846a832f01340cb512780ea000c0a95125812a0d3c891c789224322743f2511f811a447626180e2a2334464062511b91161e9a88cc7a70fd3222c3ca47718ee21fa243dc08703da21ea3d1c89b0f454436031910ca1ef01d406290f70ef9445e43787b8a22b081c0a947cd91361f323dac89d0f69444e3da889d0f2544463df8236a21f03c411a80c521ee1efa886c10f221703143ca876d0f4e0552884c11502d11ea63d4886f0fa5441e0a98075220b1e8c44d877c8f3f22743cf51038ee21f52880c8a510c7227c43150ff8faa03143b88798a1fb09bc15250fb869e43e606287e321ef226c3c8487b80a602923bac77510f543d6079807aa1e71c5c3ab90f1a0d61ce2877c5450a8e1344840506f8e2e41ba860c6bd0ec11fee2ad865f21811de63bc87faa1db0a041418712a1d7141c874c8330e7a1dde3bb88968ef71dec45050e782c20ed2872c7190cba1ce2871c7170eb1438644787ef913e1fba3bdc77b111a1cf286fc729077e1d1a86ec7170e79436e13e8032a1b320bc28350d78e3e1d623fac8a30fe943562ee882d113e212a869c13f03e943462768569219f169c09f851a910b2214382482f912620ba866c7230ec1432e4158837914620da864c2530c011dce3b987f907310dd61ed83dd07060bca1b0c37506c2038a863c28706820bca862c33d05e5430e3aa86e51142228c43a50c18e7242fe2ee84e59122224c42644db89b6033c27250bd803200bc23350bb84f609e41ef50b987b60f7c0458279067e0bca85bc40107b542d629d8535024d42ce08c81448a93113c2a450b1811a132c22784a6a15f061408a8144a15b35f46c084791ad942ae1a887cd11361f8a854c0cb019e175c3968546a14f033c06f825ea14b01bc3988470832f01a407d819700f5428e40890a190de1ea284fc08b07bd427606a80db006509f613d827d0e25426e393874284cf01a40818266a1331bbc37b833b212f135407150958e0e1c342a2509381f608540c5825ea12303ec0348267834201ea130c26701960982847c4c709c5423619d86dc8a930234265849e8a8715243848542a11717d43a750898bce1d3a843c21904be17a43a750858a8a150c3989082a0f302342249078a1071314840c06f088e11c283fc2190bde131c2eb507d80d21314238507b80d203fc03d50798986127a83bc71b0abe1cf283ac4910cdd41ce2488584a0e31924832506f8e7641b63ab906b911a41a645188a0824b04940e644f38e361cf2278c4f109e600ca833c34d0dd1419613f833d0571) (ReplayFast.packedGroup 6 0x12b2943d28725694b6e2cf84ef0a354b660e381f8a5af208c42552d58e6a152a969c73507654b461b886f0a59f13b428e52cd8e1a188c310805d0896119a965c4ed0a354b2639a816107654b1e2d2874ea58b16743a752c385da0f7a960c69d0cdd4afe3058682a57b094c21952bb9096177295cc73502c215a42a252b789ca1cf295ac5ad0b054ace040808524e213a486cd0d910754ac6348874ea55f0dc421b52ad8b424aae0e38594a55308cc2f152a78c1e183401952a589de164a941c5a525050db604280830cdd0d6e1ad836ca5471b1436180e3253e13642fe52a18d8a038a94fc2510486038a94ec89109e54a6e32f873aa5330d1c36c529790d220a425752958d1e1d3a949c72d0ec54a3e04080850b3a168c9475291810202142d385a1251f26fc93889b0a51b0bb4342528b833a07d2942c60b0c45262694289890e9d4a2617683d8a50f20f441384aea50b4a14941d28311f14a1604080850b4e16844d889bf133e49c44ec882710794a0e1f5894ea4f309e417949898e5a49e44c449d9810a01fc2574989810a020c34b868f123e276433786990ec20f942008988a503247c93fc3e9129d49e6042807f10d220a493c527d9122219293dc363086149e6257899ea4ef20ec93ac8910e7949ce26384d901c549c62748584a4df0194409880f220644b400482a6a423021425d87909f87021c07a80e290af215c31e4235846a484404a4fb789023f0c7db926d81f249ae02b80a6a44f040c913518f8432040c8c750a380c622148518158a4d3075c04a43f3864a10841f95267864a10843cc87d107e5226e07584a90086226a932c5a503f5498e02580a6a4c30cec37584c90db1497e2e484f50b2549762c78124a4b702549088236a4b308341c88152a3fb0ca413791fca3a703bc194826f23a5495e27a859d0b72164a8e7c32904de473a906c68f241944f617b826d22790a463e58290a4ab085c13252538be21d3a928c6eb09c546f630c91bca49f18fc3228712a49b014c053524b8b4e1d3a228c45308a21c4a889c0830656444a8adc39122b61ea41525249a376119a923c1ef0e9d49162628470a48713b428c5241862202a291fc6c30ebd48f6035822101c548ee2f78264a4731cb42e08762a46f088c0b45235831a0972888c7a3222148ce3058620a4631adc343519f80d6467a376c6ed0e9d48be073922d806e01d2915c0e109b948a608084dd09be1bb484552278bde098a912c41906fa0f7a911c695063548861ff80e2a43f0ce41129190a12f089484b521d81fa01ea90dc6dd0db648663088688a42f1ae4071521580ba119a8e0c22100d64702909c62b08e148463c487c0a3f313548fc520f864618bc37186aea12f0d1c84b520d8c161a22905c6110ca548263d482a8a3f31d748fc4e059c0a18c4709520780ea1df43d191e4a40b05548508012a407131426e51d9a3b21df2900c61f0e9d47fe2238466a3fb1e9c3be87d923ed42ae191862f0dc642ac15351fb8f2244428fcc3470db947be8f7879ca3ef0be417051d385f600dc8e947b9836a1ee417351f586261d3a8f9c4d3210147c63be91ef8f4605528eac0ef06420bdc8ea51ed809e01ea8eec26f06420bdc02282e10fba1f2c8ee51eb8e5a1d7a8f4c22123cf04540b451e5840e043c0aa51e3868e478626980e2a27b0c8489e82e0a3bf1d741a38418a3bb0e1c14651db8f0201d2884c1ff03a200e488451d98f4621ba8ebc0f901514756136803b23a70b848e8d17900e9473e04a915705c1473688d8154a397113401951c9a20a01d28ddc44d08961c4a8d1c055062602a28cac075220a44528bad141023e0f7a8b7c72d0b821d7a8b4c8510bb945560a591338b4e07da894c0eb00820c0c44e51258206137287fc7d3213f42840ac48a382e644521dbc05303da46ea1d7c3af0e160eda44fc10f02b1227603f91248fab01fc3ea489b80fe44ca449c06521fd1fa603287e89117013403d43f980ca0fe2444c32522d1221e0429154910b12e4894487d8112427a439c201234521c6037919490df08048ba486b840245ba03ac06100e906d604081b4854b0194152409980fe026204ec07f01390b9604182e485c3020c17041b7810206da0dec0810379025603f8094892f021424b446b80ce11aa0dcc08103710aae03282aa85530194154415980c605620aac06302a9055e031815682a7018c0a94495810a125204bc07f012d026e03f809a85cf020c1734499810a1262171c08305c506ee04081ba90bb224c44248599126216240bc893102d1fe644987f88f5f224c3d74823913e208a429c88b10b920d644588348f97222c3e547a191161e823c8c89b0f211da644d8768903b226c435480b913620723d8c80b0f6121464298850907f214c41f483390a620ca414c8531051206e429881a90cf21f4433485b90fa216a413c87d104d206643e88188edf228c3b7486191462182401c80310e5217e401885e908f200c4234845908a21c2421c86f10851f1643787c48ed722743b547c9913a1f22382c8890e09220644387048edf220438240138ede004a3b5c76b00251da63b48012a21303b40309108a38f082419583f2a22b043c0319114a37f07fc8df50c78116431a862c08b218942ce02c90b2893f023424f40ad810e02b2054c087015141c603690708943023425044a5811a)) (q (ReplayFast.packedGroup 6 0x1eac42291371a7a350c69a8d2704de104416f870505ee345a69ec06f042e13447e1833906860c7c70f838b0852477c0cf8d3d1a4234bc6a5826f0cce0b9a69ec06f042e13447e183431c3e10a48ef819f1a7a388c6948d371b06199c9078d809c4701bc10b84d11f86104483f4d3d842e13440378e1f23be12ec2498d831a7a0b846758d1c9c3f022c19f80e29b6305ac08782071b62073c8e64dc181de01d26d8c21704c6489c2e0841906860ce46f9815521421e0c65a8da50f4e37823eec113042e10a438881a30e1606342a28e9f0a8e01bc2688199033e05ac3ee83431f8636c23eec3d10716085c1e991df00de13440b587dd1b9a370419c8db09b9b16e413185a103f11f761c1838507a2085c1e991df00de13440438fc3063e0ce420887051d7200d402b8e231b9a33c46778ced04de0bdc16f87dd0f960a3a6e6c06f09a23f0c18f816b01de3734984824d1c3e01d43be87d91c4a09bc16f82f50155389679684811e4d387e78c8f251e3e3c5433391d49b9b152498385b90cc6098c0e78dcd1c4a47f470f8f269c4b38dc8ea8e349c3f03bc03a877f0f3e042c8fe8e1e9c4733cc79a84811e5d387e09a85031e59373679184811e3937066df8dc11b1e32946e68dbd260a47f26d8c38b042e477c387841901c617041e883d3011a098c34581cf1b6236ee085810f1b1d36c604691cd1b7e373475d8dc682270e2c10b84290e22068c385818d0a8a477c74f854700de134438781131b6236ec6da833901c60f448d34db19d3e1c2c38881a3031a151c037854509a2067c21482171f860ce466c8edf1dba18d402b84811dad18d610b85ef0c6a1d3c054869509c133ae10b863500aa1da68fa91d68e0b0154388870b04fa021c10b83851d71140608685008c6b17a40f782628a03020c137806500ea1df43e68769225610e490941138716085c214871103461c2c0c6854523be3a7c2a3806f09a206640cf816b06f20fbc6d8831f06860cfc2808e251b1a389c65b8e3301de18d413185e907a6044a31ac38b042e10a48ef8e3309a20de41f781e303de044e70f81130c6a1d3a089c07502261dfa31ac03b2346388a089c08304de019403a877d0f9a44ac31587210c6a0e643fb888302261dac21c84708a030e2c74f8cea888b00e403087a704de1df43bf87d90f9a1e7c895872107321de48fb80830cc6181485885010cce3a94382810d088a1da2280ce9d1e021c140868501026933ae0c6871103461c2c2a282170852477c6754db1842e10a48ef870f07a24c02675c383070a0f4c1e8870b0e22068c0c6854700de15142688199033e05ac3878429042e4c04069831f068610446d88ceb19ae3a6c760810d1d621e9c13185d70efa073c2bc87b303753ac62f78ed099d71c4438585450a8e3ae40b58ceb1d613ae603784d10066113c984824d014d3ac638587110a8e1514268870f00aa3ac43ee87df0f02445c8bc93090bde3ae466a91dd19a545e626893070d0a1a443468549015615e42dc81cf09c23ae4667810d03753ae63d38ec89d630b9c170826f1d6133ae38587110a8e1514268816b0cc64c1c984824d014e02ac01a805700aa0bd46758ce11d723b1c136917899d7020c3338ceb1d963a9477a80610f4e09bc086843d0ed61dfa984c26303de4562983c4d1089e12826d8cca31b7636cc6d887a704de1df43ec82e70cc6199c6db90b10b1216e40fc8262a60310a410b8fc301c636ec8d3cdb3011a1a2c6db8ebb8cce26441f189589d3f1c440d1870b031a15142a38199033e05ac21482170716031c06680e5020603d408084190b961d741e883d3070a0e0c98091a71b7201bc716803f1da2338c7818e9f06420bec0ea809509021e1c77787d9088e4bec019805d1d75469e8d38da500fe398471f8e9306420bec103810f02aa442c3d284bb226e3a1c17186632161469e8d3810b1b92081c0aa90a10f0632d401c8074a60b198c33390b11b8d469e98291a6a217018c88551a7807e042c69b91a719f54c1601f810b260a3d0c7ed91a783aa081c17d81b5234e0252982d2ff260945e63d3917905bd4c162428f46a6070bec13782dea603399c6f98edd1e664bfe08581d5239b081c8e687b703694bf602e8032a5f709b417f82dea5f310a40cf909b079d4bde3998712a5eb033c066875d0db51f6e190834f0fb60b7a170c32104da0bdc170491f8996247a88cc2012232055a979c5dd1096213441688910a16141c23a86fb0e714bc633692ef87de0b6c1ec52ed907e22ac41e88670d3a19ac37c8754a5d715942334311862203dc05452e987f60df41ec52e789be17f2970d2e1086d4b968348754a5c715d43a552dd84b2168c96e52e1a43e180296fc5df250f214445552818aea16942fd527f86c610da4f2c5a30e9d27362d18518829f13d42ca4149829e00640a449bf8d3a1d5a4d8c33f0831267e346874e93130f2c3a3491f889e11c2284c98913ca0204042807f2502273448f85091362167c4cf9287137d247e93f9291123d4a0e3938746a5034a0c94052dd8c0217ec21b921f08654a0e94192918d2e1d3a947c6930ded253e224846691f31a4c3a74509a5222734947859d0b4a20ec4cf89bf11f220bc22f84e9129e1422948c08500fe153c96e929111f2267c22f84ad104a20bc285894f8262253a96ec08500fe20f4413899f08be) (q (ReplayFast.packedGroup 6 0x1f74194826f0f6e445c06287b9227e1aa489546358a8a159c16986070c69339e2bd84948c6b37cc76e86351ccd32f620c870b0e220ae43a18cbd0a9619243af4cbd8e1e1c2c8ef85290c99226e21483cf042e033420c80f50206039489d889b23be170413081cf197a081c6734cbd9d9236e476883231979339e030810f0fba4734670911702ee1e3467380371a61339e3ee87b7227e445c08780811c3237846f58ce704de44ac06286a90f7134c604a82fb06063f6c7308f870ace181a673c32106463762670c10d19c1226e21483cf042e033420c80f50206033c06480c722761ac42a2854b0ebe15ac2b3826105a6073c30381f90e9a168437b85490d121b64315846d006601740308ce711361f7431a87b71cc2397489f83212255226e7648f051dfe3b447778323041612e417d889a8c6b05bc31a4ce79b7236ec6d28ce182de4732303c0590295111604d838b08521c443858113079e0e1489d86b107060f4c1e88217088a099413080cd01ca040c07a81cf0832181c2a5875f100e3ccc79083231b923cac65ec03705f609bc04a915705bd201e32482b88c0f1d0c2948f4708fa3cfa222c38b08521c2c089844481370e2c089809b0c0d1e3e0dd82648d63085c080833904ca10642b585c10a89181e280870b0852085c3038265020603d465a46078852111204dc1130e1610a41c5809b088b0f3c0ddc56b0e85026e1c58113088a1404387870b06f21c44214821704ca098406380c9019a03940818101039e10641e8838507060f3c89d81bb0f1e181c04d8cd91a7e1f7402191170f1a025a04dc0e505f60c8404d86b105be4bec3c3826f0f661f7466982bd19a9181e06380c901ca073c1c580cd08320f3c0dd878f0c0e00d402e80970f0e1f643d987dd19b2334c19092fa8fbb081c08781b48c0f031c06480e5039e0e2c0668419079e06ec3c781b3011e00cc22484470a8e152c2b391df0b96052c37a868b0c9a07e43a683191a8a0bec19086b116422c6c58e8b2516460b7c30387210d36196c274826f10ad1e3e66b8207021e06d488b878d012e00d401f8043006632f46988463029506ee0e78d37019a1e3c0dd832106520cb46908d4b05721d748b5478f85f63512382c56708cd06ee07280cf0d620b7c171800d000a198c04a87870f6606ec0da85790922081c2518ce08d63039406480c70fbe1f8488b878f012a00d4001803f008600cc0dd81b50af2081c1058cb719ba339c0a584470ace42a2222c5010852085c222826502060f4c67d4445888a1406214821701f64be4132856b079d1116385871108520f441e99175079e15ac2a285ef19f5044e3858711033e068c0c685450a8e3a7c1e98445022613441708cfa822705ac0cf81a303320634388870b0a8a151c74f8113088a140426892ff05c2331a280c4d105c2338a222c38b1d3e044c3ee8705042e10a438881a30e1606342a2854709a201bc70f819907a6023c35884450832170440385009a2f0f8c48248079a2e098a280c2171d3e1c440d1870b031a15142a387dd00de134470f85011d9a48a47684501842e3a7c214871103461c2c0c685450716151c1e981130332023c35887dd0e0a111420c85c104c6073c03784d101c6477c70f870f0a921a2c1bc822907de14041ca87f9100e360c6d886671db60b047634db19dc60b047654d83884a2642280c5010e161c442a3854509a2360c76d92291dfd360e3338ee324523c22280c0e7006e0c048e7444581ce00dc1c582170852477c268806f1c3e06340cc81a302d60de41f7831f06860ce42228e291d861404766444582d6111468b9226888b38b47688ec903aa111268bc0e7006e05ac0e78d1723b61e2a68bc0e7006e134404a82fb05c23b42382c70b0e22068c0c68547042e10a42a284d100de387c0cc83d3011e1ac42a4816b0e091f761c5816b03460664388870b031a15142a38e9f022618d410b842909a201bc70f83d3011e1ac42a487058e0a1f72675d15d01291f7610b91df04c6489c2e08f411e563d2420c866706860ce479091d31e651c1610b842923be13440378e1f0e1e1524345824d0bae104407184dd1e823cac75d8f488d63085c6e64635806e039c90342e18bde1372089c2170e161c440d1818d0a8e1514268806f1d3e387c1c5842923be06640cf816b02261f740408207021e05543d287ab226e1ed44228db11f860c7c0de85790e0a345c31a86b101de442c25d84931cca3a4c1708ceb1cb11ac6037821709a23f0c19c831f1c3e477c7358e5f1cce12ec33385ef20fe1d443588d3d8dc2138231ac16b00de085c2688fc30672055485087830f56440c69e87a71c4618d47f884811fc518d602b844700de085c2688fc306720c7c70f86351f9e484c8954d3d807201bc10b84d11f860ce41a1831f02d6477c6c184811a7a015c6e086351f3d37060aa90a10f06370269ecf9d1a7a3eea6c1cfa11f9a34f607784bb2215345e382870b0e22068c0c68547071610a42a28e9f0fba044c103810f02d605543d287b5037a15e40cc819f1b62085c268806f0a923f0c19c834302d6043c103815521421e0c20891cd20fe073c7f68e870f4e3f143d38fb68e0b0e2c10b84290e22068c385818d0a8a151c268806f1d3e387c3ee8113040e043c0b581550f4a1ed40de85790a9206640cf83d31b623f0c19c8343063e) (ReplayFast.packedGroup 6 0x257c1f588fca6871cc49a1536ba6d622e49ae937708ee4dd67859038a6d71214241847d01b60324037937a8cab19549b580db019201bc9ba9377090a120c9bdd37b26fb1374823537b917201bc9ae8f0b20554de628b874ea6ef01bc785904aa6eb036c064847708fa4dd426e9038a6eb11ec45c936b0caa4d7423e80db0192137482e465581b6032432a847d09ba3a4232ac0db019201bc9ba46518caa1c1c328537589ba39fa9adc0d701924d6a9b8d371090a4dce23d9004a6e3400423e9018a6df22e403785770a2a3c2c98d536da6da120c23b9004a6db3fd423e8ffaa6d73c3c23e8f0b20293c3e06d80c900de13747ff4dc59b8a3c3c0ea8dd09b8b075c0e88dc4a6d301bc0358ea902de390a9b3d1c910dd4d96398931ea6c71c5c3aa536184d64c5a9afc51111f14d760ce85150aed4cae395932aa6b7068c132535988021d8224ac43f09294436103910ca6af1cb49a151198b3e1d3a457c05f07220cbc4579118a6ab14443a753538d1a1282999c3c326654d463918744a69f1a4c310534d86d610da99cc06b00d24ce29a5c729077e1d129a4c72721dd4d1e097850aa68b1c9c9a148b98e4e22e43a15329a68a4d0c9945345919e4d0c2a788c6a68701bc03584ed0a8d4ca62ab855d1355392e6aa817519b522e645c93291c954ce67159339197e01ac034934182da336a99cc06b1c5601a46824e2ba67205cc0bc8e2aa67339040b78ea6a1ff43fc155532d99c605b466353298ace4ce47858025002a119c99f932d00de01ac0b99328a67f01bc0348d81267b35b499dc4751ac14ce606b852b02d603248778264a66f1a3c250501382de3b92725c5671c96404c785c0c901b61372725c8b900d2036c06493371c9613746bf4e4b82d6008400a8f0b0296392a785c06f00d63c2c23e8efa9c9705bc0b98e4aa66f05ac06b80c90792099245cc56f11714cd68b48758917322e47c35169a2d222aa999c7290e8922e63a090ef11714cc62d081c703e922f62b3814a917322f41f188b8a65f05cc0bc8e2ca65b3db42418f7ca65701bc03686bd0ca94ca677b847d1e0d4c9e2008434a64b16843a7532380da01ac207837d07714c8634b8628a63f01bc036931d8c12194a98dcfff08ee3fe298cc67f0d0219321f9c20307e544168828156a62f0c8c449531586fa0f6a989c26b26230cc4153530fa13a11c2986c4d308e14c2e308868aa6131b24308864ca60f033c066875d0dbd4c16224849ea6031cbc3b052fb8af606f28bbc211066645da44fc207113d4be6031820f0f314aae27b84570e2548c606480c70892016c019522986520aaa90cc20d02b13c96267867b08ae12821d4c5c122de48e42b28edb1cca3c942fc8185075213b42a08519210618fc3895207a53e45e28fec867107947de1dd8432a3eb1af48eec72b0ebd475638c8738a3a713b48e7c7350e25469e39483c30e8d46160b0873522d545e62d285fca2eb1cbc2028762a2d713d42c9891f0a9543868708388a2bb085c70f51558b5a455437f86fb22af19ac8808754a2ab16b49768feca1fb1c5c39c50ef87921d12860c74d215307dc0fa80530151253e311862100ba253a7f9c7350a813fb62d6857e9fc71a6c302866a9f9f015c0564fcd811a022c90c4fc59a463e947ddc4771f4d3ede7cc8fa90cce3eca7d0c0870112092c0f94f9f8e5643027cec49120113e1e39387449e931c342a54f33811a02242d085969e5f1c943a24f2d8ad64a0a793c25903553c9627685c10e5a1512791c259086d3c8683487569e3f16ac34c876491331a3444c4881910220cc2824f1d849607da78cc6890d161a3436e4f158d6a1bc271cce411c72074c6cd4ed18b3a3b42780c6990ec13b8e14d83149d3f021c045836b1d3d3b763a683189d97021c0448eca9db7168c2b292ca9daf12ec35988450f3125be38d871912dd3b4604680890b76165a765c5a504a607da764c4910cd53b1e2a98ec189d2141a478c08d0112167c76048c991e23b1c45d813111913b1e096812b128923c645a88e5025e23c2761c087004e005c044915503e53b0627785989d771d340fb4eb9915621442f04eb18eea1b92752c9a509c212447a04e9f8d2a0c6244cc08d011648c23bcc71b0ef11dce3b988a68ef30e6439e877911313a7616484369d3720cc735c89709e539962e085fa9cb316b42c04e37811a022487e4e35849610ca719c7270ade1d1a714c05701510a1e0b084ed21de1462142c285050e1c4a713c08306421e6224cc4b7087e11ac8c284989c4b12ec21f863708d5388e04284b90f21386619782112259329e07580f1194d37ce0298de181ee0c240544dcd8e3a1d5a6e4c1011b83085c0714db9820236c610c80e29b07380401f8e72914322844464d4b89d21602229c06b08a534fe27a92aa9a63387c071808907bd1e3e3c783ce997b49f43364bd58dce226e3ba88948f7320bc432478f842e1bf613281bb8e4e06ea358cb6b07c62f52354cda702ee3632280c49f0d15114e0378542888b134c3af439d820603d46d24395872a1bf41ce41138a52114c3af863f08e1026e214821707161c2c08983cf01361114280878e8c6b0bdc16f45018102018421487110e160f3c1c2913b0d620e0c1e983d10a021c3c10b80cd01ca040c07a8419197a226c31a91df0b8209840e78edd1f3e3fcc7e78207021e)))) (q (q (ReplayFast.packedGroup 6 0x4b2a3d0c0c92346491a3cec06900de01ac66f810b0f3a33dc10391ef271d1e7601f806900de01ac66f810b00da349406b8021039a073c09a879d0f421e8c3c5925902aa356c05883d5012a40bc69949ab8a9a01bc03592db0a8616ac2dc88b91356156c4da538f807e075409a53758f421eda665c025002a168c23348af8e1a147a0cec0db0192067426e8ccb115e4cfa0cec8af19964dd40378069033a4e3c68493978bee35b29c7c069271e341c2fb8d60a71f01a49c785f708ea343a9c7c47500d236020cec8af199601bc034819d11ea353a975c273196140be17d82ff1a820b1c68a427381b6032481784de833b09cc2d5822926ea22bc0ce874f26ca17f27fac06f00da1cc4329419d804200542f885a30b4a3fd40ce8146a06301ac0348ce29feb01a46634eed91361b92742c39110d539f6398854a915f22bc2418e7d1fea3bb40378e849feb332c037936c9fcb1df403a4eed915e00f42418e7d26ea09cc037806b004200540ce8efd2096083c7858e790bb23ddc076817300ea1e0c3e28237039e15940a340998606026273cc5f71e1522be73e8ccb00de22bc815478f88521e3a457c0db019213740378ccb1cfa3fd49ba8e79033a01ac7768021002a17dc7b58173115e235c46c85710295235e32e865f11a6235c7dcc6931de7182431048af999639f40379030871f017c0768173115a2364457838f11bd39f623e847704e612f4665937501b60324037806d00d6017c9b68e7d20723bcc7dc819d09ba137c10785f70be23dbc0b988ad209e1bb47f24ccba6ea036c0648025002a332c2338515271e11f474892eb09b94e3e0348025002a119c28a851126d6331a665c06f271e332c73f479b8f36211c2da539583c6029a665cccb26e918ee350863aa72701bc035870d0e0e152a9c8c6a107e237329c7d375270f3c2c9c2c5f126d5206e40d8486a6ff1c449bec70b0a951dde3bb8504a6eb09cc8ecc5ab08a5413e0778323207b1e44885877d000601d21c7c38f21e540b623c847f1abd27467ff847b2021272e037806926de42b232ac655205a121481846558902120c827463988ee11f423d903c84e709cc31c86551396476423b847b26ea274481d85e720694dd64e591d90caa4dd29bbc26f11254dd69b5936f88f611f482e51d98caa272c03791d919814d763179312a2570ca489551d9939618e432a91d926b94dae3a7936581b6032434984de850f1cd4143535d80de41342429050a687083488349cb8caa272c037806921594c8e450914c939718e432a91d913954c6e3e487e4a5cb01bc0348d679ae611cc6b351d98192036c26f85e711f140be00a91d720071a543a74f0f8e461d0a74bc771069d3a0e0ba82010475361617d83031a2135c636387609acb0bfc69749d1804a005428b8466939701a40378d711b0a11e46c446558c7209cc0378069004a00544e589d10bd635c46c484750caa35926a6c6970d1e0bca665c5151d0127464e5806904e618e44e88d529987071c98a49d78e5e4c8a4e8c19d13ad272e31c82731396159423b848308b601bc4e885eb20a127460378021002a274498d49cb8c7209cc4e585eb198606742b98e811ff1330e139863913af159401080150295272e0378021002a272c81790030a2a27460ce814a939711f42b28e81207d195628a84668c7309cc32a88b913a2332c31c854d26ca272c32e87190e72223c41689d708ee35349b7854d0ad2330a6a6c9d10cba4d749ba49d78caa275a661c50b1355275e45c89d100d23a0c9c248f59ab211d46a646399996195466188f508fa11ec4eb80db019201b431c937691eb330c32a88b913a201a49a189cb0cba23d46c349d7a686272a31cc8b913a218e431b873926ae223497289d69987332c32a88b913a201a44d5855519863a046b184751b0d3a06012801508cd330e32a88b913a226ac2aa8ccb08ee11f44d58cc30e7d332e32a88b913a209cc06d80c900de332c4d5855526fa22e42bb819d1e1d332e665827300de3a0474b936b26d93a5e32a88b900de01a44e88d731d0719749bf4e8181b6032403788f526f9332e665827291eb195445c89d104e61584467813f11ea0fac4a54ccb81b603240378069004a005426e84670a2a35b4660d047090a412a139c06f04e6330473f4cc3911e20b42854cc180d201bc1398cc31d063c2c2f58e810902110473c4cbb89da147a139c0db019209cc23e847b1d2a3a4474b85eb09b9110e8ec917084e701a413988b90ad633242398441198109ce034806d1976332c32a827308863334318937fa6ca272a221c06b00d24e1c2b681a884e701a4139847319821104467856113a11106012801507273b6c233427380d2332413985eb198d09ce034937e84e309cc138876e871f18dc198912d101e11ac007844308821db41c9838f0e724e363b7888ca70f17bc66348fd8eee1ce232ac0690bb2195447e937f9e16331a47ec5d90caa01bc03488fd135f3c2c6b648fd917223f432a89af117201a49c3935d25e73c2c9bf49af8caa01a46ac80690caa35540368d23117211d43188d4d0a2a4d944f092f3135d4e2e46c873d21ca1c549c4d31f11a54e1e06d80c900d213746be53859e1636029c1c6090c454e0638687070a8d206e40d8896a6ff358423a8d80a6f70cbc883537789ba3f1a47ec55b0a9e15744da88d9027e) (ReplayFast.packedGroup 6 0x139c282882d1096178a138ce810a06005402f854d1ba2233c9c589d1112d0056138819d02da017c2a68503002a4e2c44b8851112a206446c85d90aee1434100845b008a036c064806f00da01ac26e85dd0b5612f49c9854b1fea1cd439688d30cba122c1c78fc8802b017c01280150e0909c60ce816d0a06017c467856b033a05b428188cf0402116c02f854d0216011446c8dd1118e05543d6884711be22b439e84bd04e216d246fc7150e324e22456c50300be06740b688d91ba2231c456820108b61534085804500de01b439e888f112a2234416881920d2389c46f87590eaa1a6425f83330ca2442c46980ed0c5a122a713c06f00d61cb42e0854b09ce14126e8c19d1ab704a476d4d158ef61d52684d3551d01332e06d8025266d140e281805f004a00542b48466939716440e6450380be036c0648503270a137247ac20111e9140e281933e91971eac1f9c7d107e521ce16f87e11c4d08d607482348eef03b43d391c904e640fa281c50300be15b47854503808a067402f8135034605ac281847d1ef9140e085850288a71cfc138c4e90eed017e02289cb19960674439816f008a11dc01c847b021604a4036806b00d2017c22981a9115a47646848edb0b8216e446388df119613a4282882b106e15fc2c084b7087e081c0aa87a50f5a1ed43b5881508d61c7413891bf1ea53426022847b08ee1e9c81d4ccb81b6032426e89cb0089274642885e290e701140ce812900d227442398ccb1ac221cc66dc0db01ae01bc0358025002a150c23392db26ae175a439c04513a211cc0348ccb10e63582665c19d13a201142298171025201bc03580690352150c2d58cdb1db63a046654cdb919e22e42ad88d8999711e497248c388be230a4e8c069008a27446c384750f4e358a4e8c0691af923d6078910a901321444044135833a01a409a88f513a205bc0b88d5493a323d4022806b00d2336c23d8ee691eb06740948135267201a403588f519b639e480948f580d204d40ce816f02524ce473c8d5290e706740948440826b01a409a8d5300d204d402287a711e90e4e1c984dc8f4f4d9406d80c909ba17b6665874e826b011406d80c900de11f409a80ed26e240543d08f64826b067401c8075008a11f406d80c900de4db49b890150f421df43d1877f033a00e4022847b025201b4035806900be069c45685ed270e3d8c7738fad1ba221cc100810b201612dc21f81348bdb0674035877d0f463d8477282e184020a8e0858154826b04d43b54273841e055209ac2a30f210116022806f04e604d473c8ffe808b01140378273026a114c4e84273826a01140ce806f04e617b41708fe9090a3faa170c5ed1a1204d40ce80451a2a05bc077812901b60324037806d00be33046e88ea9090a3f0482283230f4e1df41708d5b20a13aa60b780ef01b60324037806d00be3efc82183230f4e1df41708d5b2099374601280151abf41e496d84669ab7083c7114d1580de01ac77c84851df926be1f283508bdb067402281351cf209cc037806d135e05bc0858d1508524d6c2f68fbd1fce41243d3820f23e134564d7806f00da3ef47f39021064603bc9a14d09826a011403786551cf222c265dc5a7197526be037806b1ded114e78585ef08a51e862fb84dc84e709cc21687a0916340ac241904a8f43036406486930d2e0dda139c06f0252036c0648025002a09cc660865509ba119c2fa851b0e1a1176163862284e710b48d7935a826b01140ce806f04e63d7c3d08f59026a3ddc03780db019212147ba8f73135e137209ac06f00d63aa4085806d1ea204a49b4803900be009400a8dd100fe039c4588d090f16025c1638f4b22e209ac3bf876b0f3e117409a8f6b09fe119a684c06f1ba2039c09493691a1122c60378dd101ce01ac754806d1ea204a49b480391b8a22c47b3820d26f522c603783d51eaa22c417f82c71e9522c6036806f1ea209bc19480e723a20b7a3d0c19d00de01ac1398ea9021601b47a88129008a4da43d383230efa1f643d192591ece1e844588dd11b8a0f549818f5491630674022827300de1e840e7812926d201b47a887a70f0a1dc419180ef0192005405282f507ce0d3a3d0c06f00d63aa4085812926d201b47a887a70efe1e7c01c813509fe3a047b584831eed09ce1398045033a01ac0378ef7021605e4281c0ed00724d9a139c7a1040201ac03782051df601140ce817900d204a478585eb0bce140c0d4827303f622c23d0c0db01921e8426e4d098072476a4dac32724211e86022819d02f203b401c89ab0f4126be2f882729357476c3e147a18bb201140ce817901da08dc281c0d7039e0084037819d0a0637140e6859d26d5140e0e780c9002a029a022c06f00d206740358d4f19be042c0228d6f0a0634240b6820102aa446c3e187a11ada17c44d580e925d526ae2f885d900d201bc0358cdf040205b411b81d725d51e86034806f135d1e760eb80e9012d140e037806901b6032428184dd1ad9140e0378069008a4e5c6b7404580d201bc0128015008a13fc28184671abd0116034806f00d6337c0b8854d0252035c01089ab0f3a32c40228cf7039a07ac0f181a92596231a022c06900de01ac66f8171025226ac3ce8cb101920054053806900de01ac66f81710216081c0aa87a50f3e1e74658854d0252073c09a80451a2a1e840d488c70b4e)) (q (ReplayFast.packedGroup 6 0x43aa9e9c3e3185930ae1f18c2aa7a30d9c18e52eb978e4bac5da53cf8e3e0fc43ab423f847e038a06dc0db094d1d9e207876680bf181438c805ea79b1c9c2a047678e5e1d9a94bc6050e3a4a5a9e5d1fd0b094e865ca93a117353bc638c8ef11fc54f2638b855124ee4e329e3ca9307ce2dea95fd2bf114d4f162b68540a3ab19648ea53c38e1a1c1c2a053c18cbe1ce29dfc6090c994ef61d993bb843604740e653b987e22daa9dbc7030a0d47be20091eea76b0fac1f18ab2a7672a641f38b80a73b4e7498153b183664ebe1fd9314a75b0fac56d53a1a7422e82975cbab22aa2f2a3dcc7b90a0d2ad655a92eaa7570fbc0d983daa45318249cf4aaf955e48a29d4c1b307de21741bc83daa74f218c43b86e4a74b0d8c92c53a38e3a1a843aa53a1973a45545cb539f8e4a19329cec3eb07c62ac255ac3eb07c62ad29cdc69d0d4e320a9ccc5ad18f12816098812f14094e5e22a802f0e4e152c955837d02d14e3e34e86a717754e362748feca71700cc9c4c385270f13e438953858e4648fa9b8c4e926e249c29bdcfed26e3432c282536f8d4e22b29b6c4f902ca4b529b5c131025e27ea9b4cc8b0b5a31f29b3c3eb15394d6e83490c4a6b30f9c5485357906e21229aac12d21d54d1641b9270a687133c379533fa1d2142a99dc5510a154ce61b4831ca66f037413244e58bc6139439f5297a52e19ca450c8a10e7919ce30286a70ce54ca613c8626a6230d8c18e5303952e0f9c5bf52f3a5821a7443388a90ead4bae54d83e717054b9614f8626a57f22448a6529790ba2192940c6a11b9949f610980e2a4d30fac1f18aaaa4c70a6c313525d853618a292dc82d10c6141437f8670a4b30a6c18e5241a4820fac1f18aa6a4832a341f38b74a4532a541f38b7ca44f08cc4fb51f186821bc28f7c7650ec61cac68451df8e461d8a557c3e307d62aba8edc3410db5476638b871b16e1044e2978112a3a303a492d51138412444a44ec0eb11391f5603287d48c771c7431d4e1980ca3862143c569050d428e10790a2a2b70cbc8ad51cd81fe222a77cc1011df10e3e348838ea393153499440998082026232ac47d267518e631c8654a2ab1a748aa51af84164bea8d1c24d2501372619c8dc8a213043c8e650f1807e49a2863c179221122260788888910f12dc443488580ce2212817c5a1205d3efe2cf8fbe8eef087c3bb49cb843e272a3cec03f0f390ea639683a8994f03bc6534807868a201a862c3f121ad42b611291de9a7f168469f509f8432489a828c6932509413607c9240a08b1a3c95f50438ace4d12719c3cb1c6540fe10f925ca06319f48634929925240c4054503b8892147a818c01b003a0bcc07084a0a05f071c2cb5013838e165438883de9253033406782f300621282337c66f12523d52805c4d101c53d7e26a834101c524a61f486970d2624a2337cf5507d219bc7af4ff587c60fa44844feb8e160f627afc6970d1e248a337cf5f0cde0fa434b808500fe020c4998f01a52e4b02337c3e31ebe0fa404280830d2e24242008ff5112e21a47f58f010cdd3fd641489d89fd71c5439587230a1224b47f4c6590e753f9e20092929f83094c8bc4fbf838e233a7bac70b216d3dae1b191469ebf1a5c7af4f6787d224a27afc3e9121d3d661be83b09eab24fc042807f095e208443088370102020c34789570ce21bfc83989470d26256c04280830cde3f8c96086990a1225942e591dc9ea71c948774f51905221fa7a5c72b26b13c2e20293009df71cb43b04ef9885a098a778d27d0e793bbe38786529d53182c34786229d0305cc9bd4e798dd2226c39f4e2781f202aa6e8c2f72241342626783410cfe1b62683c4d5044a1d742eb4ceb84de48a266ec5cb029d336e02c814c99970fac1f68af29983168c28d49e1820a04042ff48df91be42b24eec3df060e42e246fd36f19811e9e01b87a691b31ea40ab48d784d60cbc15248d381e6498a467c4ef0b29231e38991bb1187185401948ad8e2e43c43aa484784fe43123d3c0e719d601d23bbc4cd0b22175a382c11d22811b5e2d290028dab1cc432645ed84421062281c2770571110636a80e10dad0e3e1768316852345940de4271808e0a420cec05100f5017e9c6873a808b18dc988401580be0054022819d00d609c423d84771de21e9c781427180d601a40948ce508e6338c66e93650bda336a02fc05f002a0114138847d00d6036c06484dd1e0d09c6034801500d6017c7858ce280bf4e1400a8045033a04a4220806b206211dc7774015808a09c423b847d002a40e402f8e7901b6032426e819d04e205bc022847d08ee00e400a805f021617ac3bb8f6e84e3005402f819d008a01a4138816d0a061c142fb838e8e0b005499f438f9a0e11d41c74271802a0114138850380d24bca138c50300be09c42b588d884e3017c2a68503002a235c39f88951032122c281819d02523b6c46188c6826b13a4282401580be04d4022819d0252036c0648069002a09c40b7838f1d02159c38288471a163b6c26e48478a2201b40348e791a5218c44f0865f11f22772382c16f1d02042c09480690c5634249b28ccb1a1635dc25b843f1db601b40348d2926b610a42358d5d102208341c8909e871f01a46c08e791a1d09c602f82710ace04d402f82710e82005422d85030a9a01bc03588c70ad6233c45c85ab0a96) (q (ReplayFast.packedGroup 6 0x405a48ec5a70e1a183c30693b50a3d2466a438b0f1ea20fa448c891d168e539e23284630b4e13b49e68567259604ec870872729cb00cc1c18712a1c3183c304930e9ea3521c58785a707d2518c5a347578d3a124483a87570cd60b6c1f786ff07ba06cc8394b0fa6fa2c3c22d83e9168a2c7c34e84910cbe12ac7a886e4961f4df42d383e307d22d145878b1f0d3a247448c871729ca2bfc1bd94df0cb22d04304862505160a7414a84f10a32147c2a6812921c21cf2a72d3af25d206cc16d907510ca21a4448883f0e7a41cc2a684e70a3153865ea914ca9b70e14389546389da159c28c53eb8d421964372537d8b4e23e206dc08d01b613343bb85d71cfb037411283749633197ca6d40db9f7e42c49e680da8c6716b48aa943d1699036e1f48fbf01b642c42d38633284e12349be8b5d16b62c64a318b070e36128c25280df006200bc00e845508924fac28f854d027e1cf40b4888f10c63f8c73e8b5096330f8c58c537d87d253847df80db0b4e18cca13937d167a2cec38b869d094a00c400e93eb29c71534a56c73d112a1dd432f86e4a6fb3efc06d90b10b4e12348aa8b590e2e538ca3184a3094a037c018802f003a115422493eb0a3e153409f873d02d222449be94aca9c745541f18b14a9c33efc8588633284e0fa45a28b4929c24f345a354e18cbe537e34e94db9dda4532a31d2e90946518c25254d787d20f8c58747578d3a19ac37c8756a86f0fec9748735286d53561be840f07b5533616d949186fa103c1ec4633a922509ca6d8632a847115c31046339a7e533424690b1290e535425184a501c2130c267803105e62c4c974948528460fa459c8b55160213a42d6938d24520dec38f904920c620ec5a5863310b95356a669487091a0fa45978b3927922d5aa66d4cd29a9231e0198383118d50ee97483fb28755356a6a90b109da535aa6ec4490949536e8f78b12a9b30fa459c53cd89da4f32a6bc3e9279a2d528a9c3e922a547be8f7945497fb1c5c38d8bfca9ab521c8588b130946129407080df006200bc22a844905e64ba4a6a874d0a3e14642a683eb07d22ce453f8b01027e1c6c0b4873d112e21442ee85ad0a961cb45ab54d58e9e169ca4854d387d22ce48a9cb5322a62d5a589c3e31625533ea4894cea9a31a6437854cfa82e2a52a66cfbf29214f362b393cca8e751cc5c054cb8e661854389544fa89e2bb2a64c3ed1535531e42383d8a98b0f7c1ed833f05e5530e1f48b10a9830df48e954bf88fe11e481554bd8e1e0f62a5dd14f0e7952e66658a98a85b0faca1654b787d229d2a5ac60f052a188aa59c7310e2552c61e09418a95f1a5488c54ad8b5a20ec45392b527574eac87154098d265022880c6a7284a44046e654ab87d22cd2a54c37d0e521c4a994d32905e5529e1f48b32a94b0fa459554a387d22beaa50c41907b1527e85f90fca93b0df41f0549b870a0f62a4cc69922dd525e1f28ae6a87b50948809480a86350f4577541594e650529cbc455272d29ce1f183eb14e55056a0a9430a92b07ac18d549387d629f2a48c3e907d629faa47c3e3161952365bd83e515d9522e1f583ed15e94e5e9cb856f0a8152260978506a653183c994548787d22d0aa42c3e916ad520e1f48b54a8cb0b04329467389d21814353871d284a19cc43288a510ba51943ab4b1787c62c5aa2dca8507d22a6a339c60509d220e4431888324e2516c3395471a8e22de2a40c6a70e3a1d52a3fd275104a12aaa3ec3e9167951ee1f48b36a8330adca0c547987d22d72a3bc3e916912c5e1f48b16a8eb0fa4586547387ca2bcaa38c3e515d551be5bb83e515d151b6a34946b87c60fa458c546995ea0f945c15467a686128aa32c3ef06f20f62a31c0e100620bcaa2dc2db28b5518601682f2814b03d4052545f8e4e1c4aa2ec12d1459516e0d9837907bd516657383ed1519509e3499426a8af0f945c0545588023faaa29c37d25d20fec39483bf108e0ec2a28c3e516e5513e1f68a92a89b072420985950e121d8aa25c3730ded512638c8b68a88f0dc4218485390a644b28afd15f0ded458e8b186f6a88b1c3c85c54438ade426aa20cb5507d22f0aa1fc37301c550f61f28b7ca877211c7ac5437908e50daa1cc73502c21512a1bc3bb1eb150d61a083d8a3170dcc8c554338e461d7a539c3e914e550c653783e5151150be02a80aca85b0fa4541542b84b217eaa14c70b21dd404e2d09012a84f502425084cf09861bbaa12c6050d4e19aaa0ac3e72829508e1f48b2ea8430fa453b541f87c650761f48b0aa8372a541f48a7ea8331ccc7ac541787da2bba589c3e9162550561f68ae2a827119c313541180aa029aa07c36727f150361f18a90a8170fac5bc540988ae11243104aad87c62ab2a03ca8b07ce2dca9a1c4c32685501626184a0a807103ca00c72f0ec54ffe1b386f6a7734ee45e253fd889e132c25053fb8e220f6a9fcc29b062d498e2249262a7ef1c2c1ef4feb9fd61d8a9fac8e307ce24ea9f9c3e311d14fc61f588eea7df04c495953ed8e5a1c4a9f5c08d09e2146428d8449276b04ec01950f3a71e43ca9d9d3b527654fa6516907716e140ee0468033028a40ea9f3c0df08314f961dd83aea7c7037c0b453e190724aea9efc02f003a052a9eec3e318394f6e09793d986f60e229ebc71721d5036e01280daa7ab13dc01950eb825e) (ReplayFast.packedGroup 6 0x34473e452b87060f6222cc7170e361c645fc40db87d2285a06cc52b0b4e036447c84db08c63efc252846501b613b4868856720861c9c22c9465129625644a088bb12921574248905281b314ac7df846508c6036c2d38f9d11f213b439690d108b20364a42894d2392519206cc72d11f2100431987610ba60364a32808929b525364a5948528ca275ca69895e929725344a594649f7f169c2778fbf038e1664975c4cd12293e7606d852b26fa3e7486892eb0b4e1d3c30d94c10ab64fa2975d2eb29dd53e65e285ad174d4bae2b08a228a5753d42955153892222b2858c4a30ecf133426794328a5714ac85885a70a5623e406d876709da1cb428c851f08b2153409d814325d6454ca699472a2a71cb431985d30a52454aa69d4d329ef197ca7854d3a9e2249c38d946f0e72223c44a88972862208c3ba885128a2124437485e3095e108c1828ae2a5d72e8c5c48bb115d62ed45d98b6725d6124438d94f90e715146a288ae4a8c706cca6953578c0a1a6c336492796be24761f28ae0915b17749ab85828a57036c2d3891d09de3efc0e385190a3e16ac2cc854d027e1334a3185290a561164a62870f06fa4d3ca7788ad124e2c3c861c65f0cb62ef2587c6530c9a0ad436d4927978e28a44938b6c915b53dca7d88ad17962dbc34e871f218522b64568b0f16e153ee5e18bfd0ff553de5e3949f179153be5da92eb29dd247648e94f58b4e518a48ec0db0b4e13b486885190a9a4df47ce891d27d34fa4975865f17522f245148b6d0b5a249a9f4d3e929dd2476276837d0e6a530422c891d011253129f4d4f729ea4e4c5d68b9315ea4fa424894f9911e208c73c8305095d53de5d48bc90b5a527aa7acbc117fa2f148a88ba6a9df2ec45db8bb327271a74a77491d8b4e13b428f81430276183c306891d213a035c2eb9392a9e32bc41f28b7ea9db10cc1638434a9d751e41ed94e7842e07d2a72c65f17814bae32f8bb29f3b2f0c5d58b9109224baa456c69d1159036e7ce846508c6036c86884ed0e5a116400a94650112521420094db87b60f740458382a9a716ac7ba54c78112022c1ee40d981b24c7c36c5485818e03441328ec2a8cb0e0c01981c329890e0e1c1838500653e7606d8f9d2163172c7df4f9d8b4e036c47c8767216213b439690d128c6174c28c851f08b2128c294813b0286136c8a983e31f39454e39684011df6454c0f083dd011642fa8a9c43508660cec8a994650db13e761e78f9ca7c70f741ed808b0e1642fa858c5a709da14642b385a701b623e4276851f027e04ec3b394851eea0f3c39684db07c642c47cec3e916262c347ce8b08a16342c425193e30a953dd67ba8632a90b169c276851f028604fc09d80db0ece02240df81690e5a152c22c806f00661144a41c3d30ec551f62008432a8f307d40fc80f504c91d9e2d3837d081e0f643b382f30c1e53023b3c40f06fa0f6463a83410ece13b42968518a2d30cd417951538c1a182484e86d8a17f10041ba83dd18ef0d043b04c7586fa103c39794c707712d2e1ec90310e2518ce200876281b7169c06d84ef1f7e071c2d58599099a2454a3185190a561164a62870f06fa4d3c319947728f20fa45ad8b07161f1c6c3fd463381b613bc2d381c70b323efc26689150a3214ac22c94c50e1e4d3c1be854d28c616ac3198a5729060fa45ac8b050d3a1c7c8b44a578e2e2442498c69d29d9249e85f9076922342fc39e46338b4e036c7df84ef038e1664266891528c618cc488491588921282488c5ab0a32153482a8717290e1cf444683e920d22d14486c69d26c518ce06d8fbf09de169c0e38599099a502425040db921a036c319891528f118ce2d38b4b28c5036e48685ab01b62d2c52b893126fa18cc488947d092245541f48b5892230fa4593463388ca118c276871729e20fa4a71849122aa18cc493892b0c121cc44884a57921a036c5a590d10b564df4a438b0f18ea31dc52b869d0ac2197c4564b0fa90e243406d8b0f1697119423184ed0b56169c39388b90ace146c09d84590066427406885d688b30e0c307871281b7036c48684ed0b56169ca3185190a5214ac5a5915326fa1164a78947c88b311641f48b2716b251ee248915488b3169c28f814302761c5c1f494e30922455431989271256182422c94e4a2a72d2c2d3946328f62c3e587905587d22d1a5a5c5a728c6521c498d37d29a6520a486c90d122a2d2c1f4893116ba24d4a734b4b922a169c1f4946316b9246615e8744922f197c39f4915a90a036c9be83e916b62cfc594849109b6197c82b490da2a6246406d905516964df448683e9122e2454a738b3c9223536c463490d87d253ac8aa8491164e244448694e6a2d345a43aa4b4ba0aa24649be94d90b5a2d2a82ac91901b64df426d94d320aa53c61f48b3b0d3a156ca7854f38d3a53c632f94ef9dda43f282ac7170b5a0fa4a71849120a9538e3fd8b24a5e3181435392f11b99454e8a985a729c60fa4a318b3ca9c7454c48c80db0b4e16b49be83e9169653ac8aa849128c62c9a5a5c3e916262d4c5aa8f5308822d2c35084db20c5454e06d891926fa1c5c2d3915307d22ce459d869d29c553b68b49362a9c713b4a718518a2a71c5c2d691530ff60fa4a75cb25092216b426d9054a9d3093c21a53b58e660adc304864ea02f0fa459d4919a8ee2464a3d4f518882))))) (q (q (q (ReplayFast.packedGroup 6 0x1dee2f094730caf02440e385a119ba24c406c8091038e47542f085a11a7e16ac58b93af1d72154432b90550ef64dbc5b8477b8e2e1dec4865055a75e4ca232bc1c7208616845e487170ef62f04871948126c60fbc32b8bba9d7316ac5d0929d17392c5e2d5874f125208a4a34943129e23ae44864929929607dc8608087019a033c1ba922512524562498c0d90bc22fe404881c7162e42fc49888a7112217849d784f316cd2c5e2f09470926302448ea85e117662ec469f90cb176d178604891d5038e168458b93af217e34fc2d5893120aa0fa45aa8b2716ba2d645828b43114a22ac41188510bc208a40fb84f5011e166424684ae96871a7438f87548caf0f741ed8699108e1c44385865727fa1662498c0d90122071c58b90bf1a7e16ac9d791d516860fa495d855126524e849b78931160d4e86581936f8e362442994cbfd12214aee2d58b3516624a7638b87fa968702440e38b17217e34fc2d591d507d22d245a18b45252f243445388910cbe453285fc40127c52c5e85f8b16a3ab168447c5153899a128285fc091038e168466e80d9012234fc2d594d7217e51ac38b83e307d21fec58a50bf838e410c2d090bea19716ac48650bf8d263a6a763c69d069a538274dc94f259a1662735d3eb1136475263ac12f1d8d2e2e1588652970f0f048734afd84f245a2441c28b0c491de630486248d570ef4964467389d219cc16d92968a6f1a4c9c144eb8d2618a2247cb8917462ec422f84e9092204d486585848123220c06c8bf901222e445cf8bab17860c0627493b08123220c06c853718ea2fe485f8afd16ca2ba45d383e516ee02445d6915309e502465c3845f128e3a6c282933b0dfe1c0c2758b8b091e1c6c39e888f112e208c4318851096617742f18091060216cc33686ab0ea61de40b6910a9717117c255929d10492bf65c584e908be2bf409a8491106639ac5b54f1f89d2117c57e8135092220b4a7c92ba971713a45c68b610e3651449b78b9308021cf444a877517162e3c32f87fb1e3e1b925c5c401171a1a4c47c8f9f1716197402f837907b60f640f29329066a10d22c2c57f28c616129b7c71b0b5a1fec5c78e9b026a116c7dc8b8b0cba4dba85fc88301b214dc63a8bf9170a2e545cd8ae7092242fc37f93a1111e208c43184af060219c285fcb9b09222b9c4a2937b17421cb49d0888f107241cc1f281b3217e2dd29d0c4f316c54dee2d693e11fd931d65fc8b8916ce2ed45cb8c751745220e29b8882915b0f1c71a4883839e22b49bd93a107d2220c59e8b55164e2c862748491163b153c57ec45f1641220e1f183e90aa2220c58e8afd0e36117c39e888f112e208c416885109664cec2ee85e3007e04bc1028234910715441f183e909d2220c63a84e916024ec622f8491164314142558af9904e20c2441caf916122c8c1bd871b08021cf444788830c0a2c843958f9f0c6616aca7153a187d22d1c58f8aff166e155463ac45f0e3631d29bdc8ad01b253bca0f83e916662bec38d855b0e7a454e44b88510e5a1774874c5ab0c6522b606c81cf115a43a41f49153167a2d545938b5d09d212442a7845f26f5454e1f183e90aa2454c57e8b1d167e1c6c22f873d111e225c411882d10a212cc99d85dd0bc600fc09785b30469454e2a883e922a649dc5838b570e36117c248947ea4ef154493ac7170b5a24428a9c4e90aa20fa457c8b2916460dec38d93c90b5a49d439e88a7111e1d543328882a1d3036445683e9168e2c7c5a48b370e2e155422f8c75a1d204d2595c45f026922b6a7794a507d22cd459987170b5a156c4884537915a31d429b9490915b03645958bf906fa22b48a99277286e51ba93bd3a1107649dc0d993af28d250c4a28849127194e864178135286e117ca2852779cb249c45c984911789454e5c48ba31762124422f9371276251c2456c0d9170a2e845ca8b9b172e12442d693a124ee22b2595cb2b22a6542c58b515381b2529c58b93af2a3206cc1de950120aa0fa45ae8b3d16aa2c9c2d69152aa0b07d40fc80f5015149de0d9869321712caea828b2b01b24ebca8581b325d20df493b9512aa334ba44238f5987f61cd47ac527787d2547c34995192a3a49dc32f8b5aaa3f0fa499480cd01c20cd41a084dd0de6546496692f72a3a49dc32e8b50a4ef154493b551d8cbe2ceaa8cc5510e7e223c44a88390eea54645ab8b29167e546e2749072aa33396459c8b3b2a2f1a743725329a6520bcca8ac01b0062119a93bc71724ed544e9d781b30aaa0fa458f8b372a262d0a595d5051656542e974853718e92cae06c9505275e06cca7783e9165e2cac59a8b1b0b5a12442ad88acaa0b542ca6a81b32a0a0fa41f194d716262c2458685512a271244a88c45f26e114de397840f06fa500c98090310a6e1c4aa87c05105a5543622f8c06a173410c85c8622a5ef182497b550baa0a51ac1f483e329ae2c4c5848b0d2a1312449e45277a4ee39662748e58aa0f0a74314550581b2507aa81c5cb1a7d54062ab894c997b32f439d54ff962e51caa7ecc1f07c62e7aa7dd41f292f525c5ba54ef87d22cb2a69c55b18d55196635855f14a92fc62a78bf0a7d30dec38d8396a393061484250438e1e183ca624fbf8ab6305a7cec14b29d539f638c8bbe97f3275c5da854f173d275e2ad8555172d257e2aa8bda929b29842a78a529297) (ReplayFast.packedGroup 6 0x3e2639893869a1b1a4c6864df5811a55a26f6c22507b537566ea8fd11bea0bfc7c64dd59baa0bdc1818dec9bab375417d8f88aa530714a9451cf89ea473aabed1590b2d55ee19a833b0d0955e64a790448603032c1805577aa8e55d6aa486f0aae75524aa3557187de41baab7c05d0c413c563498f14aadb086c08e8168aad720dc95a5569889200caa09c717256d38be252860d0892189a686c01b0062504a664cd0d1c9233240b98e2e9d5b502424f4d0d97ca33940bc8eac97cb05b40b78d0c97b72f6c09a8be488ab115424f495f8ab6257aab3c2230351559648f91530a81558e1a386deaac31344238555f8a9a150aaaec49d20890fe61c883f8aab711d46b75559a48a4c3437a55358b4213f40e2941d0b4254d42ca84a1038a42720e0c1c10b294c7e385931f070553aea9f813b0386049c0fa818f29d5555e35a9044aa8f1bdcaa386f0aaab1cccaa28712aaa71cd49c3554586fe5512aa8c05723ad553e1cf8712aa9b2d1c2a78b32aa9714cc2938712aa93033406786deaa8f132426e5545870200caa9bc4c709b9123e38b848e9a2b1c5c68a504f80ca413aa80d53728f12536a80894d0aba31a2aa1c73509f20e04389553f8b4e13c4019813b0a35534ea9f90e78aaa534a7f9c73521cd0ebe0b083ae97e33fcc39a871107612f865f88be0aa833efc60f854f18653efe2aa8fbeaa7f31cc2a78c8eaa7b016c0a5553b8ff2229aa9cc11902361c4a124c0cf01be099211fc249047d54de10c81f4aa6b16842c9553387e22d82a98c11703ed54be5bc8b7716e62dd4a96c5ad162154ae05081f6aa5313f42ca4e7d8e76453473e552788be153c81a552585360c6a95fd2bf26c5498e348932505da182c34886890d0a133c931849ea4430ff491055238d224b1aa90c3c91e59547e2b090d1145954762b08a1eaa2715542b08a0c949f15542b08a4eaa171cc432754f99aaa11f480054f18e2e1c6c60054ef838e1662a71c0cd01961062a6bc4d709b234c2a53c2d723da0b42a52c3e916d9525e12991f787f647da95dc3390831215695d8854a913103c91c5487a3460242a40c5c123e909462e08251247151fe2009238a34716e469f42518b4a15ac79691a30bf609443c7494b837e252aa3bc3c9086d51ce20981bf07b551c620886c50ec14a8e2d292a30ebd31de2088c7707b151a62d3851aa3fb47f4839546384964f8aa2bc66b23fa160a5c5c7310e26230e30988c28c2b18545c55453838e0f6aa28d0d117354eae274888f111a20e483493ab0b0150ee34c875e91431c5c4505431877650ea9f0c3bb288d2cf69f08b3c985730ac5d55429811e12c242ec37b0e3e2172a0ec5c9094216629f1c3c7255d2e1e39a8b86a7c30fa45d5480b8d7a47d4378921f0ddd1e1e4058786a793174c3af4873864221ca9d8c3e9172d4e6ea7480e29e433c8443a4c8da9ae51c2498d39b126232329d0c1b303e94b7e96f8758a71b405c5d4536f87d22d32994c3e916b54b5e37d8580a5770f8ca78485590aa2dfa945d38f0d362efa912c3e310ab0fa458a47b18f6221528f0d0cd09aa477a871c01b005a052a865d271217347f4335506d80de4782339c6731a95415696b84aaa08712442554cdd962650c258bc3cd26a11d26a3a8b768caf50745ba419983ea07dc06cc0530295024604885a1038e337432b81c70b42036469f894b162e066444187110e160e142cc93fd099a128400e9505029615bc2a381890e912c5e06c8d3f0cae071c82185a10e4e38cc27a85c90e2616641c28b16891f41b439e430181be1372048c0d901220c0432b9055172e51c47198a230aae123a82ad3492862525ca378b2128a11be641d883d1122219c39d86f90cd93e7627b93ec968b13342514091968a024278fc4f70e253ae634e94e09d3706cca8d4b4990c641a49784b45968a4d241809450968b4d2418080d928e251bca4b854f1e3d2c5e250801d02965412588c45f0a9e178686a8134860317849a483008ce720ec4178134860319cca8186570ce603641808f0e925354143bdc05703f10c062a683e907c6507c5898b0d06022c22339c65701b219cc2d081c71a7e410c4a5819911061c4438583850b32133458b84a11252007422487450e86068c3bd95048333071c32b85a101b234fc821837d0e5252a4a6290b909fa006c4948f9d2a0a06643a246738ce6195c06c83e907c651aca0f8b13161a16b45848491271a4554a1e883b162a2c4441791c51f72153422d813496830f343a24b1f8d3a4f3a4d8c70b0e89220e1ef89b107b519ce32b86730e4643bca6b477b8c0e18923abc1a3251519cea3b86570ef6535c5a4945320860364a4383e9163e2cb45a28aff06f61c7c3398b370b4234fc2d58b43114a229c3f7882d0eae2d0439287450e860f2c2a68a0f025e142c1c4845b11051d5e302943d10ba123474d467389d212443398b410e4a1d143a183cb0a9a283c0978507106220ac4339069106e1d5a74dc4e70b312d26349942921712c5e8218e9a92631a6c643490d8d421b9a3bdc65701b206cc0e394d728a6521ca7783e9163e2d2459b8aff092213a41bd92710ce620ec5a0882f0e4a1d143a183cb0a9a522450746578122071c2f0865715e61dec85f94568ef702440e380d923aa178432b8bc7176a2f0c5e58d3f0b561dec9d78b6f168622ac4288bf90bb9)) (q (ReplayFast.packedGroup 6 0x1ae2d182291db614542fd850f011e26d4111811500b6062491b83a70b72051403581f6999f01048d28d65012926d62d185150c0217ec26386ed086d01ae0358089039a4ba41fd837d050a46ecabf47c78af2073234fc0e900fe33946b78d791a8e34e40318201096e0bec19090fa86a7458402d8353006e03a434f817f08f63a0c03a823b1db23b3c3c280bf05f63a5a34fc03701d21a7c03a823b0f0a02fc10087711dbe3b4c17d834e8d3f05ac0a24353806e458407487c30f8e1e043b8807502fe05cc7698edf05f60c841a742e3a2c24d9411280e90bb2333c67e8063040208ec3e187c10f8e1efc3c091370ee248b42638cf305c633c404592730d3e19e433b83528d3f245436d835399f226d468042e380fe0bec19082e30f220d4c331869f0dc21b6c6804ea1a2e60d3a667cea1199e12147514cfdac3233f40b98ea08ddb1bb4b0dc10509bd58660bf8175199d585e06580df09bd24562618914ac2b024c50a561380ba118c019560b8452168cb0580ff0aca1802b08c083010236fab07c7b50f811f6e13682f70fb558360b68d9aac1708a42d1819d0ae618041e385fb086e131c1b884deac1301340a5560781f60992005c00b2c0b0044449560389821772b00c69325a1574634795d08737018c032839aabff43d416755fd8b3a16ec2ca46a38d4616c43aa55fb8b2a166426684492442536aafbc3490dd106be0b081ae95cb0fac57255f5868a140a7f9d1532a8a3fcaaf9c2b501c557ae096850aa2a7184c236865288af1c342ca859908ae454a9a1c72d0ebe172c266849e90832104507855114194a165998b470aa62852420c55f0ab22cb22dac5b5036e1ed44204acd959a1a5caf74acfa6861ae4341481b90361ce2566caab159a0f243a287072be92b365558751159a57dc55595eb159e3bb2568c363071d2b3e34c92d115a257cc34e9285159d57e624e8592959b2b4c3a88acd2bef2b44af995f0959b196456686092beb188caf9c29b2bdd57c61b885370dee1bc431186290992182c36f9549068a0b4416983c7033957aeaf595ef94f60fa454855ed87ba10d410995a8abd70d8c14d83172ae22b4c8a686230c12197456655719ea60f249a5906505a1538634e9571086a0d24a7055e986d610d29d3d3a70cd5579e2e5902eabcb01aca6d811d0065578e1f18bf88ee71c7c3b990d6abc3463c2628540abbf0bbc1748090a23b084c04481032239012621e80490025577629c85350509576e10782a2abb304340ff81b6abaf083c0ac55d581fe574e2f59536aba3182c34255cf8d6e1bc2467c59f119d57360b98ebcab97184494653fb838e4feaae4c5a1038e1d5aae3c48d0d050446088810b0a0d571623b9038a9771544a5d55c3878e06ba9d5c5ad2755226e44d873aab8305bc0b68d0eab7f167c2c955bd8d6e4112addc69506d61bc2457c697115e189aac4d28d05da52f2946c69125190b860b682e09f1b1a347c654ef8b4253baa83c6932a0d497634b925c813303ac04c50f181d243c265fc59d197d54a62d09528a4cf1a5cac44ed7810a3b5a101c20324cd56e63e9878300ea0014153510d81024432adbc6b5094156d6963809086d30da41ac80e2ab67016c85e8146ab6315b47325261a4c21d92ad7d1f50d7a3e7c90f86f0ab5b202c7cf55ab80b6119aad4c1032289569e3b0834118ee0f7409181ccab4b1a4c3114cc18ae63302950c6c32541568e20387610ec610ccad0c43108130cec6dc44078812101c07143a98b460ea28b1d1630ddd567e2aa855b18c956762d690d6a673028499c559b80ae016c0f95599819a033c36d559781ba037c36d555b811202342cc4d638c72358caad8d86ab2b05942a395610a890ece1d982bd07710ed6aa2955282b7056c1da5593859a237aab4c46f0d7e1b52a97c383006604dc0e184f92ad10096349802505360d9c9c186230c1654ba079c0f30151564630684630c41563e31486230c1a119aac6c9632b170f8c4cb55838d261194a83557785820ee2aa0c70f0e0e0eca4c5c65d131554be9639576a9d71ed43bf52658b42560a79bc6470e2539c61299264844f1a4c9c18609056e089c670c29d23fd2c2e26184dc844f1ccc32940258d26492c0124079870653aa012c693258e02443058623053a18844a78689004a55446f086f6804b1a4c96380910c16253c344904506821ae434c86210c460a74aab874f258e0244344958b08ce111c01290bd00f254f4113857720ca0f3c58595470dee03fc16b4b0b839e0dcc1649183037e07cc10c82152abe3b9c7388d5519c23cda03cd2c701221a24ac58467004a00ac11f8b0b00f2089e1be8f1e80f34194113954700f20b5a113c3730592460c0df82270a9a057c0d74227a8da53fc68a848f0b560fbc0af822696171684963958b0782116ca368b0b17c32fe41f1954097b7257c5f04b0ba9fe4374247888f111a225c416906910a22c2c9e78bdb083e178a585d52f07d22c2aac5d0bd06e2551c12794ed27c60f54a9e81f2a9d7169c27894eb0065562630782970c45561e0669336ab0b07ec0fb81170c0d560e71b95350065560610b81f29a1b183c686557f8066070ca6d556982ba049a9c3c37d1fe54d0618085d69e3f1cd478f4fd1972e04d45d14c478abe311a65fc5b9029d2c367158d05268232fa585cb0b026a2c327c6c6b50d09) (q (ReplayFast.packedGroup 6 0x34bc6798d2119b212dc194826f040e224a087ce432c3e023403e808b01120d2c17d834d021e33c469a8cd70cc2081c25b885290e70234043807d011602246568cb3196232946578cab194609bc25b8207262d124e0438873092632c43188caa90e735043188d208927390c06a80d3011a01f40458089021e18b43188d1f1a4e33bc66a8d2d05f60c8425b82070db21b8487c410f9c86023404580891ad634cc67b8d2519be0ca413782fb040e043c49282df10e61f7c24991170379242ea638d13080224f477183e91215344e68894c701a60344045808908321a2e1ef868b0e1643bc4f14d11a98e344cb198ee31a2e3444914963592c60fa44974d118802265c4859351057a3442b19c08b01123bbc1ef4d178c12587c06a808b01120afc162853707be1c2c4d88b0f0802265a689c609298e034c068841b08321cac3298ee31a260b149a896329a27531c06980d108361064304872b0ca63b8cb1a9351057a345c688c087011632a66888d1319520bdc6574d1385f60bfc6895635883653fab12c6930de11a2e069961f01aa1b7c01482b90d165892914d61f01aa034c91489190d261b6a345c6310d15246630487250ca624649c1563387ca24ba771c08701163b8a777c70b1ddd58c6063801700f558ae7879351034a01eaa4ec08b0112103ca4e49db86fa21f2345c0d301aa022c044868b0dbe58ac78c468b81a600a415c808d1a4e022404596311a5a18b44ed962b0d153c6606a80d3011a022c78c56319a3e199c696562f925e0fb44804d4583a608da681c3e312c532d62f5908e994f03440438d03195e329c3ca8cb49a0703ac0748d450f2a340ab16c70f10f934466568d11060634ba773c72b0c223b9ab15c70f07bd58a64e3962789ea166ab12cd750c5e3492b11c13902ba15a40d656218c1600bc1768385251a48341ef84cf0396127ab0fc08b011a4832972c69708ca4b92b0ec2ed071e586618d80f7014d28c607d91ec93f32864518813113f1582e2bd8baaa7370da49cd55dd81f2573626184deab87094c2fd4ad585da4ba2566cacd15a956be1358323054d56a62ec84e0ab430834151551f84b24f8aa6bd2a122dd515e2e9923ea7972b040978a9894bf15442ac8a5ea6cb0f8c5de531b8d8a1bc297ac35f05660b5a96bc4090ddd4ae695c849120ea1bfc9e552b98922515a6bcc68d0d6e1bbc6bc86f0997b181434d8659197946061099180a3c308641098f74a34b10048f091df234a4332916c3d7207e2d2a905c3c924f54696ad0947ca2e71a6c37250cf81420c72805c40524f53e4e20084309f1b198c24884a520653c3617583de9dcf1b1c3264edf87061c4a76cc0ef22e13b4e80586509d9f182475b8a0f07d2288a75ec69706393ade14d8ea38d2e188a750c0fb04bd0ed61da80329d2f1af434995af0ddd102626a84089d071cb42ea87629c971a4c3774ded843e37b222ac4f508a9390e030806300ce337a146c0ef064209b401d82f7069e4c6c1464e3b80c203bc19080c49bab0f7c1c2814a804700c40148023003614aa6e7cea122e1370e2768d858e6a05842a34d79a866487c8664d6f8b5a4d8a079c04b01e5359602a91d69a8f13b495c4d399db6168c2b28d1d80b6146268cc69d0cd9340634882ed07ba0f64387812313961a22676c4d504791a7e3088f8c8ac733b42b1869e99fb169c28f4cf981160d04ad44ced83ae1a7a672c1d703a236f2669c32f0551333e33f82f29423110436c84d50ec526d615b82d0935716b4834883725ae1d52463c4070ec520d62fc81030bf51bb63768da08f4f1b6c90586dc8ddb390c0e98e3a8d3f373c0e88dc28ac7075478643a791361ba21a9c037113908f61a386da8473392c0bf81731dcd01ae03585a304523b6c0edc515017f17ec11c860080d708f40358edb0a2a076cb05841b0bb20d4c05f85a324010d4e1a9817f02e63b7a1a9c3a719b108e626386ec817f02fc1a9817f2b9902fe07491a522521e3405f87c504710e9e0ba8d4686a734640ba8cd2847b08f44f242e3805a051211ec3a7118e106c2ec81db01d208f43e087890f6a01ac11485a31db6145430085fb098e582c3768437086a10041fe861f0ac6469434f87dd05c6045c1ea8353199d1a7e76f8cd908f63b622b1c4c70d26137c3da851501d2158c1ea82e30fba3af4669847b1d6d158e3c4808f062a1a3c97a8563012a29fc5408a85006e1a7468e4563811e37544d58d1b08f63e4a1d3c5a30e9e1a3c2d1874f0d2e168c3a7861f0b4608a476d85150bf6023c0fb8601098e087c376874f228e4d9428788c7074e076c035960b07a60ff4a6b82290b4617ec04781f7228e0fbc867841b0bb203a411e87c3106a16ac27f8e6507aa1a7c2b187a713564c8c1f4951e935711e42428d851a811e9e5098a11142e197ca70469f811e37543d3869e918f231c07481db0836176411e80371355231e1148edb0a2a076c035960b118e3b2cae188b4918f168c1148edb0a2a17ec3009083088e131c852806f083617640ed80e9047a1f043c487c3223601ac287960b118e26d408c86090e2526d622384c7214a01bc02d80e90066339410089b499cb111c037805b0066131c85295dd04fa334c3768cce936b0554001810f012a577413e8cf105fe33b2463c05b022e231a1d3c5a304523b6c28a8601252a24520c4c10f036d) (ReplayFast.packedGroup 6 0x227c3d587ad2206205467582ab1a6e004433f846b096e35da35ec68d0dde1bdcb0f86b922be0054a1f46558caa06e40a385e508fa338a32ac68d0dee06e429681d28bcb005434686ef0d72457c37b961f1b7236047be80ed202a179484c90970446087c8138f071e8e05cc32a82c71f2e00ec8ca46558dee0e441608fc88bcb1a34a2543f98372051c1fc8655207211dc6c043f98d1a1bdc0dc8147059a405423a8ff883a7564c3a541b98a5214e43a14147a0961a3437b8147059a3ffa0a3c8df1ada005434686ef0d72457c37b801f1b72098c4588f7301da1d3c28885e506f23ef40a385d71a0e07f411190211d023bda0a3c0ed0af216842c590bd1e7e3aa40ff805d2272381c01b81d303721edc3c0807502d605e40a38e7e86f30aec75442638d1a3c3c44c86b71af250cc37785ab0bd622e200fc8dd07f21af4a40801f0cba0fe41bc826310a51af600f865d11ba0fe41bc82630d7a214e42983e512411af630486bd0e56329432648dd87f2007c39b802504c60de4a0a485d89da52ca429c98b003d1f8629b82b905a5098e1fc826301aa0dc4947951f0cd344949f143f98cd2214c49583e907f11dce3b983eb0fc11dce46e88e486f30d9c771426384c61dcc1fc426384c63b0c1318773003e217447888e511920de449e8e9f11bb0fb4482437986f222ec39b841b045a39044ed83ce90bb1dcc1318027002e587c0a2894911ca25044ac849110b91dce1f5877290bb02340438089236e217478881d71b8d1eee043808922651dce3b98263010e02243dd81f311b91eee1318027002e1eea46ec3e307d223ac74f88e090bb02340438089236e38f23f0c3e911c11dce00f865f0ee51eee76181448ee7098c1f58ec311f5098e00f826307f219a432e89df0c123adc1f4892a8cd3197c00f43f9803e197c4ae43538d2e4e92131c0d1018e098c132825f05cb3a7c045887d298e0244200870f0d3e3c6213ac0870116488a131c69304c6531c215908b0ded098e34980d1018e4b1c12e410f8852531a00fc0d1018e043c1a9826313aa0fe400f89c704ea0b9412f85a11c6d0b9646e88f11372154c043808906f207cc172822f12010de64788027002e052a172c087011207cc724812d120109d604680890a4a14a42cd401f84c6563400f826306a60354063808d01120b9474f836304ea3a944f542e584c658d200fc263132e0fe41a9801e84eb021c0458800803f24042bc89d501aa034400f808d010e00ac00b808b0112258c4ed887d29b65214761897906f20fbc200842b085227cc2eb85ad21ae1dcc7ef900d1bfe3f5c45387dd05f615f442e87bb04ea19a43f082e4932f098c4cb961f13d5265e13183f911ba0d4c4ea822f01a2031c0e7825f132e12444d24997839e02340438027002e02247888145236d0fe613183f9132e169c480874d134a23c44e38353021e0354063808d010e00ac044847109ba3f342b489eb09223d048298e0d08fe07547c685171d0d265e1318963010e02241f583e312023c744cb43f984c60d4c4dc961f07f227ac4d289d5011a0224590962887f30fe4087802b002e00a4013930e917b124485c857e87f3098c45e961f13d61d444dc835313aa043c06a80c70116022465386490d7a1d74271854f0a7614a47818fdb1e86408c1fc8fc6994f32944ea80d5018e023404584e30a9e14a47ed905f0cce414a652c0c70d26480c37748bd84c622f2651c0d501a20234044957c917b034c068808b0112276c1ee83df08321c3c45a8eb72c5d098e0878017005600a4013930f06a6031c131801701a23d4c3928b4104ca021c04481f3004e22f484d42638e4a2d043928263161f159c3a1426393b63d4c087835301a6034413191c50a5247d420c94c684c703440138169018e098c06a84e3002e009c0a380c700f6021c04488c9198e369471f8e47265e45fa4d8c2ff05f6394a1a9c1bb06a524961b386f092171a447e64353ab1a3b2c48083eb12c50d2e046808b2615043e087834b12c60d4cac546fd812612ca1a9c353021e0d2c4b186fd116b0f1ca6380d501a60234043808b01123b2c12592af1d7610dc1b18401012221ce90d868686a7043c1a5896306a61bf61f5890086a7043c1a5958d039e043c043808b0836531c761842908561bf47ea8fdd1bf20c8417d83528dfb11f4087434ba8860d2a345c0d301a2022c04489db08320f721a5c34b1d861a2c06880c70df91bb623e88b086971a2c06880c704ba0d2a345c08b01124fdc877434b802e009c0a2808701121a2c23e834a8d17005c0138145116a239434583e311d51a2e068802726960f240b48e2a821f276c08744938c6235d2087c10f0926182475b868b01a6031c1bb8537057658ca345c6092c3e03540458089298e10041ef870b06e22c3a249d4c7018e034c429810f0d160ddc34980d10832124c16386ec8927043c24980d300520ae49a889e31a4618c46a7468b821e124c0458089298e100434548538d2e021c04595248927021c04584930d2e5492249c2cd09251bb6b1686228927022c04483df136258d2087c08b0112531c771810f09260f7c38590ef2c69124e06980d1018e005c20c962b2b190d2e6e286ec821f242c6818ee3298e344468984011216034c01482b92c3e0344046807d004e022c0448f0f162e05a46538493124221cc0878d411a86)))) (q (q (ReplayFast.packedGroup 6 0x19248414893912634ca667c74d0ded224e1f981730d6636346b58daa87e736d41f9884581e203bc6c8819f19410fce69a81fd01ba366c16282bd194236ac6c98061108a224c3c28da90ee234f46ce83251c46368c1f98d8d042a36442108dd12242228c6cb82f51b5a09fc66743f39b360b1469e8dab112636a469a87a307e636441098dbb04e534f669a87a303fa088410e8d8d1b76055269ac77d108a34ca451c3271a6921166d58db5114603740779171090a11f46c98da71b42140c3248dad0a6221146c648a39416228a69bc48308fa36946cf90831b41228e6c988a31b6932c610a82131b1a44546c748a39a42328401d838b01de01d43be87a31146366c1d28dab1b1a46541f98cb11b1d228e10b8221043a36444518d8c9a2732bc6ce48938446089410c8d8d07e63642359cda70d5205fc10a8d9085531acc1548daa8d6713046d78da904461aa2154c0df0196224c6ca83310c5e344c6c686a902e6364410c82171b5236743a9839105521f5c4018da50d6617dc69e4d13842a36440bf8d6b1b4d224e030807103fa21144498d131b1a367410d82151b1e364404080ed0f22366c3f18d369b5f12fc2608da10a5236a26b5c47d0a623682422c845042e36446b581731a67348465048459a42328442280811b1e084c6c881731b5d21166508d9d066634cc0b98d9b1b220b0410c8d991b5636a407786e309821d4c97c884508fa120c3598da11b3e369431590829a6732846ce83331b5e364410982191b1e36a42608dc50076364c15d8d3301de36626e2c2191b521304199806303fa43dc0778db59a8236626d7c3f31b5535ae69082251b52130410e8d8f194203b4449910c87e735041f948a39146363a1f9cd6b1b5a32840768d9d03fa36646bc838b07e6449a6bccca11b3a108419280ed1416364c6e782f71b2e41c46bac47d1b4135ae65080ed1b3a35046cc86e311121f9c50587811a8745c46c94d418582366a69bc2c11b32108469ac6e306a934ce04081fd1a5f34bc8b64d13842e088410e8d911b1a363c07681732219224e06f80cb01ae3284059832d06660c9c6cb8d9d1b324574110821d1b2236346dd81730576110c6c9400580c20cc431788930f2200147f24abd80de007c0718e1f063e0d0c19c8d971b2a36641378d13054e1f5c401920f0cce2af46d14d2f8076277a694c325066636646d68105099245f2690c2c51b35067e690819f00a24662690cdab1b3e3484693c47f1b4d34866cf8dab01f611d46d08da5098a1e8268fd20902ad345e2418471088e367a689c01f0c6218bc6d091e31b590aae10680630722344c896876d227e00341554d13800e002487f4d11810609bc98b489f87220aac3d4889e8a0336b407080cd097e130425d8da51b4236a46d1846d27fa184434f85010b72138a11dc23b1a1305ac0b981691b1918d619086349a0b11f46d549df9b360af46c94393866203fc1c98da1098a277c682862f1b55277e03487cf0fa644dc850815702aa0e446dd8d9b1b3a0224165821d1c3e364c0718d970672277a682d313087329bc6c9439381fe0cc431b84bf1026389421d846b1b46367c21c84c300a20e4a409c8111026428488181551a0700341534cf7831a366a679c323065236648c38d9699e346ec97e4cef8a5a369a671c3251b39067e0cf8d9a99bf366466cc2cd1b35335e31882a68b1b0d04267867f1a12128425180310b1a400c1794cd5874a366a659c4751b3d32c61098d90995f0e846cd4cad81064dda655c06901fe329e84b8ca5803e36aa587c6e30c5e2c3c651c0830102365c1ea8d8e961f0c8c03288930f3243e4134826f108a0bd46cb86af07aa198c1e894c4957b132c03786e30c5e0c8c70f8d9722561f5c40186af0cc64ff2537c2cb1b35292e6c6853b1b5128366c686a9220d282e15e8d9a940b088450281690a5a00646d3847b1b4a41ec6504a059b3606440ca8ca10f1f11ec6d34209940a364489d818d023a363c1048d9d073a1e3a502c1ff040a363c6d4956d0322065429d8ca113ff369c23d8da093bf277c6cc49f3808a368221dc637087612fc23549df84da18d2187c30f2aa1275644f91650fb926e61b986f701fe0b624a6c94d132f15542b0855b1495158e2b18e38931726ac415452f8a5e149438949798a6a14e4876494994360fac4fd49418a060b6249ecf631a0a05dc753492b82ee05f40bf8e20920b241417f82f71b6924166d782fb1d692106420928491f7214c52a48f18a7e1c4a475c1670e6a1512472c8e511d629dc0978a6e91d704ac0968ae691cb28344fa8131140d07062d081c091c30fa450548dd9d0e12a46d248b98b8a48fa458c05b029922661ef821d07b117962fa91248b1327fc55e812f1525148e0a3868d21121af42c4852305da0c62291c68d04c6051c29185e52829214e502945d15351af607c95368b131a340a390890d79148e13181470d1a422439387430a46162437886bd820a54da2c4c68d21121c9c3a784c70dd619542c59125086a1eb42c486bc8f5b1c3c33e83de8d7b1c4c1e886888cab41fc68384348bcb4224263932526810fe6145838e86f313a486c857e83a7175c65180e283731c9c58741478d1a06e437b81d307f2051c07e80510ade01ea0a3c68d0dde06e40a386bd044a19542f2847d1aba1bdc10f8cfb06f234a4318832f0722) (ReplayFast.packedGroup 6 0x365c19b8d9504de08ac07083a1021200bc89b87b505ce06f433186670af2129c6d14011808a36840088d950242038401782b508e101160088d95008a3284030811d1b1e04841a18d9d067a365c422822b019a02041d08109000a12fc3cc91130ee2073c032841b0842364491a8d9a80cb21144518daa808b04840088d9506860cf46cb8d9d033e364421088450fb60afc6c94011908a08ac09080e1023a363c040802f041236a42608011194201946d09213108a0112032c8450c6e01169b08438802308ac032811d1b1e02041d0912d101e1e6488183931b4218dc0088044872736ac2988355890a369a104c209097e3352104c065108a08ac090811d1b1e02041d087990ee2440c1aa8d9d041232840cf8d9111121b8c6d54355867e365c137804519a908ae08e8d8f041607fc6d48d91033e3284104c53b1b4211ec6774121804e0084002820901c61d6c1aa8dad195604746c781ff04120e4c6d0802f242623646ca8065023a363c04083a1004e0084002820901c603940629117072636841158da30242047c084802f195a365c0de8579094e1a04478439386aa36b40138021000a082407180e511b2365408e8d8f01020e8431b84bf073a36440ff926f19a50046008846a84570d546d684bb004e0084002820901c6039446c8d9500ca04746c78081023e0e8408483931b4242d41158da887270d546d688d91b2a18dc1f94355823a048408f85b706aa1eb438943558726082442186dd0dc2001408e811f196236742db878f1b46009c01080e301ca363c1d08109075a106420d83611b320d543f287b5235e14f46d44843823a047c09085b70f1e368c315924f07e636823c7c67f07bd16de1c9820919623674090811f005e558c315924f1b420fcc2508da287e7009c01080050412038c0728cb11b3a23646ca811d1b1e0e8408484b707e636a42db81ff0eb70e746c845b781021fa41c58a0487e70194040822a8727009c01080050412038c0728cb11b3a23646ca8065023a363c0408121023e0e8401787510eb61d743898da904160e4c6d184b90af6031442185b68457082c0629117235d08261048cb11b3a236408e8121000a19ec6d284c5098e130c6d0859b0456328407780ed1b32364421583f30f1d08ae6c78da50986368c2638da90af613146d6819f03e619440cf8d9101e236646ca8da5098a368431b8ac504560b2452c800f1b2508266588d9d19c6366c1d1820899c7338c2618da499c704746c78081074212d446c8d9500ca031488b81091b4646bc6d48cd9898e369266ac53b1b4119ee0108027000a039433d80e299a758142354cb1823a0fbc08f83da9957047c08e84c1097e36a485a8da091b33354090811f005a0ae43598da110bf190c32587128d673484320cd0519410e86013831f0042001432086b31b5a00b41d088d905721b240718dab10be36846d280ff08fa328246cc3a11a8236641928d128d671acc1d0485f8742217c68983810c820ccc1958dad1b2e19f4aa948d78042009c07f919290bf0e8418f8027005a00144038dad064e1ff66cc87b390e23692320c3a10c8236b4359c3271b691906320867b89923692320c027063e008400280e3074200bc00c802d070613e432082b90db21b7c1b9840f19c63662320c6411e6d0fde6828da08743365401083319b4a0cc46d68005099233ca1c9c67b0941055e3a88d9104020e2c07280c71b3200140388173020e366c1d08d9d1a5210841fb87fd0f020af46a1400f9b2a09ac6d080450fa61f5c8508815097e18dc0b5846b001e0e4c6d481571b490e4e0b582731b1a064c1c98da68cc30cec8a243f3831e1e520abc1572baa369a0abc1571b420e4e23c8daa82af36ac0ab84471b3e14a4693415789a201a4002956102ae36546d5801f1b4a03fcaf9415782ae36920d2c39111b2334a0abc19f1b22134429d8d8d040255843158069000a03fc0d28dad195636ac6ce801f0722038c0ab83410f56365c154d10319d506960cf8d911b1a08041c940059b4a06946cc800519b232820d2c1a52c2d07f61c888d6834b00146508a6f0dc20d246d5800519420fcc16881fd233a069429b8da7210611e46d041fd87e636546c9826b06920b440028ca1033e364407883231b56032c6cf847508fe36846d381a500f6007483e862b054e1f5c89f885f0fce198444483550e6e367420d840d079d035e850886e800b36ac1f98d95000a03b46c88215042e36346ce839101ae32c43d591031a6e18ac66940d7800a03b46c880ef1b32037c06582a90d6636b42fb9250800b35d41f98d951a6636a469a81fd1a7a368c04280050d66035c6ce8e19227e1ecc2988d8c8f670cbc1c882a5001a1db206bc217044236440b98d8c800b34f46d1808507e636546998da91a6a07f406b80d1000a36b42428da70f66120c03a8d9f006a111c84187310a4a18fc76f47b3810a0fcc6ca81fd0efa1e043d98e191b3a088410e8d8d1b1e36ec97d4d6b8906367a69ec91f089e037c065830109be4ff476d93530c22253a69ac0df019602d469a8dad1a6636a425e84b91b42368c227891f2b6e137a699c3f31b2a07f41118225043236346998d9c9a6b02d406183f31b2a07f42608daf1b52088c1128a0d1b3934ce7408d909127247c6d143f387e6224c6c8819f19420aa46d68dab1b4a120c23e8d9f1b42)) (q (ReplayFast.packedGroup 6 0xd148a242098a5236820e2c3d5085d06f614083ab057106966c6820d141905668418d9e82af182c3134121832a05a429385332a9d030e00a8cf8816332846ba8ca1108a366419b8d95067636b431783351b2e44ac3e987ff067236740768d91016233dc005800502d214ec1c591771b5102c60768d91108a36646d280051b1a366c21680b102d61e5435440b1908a366419b8d950672367419d8dad0c5e02c40d240b5820a1982010c015194a0014010833b232100866c88ca11b32004425a800501c600846ca80b50242055c06185eb24e61b7432489fe81870e2c6c88ca10022054406084b5000a175c06185791b76363c1489166824332840b98d791b55030e25a80050242175a05acd91194200846ca801102a21d7405a8d07018604863bb8da3096e3684324852912f20ae46d381a925b64ccc4a640c39b7604846c740b582a212d400285eb24e647e432486471b4212dc6d184550a8d00860088173016a0304061800b000a21ac742838b1b3a42b420d80211b76363c09085d924e608ec8fc87c50c5656e2090c0c11a0e15e4148886e80431d7425a800501c6002c1e980211b4612dc6d081211a0e14d429c858b249e1c4c3a78675260d04869398e7123f240fc92740218eee39c44e54011868a0d1c6ca8e851b39002e01781211b4208246c7800b096a12f425b81c51b51002e1048d8f002236341d081090042009c00281bd1b5205640058dad054a13540718da5073a468407f8d911b3232840b988f4838b368c2c8849e801704846d081c51b2a18dc0de8da902b20b9c0088d8d07420084013800b040236448c78da482b307146ca81211b4200446c683a1075a05641f08dad0c6e0aac6ce833f1b2e44ac6d287d7102a389421d8da320f2367a0acc0e1038a36540de8da9024236840088d8d021202c44228da51b3208ac19d833502b236b46cb87ab0c6e0aa21f0c1c51b2a00446c683a102120d1c1a08d9d1b2e08341c89188875b07146ca81bd1b5208246c780111b1a0e8408485911b4602141d683e11b5a0d1c6ce820d22f50f861d682091b1e06f46d485911b4615e40e28d95024236840088d8d074218dc15584991b3a199c19f8d96875b03840de8da90022363408480b1108a36946cc822b06760cd40ac8dad1b2e1e9440f83e0838b0eb419e8d9701060e8419b8d99108a00446c6806306863674106912d223604240e28d91221621bcb0682c519410f861048d8f024236842bc8591110e368a0e2c19f19420eb419b8d99108a00446c683431b3a083419e8d9701060d1406681bd1b5208246c783a10212442c0b586a9235a07146d28efb20fd0eb60de8da905ce00446c68021004e00146d2918f098e3644071820101fe32840b981bd1b5208246c781211b4200446c683a10212442c04284771b46367c2c8907885cf0084013800501ca336407141bd837a365409086b31b4106f60de8d91075a36640908da107e636b431b80111b1a0e846cd82e701da0f82173c20f001506f61f98dad075a36641048d8f0022363408481c3037a0ce46ce839122ee46a4aeb41bd875a366408081211b420fcc6d686370022363410782091b1e0e84010800505ce06f46d28391223a36746cd8da3084e221412e816b10250fce1d68d990022363410782091b1e0e840848005067619ec152910b0eda0fcc0b583911b223674215810103860972152c2091b1e00bc15243f3875a366419d867b0022363410783a10212442c0b9960d07c30b3465043ad908a0b9e0088d8d041e04846d083a1001618c46d542a5810602146cb8da3099e19fc0e584a6801749bc005846a8413009c0108011036600bc00c838307e506f60908da1002236340848021004e001407280e31b4a131c2618da92146368a090c209024236543258643271104861738ca100223634090820f1b5214a40de4121804e00446c68121072236741d082090c560a941d6800507c21ff21f9c4f9024d0f8610483e10c7e19149c443e1908a0a940088d8d02420e446ce8dad161e36aa1d6c339067e36646cb884519590b9e09080111b1a0eb40028209054a00446c6819f1b22080417388d71b490b9e3158339056a0cfc6cc8d951b2e211468842a5854a328409080111b1a0b9c1d6cd9d07220d566908d9485cf0a9465084b504120084013800505ce038c70f83470a010b9e07f8da4854b0824008802f00320084013802d054a1aa46d78dad0c8a18fc9c542a5816a0304104862b002236341d0810902aa4284adc8d950c9236b46d58daf06a908ae0088d8d0042009c002822a841300bc10484708457487c0828d9d22fa0e446ca4121824208262628da4824300446c683a1005e006400284710c5636940908ca1033e235c07f8d9100f6080415a816b1a3e3652090c1211b32369401784f908e200446c68109037a14a46d4820f02b2428410481731b220e743d04209908a18ac0088d8d074256e46ca885f0c92048c6d68d8f098244320decda7090a36aa090c0111b1a04240178121066e0ce419a8d951b3a365c238862b24321ea46754121804e00143d940659a823652022c3910549004609080111b5a0d041a3811d023e0f82008c1210022366419a83371b2e365402287cf00ca18ac8954065808a1f3c09080111b320cdc6ca83351b2e09bc4f9812101c246ca022c11d1b1e04840088d99066a) (q (ReplayFast.packedGroup 6 0x12e467343ad83ee014c0fa43ab82364f521d0c3c10566100c1d7435587820d521ced19b2ac60f621c9c22f0bc50d7e3a683710ded0d5615b938686a31adc77d433da0aa178a19ac19b23990cc629d902e85ff4a9c31242fb8d220bb418d42e78d1a414402e923285571a5414c93d085530d7c98d42a58d6a572a148c69506d61bda11dc6bb242d08e61fd92bc8457184c236864c841b1bec2834209880a48e2101c02f003a05120d2c1a5025a04bc54b41a5957e04ac5ce419f833e2ae40958b94833f04b40978a8e82b302342668db0801f003c6fb8dd705ee37ba0a9cadd02562f1a083cee51cde05bc6a940d786d610c2064cbb90cb22f02060c239127902c6a81802480df15a4965406d8d36196c37240698d2e189a032c0a903e500f634882ed0d1100d638787070761008634b829b270500461a38dc0801f003c7e982ff1f1d003e18182fb1f15003610e95808017110436e84cf0d1100160028d951a82003c6508d9900160fda002c00500220324198400b800a0c946ce83211b2e0c9c6d683231b2a32bc838400580220e74002800f00ca0044083800d1b4636440108da104563634650800b1b2a00d43be87a30f9a247c3158d0310dd00361158d8d001e12ec25c800c806b36440058d95045636340078ca102e601940088107006a00140108da101ca01d401e80031b3e420c31580d72b71002e4ef822b1b1a003c650817300ca366400880e522e21df43ec80690016365a034c7850ee21df440e80651b3200d400280211b420044072906520e218ac6d68dab0dc6228c1a8888908360bd46ce94e3108e1d4433186ac80cb01940084035800a0e2c01a8d9504563634008800f194236941ce81051b2221ac6cc4035871603041158d8d002203940078ca11416364c1ce8d9102e644148b8402184563634008800f097e12f46d2839d001b36b40108da8800b00140078ca10456363401a8010800b0034002400b84da18d2002c00500163654651801101ca003c6978ca0801708ac6c68011001e3284005803582e61d6a005c0051946002c006c01104563634100875a8017002c6cc822b1b1a003c8278ca080170014651822b1b1a00440808d91040203940078ca100c240f2002c01101ca003c6508061045636346ce820d00de44b489f911b000a36541c88045001a4862002c06d045636346ce820d001e3284030801101ca01bc3c8877d007a367c00280350076364c13b80110192031c0078ca1001600cc22383f6800b01b41158d8d1b3a08340078ca100c20044072806f0016001403490f6807b003c650803d016101be0368d9d04563634000800900de364c058877d0f9a01145058d9481630044072800f1942002c002807500d30e74034406f80221d6c0078ca1000e08ac6c6801101ca05cc221406d9b3a004403680651b3101b60368007071608ac6c6820d0022003c650839d1b2205cc465815280db0e2c00880e5001e32840308da5073a04146c882031b3101960828da48023369400880b11b4201bc032806d1b2a0c8c0078ca1108a0014262819f1b56007c07183411b2e0694656862b090605620d2c19f0162368403784c5000a36ac00f80e3068e06920cfcdab033e368c0428dad01623684262801100ca01b46ca8323001e32844228061000a1b8c3178abd1b3a069476b92110fd20fc43f188a2834b367410682111495067e0588da1123e18ac03680b11b4201940cf8d9d00223654191800f1942211415583931b19067e0588da1098a0044037800f194201940368d95108a001470f8d97123e18ac0cf8d111b3e12046d385310a5236341078da8802302c46d08da5041200446d684bb1125004600280b11b4201bc1048dad0976368c88f84b500ca01b46ca8323108a003c650822b002206946ce8e1f0a0108261048da900ca01b46ca8323108a003c650822b002206946ce80b11b4201bc653420980ca01b46ca8323108a003c650822b002206946ce80b11b4201bc00284c1097236946d68da3068e447a008c22b1b1a12d40588da100de01940078ca1000a36bc6d682091b5212e46d28da3223e247c00886c123623642104c0b1041108ae0588da1001e0e4c650406d9b4a01b419e8d97068a36b40328845001e32846d586e31416364c89e86630cce368c48a8d6a833f137c34f891480db01b40588da080db36940368005098a329407140b1801e1902032cd9900ca36aa034cd091b2101960328069003e001431786311b5a368419d906c80d3003c650806900de35d2034c0691b5a007c0078005045608ec6ca8651033e460c0718d9701620ce4041912b1b3a44fc0078ca1090a369c2948daf1c3236a211dc22b003e003c650800522fa11bc6ba422b801e32840cf8d75001e345c650419f803e003c650800501c211f43d98da080d3007c00280b51b49003e66f8a6f1b5608ac6d6801f00d2369407f8005001e13140718d9306aa36ac371831f108a067c6c8862f04d60a9c855913f05ee1f9c6cb8889067e3672115cdab003e01a46d280ff000a003c26280e3108a067c6c88341068e365c6ce842114de1f6c6c9400f9b4a03fc6d5801f033e364403480051b4208ac0078dad0992038c1a28341068e36546cb8d9d225644fc3f38dd10871003e6d08da51b5629bc6c98cb3233a3484007422b81fe36ac00f8069000a18c43168d951b5a) (ReplayFast.packedGroup 6 0x7243a6859f0c660da45cd8bc50a9e117c1c9843708620ff41ea8fc306310e4e1428bb111262df44518bc307961ff451384870726206442748a3850a2ec45c686e10eda13d4064914d112a225c40c877510a24fac5dc8731114611a49fe85930ab6121c22f859f1735228e1428bb10a82152c2a681951137178c1178a268faf2f141428bb10fae16ac3d9c5ad0f65224e20d8d3f155d1f5e5e286e116d6431445388ab112221444498a27079a1f5c5e14893850a2ec4119855d0bbd22263929383057a4c72443c95512b21974ad68bb8910b16ac5e287170ca921be1428bb1178a527c064876c8cab0a145d88655144e510c5e1855b050a2ec452b8bc4903b0fbc29c4655903a0a145d88bc510de221434a836b2b760a4434c86550eaa44644558b9b10a2154c2ee4885850a1db2437c28517622df45e2886f17861c9c99987432772153499a486f8466157c8a790dc903b20745e18bc1050a1fec5d8481d97822f1440e8bb9274622ac428909b050a2ec42a685dc903b1c9c40e85290e852076304931d273e0d1440e486b8ace2624422d0d1155d1e567198a268ee33d4c5e14285850a1e5225fc5a525c24af2159c2b3056e1b62142c4bf050a1dc21b0cbd50e750a161b094e50509210e2d290c8903b135436d478582524e82142c361178212fc2d592bf0d422ee499183ef0d3225544ac82850f0a094c95e843505820d8c1ae836f12963b4a142c361178212fc2d592bf0d422ee48a6888f10724c8c1f7875112aa25645be93b906fa2abc1ed85a50366071c1428ba71a962e6a142c733056e0df41dc83db07b2047414240c98042032240ac6a120dd203e5e094e51cf11ece1f38ba71a7e2a523d6c2b727c912fe1b08bc1097e2f143d9854d101e2f0c7358bb900422e343d987ad0aca2e6a3d6c4bf178a0d845e0880f17861ecc2a68e6b17721eb4577884321fa22543ba86e9111e208c40a8b7d09fe0fb41828a95096616947e0825308b62072421c361101e1fa240ec7791aca561240ac41b19ba12fc3d9880f06c22f045e2854d178639ac409c0211771203e2b587b28ffb196c7a98bb88f671ecc5be87fd2a422f0a3fec4bf0f5a289c1b08bc1178a1ff45dc85611cd51ff63d98b7d0fa61e163c28a948fa71694ae147b386c21ecc3e98bc30e861c1c1f28eb715dd1ece1b08bc1097e2f144078bc30e2e1cec44a877520ce1ecc3fe480fa38a1ff625f8bc51772203c3fe8bc2901f0d845e0871d0e761ffe44a877527d51ff61b08bc1178a1a8438e8645234e4ee23edc6a10e3a19123d6c7db0ada1eb42fd47e9a9ca2f0a3f2d5f7086d1f6e2d28a950fb62df412c83c7086e0d8ca0b47e38aaa2caa3edc5a50fb30f9c54a47a981921e161f687b2897f12fc3d487848f5b09343d647a98f52500c5b547a9897e45bc34c871b06c22f042a694e51dda4f0225fc361097e25644aa87a9106a17ec2fc916f0023132400844bf9782477c3b1876507e62f0c38a8699019212fa3ebc71b0e761f4e1f280c90f67008457747ad84b22aba3d4c5a5152a0f9ca3f8b7c8f0b15ac5e1463f8c7e27321b0c3610f0a4b1c557436186c21e560dd8bc2844f089c7dc4643a1ba2f121b0c7ad06c2168c2d28b9b0aaa190a1b0c7a906c215342b087950bf51ea63d487ad0c872a541f6864315dd1ea63d687a917891eb63d68361171a47d45dc865d0e32168c2ce8b9b174e155422f88fd02691eb64ac89550f5a0d844aa89590bfa135c26c840724711eb612d824729ad1ea63a887a18e6e00923cac259144d1b0614a82fe8c871a5432189e51735190ea1383670d2a190c5e286c121fa223c4168b8d08be04d492b8ba68d8325544ac86f70de2136426b865d01c61b045dc46438c862e6c2d183610f2a1e662b285fa8f2b090c1238aae8c87190c3c7c45f1719190e5e287170c86090c1098245152a32fc5139355174d190e5e287170e6e0d840128a950e7a223c41681350a162e9c096859d2296289a1b0c5c306c216e45d3436192b20d8426b89550f2a0d6c5c6878f1736117c32181bb17861a4c2d58135105641a42e08bc529a24d8a3cac1bb15de17041f680251529190e0dd8bc30aaa1e3c5cd43618d261bbc0dd8bc30b561a641b086430a9a17043ca436189aa16941b047959a2a2f121b0c69312aa25642e186f706c22aba321c69312aa256432186008f1f1a4c4f247858d2a33723b8c5c117891db657783ed01222a523adc69706c64fe2359c83509be17e2356c34320ca0f62354c1310a15051e0a391628cf719ec64a86a7193519ee34e86a11925199e64c8c9f0d363272330c4c924a1192e2d081c72a09191e34a829b0a6e3aa48cd940e8c8b3c843724643a5ae1bda320c5f7224910be21789051b650a1639a84ed0aca530469c8519050a472a31fc5f9239217ea31ac6092965184e080826485130bc414445b780b6145485e814a8b233d3c76281731a450d0e1a182b88b1715c43a54589892247f4335453d87f614e61be92c8887310e4319453584aa12d20abc68f02ad14062e58632897f226c3724035806a193a25dcb3107d22e7225ac36f086d129e100823688ab04ac0978aa68887101c74192a088771cac2e286d10ebd10e6219843108121d82217c08f120a3acc1818ecc87ef16241fb812d026228921fbca4d02562e621f9c72b0ec50f86261849e8763)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13cc83593ce92f325e484a4131834a28040988a28936326c40024a6f98e6154c6474a6b8706220a52cc76108121d8a33dc03901da05e403a46678cf6199a52bc08300fe379a526c2ed2ba1292e39785bb0ec51d6638e85ad0eb129260c68260944f1cb4223844508e1026604c91232261283626484e29417085c7414a05899e127a4ffc29b13e70d9c275928f24da0c72475c5c311d523ee0ba8cb690a7214c47d8ac302562e824efc027028927360a487e90289272e017801d029926260b2812692f355849c0429385260a640194959a17a22c20cfc19f149204c4510495789da27324aac4ed210a27324a9c82d1d81252e4a593cb025a04ac5cf494b94a6280c0988a2a82a7054c53549419c9a5704757493d9eb61b8c7bf49058ab2311a47ec60b1d6d23c6197832b1f3123661f58aa491af419415c83452ba1232e14d84ea888b174c22248a387c6025240dc65f1035050609c814100650dd6a638374877f07fc1df401182060042022c32f0089226e0418e3a9127086491d48878d2657c2442c68d159d1ece01687b28f531ea47cf4495896e1252330c1050cc108ae398822a8d7b066c44545e78bce1af2172cecb05c921fe3ae8cec90df0eec805486b8ad2370a422c73122a520760e895d8902f167c952480f8d1e48ca405c72d28ad1ff603f96108fd313b469c47e58822569a3ecc44f272d1f5e2b992dc8f670064a9a47a9a656202a3cac17117c91e4e30690e08ba31744a26478f8d2e503a1bfc37f29951dc626286408edb250416b465581ea49aa321c4ed21a256fc0e644e581ea4e521e5c05921b50efe0748d44850b0c8c66b41dd843a387a0e0c3410cfe49e2058c1430276230a04ac1dd17821a4c0ee8bc1012a0efc0e08887178502560e08bc3050a2ec404a8b7d178a22143d981c1178602545be8285176202c42a8855f1736289c86887d881632f1405882851762177c0e0941317850efe0e08bc3050a2ec42ad84e501630efc41681dd17820f2c04a8b7d050a2ec41188a950466289c0e090d1173602c45d3878f02690efe1e581dd178207045e1895512b2223c1df8bb91d2e190a1e5c09516fa0a145d88231152a08cc51381c117861544a2843bf838243945e141dd877e07045e18285176207745cd8551012a2df41e585b1884613921e5c1c117860a145d881dd17361544370880e877f1b840e087e887271a649da41dd8dc207045e194e5012a07744228a2683bb07045e18285176202545be82330abe13920e0c095050a1db455781c1077e16c20e0c3cb177219545e0865b03ba2f140e086a107261b921dfc3cb177219545e0865b03ba0a145d883bf174e2e34588845f0b5604d4a1988310d323ac232ac09516fa2abc142876d03ba2ec44aa89590d2a4c945c6924b174e2e6c58884e908be16ac2d68b1d026a2f142bd8831105a477c9c288271096104c25985e306b6023c11984230632289c1ea856f1e6916c65cd84878d2e492a1e5c28500421db21dfc0952a062aba1c9cbc5050a2ec404a8b7d10ea21fc83488511b9a178c9dc8233103a289a19ec695249507761428bb10e4e15742a78a2710d62e6a0e0c09516fa0f0c3eb40c98b4e434a04ac3cb07262a540ee8bc1171a02545e187fd03820cf4a1980c90d322e9c372887710f220b440b83bf026a1dc424343bf88b6117c3ca433d83822e3404a8bc30ffa0a145d881dd17820e4c54a895512b216ac2e985dd109e1dd437286e90d320d248668407049e51da0e0cb8d012a2f0c5e281c10b56224c32a41c1978a2e3404a8bc3050a2ec40ee80c9174e16b426d8b1120b6159c5cd40c9971a02545e187fd1c661c9c1428bb103ba2f041c98a95205e13d4a94848d27fa07049e6854b173605a422f83bf09560cf4414822910fe1f9204ac285176207745e08393152a254c4ab87a9111e225444b88230eea21442ee85e30b5608144378bc50eda16b42d882f501922e9c37286e9205e1a94078848d0f2612ac257878908c20252437c1dd17820a14396875f0eda1a6406486e48f530a140ee876d01921cfa1c9c393178a1cb41428bb103ba2f044aa89590eda10043198efb1d0616ac2e9869906d210d411485df109e1dd437280c90ffa2f0a1c9c39317191dc623493cd17350e4e0ee8bc10f521a845dc8751050a2ec444d8393174e16b4437877091371d442d588850caa2f0c449c71f26962daa3d4c1dd0f5238cc5e1871717824f0444a877507da2bbc06486e517811ea60ee8bc11126213c3ba87a917861b943fec1dd0ffa2f023d4c84d11221ea487e4893850a226c5d848138e4643ba3cad4f51735077614281dd17361db4a578ba707961e54af495bb052213248924795850a2ec41f783fb08022dac5e284ff8e3e16b499a41dd83ba4d245e141dd87960a143b681dd111e439440941dd8e6e0f2c5c6882d1046117c25584b30a1604d424681dd174e2a54af3802487970a145d8855b0aba1e545e1439391262df43988633178a13d41c9854b0a8218ac2bc83cb08be2e6c3048569119e5304ab643cb8a9a0a145d883cb093212ac19e882503b208bc4178a270a1615a45cd43cb8dc20a1426d854d0eda40ac1e58b9b0ace2f0c38b80c910350f2e0e784ff217a22c473f812d03b2289c0c78f7287271cc44498b7d050a1db427a8bb112aa2564234846f27fa40bcb138593152a) (ReplayFast.packedGroup 6 0x115c8c2821f0b920e8464449319dbe08f449889d18cbe14d632e853519064e6464b493186fa473a29ac65d190631b462c8b1118f10e863a683a10a6a074a237c3c102c2188caa08edf047a25e42b6854d0e1e18a439a924907de18a403b805b034e08a432f846f0cba325a237d0dd091e225c4e88930847b1cd400f8609056e4ed498e884508de550c11e8daf1e3a1a3c6f386da9e3b0a7414a80329bcf0cec3bc8e431bcd36be00f83afa70652d414e8032847b1cd415b931d08de4ed400f83c1075e36bc11e829d1d5133062788cc09e331cf4447882d0fde4edc1c446078c0e54f43124ef78ada05840d781ad049a2562724c01f0c421d347244ccf8c1211946674a0dab322832660c141198123ae276856511d53b7e39b80250d2627fc76f4ee3804a505276fc737004a505400f83bb06e258049f08da9251d3b5e26c84d724793b4e30595429d871a4c96689790a8e4d3c2238ec29d9b1cd4aca4ec38d264d3c90a86229d6b14343894d8589da50e4ab08d849d67504418c4eb187de109ca68848e9d5f007c314862308ca369a06bd34d003e56ec148801101ad25e630689789b930dc494744178e5e105c6e44ea787d22efa752c3e329193a5e2eb91431a8f131c37744518e6a351c43584512ac13a161fd93e09d0300640544da9802210da35fc4ed0a95193635f846f0c9934762778712999f13c46d4440d85d60c5a205c40b081a038a28dcd350ddd02c62d3870d0162146a4f0cd1d0a3520d64f084d9199e20d2729c74d0de139261e5851e9c870174a874ab187d62ac2720c3eb15ad38f68ba84d51e1538ee1be83fb277a4eba71cd3dd17392dae2e08b6a99c7167467140358e660ce419d803482b70e040ad4e3789aa36aa715c6d30da2038a712c2b7108910e620284389c470fec1dd9418971713dc5c544b584b612d2658c3c7196138861e384be9c3f0f1c79147d7878e1f5a35ac6b525a1386622d8e078aca255a31fc5a309da3b6c2b2863e9bff15943e944bf84a63b2c25f87d2995f32bc99146cb8d3208aa364c6c90d96038a6fec4010e5e45d4785922d25d137e639685cb0ec537de1e3927a88731cbc1de8438942328443b04b6b96d61d7a6fac35706ca038a6f3c0cd068a375e03d82d29ba306fc1b44a598ba6038a215c42b14b1373e6fe900909523fe26e4c5c70ec5371e2b391a69b8b0b5490e82d09b870b5416880512439345606e8d149b830874a7344438802531ca74880b088536eea638da386de368a5a5d03f039a0e145a54cd38b76334a644c0912829005600a8c88978700545e14ab9802a2ae25d8c01517612e3600a8b8c9b730054ad144fd802a13f25b5c01516d50ed600a83b48a3b005428e4db5802a3b7a1e5c0150795296600a8a58852700541494141802a0502535c01514d536ce00a91a4816300540584011802a00420eec01503b912fe00a84be8873005421c4db1802a462a17fc01505fd056600a8158875700541d548c3802a230a5c5c015171536be00a8ff28477005411d4443802a110a6d6c015223d33c600a8cf0816b005405a4dab802a4e6a6d4c0152aa9369e00a92a683a700540e94da5802a4e2a6d1c0152319231e00a88c69b43005474b4d9f802a584a295c0150a55367600a94d686d300541b44407802a101a6cdc0152bf5366600a95e09b2f00549504409802a10226cac0152bd9364e00a92649b230054abf4d8f802a54ba11fc015047d01e600a80789b1b00546fa4d79802a48826bac0152a7d35c600a9544870700541c14d6b802a536a6a5c0152075351600a91829a8700546dc4d31802a34c26a0c0151b911f5e00a87d686b700541ad4d3d802a3f0a69cc015253d34de00a90969a6b005490f4d33802a4682697c015232134a600a909881c700540714033802a00ca278c01509e1349e0e394d49a43339c9464d1f802a1cbc3b184172545345e00a8fc1016a44d268ac01501be585c9034d138e4616742b58ce2924b1a544924d118d6e45ba684c36719a934168ee8d038d321b9267cc72b1ae133de17694bd00791a0634083de99e74feca774cef8e2253ba676c01509fa57e40194ceb881e52c2673c0152379338e00a85bb1da22dac66c4cdf8d8e572a66cc5bb0ebd335e20886cf0ec1335634695ce99a718cc384840107e61d947f58f750b3a16342c9414f8e5a053cab6916a8d8300543604cbd802a404c95682eb09f932de36391dc9967084c0f0825c9963092c21b4caf8b561f4a656c5dd0dca16aca1d4cab807e08d2653c6910d09267e2ce899e86c319641b04ca58af2127a651c7310f4d0d8638c869b06c1202640484249943168c2fc4c8f849e54aa644c71109fa0bc41ef477b80b61dea623ca8107d62bc25f2c3d70e2514d61e3853497ab3604ae2904a978b169c2904bc3aa72143c1e54bc18e5a289c2a342778c1e09dc3114bb9882e3a0a221c443080e3bea0dad37503692ec6044927c974f11d48234b9b80fe02146e34b8d8e6a151c9c08711076b3c7c1da451d8282147227ec4fd09f600ca5bec5ab0bb922f6302869b11792dae3b185fb002217e2106c82d04192c7638c8cbc961f00f4267928c95df505414d8acf871e0bec0ab80f724d52366a0383e311b11bce26c86f295872074a75867a957f17ac26d4abd85da2002498c93119112ae60458f5e954b032c06f84e2952b)) (q (ReplayFast.packedGroup 6 0x28ca79bc349074d36e644c94a086bf1c441af95fc8da31b446dc4a558aaa158452a4f358aaa15845284ecf8ab615847674d318826104469843f3882637b41f94f1f9df6174c2034edf88022842766c2530b4a54c47384ea59d4a530ca464ec38b424cc496c82290146177c2d58cbc952b54ec4df464f8e56193a369c6a71529193e369864e9d6b10041f94eb396ce15445b14e83a4c210d2724c3631c3d390639590e89b5348e494c916e9b3b2ecc2a88b9c955b4f1c1f58aac8db7132436d4ac38af62b0a155c0a30555365e7a4934e99233a0c6cb8efa98f3104c7414c598e3651225fac2250865299672984311b521bda4fac3eb284122061f489f48a6b0fa453843318b7218fa17ec88105fa0cc429a937d13fe1974a2743318cba197c44082fd02ce0cc45fa8c910e36367462c8a651c821a5c14d95910c523abc22d87b318f2124439e83e3111e30dc411942906a529962b090d114c9390632f865d05fa4dba6cec2fd0cba197c72083319102367419e83308d8b1a5c3624e2582ba25e2667c36b088531b675983169103333c17e865f0cba38945dd8c6d0d2e499c14d8eb70aaa18a4301860d08b6059c5fa837b0e3631b400f8e4111021cf4274888f18f220b42d093470a1629940948d8f01464b62712cccf0d2a36741b3829b0d8b1b1418e4d9d999e27fe34a89fe999f197417e8ccf0a6a1a4cada8a930cba0fb45764ccf8cba197c17e936f0663333c1988d858b4a23e2198c65d05fa0cc2667c2fd0cba320e53e8de686bf16eca4142fd85fa0d7c00f89578c121cc427685650fd2255c2318db4988f52945814b4b843e2d2a1afc02106be197c6d749318b8618fa376c6ed267912ee6a9847d1ffd123e1f68a0686bf0bf47dc84650d265644304801f263e217217ec02105fa0d7c32f84ba85fb0bf41af865f244a0d7ca7b82fd85fa0d7c32f84b128fe024217ec55505fa0a2c1af860902ce007c32f84b112622f2414a829d0122094ca7683ef091e1a64398822b1b4924c649884b085fb1de422d835f02ce197ca78864d05fa24c4048873d111e20b48d18af1826a2ea2498d4f107d224c478f8a13070f0f1c2b684be85fb53c41c3809515e20bf4048873d111e496c8d18b8c870f0e1c99f464d8cbe12c662384b119050d7e010835f0e6e007c6d08ee286bf1824398864d0a6e3ee402e801f0d261d3ca5a835f1b4a21142f282bd255d325e129809093e70a6c34b833d13e5274630e8eb48d8b028cac7423daba24834366849e8473015402c81fa82cf1b1411e872f047226e40b346c5847a1cbc11c89b909da007c34995832b2252d40198ecd26be1b124dcc4ed003e18241bf9543199d08e611c8c9702cf059c29a4239992e27440b3823d0e5e1cdc00f8bb9101610546d88d9d01c626e414d865d047126e694780ff0d263cd44dc8ec3078215da0b3c01f1b0a059c2768e2508ca118c6b891d31b4e3b342889291047a059c1d48ede82cf08f4a4481669b3b007c4058d9d08df36c40dec4d9251d059e7128d85037a39240b3829b08dd059e79b958f00ae1cdc2bb823d0e5e007c311897902ce11bc18e835706ca038c2078f5b8ba61d8a77bc4f91d9939264e88d851c9206f46c2823d1dee3cde34b846e9def05841e08623081e55020dece251b0a08f43978737003e1a4c5dc880b082a52d46d880e3217a4a3c07f8ef70aee3b0c79a8cf1037a0e7c16b4f3593720e941694ef7847a202c5dc801f082a038c3498d8513a20f044dc8e4985363922712c23d2912389434b8edf9b0a2744724c65d14f9389631486210e1e183400f8f1d047a1cbc0b2840f07651b16397801f0d262ee440584eb269e541c6d8870f0c1a369c378955902ca4db43ae83b2882b105436293009b0b08f4397801f0c12550c64b84ed06fe333e66787791c4a3922667c463199d325e11e86092a86007c4e882b7276a008442286d31e3a1de4a8a8ad785e65242143c5c10bf908f61438edf047a14d632f853486630fa4a4942878cbe0cc476f801f050e182c347880f1d6e5644a5a8ccf1ded12c61f48c46850f19741438f3506623b7c00f8c91192e158486e888f1046361422d846508c631646b883eb15ae364c63c849109620fa41f1808f169a0d4c61b4d93a39e183c6c94d859dbe3cd419884ed003e0fac56b8cfd0276050c6d394c0850f3cd41988edf050e197453242878ad20a1c6c2874d2b213cd676f823c8473379c576948d07da0eec11c8a929e430fa45984f1f825e156478c4ef787d219745a643318cbe3b7c198823d0a6b19745dd43318cbe0cc21d0c697258d0cc619889d107423b7c11e83e90cba14d2769c37d25e114d629a8b4d0b3a4a426f3caed07da02445494a7d87d20fac0488a7c9b5f24c4578809119070fb454b4a5f94be319c2af8a50971b2e3c04a8491175124c61f48091188d14d65dd8c6d192e31e49eb8a64866327441d08edf047a1cd439b801f0aee24c4386860d12f23b346d395650cbe14d426d87370aee0cc432e8c8318da549c62c43318e6e15dc028865d11be2eec1988e4092633adc76f893093a31cd400f868f1d52203c76994b506fa33c21d0cedf07420a6c498c23d08df197c32e936f17750e860b083c11dbe08f439a801f074215b44bc86252a2a3bdc03b92491ae2111c5c643a19dbe08f44e889311dbe08f423786970e9a) (q (ReplayFast.packedGroup 6 0x3b12519ca330c5e18c48034a339f4e18b47d94493892634943168d2c8017002c34249918d0a1a1c0468ce6892718bc2494307860e2bf2376c6ed17a9263631c8d6693074dcc6ac44bb89764052322c69d0c8925a643885fc92930cec36c4939a02a354c2418ff88f631ec40c146b18b82347a31ecda71ae2474a277c40f149506d6277894908921662058c0b12981017e02f86b100be216c02f8a510d2e4b1c0da4361868a1d820dac63d00be06d41b08eb30aa20f8c5e741b580be0d840da8a5086c32f4c1f18b66836b0bf402f873f112e21444478839105a322431e836102d6073c4c1896907c624e45b08b631d8606d45b249698e7e225c4288969179a2f3c7618b2117a1260e644812913060f8c5b18ec1046a2d924c1cbcf1d8208d45e8463d80be2944868836080bf18f402f8cdc8c7b017c31e8aae91b316840e384568c7b18f402f88a28c7b017c46c85a513220d842b68b6b188218f461e871b05fa1cec44a877500424fac61a48d980be0bf431e8c3d06c2434460d8c2f0aa21c6c39c88950eea05ac0e7898d131e225c42886d38dca178c2ee86e92c060c9c102910e8c7b1a54963805f181a1c6c02f82fd06c2434460d8c2f0aa21ce4447882d11f2117c2d08135184d16be04580870635082e5bb83eb1551017e105941506c2017c10585af049a1694ad8871b05fa51b442a823f847e1cea2d7c20b282a017c1b08737049a1694ad8802484171c6c10582fd0e762234834888f10c60d8402f856d0b5e18f41f383e311b24c0c58f8ab50e5a338c547849100423f8c556463d8742017a2d7c69700be4b1c4ff420b8b5e082c02f871b05fa49042aa8739112a1dd44ff8ab12a2e52b4a4c8ab48b630b6c1a493f88b5f017c2d2820b0e360d8417e88f90e7615b42d2824d1cca0bf4447882d2346118411f8c1318421f8c6164461983a303c3f18c28847f22543ba95168417017c0ecc69713c9017e0ec805f0416156c555420b83b2017c2ad8a3683b3017c1b090d103b21cdcaf141d980be0d848688fbe80bf32240ec805f0e360bf41f18aab0b6227fc98141b589d23b0409a951b092215fc023810d041606d409941d980be1c6c17e83e3047e07645c485b1171d076611f81d900be13cc447882d0e360bf411a8b2b07c62e8c2d88ba8847f0d848688c0a83b3017c1f1836121a21c6c17e8fbd170a47545ca849103b200845cc41d987c643444a284f3111e218c30286d30ce22e8416d880b11f231e411f835b03e23b7209ec305074d017e644871b05fa1ce444b8851112a1dd4447882d1046017c17a836102d6236451b813d2482117c0ec850a827b236434b83610ad204f4010829b13fe2ab471784db00da414c2488c2883b317742f184b303b2118209ec6972231017e11a871b05fa1ce41b0888f0fde208c44b8851027a20b402f8c091656308a02fc71b0e72223c3f78823112e214409e85af16e6301c1bd84e900be28ca2d7c71b0e72225c428888f105a208c0e782f502d63f0a11fc697101631e4396947104ea0a7c14b835b047e038c6c780a10c1a3e740f983d7063109d613a835b219e038a230c205195508d634b9324827b43440e782f502d6305c5ba8983180a04f47618c150c7a17742f185af095612bc2308234827b43446028983025204dc09e93d91b4e0a2c03485dd08b656ac2d584ab09ee4ab431e4fc38bc6177422f84b3040a32ac99d4fbd972e16c45ce4c0b85360aae34982ab2b1d16c62d883a6954f0fac553440d80620d9c1498695081928ce0108c0a929313bca0e88ce86c328cc1b089491f1f0f941f18a0692930d845198f8e86c328cc1b089491f2f0f9c1f189f695570f9ca064a37a8162aaa1b0c361146e28cc7cb4f9f943e15445114f9787420f8c7c6c55b144536661f18b96946f28cc1b083a10ab628da519c56106c12176304885c88ab4dac22a8a3295ef050c09d8da6923b008414d86971b310d861b0891d14a33e349b38b5e923b0d847e1885b923a2bdc5af436194a20d8466e885b06c230f417e871b0e6e0f3c14d869700423cdc6cc485b90b60d8466e4a5186c2228a42dc7371f3d18f6602849118290d867de94150c7a0bf438d8739112a216c7de8360826304c40d28a5086c31cdc14d80211f2e0f3c1f383e3155a0d8454b463d9f7a505417e8fbd0e6e0a6c0108f970e361ce444a885b079e18f45584fbd9f7a1c6c7e18fc905fa1ce444a877510aa545ca364fc99f860bf438d8fbd0e7222543ba8c8922de1a6437288549f871cdc1e782fd0d2e121c96387370aee40627dec7371f3e1a4cada4f9f853600847cbc3cf1f2d29662ea8a589f2f0d9c34a8d9895632ac45bf42cfa0ca0b3a48ec3e31239361e74a8d8702f23e027c7ca1b07d228227c6c3e31e670f9c5434d99862e0c7483295fe8c7b2ab41b0c605163a1a6c1b082db0c7a0d2418a82a12bfd32f61f5809492f303846cc4113888a044a19bc60912f100d619b803496d71cb45b549559e6632f2498c56512a90d7e385835e91d723ac4984f8b8b424b62222c72d0889224e08188928f6700bc3d94b9b81022e6a6cdd55b1b353656a638d949b3303546cc47e581ba1f922dac20b0b693dfe348961c809302140244f75a98e57927afcf5f2a991f6639387d88a57531c2954af787d22bda7b1c3e7244e2a427afc5550ab62cb27a4c5550ac2) (ReplayFast.packedGroup 6 0x10046dd932694ef01ac143854d1662017c3e98843098e4b1c1298aeb0b4a3acc71080bf09be451c07c83ef1d7632bc1ea800f0ac2285a143c28706631a5c5784311846a01aa143ceb30e361ce444a877515d601ac598805f04a60c44143833085ff050c76582530b4a4c9c05f85b705fd122e85f947d08024c9c0e183c706ba54f43bc86250e0e2842143c5a50b820a1c6828b8a86630cc4188806b1662017c759871b0e72223c41c882d15d6122c1d482530b4a0fa4548495784a616940fa8401264e06fc6dd85c51c623f02245c253107220b42d283a918a50cc61888b3119a6017a188c06b1662017c1298aeb1d661c6c39c888f10460cc44ab8a7706220fa459f8b571652124477884ab14f62d42188c71b15d62cc4035805f04a60c44198895714ee106c7598739112a1dd440c888f104653841f48b231c0e116c2454a7788363acc39c88950eea20644478823012a29dca708b9309223bc42458bbf14f7116c3bc4957866201ac1888b3100be3b2c759871b0e72223c4318aeb14f64ca45758eb30e361ce44478863166201ac02f8ecb06220cc453d83e9164a2cec5a98491284a255c5a64a7b971a2f2404a942512ae2eea198c331062301ac598805f04a62bac759871b0e72223c41c882d0b4a0c446568a7b07d2094c2d28b2b29c22cfc594878516692cae59c8b2316562cba53dc09514f629dca708785172532b654883e918a72ea45c78b9d0f0a0252188c06b1662017c18892c696631a3c578d2c700d52bb634792c695d7361403548af8b4e01a457b88ae95cb34ec6294a9b83e60c2421a4a9389fa366a548cb53164a2cc43c28b3a8623024412985a50f66071c0cc8ebb075a0c448eb91352b92210a53ecaf1173929ee5ce94e117411e16a8d87851d8129de5d494e1175929c657483ed151d14d61f5853493eb10041a849118bee3d92035cec300d61a5c988875b00420d8c3f0c8d320ca0b4a3ebc72d14211166176875a80d73b0c035845909d61a4cad28d0d110e0dc4154860d0fc201442334773913a2a42280c9f528b1116622c806b0a020fac1f4855514ed140622c806b0aaa516222ccea900d63b0c75987730962116420d850107d60fa453b8a7114ea29ec22f871b122239047df450194fa10043eb94ad0e2a140253ec095080242fc0d987d714fa2a2e5728a8a94fb1b94a5688770df61c6c41c907316c91f5e04a86990d361d843958de68ee712c47548eb30ee61166a67845907d60fa4a798a8488b34764a678739295a116434e8a9a8ee751fc761406b9d8601ac27586930a6e221c1b882a9296a0ae433a83c705a101ae0358ec314fa1dcc3eb8a7f8ac2220653f83eb110129fe50383ed13ed29f62ad8a7c80d712c40358ea91d661cfc44a877508b2506ca8b945a88b322543ba8e1880d712c4759873f00d63acc44a88970eea214422c872b195a29f6af7889d87da0fac5754459912a1dd40358ea91d66116444e83e914fa1b9434d8a7e913b02548b98a9288b33aa475988950eea2bb2035c4b11d863acc22c86090ef23f3c232806a891752b425986e909160c1401b8327113a38661f5948b2a2e0252035cedb0aca1cc4a9c8e1b028a01ac12c8f8088b30ea47618ea908363acc22c8fc31c323efa576c3ed15d93f0e57294b715152b961f68ae49f7f1ce444a87751032223c41194ad09161ba42598037064e0c1444e8aed87d602548b98aec9f7b1cb42804f9d87d62bd27bfc68f13c93b76200868f0c1651f422e84349d87017c0ab94151efe015c17d42578e623692122c24504ae08ea531c55114c50e761ce835b0de9364e8e7860d1b253ace75482fc9d071b1cae84e6594b612445224e518ad24b3a718c4c9098e1d92717c6cf0d9a038a13ac69504e9315e34d8491274d313662b8c4d0aa6291268dcf4d1d7e05cc68d4da9820a1372628c13518a1363e40782fc9acf13d49f646758cea0b4a11ec23d089248326b1d32f26590d8615c834306c1352691b91410ec50eae01983ab022a151269dc135189534b60f892908de726c4728437386e61bca15dc2bb0de12ace2b68b6a947f1b1c8b7422d845a28fc1198ad28de755243794a3f947e08b45594d25aada220c11083da9a3f247c8f9868299531314b0d42b185620b4a525c42f02de32a2118c231140525064a08a4b199933a68f682c909b21bda33ac051233a512c03d46198c32339c33a808b1321338e241901e9957071c2d084fb093a166263cc2172c0d310607093e6980f13dca2f467d819a033c36e46758882339c33e867501a6301a616c0f3034207ea19dc33b06ed2e9e5d394bf185a40e25d3d05d174e40d2616c4732095308eb0c8316859f234c167493d927a2b741f38c42845b08bc1168c32846329841188a3e98273e1c2bb4c0faada47a41ed4c0d8e5a1b349e44c0b82fe3d92603c6171322427436e4a638ab2298a537ca6f14d92f5624d925e97a3116439d4bcd89d21dba34fd3fd0d3e247a5cac5152b652ac692984da94a315ec6bd4941928205e40b98e3091bf237c8ff898d95622944242847f1ac118e66b18639205a26325c5d16f099236a25c2cf89171600ca46ec8dd1cf52bf668d8d4905ee34ea558ca51207212046c04aabaa262ccc2ab8a14955314643a6862694a340d46be848320b9292eae08ce8880f101c74149839306406251bcfad02ee)))) (q (q (ReplayFast.packedGroup 6 0xdf41dac6210c4601741da4bdd8cb61f6a4d8c00513620c0c72f46178c2e070c673829301460bea5edc3eb14052a0e541812b14292f5e2ab934697170df49444a5f86fa2d5c52f4b85a6ca30e25afcc4307c62f1a5abc37d081e4a22206c40d006506d62b081b496a74e3c04a46f589aa1bd24c4c4f91311008e175802281bb037406f86de969b070c1ef4b3b84fa00ca15bc5a12a520ada531ca6328c907c60e181f0967355b42a24b31880251cc63b86331c6e1d8229cc53915792cae7cf85590abe2e5a594ce2f2b111b4e44b8851112a1dd4447882313b21b4a00ac1c70b424ab41d6801495cb2b946c84b25aada05a41c283da8e0b458438281f496471cc42a5870d0da92c0610f8d1495ef378c31b8e0895e33ccc5af4aeb85da36e2572c2f10a552b5e34c95ca92f735bc4bd8fec959f15e42a44acd8126124470946b58d1a1ad254dc5552a39056e0ad814c9523100467c4a8581fe137a0a7c5bb0b3a053a206c029081929ee0178ef68d83006c36046d18e561b424dcc731137129e63048e2494ef37f49d74a719d96345a15bc2b719d91b0601486c0949f29c41f483eb14f127f64fe83e9299127f67ce8a84913b227456649b585da34047f549718d220e3c17d9339010e028c29c8d79161e1c3c67381c32585193e04784ae8b2f1bfc2bf453985da33dc1ee9589099e374219dc69113c90cc635086e485ab03fcaa342b7811202342cb41c58ada50aa07ec1ef004201ae03581ef038a0b5429b8609056e1de49da80fd08ca550c48e80c70676375a16ac2d500d607bc3048ea9056e1de4a8a864f15ad0b56754806b03de14dc0e282b70ef24ed4422959908ce0cec72140fd878214dc4da82b7276a0b5407e833a851303cc0f941ef92e214e4144833103de01ac397840f2922577c508453992e214e430dc33d055514e614481ef038a3222144c97103de0cc403581570e6e071422d860b0e5e3acc1be9263081e0a2438984e70a72253453d4539878214e2198c1ef12e20cc430d85a72522024230dc97108860cc60e281ef0662118639b8be08663071403581ef1d52322434b87350c521cdc0f781c51d661cfc447882d00d60df44b88025191208d434b845b2492028c18e83491cf229f41f1846083df07bc4fe833114ee01aa0f7c06b12e207bc0e28e071db61fa4231813b0d1618f20f7c97107420714035837d066227f4759861b1522293c0f78624952351b439f888d20d2223c4318cdd25e23a9230dc33113fa25c4035837d0e6a07142d28eb308b646ec92495ab00ae07ec1268a4f14f6139c389861b0e9d293e5278f491e6a2954763951294f71cfc447882d14f50cc66c289708513587c0ab846308ca35c4305926305120cc253dc50529f527f634792c712e125ee34c95c692e325ec03589fd12e229de397837d14bf103c9809435142127f6035897b0e5e27f4b0f81570c1611942318d710e26347427882f1047925ee4bd81c5156925ee035897b038a3acc53b451d89da15a428e4289855e0a224fec1c514be27f253bca772299297e2aa924093fb07140358eb312e225ec5578aad0e7e223c446886320d2297ca4882db163a4e720cfc19f13f929de447888d10c641a452f497193fe25c252fcaaf156a3b4c556497b959e25c60e2941492af1c3457b8cfc923b1194231863c8ef70eec1fd927a85ff094c2d290a8838b07141b182fe89172e14019871108da152a17fc06b1d520bfca8c444b833630b217fc3bb00d507160e2806a83df05842b68336838b0fec8a440c98eb60d8c48e824b038a03220dad0d11f1901ae03581b5090e112c035809100d6112c02f81b521a24df40f78eb3091642fc0e182ff12ad122e02f82530ef5112e03581b508871a3c92541b580d63aa452f81b500be1a5c22541b583de122c39b8bdb03de3aa4245844300d6017c52f81b514ee106c0e78eb30e7e223c44a8897105a1dd442889712a2e2fcc5f18b7112fa25ec5f58c750da525c604a897117ba25cc5fe8be717da43ac3694a7797be2fec5eb8bef180254245f4444380d63aa402f873714be0dac221802494bf3aa40358091091701ac2d2929100d63aa402f8aeb14be094c245895694bf3aa4575806b00be094c0f78eb30ef7311c18883e9012a53845b8431196025384583428787d22c0a0f7c06b14ee1a5c925806b14ee29ec02f8697089607bc3708eb30e3601ac1438a7714f6017c188873b111a1fd434b873700421d6c98882db01160bac051877b00d21c34387860d1b4e36440e183ef1a5a049c0a8839906f602545fc90f3163a2efa3bdc6972622023c3ad82db00423acc38d873b111e20b4411845b0ef62c7425988950eea545c62e477b88b61a5c988808f2b3e12cc6288c4883df01ac53b8a7b00be1a5c225806b050e29dc53d805f06221a5c0f7874e83e304dc0fa41ef8d2e1cdc01293110146023c3ad808b06c60084759871b0e7622343fa81f103de07ac54d843707de0f441e38a5f0ef601a43868da7024e05441cc837b012a43cc5e4477b94be1c6c39d888f105a208c22d84b315c9112e3a78363262207bc99341b58d2e168499c81c708ae01a43bd81b508ce112c6cd4a7b80d6498c53b4311862229de143806b10873aa404843318b4e11942318d75006614540e18928850f0cc4143854d00d62cc402f8a770fa6171c42184c704a6) (ReplayFast.packedGroup 6 0x133c33e80cda11a31b2005c3c107620b0c00580cd01c20ba41ac83dd228e071c62d84e118f603dc12581e103c6299cab68801062a324c251843109223bfc1658e8702de35da07bc3c10762002c1ac843480170f041d8800b01be06fc1ed80f707ba1c2c55282ed0db21d841d883c1037e0f7417682c320ca03dc64283db0e222fdc64c86671f9640a41c88f0904464ab483185ad18f5002e1e083b10a1a1134649869125120bb4387800a889b143422685f919320f0464a83b113c632148aa8c7b0b42514c0e38711191e4ab42e480e28bf30f047b583b08a1b0f041d889e31b56033c59487d6889b0f041d8848d19ee33cc6498c7b0922316a1e0cc9507620b0c5fb83ef07fa100464c871f0782324c4df88a510c6113416d8d190c063ada226c75b07610f0634b82ed17d90ec65a783e917790e9604895e903ca400a161c7350ef60b0a1a1c3eb15b10b0e0ac943081ef451c12985a5075a07dc07b8f6b01510ae6390871d18050ab6792934e851b17e43a6828d01fa0ae465082ad00ba237a156c5f90e9a0a3407e82b913190a3614682ad0bf21d3437b82c70e950ae616486f6855b17e42d293b305220b3a146c5f90e9a13ac311938323e64f0a144d19d035604de02b8087233a49b4aa881371b4e3ada141c78d07d243c2140c43d09520ec43c3809682a31454a9e4077855a0a02007c15100ee003c14190c3178e00949d9428383720a0a140c2811b710a0e1e182bd05061894387860f0d590a0e1e1951505720d141609625001e0f0c141870f2a2a1ab2141ceb710aa196c752415182a20f0c787872306c243b400d802d05021b04286924882a30af400f8077001e430c5e395a509d61c34383860f06c20f041d2841702a227cca7f41518aee2f0203bc2bd01f9003e15e80fd077641941e483c705820af403b828315e6054400782c3085d003e15e83c9001e0a2416083c7079201dc21a80f512c60a320a8c2bd058a0b041e383c9077601dc141800f086a2bcc4b18a2b20ca05441a1844b01ea1134146cefb2472282c1a2828d04bd113615e83c90512003a225ca4b086726c4379434392c60d0c144d0c305110d0e77d872d068a0d8414682e380360b8a146c72d1df6093c1208c910865003e1e4828315e601dc1dd83c720ca0b0416282bd15fa10d48328af3001e28ac20d887b068605bc14644339c5e28421a1ce571cc60bdc734428d868610cc14682c31da910ce1618ee086873afc161d56d07b90a0e1dd90650eb501de1e483bb068601dc9338af280ef0f1c1dd8343005a450421483c91456419420d82c1058a0af41418d1b15fa01dc161428387760d0c14183c9177a0af4ad2865b178d01de03b817315f90b0e76a828d1dc10a267598887178d01de6878f4d1eba0a347ab406586e20d741b783c70d5634d403b82c3116a1eec03284d51b361b446514065878e34d4164836300ca12fc42140659a6a0dc41b783c70d5601dc45a83631ade2fd4032824b08961d342d2843301220f5434340658592092c144844d03360192226c24b03562e9c09b813f2a2a427422690c10c452fd61b8836f078e092c3558077116a2fd43ddc24b00561eec7d0846703362e9a69ac8b5078e0dc41b784bb0d571aac95e908e8d5734d476586aa916b22d46ba4d9ba3f238d26bac24b078e13445fa4d6f84960f1c04684cd17eb2fd46d14289830e0a226abc15901211aae06a84e08cf3043433bc57b0b69126e05a84d50bf905661fd83bb02b2126c95e873524ae38ea24dc3bb07f610cc33c92e902b24ebc8228677093519e61dd83fb08620df49d783fb23ee1aac8c04159a5d219e40ac83bb07f610cc9d7849b83ca1d3a0acc3fb077610cc9d7843106fa21f41098da30936132c97482ef06de056409293bb25a934ee12780e29a5b0bf483742cfa85a52e20dac73703690326010875b06a60d8c14d80c9059d345e82286090d1e253a0dac1b517f126d612994ec929314a44444341880226d434b87610c6634544a480cd068210d418c9247210d345650889b5a4c626d2154c69308020dc4b00928f296a0aa466a82f31b29343614d80fc9a17017ca668b1c94cb29943a74a95878650621cbc71f152a0e5a682c2fd1d7129be383870f2aee5502531ca6314dd33e6a0289152845051e349814687e70fccacb41fb83f607dc08b960899eb355c2bd8cf499a33614048868d19a2009447c860b2b7a169c4a74ceda61a49143774cd18d2656d4925860b101e0b9c2338447217a148c963909b19931a4c9668f87058e1d04947854b0602048229cc4010a7226d265cd2c30e1e00f24bdc4ed08c611946da492b85fa1cea189cd650626422247dc88f111a20e4834897a842f085c10c91de8dbb092433e93370db91e56664892b11f61e540bd8cd091f724ac47d8cb899c7409c6718d5c995b0924892449fa556127a62ec2492355314e066922a98a3391c685816f1d551d1e39487469893132436e4c478d1e2fb2621c5a30bf930e67d384bd1f5d30b60b3906e980304c442986a107ed2ff638692e509e126262d690d51d8122e616d935688df0e044c444178e5e105c45c841508de038a122c6930c160914abc4bfb89ae4bd407143318cb60cc25f9c09113f92fbe34994b50c162f7a5f6c60b00152fae04a8be988b6203a5f3c71d25bd2f8e2ee928727452f86350919697bf)) (q (ReplayFast.packedGroup 6 0x6dc0e781d71bb649b47e241b789860c1426e80350bb217ac11b82051f5d052e001867b1cb504fe7d382290006396c78d810d03a207fc09f81d50f821ed40db814b1f8907561148fa7027e348c07680031cb63c6c0ff81d1098600d41828237032f176426e413f9e36130c00183052baa13747d785f1027e376c02581f5014d053622480511abd052e2bc907881c3130c2ec808d060a052c7a785f704262ec47d6831f01c208441078fa31d8a047420591b9030903867d6807f0986023418280e101d63e6c05a8d4508e63e94ae8891481c312f403380e10f35052e03f84bd00ce000c72d8035060a081407481d723f608dc18f87c31b5a446c10d82a31d8904fe0018e5b0bb200d40ea813f1f5a17dc7a783bf0f821ed48df413f8006396c08684bd0b6a03862bc907901cd0046182808b1a6e3ebc0018e5b006a00442648f4f03ba03c41028f1b03a215ec11b960f1039010eaed8ec4806f4a3c16495a480070c1401b800301c20a0201bc0371f4a010c7d6800304861204691804d1c0e0532073c4731f4900de01b851701cd00de01b8fa7008604de7d6810988f23ec2073d5ab0006272a01bcfab098a0c1401b40e1822a3b1408b8f1b040e04240218fad0486176401a815522361f0c1df8f4f032e1134691404384863eac2f58043000615b429889310291010e12180431f4a15b40018b9480870c1435e8fbb1a45000e07080031bb607b412185a50c02010c1d28fa481c3010c7d2814b0006376c0298243060a038426280a90dae137a070cfa700863e9419a82648087000c6ed81ed1e9e079c78d81ff00a6073c12183051f56010c07081371a4503867d385d9006a03b411b87c30f8a1e040708f851db211ec7cd8fad209a494a070d551061e0c2c1898f9b1f3230e444d40039f56000c6918243060a1644021c5a5098a00de47c84de80073eac0218fa5233a04fc00186251f4d000e0218fa5006e3b140e780350486176407381971e9e129c3e1911b0f7e0804031919d027e0c141e084bf00fe16940aa800323a20bd4ad5844911f23ea426f84b701c213243c88377049b3ecc1938f9a81cf03a47d58f4f049a4672021c04301ce03a469181971e9d010e0218fad074b0c1435e814b8d56348a021c45b0486010c76284811a46381c0a540438086073c1d2878d08e6025c7d38fab09523ea49fe8549098a090c182899f09bd0e960e782430bb200d485087c523ca129c78d81e11e9d061e26a80e282970454026818702950a069268dda84873eac1408243066a0c149018fc484870a047d28fad074a3eac182824325063eb44a681872a6e3eb418292032abd0a061db8243060a0a041f0856f1f56136c26e880b004a22c21f0c243076e54f21e0c19b03390a067d683c11a460a0423d8fa687830a0402d830500f6061c2a195371f550ede12190bc85031894121cfab060a090c7d292030d760cd47e2426588e63eb2121c305240614541808c5309ba36b426490451f621d2c3288a3305fa002a0c2c47b1a4500de0c3919c806b0c140b583c11e9e3eac01a8d2304863eb451b817d042a396c0c28735006e099486f894d09da25e4892403787823d3c7d58243006a348c51b8fad02fa396c0c28735060a05ac08a89cd0a42073c28c8cbf0bde3ebc78d83b71bb600dc07393df2a7a3e9414083e11f5114862fa85ef09da25e447c86b28a333d64659424387823d3c7d585f7224a00d46918fab098a164208dc5f7048500d67d583c11e9e05ac182919d006a0cd42fb811b0487090c65d8576848717dc60987450e1233f208dc5f70602097a01acfab02d646741e08f4f0a3217d401a82430a42013408d4243806a14647d68fab02d6473472d85611e5a252a01ac3c11e9e3eac28c8fad02d646747d2830504861ab472d81711d8a58c403d8019003a05a435d907d098a34e401a94a68d773eb42398fa68a333eac0b586bb239a396a08dc149028a046c28c46bb9f5a3eac0b5919d1f4a0f047a78305025205c47629093178a1aec5858fa88d773eb41db8ddb02d612a4482928318990ede1e08f4f076e07b472d8fab236a348c0be8fad0ee216421dbcfab07823d3c0b58305236a348c1db825f0bee3eb451b817d0d76396a1dbd1b51a460f047a78215076e3b12360c56502910ede0b783b71cb51aee02981ed215d0f060b583050782348c35d8ec502da1b0235dcfb102d60f0469183050d7605ac1e08d23060a3eb40bd86c19116396a35dc531033a3e9c23a8fa48d5b05ac182888a878308a403883c08d0f15e49824305860a3eaa207c1d722220b82182c0f901fe376c691840f245e03fc69181031e9e03e46ed81051f3611347d683051cb617e43438fa50d57120c7d846878a2a189622395aa8bf3348c2c8cfa70a1b11f47d8444d890a3ec2182c77f0f120c14878440f81fe348c0818f4f078305fc7d6859102d605e472d8531022a05447e243b18a523eba1d2c4811a450e461ea8f9886d711ec7d64359881e017a093d093024d0d0eabd8c6c8347068c130400b970a2ef40058342818710041b582912b7613246bc956301f22af2005c00b0186100401240c38762002cadd83590762002c1b580c319260bb435d8d9481870d6400583b12bd20dac5de86630686451c12080c3074a0f721acc00b05220ec2005cbbd00160d0a07bc69105da562467b8d0123de) (q (ReplayFast.packedGroup 6 0x9e409b84fd29de12c209bc0fd00b201547c584b0826703f414e849d12ba182c1c18d66823b182c01e8297053e588424e8032823713a447d410d81fa0a6c2588443021234346d7410981fa168c9008e0681d30f9c54b40e7a52212c2070c73f09e6059c5b640d780a6045c0f38144818b0fbc1f88b8b143102ce3048f5314363adc7c740a99622287204ecf8f1435025e302807b80422892033c0a30631018e3928ef327061d1467088888097012c6cc8c1707924ec459687450e0e3ada025cc692762343459640498092366460b404998d24ec45968ad51d0a31940b38c670092537c6354049a7622cb44d68f0b080a38f43978b9707d62aec1be8c771dbe0fcc6d540478b424ac2021c503068a0aea01fcd390b7633641a38762806b3c7c8f540118e320ae2001c0031a4600d40088f4f1f623eac24287711f59000e7d5803500223d3c3b88035098a00447a78003027e014422384671db6449201cc3e9155500d60088f4f00063e9c01c80351f5617e403d818b233a046a01acfab00723e9c0088f4f007e17dc2f785f51f5a3ebc02180350316061201ac0a91f52000c72d80352ada4b2c92b8f1b0af6067a021c0111e9e00fc2f7830500720854021825d22ea000c2fb87470bea396c9e192cb17e21cd4464885312960fbc2018ed7185a194c600404382c200e201fc0111e9e00e410a8fa7060a424c12f8d23031e0daa01cc5f90072000c72d8ec5021602a47d48fa7087e12dc03380111e9e021402487a5103e1e2424a84970af2198c0218faf0af63c6c02381cf03c6376c01f809701d602743b58f9b05ea09a416e91691f31011e0088f4f0426073400c9091026d010e7d380a91f5210fc25b8ec50072010c23580490f4a207c24b86050cc612542bc87ab0fa21e2431585f900223d3c1828219008e2ae47cc80b300c602f47d1804b1e360296a4d81cc80970cac20d86990c5600447a780a91f52000c72d8035040e15f48e392ff07ea1c841c68ddb0ea2215c02580a501ae110205ec4d50eba558a059c1cf017a02cc78d40bd839e00447a780031cb602240f184091bb63e6c01f80eb012d02ce01a9108808f3e9c0548fa9087e12dc76280390086011c235406380223d3c84f8faa809302a47d48fa71d8a00e4021843f096e11ac0018e5b021600d4182827323ca56847d78f1b1f46022469b804794663ec2021c0031cb6042c0548fa9087e12dc01a8305101a204440f90a1092e09cc8f295a11f5e3c6c7d180891a6e0f547db403981523ea47d38fab00723e942548ddb1f8a00447a7804b04ce099201ccfab1f4e00447a783050a1a348c8e18543002717bca9b40119f56012401c8fa501ce02a47d480031cb600446ed84a90f3a1e2c88d80b300863e9a008c01101663e9a008c049002202a47d480391f4a10f40018e5b008e039c25c8205010a00d429880431d8a4284031810b018a004c47a80ed1f36042469140b3807204747d240499f5a00e40994011807200447628049016614c47e240b39a463e942408fac8093004476280031cb601240868f1b0436065a024c0111d8a03847cd82c91f0a02f405980391f4a039c10280a91f52000c72d8035060a03a47cc88f1065a09b47d18fb30092470433087c50112021c2ec8ce5046d03a60088ec501c23e6c18f80391f4a022c0748fb306663e8c11088711f4e047623a8fb081d302a47d480e70972000c72d80b50cc2086c2ec8f1b03a219da070c305064a0c841938fa31f323ecc04591c0802302f40548fa900723e9421e80031cb6011c0738205010a00d408582e1240a03a469180e11bb604247cd832100223e64168830b19a244ba084c04b05923e141368de11f3100460548fa9060a0c9419083271f463e647d98011099256a2074d0a10f06052a01cc0391d8a000c72d82e122361f0c084803501d202cc25385d9060a03846ed955109b613741b384c9049903a607380391d8a000c72d810b01523ea425c82050452021401a910b11ea03a40768f9b1bb6348c0259551051241341b38ab0807302a47d480e70972081404280031cb600d408e8d23007203b40a68f1b043645b40cbc089060a0c7c07184c91f660ccc19683911f45053669180031cb602a47d48ac301cd047608480a91f52039c25c80031cb646740c98fad0bb6047433c8f1a823b467402880e70b5602a4044821b023a05347d384470066190ca8a414da33a064c09b41098006396c0e781d724da376a073c10901ce04fe7d681339f4a11fc7d841099f5e3eac0738fad0452000c0998d23233a06ac29d81091f4d04ce073844d1f59039e7d58faf060a574a054c133015204fc1d840a981ce3d3c7d580a9026504fe0738f4f040a04fc6ed80031cb63eac26180e9026600d418285311d8a065c207413f9f56039c7a78133060a130c054844f0a92577409f920281cf04cc7d584c30c8101ee7d68305031601ec02880e68267123409980031f5a0c147d5814d1f4a11cc7d3844f0996152426f84dd027f4d4c96241339f523eac7d68d23026612047d241338986000c2249079122a4b6c09993530c16253a099c3052b99010e0018e5b006a14c402140e18006396c08581d7007e00d417087a521421e7c141813281533e9c2618305027e06dc69195d509be13747d780e11bb6012c05486d711a506de0018e5b00e203b40a587830f8a) (ReplayFast.packedGroup 6 0x1ec51580c51452065e0cb81b6812f0f9404b407b945a0314514807b140e0f949a48a1a818b03140d8805101523aa440785232136182c17390bd08ce111c66441b1945603f401289f707da06c2062c0c5145a06f40e881b9004907460e881b91455074638b92b713ee123c2ee85ad03a102a60eb80a91459075e50f8095144628740eb8b211441075e34993251f2e204c50d40a98152288434981d7140e07fe11a89fe83af0fb499289f68153288c50f85ad01510746a578a20837b15340de909b145506f62ad80c580a2288a04bca07144a23f404a80970d364e9c2488a21046a06f203dc07b03a2286c0eb83ef018a0fc404a8a192a2e2a541be887710ea2d24512407b8cb601ea0ebc7db00f507467a9920b144a0fbc5ee41bd91763e5c4408a1b1a1a28ac7a983c9241628946d983ef0cb61f6c51641b781fa0a6c44041978cbe06dc44a87750dca1a640cb41b78cbe245c54d81b5075245345164197943a197c07e86e9036e286c0cb80950d36545c5128f4b145906de1a681b18536281a0cbc65f039e22dc20d8aed036a288c3698916831f2bb412994e10129062e8ce91ed0c5102ae31486210c1a3c72028c693258a0142021d333008501460dd81970316063c0db805122f202ac0cb869300a21bbc0de81b1031e06dc8bc818b0bfa168c4a581491d0d06f6a6e82ac80a336140c58051032e02ae11380ab197a12441f58b9081570fac5d540518d26065c67c818b036201440db818f015608040a4894b198902ae349819719f2062c0d881b7031e02ac100814912963912055c197036e06c40c580ab0d2633e40de81d1031e05e40bf82010292494c74441d194d2291452d8a03145629b4241848520862094410882f10c21aa4a128a53001626e431f41bd81561a4c0cb8cf9290206f4241847d1fee289c7fe41bd8156007c26c81b1043606dc0c7819709ae520420340ab831e1a4c0cb8cf903a23de40288d7b1b0a13640c581b113fe02ac70981bd02f205fc74586c120b107466c2805103ae063c0cb81b103160844349822703a207fc66641d19a1e04a40e88941277633fa0ebc1970362062c1088051036e063c0eb812902f225047c18d852776089c789812b2c15075e6c2818f046e39340d881b703ad08de0cb81b1031608440bf8d8511f2168c2f881491d29089e56d8acb09222ada10dc417079d08467328a6883af08040a4418b81fa0a6c0cb81b703ae062c0f6d40300bd062e07e8693032e075c0db818b28a9075e0d88693004a07fc0eb8ee300a2065c17e81b1036e063c0f6894104221a4c01293bb01fa086ca228620843742f40b48371033d08460c782018b461e620f6c025036222020ebc02503621a4c0eb860903ce550c0a281ec83af3b8c349819700a24b446e483bb06e6075c06e8bfa83ff27940a441ed9db6089a0d8c56d0d2606c40f381b7003a182467693c283cf55bc31141b18d26079c31081b7031e17ec2d1846700565454ac788350b4a065c2ff8051053625640c281a903624eec22e82110de1079e0db818f0bf6168c349958f00a21834304861d19da18e2028c1b7031e1a4c0f681e70c4613ac387870700a249242d185730bf5079e34982c90dee1364a5a81970536061407981ed05964b8c3789467057e063c6c28e1f03fe08040d593bb0006158c0f382fd00be3f647f08e011b060e2c3ea41e7a776079c108d1c107b908060f681b7031e07fc2fd85a31b0a336c4ac8a79269d07fe34982c924a61bda0f6c1b7031e1a4c674862309d61834028919d1886119a0dbc693036e422494741b78376170401289ff036d079e00f892f120227ac4d28acd138d078e3068626831f1a4c84586931c96063c3a741d781a6035436f41d5853650520deca452c2a280a0dbc3712829065e3058693032e06dcaab90450dd63aa431082c908ba347c25d41b7832e587c0db859d197e07245ea8db0836f3ab426b86b91c95065e3058885032e267c75641979e2a065c34992c70376182cb0f8689208a0bbc0de823b11d64a3c7548621259a01744ac81d50eda06dc1238245079d06de0cf81b683ab170c3cb919d02be42120dbc76d079e15b40af81a8833f0ffc21a4197ac3e2fba0c7c5f30bd20a320c5c279030b0bcc8b491f0829b33bc1ef414b8d260dc4532413f8d92572a099d0a70c810436931809481d304b40958b6281cf43d444581f281c3343407380950d1e043409984b1258e3674070888f105a2fa453e40e7821a039c6ce866305fa1cfc447883901d22ecc5ce8133175213a45c78b8d2a1216145e440e9821a039c6ce866305fa1cfc447883900be0df45d9813317522e749d58bc9171e3a6ca6a40e781ce2dfc42a8697258e03a2073c0e70b4a2a5c33182fd02662e34a3f8bc90e2e03f40868b9d175213a44ae873b26aa12c44478a29052e0a7c41c88630afe50942d58bbb0c121cc412b846d09ee4f12073c66305fa04cc5c6947f17921c5c5c7810d173a2ea427480e704a61cec447882d107215fc3c285ab026f15343e9413382662ecc2ce80e70266468c5d94133826603f42ec829b1b5d04ce07e829b026e04cc5e487170d1e04345ce80fd12ba04fc9628bb3029616ac45094bb09620fbc11485a1195608e4572414b89ea4ab4258413f821a2e746ce85590b3a16e40e28a28826f343442a413381fa257408e8133241a))))) (q (q (q (ReplayFast.packedGroup 6 0xc8446d831f080225841f588ad11fd0c7e0ef82dd061e2584042808103be0b7418789c5063e26dc938883f115627c4192832111b6090c4bb871f0eaa1a64ace83ef07d623fc12582ef2b1257a44f492ed13d90c960ef82dd061e27142d585ad1fce27c2190c1df05ba0c3c4e2896106420c7c4db4321825e154c959431f85ba077c187896107d623fc24382ee861f38cc187831f010a02041908583256a16ac15c85670e4e18cc4dd43218572021403f883d104e159c257899a863f0c7c49f82b90a9a02140409510863f02140409271107620bc15c854d26e231d418f430f9c660ae42a68947119a159c4d4812f133a021403f832085bb077c4e989bd057215342b38e33001e012c468812f2565077e18781df05ba19bc9928e3311650b761f582dc863f117c46242dd9c66025a0efc2b90a9a020403f831f0cde4c9416e8325045e04b40ef87bd105e57ac1f5845f127d0c96042807f11c623b4097832188be142c57c84ac85bb0b74007431f863e19bc88c431f928619bc1f5932511dd06de284808100fe020c0db831f1b7a37646ee858d0c5a37920dbc5090626020403f80831b9637bc2c681b6863f01fc31786311c1619fc52b4313810a01fc7028dde861f0c3c4f482e111fe16847de809106260c6680189ec862727c417289a2861f258417088ff00fa32ac0e383e9125a0bb44b892c30ffa01541c1430592c20bbe1f4892c85cb021403f80831e010b861f5896085bb0fac47b42678cde4c9212fc3bb04cd040e0b580511b92511c1ff92af0206097c172814a85a3005c4ef42b387ce238a14bc08b011a034c06a88728507358c628425581ea159c78740f59a1a121c07a93b30e5a3f9c20085cb0baa174ca6387e506d2296412a932681eb4ecc1d48363264e478412f80f506a507be01983831e1905966ac900508ee3fea055c37d08a221ac276885f170d01e634b829b0b5e01e40b2891d0c5101e634b829b0b5e0a5c1688465123a11bc03c83d50386308a03cc0ab0e6a0df434b84ed0c6a474c307828305360cdc14b82d1077616bc48e846f08ca07bc2b2860d1b8e08c453783b91d7a139403c926d13fe08b493580cf1efa0acc49e42d186fa13b431a829b03de1a5c2d780ab1b8e22bc1dd93b2852f0df48e983370a264a42141c1610ad20cda055c6970506006414d85af08ca02aa141c697053616bc1be91d30c1a13b431a863d02ca29ec96992910b4e144c61183d508dd009e013814484f31a14502868884630df430591d2845b08b41184027804e2e5453d84f9070218d2013c02d004e00bc0a090bc817b1cbc4058bb90d2652746d08db103a21bc466a8279269e13ac055870f02ca02f41d94279a93a09e44058bb91b624a3c07c869319aa52d4141818529210a0e75e82970c3a2f7a05ec0bd1b2d008e0118090806b0a0c39688c7006a1b3c52c42bb95062bca0c3c219030d0ae61e49282855b117c5eb40e993f203a454f812f150d049627a8124855755b48f381691d0207ca151cef51ad205cc7b84217842e581a148c69527fd0a363058ca717da19f41a142898e9a52520a6c1c702990a0e06780d50d9a00d2140c5a516d509e64058bb9082a038a139c1670e7509b64fa809084d3198c682426782b25462009c1030025081e3048ea28313081c0c4426581c22f1a12ec731091509363088618837b0a6c0de42478252192a122c1672299090e1de853c847727fc11cc29b0c35030e01095bb0522132474f9125018657a211bc6051d91086e007821a80d71c647f4400f80d6003c113c3630eb60a6cab8421182de3c1a0a7cb1f279e2b5c04a400f801e2ebc010806a801f053c0358211001e2ed432c82fd1a122eca007c14f04224d44315806b162e003c113925d05361a5c1b386748423053c315806b0422089e32d8bb2842323f434b83672ae624920a7c211176e18ac5bc8227176608e49c8928116ce08dc1be809525e2218c43b841d029d08e64548775114a218c1088bb7044e2ecc350862b00d61a5c11c80950c0a19b42d8814e847323f4035423780d60fbc5c54227842201ac34a892506ce1bdc26486468423089c10d872304222ecc03586950c56499c1b0829b11960d9c5a08674844f4ccc10dc06b1a1a2ed2108c06b16f22e2447e806b012a181434d93a709222e8c11a935883db1c8c52f406b991a01ac5da83c900d63e1c5da406b8ee607b45d98cd100d507b610881ed175e1c6432c873b111e20b4347880f08b6492c99281b51fa107b6108821b03da203a10dc211152232320f6c1ed042302443b941ed8ee62edc38b8737042207b4ae842118422116c5db8737004a2ecc38b81b51cd6206c5d784690e624c62108c60b0d1e2edc38b87370d0607b60128699176606d4a5641d7a9d210d410c8e2a83a311c4513860d269d06f615589fe829f4a2c373403f8b76053c65b8cd303da344c01f8cd3276500fe0de814f0e563b4421d803f266106f60de859d1da22aca0ded503029e1824395835f1a3a05220a7ced10b3a2acc277814e836f2bdc70e41b19e3a03f20cbc455151104ae7bb8f6f08ee343a062ce2f1a4102ce0958ad281530fa450a409d942a0fa404bc097145202a451580fd00f60a6c154809c815301ec04b8a2900a2098c0dc80a8812f025c0cb80b31455025e0cb8a2b00f64d441e48a1b143a289432d809680f7) (ReplayFast.packedGroup 6 0x20e403f807d023a07ba03fc00100fe03f403583e50536248a03fc081000201ac20d805f010a01fc041886510d222444148245095e269a0c2c5551375020e000806b0836017c0f480850106081a040c0810a12061444788630002020c0f28b1d03d507960f280850106279c103c6050ce10796000806b083602f605e805e81030614447800100d6106c02f81e529aa0004035841b00be0df497b84e71072020404282070b56163c2c382dc840f0004035841b2802017a0f2c00100d6106c1ac41df87c601aa0dbc1e500d50616000806b0836017c17e82730e7e1c64284818506fa33ac000885d132d0616000806b0836522402f40ad8cba1422035c0ad00d6256c0008d0d1ecd01ae03581df00023724b008d0d051a061417e81671b1e1ad483c90832aa21424afa8312830b077c6e480011a1a0a34b00808500fe020c6b28def0382384a056c001040e4a6c00087190a121c5c38d86fb00d6077c0408085010602b44b6897d1d6a10042d58efb0b0e1a6436382fd0df225ca056c0010e32142471181de80d700040db8185040e01f403589750e360ae496280ad139e142407e86090e7a0a5414e86210aa2095c23189b285730004347892a815b00040db818500d625d438d82070cba1cea035c001040e02b40358508815b00040db820700fa13d4398802101fa182414e8db5108a0af4056890707da239c6559486815b0004042807f0e361cec17e8cab093a02b46fd41b7840e077c00081670e761c647118508830b061474281de830b077c3499325000201fc0418d0d1b9252d40db82b9030a389c6f742b9840e00040ef83710d6a33545e841b7ac0237240008d0d0d260bf47598d8f0c161ad4afa8d1f2aa214240db831284db01441368024851b03f400040c380a2030a0f7c081010a07ba0f5c823010a01fc0f5426785da0a32103c0011a1a081c447882313b2243a103c3e9111e208c042807f095e24fa0f7c94324e2251a0f5c4af134107a61b683930a11077e49d8ff503de07ac0ef8993000202140418207111e2234431906904ce2664960898f17160fbc616928103d1099e103888f107207ac0ef8993000201f4040808506fa2d5ca488d27131e342c17589850a1249c44c08bfd25ed081e00081eb02ce01f439f82450a9a26641408079130e15444c041eb92763fd4000805f24c60fac47441df80a2261c0f588e9040e077c44788390002017c0f588e901020214048837d26fa260407e9271053e364c4c241df80020bf40ef873f117e15448688980840f24ec0f588e924c63fd20efc0010abe41dc39f816712cd0006103800103be4fd2103c3eb03be00049f941ef91d207ae1f5893a83d32b5c2844001800225840ef800107c62652000c1df05de00020f2c3e3008f0f9448140018002011c1f28ff51205011e000890907d224ea006c3e512650006a2182670002079400687230ece42c424f82ed008e0f4c3fe400d83ca07a4133800103d600340f787fd07a6081c251849f157a1ca495d4207800201fc04184c31bd507be1ea82ed03e6092425141eb8002099c0f281eb008e129425180df0fb1011e03e8abd05da56243fe84cf008d07ae040807f01062d143bb82ed1b7d0796000807f03d200141338085010637a45cd83d505da380c15c81e50492374c0f781eb1c22081c20f88be83d7021403f87531c2a132470641e5800201fc0428b9b010637a41ea8e03037e0bb4133807d0bae07ac708900306b607bc0f28df11ba610844c285ad130d0ae65cd8081010a01fc04191df219a16ac34c866f0e9e07946e98207119a231495c88d4840f021403f816d02f636dc2968e0e83d701fc04280831bd2476c2eb8e151c221d4c10341e983d600045cd81e9057107ae133800103d6037c26683050fb21292182c07d05da2c3c30b87fc83d701f42518abd05da1ff4023c1bf1be9000602381eb0142028c17a80af0012000405c807d0102021404182e5060a42c4794830d06160c249238f171e623c4414787cb0fce108c1a743058142028c2d085d1264a255418685cf07ba104407142e5a5860bb41c283dd08260312023c1eb008e0cf434a80a3010202140419263284e3ca4185958e85bb0f8c4a341ef85ba2662023c04703de081e04080851392269c4ec848710424d144dd41ef83d6011c0f78207130e0f8c00742078102020c10382ed09b63caa103c085060a26748aa89a083df020404289cf132627bc4e192b50b5a20fc45590c512ea0df498a83df07de0c2c3ac82070a11011e0f58047132627bc0f783ef07e24c544ba41ef8b42136c05080a3010202140418f411e563cec19f8955099a08940e940478146168403e804712aa1ecc22b85ab03de13eca54830f12fe263c1728998861f0b740428083061e26844b5871f07e24bca187c9d905ca20849ad8972860b0204042807f095e0b94410956b13810936126803c85bb0f8c4b241eb83d60ae6337874e83bf077c17781df05ba0ae42ba854d060a0c3c7aa809711c61d3c096859d2566251a187c2b90aea153433792c5061e22cc9f788cc861f04bc95983eb11e50c160ef82dd057215c49f8894285df19bc96342e1825a025a16ec2dd05c223fa16ec1df060a0b74a9189e885bb0c1416e83ef03be1694042808308020fec4f889770e3e4bcc18c42dd92c2077c8a3836305dd077e0ef82dd061e)) (q (ReplayFast.packedGroup 6 0x42fc85d83850d1e1d3c2d48d9f101d037639684010ec23d6c31994c71f7a03dc2e387e51696038c85f825b1db9020620082530b4a3b2c8a380dd0b8a0202032c065196103766dd8434808708ec028804304c6204c644404381ba051c0bf80430b92048206ec17f00861a4c291818501ba4b420c2c043047601442918c8882ff010c34991c512923cba0a3c04300a21a4c74b41218086051c29180510d2613746d495748107124c041404380a2010c1b88f87058e08ec8288c88810b09248cf404380a21a4c37b82d521364ccc34994b50de2010c40382d3053a1a4c37b94b50de2132411d805118a6551c0638121010a48340bf8fb903a255220bfc56723fd02162649031010904860e0869e80871a4c48c909b0d261bdca5a8051008605fcb0f860b05ce1d046d2802f180e0c04090937e80870b5c02182d882ff1a4c37b86f1099208ec0288c53023a1b7a02bcd8702fe061200bc02b0186499c0ad8057002e1a5c6f6802111961e3c1b3829b05d20c740f486f5073907a6263827524d900ae3878eb6802f022c00b802b01a6276c0f2405783d2499c34b837d13b60ed4304860d11960d9c14d831d00ae1034aac936c83d3056c93380c30d2e008446583671d6e0a6c38687070c1a0c5c18e955905d2015c2a585ed1ee907966dc870f0e16369429580d10831056e34b81ff1d6e1c3c383860d10fa056c0f281e90ec6104c698835b251e03e492c41e990fa400c34b926700a237b4683835b251e09542f385a9063a0a7c6c841e58de21d8428d875e802b320c10d8bbb1d4a513c6ab8b6903ca025c2af9077112e214400a82290bc500566ab8c5903d2086c4a88b7d00290796a278ea51aae31646418bbb12a2092c0f281e9974a086c76e9151177d07962d08cab03e206c20dec1bd03d230620c7d333031d06f60c781bd2666307a0dec1e51842063c0de8c1d0ffe01ea0f2c1e5183e3434a7d41e5837a18ac0c781ed29f5063e5e781e918321c840de8c1d03ca30845f085ab03d6012c2d68c151a7e063a0f5c1eb0376307a0f2c1bd183a30140f48c190cb64904a818c1529f6079475b8c1b0c06315a0f5c05f03ca53ea0f4c0210cad02f605b80bc83cb498c92041bd837a53ea0c7caa716e90586302858882b71b0c6a3923e823b02dc154811c806f1a4c311805105920b5401b40b7ab7a502435b934281630144070946f031e293a03dc16704e61c648a6815b00f202dc1d4807b1d4e2d4203dc15b016e0ea40b3873f0a9a453403d8079126a02c44fe407b82b602dc1d4807902ce1cfc8a6807b21a227f203dc3e90ac201ea05bc15b016e1824a6040b7816e059c39f82730e3245342ad8c86816f05840ad8079016d05860b3873f04e61c640b0855b0ac23b3c52e416182b601e4868941482b7059c39f816102b611820b0d48902c106be2ad804a82c3056c139871902ce45340d78c3b07c605820d7c1670e7e45341aa8a5482c3059c73e415b84e61c640ad81af02c207ac0f484050f5a10e40f283e9124107a60ad81e883d7056c0b3873f229a1cdc43794d2835f056c0b3873f229a1cdc5318b2b07d221bc420415b82ce4534104873f14aa059c39f854d04e61c5412c83bd02c212fc79381af009a056c0d782bf01f907a60b3873f229a439a0f2c16713ae1cfa052c72d1fce42fc2008fbd01221f942ea81cd28c202920efc70f1d450006000910a836f000487c41a7800243ea0cacb0d034e01220c2c17d1c9905d62d081c7191e498c46c86970eb60d4c14d82eb01462a4c3134155843a087c8ef411d80a2322207bc401136902ee1f1820a817304bc78c40478802011c66f80f6816f52246ab8a76816b008c6c840af975a02bc64083e91a1a2cfa057c727175a43bc9e940ad889e023448a95ab00b61e4c5e18ea8810b021422390a51b4902ae0ca9141023e552a054c39f023e44ea04ec1952ad902164079278810734ac6b986371b1502063b280b50bf901fe1ff81bf033e07d40fb8df307b901f61328dff18e201fc024812f00f901fe2b687d280fb1f4c132807d17fe0dec129820118e21534a3f91a3193e31fc38f84e91d823184418882b07d2117c413876f16b212ac8218603091a00f464d407d87f6094c21a826507d20d8c5ac406b95ba2b6c34e8ade8093025c02483e907d628542438a028093025c5ed809d14a601ac530804914d208d452d8b21148901ae04e8697012e4b1c5ed4049812e2f6c04b92630151011e200853905da3facac480a107ba087c717400d88520982004c149000f187c9bc400180d60f940008081111e001c13987190a12059c39f824500fe00244998a3f0ab6246a004c00d00020204447800704e61c64284807f147e0022006c0010102223c00381670e7e091403c8184801300040038081111e059c39f855b0aaa09cc38c85090e6e3b3c0558048800f02044478001000e002438d929a800f001c004c08300d5001e04088a5111e1fdc03f800100d61c6c39d800d07e24f3c34c80070c5e4fa45268046800f0204447806b000213cc40287f700fe198c0578009000e02ec05b80b90d5e21b4401911b227e1fac153839502aa05d44d78424801b0004040888f0e361cec056806b00fe106c00689ef19be2152006c07f00d601f434682a50f520032041c3e3126d02060db81df010201ac24382b2810306dc146806b07c6) (q (ReplayFast.packedGroup 6 0xab450b4109809e021c07e810d0e6e099439f888f10460a6c084811b15ea2e4c5b8845f09661c6c09e411b821a1cdc132811b024f4e4c04a411b8d1e182c39b810d04ca1cfc44a8775009e253c681904482131cdc08682650e7e22543ba804f010e2d8c5d0871b2a2e52b419880950d32345c5cc40c58236003a058c45f095502be07e829b00be1a3c3058737079e013c05880c50aee079c40791ff015d031602f868f258e5052058c04f01fa43d451880b1282a16940fd40b1809e1cdc08683cf035e15dc80c865f10a9013e07e818f0536505405880fd009e28c41658e9c809f042407e80b10592013c0c780dd028e587c305868f09e2031440795911b3e05040ea85690d1e182cb0f804f25b609e4218843707060f54093414785fa017c08481e881bb0a5407e40b181ba3dfc05840dd81fa0a6c0d8818f14fe02c4b0f80fd053a0a54278810d0362063ca0a84b10836037432f889d13fa527c93a85ab001e205c467859f0396352a058c1b1031e03f408681470536042453f82fd016212c20d8c1dd03aa06c40f541ed82ba14fc59d41eb85fa07a608684db078e40520d8c1d501fa06c4231961f078e588c78e41d581fa063c0ea41dd8b4603f490081b19c0e043426d85691319063e2218d0d21a203f417e814700be063c0d88095012e158439f88950eea4e4c8b986e90dca2efc1a486990c122fcc89a82bd2a1506c607e82fd051606c438d873b111e1fbc9ec81291db602420d8c18f00be0bf40a383e9192e0c420c7c10d0e6e09941438737021a099407e828b05fa051ca78873b111e1fbc9ec8d5b1b5d053e2aa845282972fcca6792f119050436686810d0e6e0474771410d8d260dc40289547018e052c028811d0e6e009405d8a7f0d264b446e484c9224a221c4fe86931d6253b205dc69300a24b446e484c90cd102c65f99393299d0056305961f21fa527c73588950b5616b43ba800f0dca0adc34c85352aba095c00a40af930653e423c84851a9d00b6347827711ad003e016800f01622ddc47e9474805b02c4007802d008630a405d8c25021a2ddc0d88a350cb6159c0c78c2722e602bc43b410da13600b205dc0b1001e00843a440b1805a1c9c877802c815f003c416950d17ad003e1f1802d00862ea405880bb029e02bc128800f0362025c78782330aba159c2f1884f0eea0f94574869700c62e94036810c8363510c016414f805a510c1f1802d012e06ec1f1802d001e15741198043175202c45b287510bc60f944248ae920d21a5c9e7814f016e2d4a058d3330059023e34e8094805b023c68680b107d200b4a4740b1a8de00b604780b12c3e077401680310361077604780bb03ba03740128ba901622bb430580a12c3e02bc38b81b50cbe1cf47358895174a1dd412b86cb0dc9077604781dd0cbe02c404780bb1a1a0fa44898aed166e077406e80af0836069e38b914d111a41a4351889710a2156c58c87fb074e178c35285b301e2069a0eec08f01ba02ec6868025202d02c604780bb1a1a03740588025271902c60478d0d011e0bf406e80af0176024464b80b129c253620ebc3c71e6e44d20e8c3630241023e59e8c550176498c00b8c7d18fe30ac14d8353011a023c43488290966116c99040c9878e032205dc0bb07d60f9c5bb8a4f044e34345d540bb949e2a3c05d81d1044e2b2a0e8ca4f03a223f456341d1949e074411d8ac9151e02ec06e80af15421c6c33182fd047d074654780bb02b24d2c5638acb01ba02bc527807b111a41a4447886306fa4bc40108ac507d62e920e6c6591029070607f8cb4837f08940ee8a6a830f1924403803108e102f6304872512f502de9318266811b00843ad88b90015021e06e80bd010e4e7405b808d010e03745578d0b1559061663b8d14818b0b2c31140b781ba021c577408d8e5a182404686c706963a0c82293bf089e0bc40508256811b061406e80211911021e0468187030a02dc04380dd028e03f485d829d018a00bc0df8d8d208a1a640d788550cbe3bb439f41bf830e203c0a340c58e5a061c0a380fd2c3e023485d860b053a3692050c29d01f9023607e8187028e02240e181c70e5a3c7440791bb07ae08f2043c14705da1a44043831b157a0d9414c80a11972023417240a185da1a44043831b05322af41b280890189021e04380a101460b94062c1c3037e031205bc187016e051a0c3c18729220bc4a6a81c3293a0df439680fd19e2203a0d7c555035d061e0c280dd1a1a32220c2c1850742061c32f81852912061c0e088950eea340c8b741c1828e28fc39f873b0a9a25bc1404187830e037442a4187830e34440a34187a93a1ac40c2c0dd02ff3434a0a414781ba017a090c047264d03de04882ce814b1c1c385838f05da22645878df4808f03744098401008e092c6fb82ce808f1004a6380a5007e094c12d80470c661d843f28186808f02941298813007e096c8f0870b216e073400c80a706a6011a052c03501ee095405240f7880200d40528df901ee16a494840f79fce00d42008efb298e1cb42158f5b014a333c0eb8340808f0374167403581ee0f2406e8429021e00d41a8824f008e0b3a059c0b3043503de07b836f1f2503deb0f803481c708446c040dd9a1a03f43968401298e18cc3b080dd01c6024466b8edd049e061a071c0fd01ba1cb420087610c66531c7de8b4b216e) (ReplayFast.packedGroup 6 0x1220ffc0010459002e000800a83f700045af41f1800253f20f7c0012b1907ae00082ce83d300044a541538002054a0f3c0010ccd077600094fe83b700049d941d78002332a0eac0011349073600089628397000448041c1800230ca0dac001164d06c60008b90835f000460841ab80022ada0d3c00115a5066e0008adc832700045c0417f80022dba0bac001173d059e0008c3e829f0004599414b80022d62093c001168d04360008b5c8213000449740fd80023112070c00118c503760008c7281b700045e540c580022c1205cc00115bd02c60008af28143000454c408f80022a8a043c001158101ee00080a1001e021c03d8c9d011e0e84645936918be2c442438c6e8143000404389eb02ea023e0008cbd15b5021e000944080f7000404a93ad012a01ec00083e907422d5203dc001012202541f181d1187d017e12981db1ce100e60008bcb011e0992000c001007205fa027d529001d000602f80010462013a02fc05f0002276c027405f8002013c07e8295053a13c402f807b06fa1c4a03dcd0d0002013c03d888d20d2223c43180390e161cbc3998ea503264bc466e405f800203f430e895680730004161804e802b525c6ab40019a1a017c39b80b11ebe00e4043801507160284280941f28c60f1c0008f20807300541c5803881630fa405040878aaa017c04380b105fa2fcc0cd94df021a36ba058c0150e3602841bd873d111a1fd41cd838b01fa0a2c78c812901720fa414e805f0d1e182c06d80b11102283c32580c48163223c41680dd01620f8c1f483eb191a2c2408686d310a903761f483eb1b1e116c09a800f0d1e4c94086865f1501036e00a838b0142021c39b89fd01b651ac01283c701c2000632f800081630f1c000401580be0284043801502ce0fa429a8b0715fe06ac00a816700be257a00ac015016201ec4469069111e218c02f808719120df40488e23029502c600a81590c161a3c06e807b111e20b42aa880f08b604d4282800f09ce253ca779414802b0284a5180fd053a0a5402f808701421cdc05883e910b62c1c57f809104da154400a8b02816314d4050405f82122bb402f80510c99017e0848aed0d1e017c05880a1229a223c1f583e9105a4b1453a87e3001d042602f80b100a2028417e914d112a1dd408488552a2e2c4a084c2fd0e2e014407e828b053a04242d2825329da0fbc9918caf0b5615347e08f1902521da4738410985fa12c4a6f94ce80bf0284043810900be51ac1f49437160d017e043805102120bf405880a107161c6c07e805f0e760a2c44787ef13fa0fa49ec8b5b025e075c50b4109810e2bb44fe40e1810e4ca405040b18142021ca5580b115da1402058c0b1037a097c05881bd01c20f1c01c40e185fa014405881bd0e2e0284280913506920e9c79040dd8162097c0de40b187c6028668680a10a02038404a868f021a12c405892c51516003c32f845f029d02c605080e1021a12c428080dd0e2e086c2a890dd111e208c4168e6b01622a2a070c0a101ba043433182fd229a22543ba95170961037605080871a1a27f2050c0dd15da03740d380e1010e343405082fd032651b45b8871b03ae00e206ec08701422e846868bf304361544686946d02b22dc438d873d111e225c416885101ba003c09a845b1b1e042206ec21b0aa22df406e40a1834e343409380e1035e0244347860b014225140d88ae507060fbc0e68b991f120eba0d8c21b1956003c0da9274835f34340938ae7034e038457680950d3a09a46968349069a0fbc8a381bc824f069c09381af001e34340708aed05fa02548a6869d04d2223c696834910c60fbc20e914716e62b8c17c9074835f049c0d380e1035e16ac94b8aed012906be07080dd012a155486e888d20d21c5c3318269137e0d241f791471986017a093c1a701c2086c2a89277001e06bc2d580dd05fa049a06ec0a101ba0ada0d7c0e1253a086a0d5d0dd112e21442ee92750b56051a0d3c0870f4106862d6804a83370244a674193a86e51b2085c9ab1cb21a74085418f8b26003a0b2c8cf001d051e69f800e82831a7438f8397137e4bcc45288a704de0ca441c88630ff20b7c33583990fbe1bfc88b87dd20e504f6998800e823715a4921410b80f21dec71c40f18c161c4a05ec6970c123bcc0f380bd23fe2222057d325001d01761f181bc800300e402e800103424062000c10d01fa00e402e873f112a206403884892032064c0cd8e7302520b240b581ab202a0afc00181c120363ba47b28fe1097a081408580f10646000202ed019015e013c07e810d023604f402e84db23fe12ea09ec6211272059430686092489046e2b68038815f00e407e810d0d1e187c02f893902ca136c6548f228073013c07e8737015e2a6c14d8038815f013c04380fd0516043439b80af0cbe04f413240af815e013c07e810d0236042209ed4f105363c8405c83e91425046e043828b023653c439c829d0536223c416813d1e420fac22f87e317ae142c0078247140104f662580b91485046e043828b0e7e223c3f7811b027a1c5c0a080b907d20a6c58d41418536238209ecbd9189e4f6c523411b85160a6c39f888d0fea22543ba888f105a208c3f7811b0e2e545c19880b107d22cbc57d871708360dec9ec839b11ca069c576804a8163117c3f180b10932206a08dc73f111e20b404383e9166a)))) (q (q (ReplayFast.packedGroup 6 0x23f4000807a80a354841f5803e8073548401c803f2a4200e41d0818b049e5484024800300be0eec01c83a100a201fc03d8121018616ac24883eb04ee02e4035871f25da165c8ab407f8b56005419d92b10bd210d41f780ad0b8201fa056c3f927b101fe3f687f320d220cc04090d701b901461d080ac807301442e09521017e017c1dd817f016206c42d5800301b601fc8a38aed07de01ec01c887f21ae2294431824f0b7e099c248907505f23fba05fd52103d6017c1dd80032a42170405f914715da01ec1f781cf06f60fa40a581b5021a093c2488140817f0fa406240ad87d6023a03fd52103d5017e25a9521000644d40f595210006017c89a801524fe17bc03f85bf1af101fe1688e6e80bf44d493d81ea8007548403f81b1039a000c02f835d06de0d8c0f5823f257a12fc0e1825f1a6605dc0568d7880ff000c02f835d06de0d8ca9081eb07d21694765823f257a12fc0e1825f00fe06d46978da302ee02b60a884cd01ae373a040c55708be142a001c0030e62017c1b183712a4207ac2d2807f1f8229c465493be80bf54841b1837100060dbc1608427085a531c02f874d0102037c973821f047e07aa040c35d1b46053432884d112d1000e001952106de0dc4056823f01ea020202fd52106c6017a056c36303d5017e96381ea80075484005800306c60dc432d8286800754841b880030b46017c056929503cd02b62d1901d085a159405f405fa52a1102001d52100160d741b8801500be2bb40ac868f0c16203c623814908ba41940018d1f1cda18dc7378c491ce9017e1b8952103ce1104005805f01e60d8c1b8834904761c743aa80ad115103ce1b1952100be16ac09b80f3032904de43b83710692548400a86e700fa052474c40f3aa4201ec1b1837100be0d2411d80f3015b1dd437380ac81e722a430288630cda0b6c41c83631b9a0fbc1f4952107ba07ac0d981b52a36071a02fc35d06c60dc41a4952101b60994079887710f221d4411882d10c62164834928127460fbc2d5805f02ea04dc407807b0c0a097c31d837525e211a4ab6937e826f548400a845b0a1604dc0f5405f86c602c41b785a31c0e116c71481b10dfa017c050419587d2053a079c0db121a0992075c0eb1ccd00560dd8d5b002a07a472481ea80cb089c0c74015825239c41d085a504a601942fe80f90fa601442b581c501e6137cb0b807d00921314264801505562c8c005865b1281019609482530b4a07d410f80651d960eec89a85bf1b450196032812904a616940fa83a11ce255b4a90804901e61e542f5828282ef094c2d281f52a420194ab683a11ce2109c0798194820b36245288cfe81ff06e4013c2810fd205dc3048463003e009c3998d7109da1c4a013c177004255442318281003e081c08280ff051a00cc66080271d9a07aa146c2950561009e14083cf004d081e10381770c12137c26284c90da909de13b8264850f02b4132428189b6081e9be820703d503060248261079e030428a8194804f1594013427f87d602e211dc3e9021905de0dc817709b608ec11e81ea84f3538c62084e284ef0e8413ac3eb033505de0dd800b0cb6014413289e50d2e02b61f4814a804f4674013801f0b1601240568d5508fa400426284472102429476d87e909da05dc060853b022a0eac1e590ed1b8502b68ce8027003e162c02485a3090a11e46a784c5088e42048528edb0fd213b40bb80c10a7604541d580ad06fe063c6a8956d19e905de27687e91db617bc31f837f0755009e2c580490b4640548ce8d5904ea406423d8c0b02fa05dc80285ef1ce63ba42628447214a18fc80d850f022a009c05681e1201e063c2bd8f3884eb46746ac89110b16145402481791ce509ce2618ca484df089c105800e84db15e42d442698af2175a133c5790945098e2bc84a4801f1654007425d8b32003a12dc59b001d07260e4800e84b3127400742578b7a003a12ac5c9001d09462e6800e849f16e400741c7838e003a125c5a1001d091e2cf800e848b1674007422789ea003a02bc07100ad0216ac380848003089c000402780b6009a0a6c0df029901de13f807680ff090403f42178376085a09fc90b027d08fe1d082fe830f134c0c34235823a221a118c8c304b9053606a849a80ef0abc03b40f581a22c0205bc11d22c501b643e8b30807f023434b81b1016e0474132823100f603d40ba872d007e086c590800f00da00047f19357091a0b6c0a681da80db08c403d80b7023a0994431887700d900fe05b811d046218ac01f92c70fca3b7c0ed40f581ea02de11d826500421a5c06d86e1016e01ec00586a103621a5c11f800f046a08dc10d89e502e908fe14d800b036213d411f848d29de076c3bd836306a61f843ad423fa87a3f8c2d58869255a20a40ed864f06a508de302871d046e1244274886521964ea4880423d823a009211ac235036254b42438174846b08d40c9823100f608f43bd817e847b16b45a188a510c6000211ac3e7014108c6931845903b508b63aa81478b5616b40a342119a324bbc4df418b87d606aa0adc0ff031504760ad811c8417172c0074209870a2d32103c0c303b508161f180fc835f135c26c8d7882cf0f8c0d7408d8042002a03dc07b1146059a000c001011902ce00080b281ef000407b407d800201f2100c00105750656000819480d7000403540498002) (q (ReplayFast.packedGroup 6 0x3a342428e908027000c76d800709b606e40098cc71d22120c73d851125221d3c34780f68027009c01781b900120f3c0018edb000e012426d8013050614a4087842d0032002c42e828d004207ac2d38cbb125211940918230804f00bc0dc8009079e000c76d80070092136c0098283021e10b400b801900161cc4304885d0c2a008436a8eef0d7e0af415a821909aa3aa469e82f300be112c100401980063b6c00384db0372012400980e30cb6054c2438286802700240dc80031db6001c26d802f09da14cc29685310026005e6638e9108fa39fa009d56d02ca0f3c20d8049002641847a38d81209615ec863847720ae3df481c8687214e1444948892880270594009847508fa358467d846300f232941319309099e00b4041800a802735b48248f3f090605e42bd902b1ee6410489d80a901e20062004c1b90092000c76d800709b640547378009020e354c0be847d202214c47ff40098372000c76d800709b613b40048a3101f63aa40ce877900ee33f45058ea0801343d40dc804900063b6c00384db1cde00bc7b0816d1dca55b40f980d724fe07aa003c69300063b6c01784ed2b22001c9678e5109d63ee49a7880f0a3e015c387870701aa033c06f8ced2a8e002435f956d13b90026ae98d28800f1a4c0dc823d00063b6c01780070ad20124004801301fe056c0998940802708f46e480d6801300240dc80070ad208f4017853302d2047c4e88ea9002e07aa004c0070ad21194349959100063b6c0dc802f09da0344004853302c6369c01995a504f61c4a004c0cb033a0c0411e8dc90181001e23286932b2204740018edb037200bc9658247000e002430e803700261cc4ab4802704d20864ab3402780063b6c34995912596091c00484ed04fa047401785450a8207b404580c701a6551c1b881e48027000c9658edb0d2656442328247005e06e400380090c3a00dc11e8ced004e06a40d685430026086477c86f6804f000c76d86932b2211949658247005e06e400380090c3a057401380572c3e02ba02bc11d016e314c6d486df1ca5009e349959101aa3c72004c693023a14dcad28ced0c1e29e419b93c3213a057c1344007847a001c0048234800f0f3c00340098c3a00dc02482470d26564408e96011b92132418080ff0bca09cc1348057128255b4082400784c207fc7b2802701ad000e0018e07001202b440780908007001c00140098126000c0048003015a024c859805905c6051408b880f298902b614d8002812713b40dc80ad0006016486881390236118c05d829505363c746c6909d285e042404480c72c3e07540e584df04ba01ec04984911c1902ee056811b08c606e409c80031e3a02ec0f740038372032400181da81af0f3c13081ff1ec103260dc80d70092000c01780c903d5035e0dc800301b6145406b870f00d207aa06bc1b901b614540ab816b00060b8c05680dd01ae0d4c0f540dda522531206dc00302d60b8c10180ad09da27840a28119022e35ac1ef874f07fa3532001c443028604ec001407783ce3d42001c48701220ea40018ecb0d15000e0dc8e0708c60ea4868802f0066000c1e780771b8902b6276874d0a2e144c05680db1552078c387860f005e303c43e851c81b702b408a85170e9a0164310870f10fa369a056c74d0a2e144c19b862080f335dc2bd8d7e805f371c017807904bd00be03c81dc804b1a3c0124019805e006492492eb04c60592012d2c72496009405640c5a8c6012205fc24b04dd00961f4802481630fa405640af80660bc44c88689099e3292056c04703ba00d601c8047036a011c0588035021a02bc056814f024e02fc2d6845f0bc102fe05680471ebd02c6023868f012102be02380910d1e02ba056c0470b4e4a54048407f808e0772012c0af008e02c401283e5032500960ba84e9043600d406d85ad004a0994023809102b205fc38f8bf917c617749bd800b1092123430890690d061a641164025806a009203ec70d0e1e1a0412e405f848234ea01ac047258e02440ee80351db9014617682090d221b9437486990692019c6904047a4c608e401f804700be01f403f8487040a00fc03d80210016079c028816680ff008403e80470472017c01f926300f6002c0f3816707c603f411b81d9037901b6128825503a5017e243829b06c61b12028c491046e0684a1e40478d2e01443a7824b0e5a011c3194051a4c601ec01f807d02ce1a5c96383e303822c8424381bc808f121c0468239008e16ac931807b00be07ec45e84e903e1011e93184010242011c39694c71eb60da4036805103bd01f6125929080bf00fc0e8816680a30ffc10f819f060e0f7201cc38700210056293800e80230054001caed0006048401c952100a201f403d8003228e0fbc7e091350776094c2d2870507fa1b6c02f80cf098a08fc0d981c700fe2c8c00581e70022196c32280e101ba13a40b0407f800600e489a83bb0c7d017e2d280391f823b2c001914707fa014436d95210fa601f41f791350776094c3828d79150a03e473885b70c7e01ec02495850ef2002c0f380110cb60a8c32280e108be0372028c003228e00e47e08ecb035d0056a9081eb000354841d0805103560144a90803f0742000c00a80010ef6023c05695210742014400181210172030c03d806b252200842d18245001608dc04340018742030c0cd87f110ce) (ReplayFast.packedGroup 6 0xa5430e8da4802700fc02e400d8002011c1e1800b807e002c03d85d9008e00d4006807700ae016c425882d00f20fc4035808100b2068c0094059807e17645b08033044e0162040c047012e3c0c7468111243202040b787ab1f8e35f488181fd05963e52040c047012e05bc1628d7c80f300fc035809700f202045b94079807e17645b98033044e00fc04b812d1512016612581c700b1016e000872700f6002c01a800d00ee015c2f185dd045216ac2d68227027a15142b7801280af000402385530119013e5728022801b000401a800d001601ec0238e771dd6023401f85d9008e05ac0b8816f02da408c6ae8f6923860b2c16282612c0e407c7c88fb5039e0864109826b04e2409479d87b70b5a062201ac00d008e00d40c68039842a2c9201ac039001a002c03d804d009e01dc09e84e9011e05ac2a9956d164a024c9bd80cb044612347bd817901ce00d2027c0471cee3da4812852d204605ec04b81911aba14b4811853b08f64082026c5ad027900e6000803f00f617640238a49079a004e01f8057001601ec04d8096801b00fc0008047001a1d441d18221079a004a006c00100f6002c026800d009e011c1e1803f000206cc1f785d90ea231045b181c70e3e16b401c959d266a22942a688390e4e15142738580809f000402383cd007e176404b805b0492013c0e3405b807e025c1ea80470506016c11990f505960b3418a8ae3086605b4217405b8aa606cc2f1884b107239640e3400d807e0004005807b0bb2011c02b806b012e003403c8a890786016a026c06b007e013402b800b00f617640238097001a014c04dc05b151201e6117812d1c8d016e01f807b00ae025c2a9800b0bb23d8c9548e4700f22bbca0a8849012a0a448348b1f0349014e9998000809b00fc005807b0bb21d44026809700a6013c125822700b35404007404f8bb21d442d68039009d014e01f8001008e0f0c620404f807e3a3c782816d02de3dec63c8d7e809b000401f81cf001601ec2ec8751008e05ac1e28c41009a16b401c8f0522123d12026c03f00021d441e2868b0bb2092c6e081f903ea1d5c4418711001e013404d80a3124d0136000803f188208948ac8727044e151c2278a6a80170004023808d000200fc003812900f617643a8804702d64f7c0a4855d0786024ca718c410496071c345807f075a06646ea81bf009d001e03d808f0aba000402383c3007e023c0b5814900f604a4049824b008e073c87193df0bb21d443458d9100b2016c029804d000e577c0e383db075a1c4411482490152012400785e31a86212c4268849105a1ebc83481810306027c03b85070a161bec3aa833300163e5470b8f431fe227541f89128801700fc0b5800a813f00fc0b59023203e002e294800a812726245b1807709fd001e01f808f02d60524094807b0bb2022c1ee8989000e06f403b82331ed1023e0008047011b0f3404b408b838e0f72043cae5016902163d885e2800f00fc0034083807e0404042407f807e495203dc06f043501e601f8af080ef00fc0de83f116c501be0dd8000802b00041e1809d0a5a005202bc057151901aea2180008097155c2ae804a80d3136c7be405f807e2ad202bc03f07ce06f2024c5ab0b5a00261258008808f3e1c000403fa6920002016c5ad044d009e00087270b5616b42a5824b123e063a012c02d004a009c241803580f233ea013d0330af63cf2012cd7f090640da008c1c707b5002e22d848308ee412c77e8173195a04aa003c1e104c10006008803f0092011c1f58027000e000422c800a800301240008046800f001c012804900be00d2003c057000e012202fc0c303d5015e0248035018607ac02480350206031201ac04904ca0fac1f480350335012603f81da80730894134402780720124050802528fe009c0ee4049804e011e05881ea8073075c013c1d1004d00ce22f854f0269009601280470121002e01380c3008e02e403581a700724ebc0d980030486021c024803f00160a2c019898b18e900e602381a7004e030c035807b00720b6c02b4039808e02e4047871f0072219c45487550b5a0a6c0194039a6ae0232005c047004e030c05c807b06fa4ebc97481b305b6017c3f887ed10ce20dc08593570072002a02fd2e905b6000c1218087009207a42a983890e021c0c3dc8d1880af1d6c0134037848a095c00740338066009c3878069008e0d8c3ad835307a2195421a4033804e030c01f804704ea009c0198ad1006e00e61138634806f01ec00586050e3a00bc32d800b22e601ea019c03f008e09fa00ec2ed2b1233dc26783dd0d220a5c01980370392029c00e8ca4806f0bb4ac48cf7099e1a4409f80cc80670bb41ec838507ba33dc065809f0f8e09641c1402f90ee21d443190690421009e02381da8027349408f8168802307ac0ee802500720242004c1c7001d001e1e380108003392400040038372000c76d800709b600242b4806f1ca21d34123846508c6009c7548623002601ec1318a7920ae369c24881d4805b3d1c830857b20ad009e00490d1053606e40f5401380060024037874d0ad2188c53c8eae8013000c004801305963aa40dc802f079e43d41a98edb01ed004e0dc804900063b6c00384db09da004c967946925961194231874d296a00640a980b30aba41746be801f0cb605bc019800b1e06047c42e4019998e))) (q (ReplayFast.packedGroup 6 0x8cc02e84db000d007600180712b56007200fc6e300b1007626d8ce2803308cc117808c802f000c00a869100020a5c029816b002e0d5c05880ad06ca038417d80bd014a1c443878385161e00f406c8df50f4e2b3c0e4803709c2001200bc01505da1a440298001157a0064a918016803300541c780a7157a0154176869100020a5c00c820905260934224844f09b61bb200ccabd05da1a440298017803a033463640158002003c06a8053002a01bc001821b00964aa44258849105a41a41f28ae115ce2bd458f8beb0a150056001800f0002017403784db0019003e03783e3002a003c00b80190006014c04d8553009e007c01283ef00560042012c0030136089c02485dd266a0834425401f8006026c2a989888033003c02980dc802f0f8c00780530031003e007801582d601bc00080c509b6000c00293df000656ac92e400f80060f8c04d80170fda20ac424855700060f8c04d806f27b20a2c0b5838b1d824d1c22d845f002a003c2d585dd013100563a68628801f089c0578065001e00542a58ea927f9005e0378003004a0f8c0b58017015e007c0608091008a089c0e3824b0012032c03e95390c0d011600189890135007e1f1801707d200940b5837b000223f402d81470006033c834871f0136435c3aa83ef0d3201fc023801f008a018c11580870146019c1bc8665179901fe5a193a300420282033c1c7049607da02dc003029200ee26d8004802f0f8c00b80bb007623f402d403b817602e4834871f137e0fbc14d80bb10c220dc01d82db1a32180c751403b8006026c04583dd1d360262012c00307c6155c04d400f815e2ce40074013825e004a000c06b0006014c0548025007642f405980010416089c12d807f0a950006001800100de09b494880c280770004012845b016a15340d980ef024a00ec2d5820b0ce602da01dc053013a02a4033803b0a95000601280b5000202fc044959b01564a442db95048157000c05a80ab0a5a009400080bf0112566c3a68abf0b6e563c053829b050600d2055c003004a000405f80892b36014c05490bd249247fc059937e8113000c0128063144e01bc50580e301da08a4000845b016a014c2a680a92a2a16dc1b080c705a61d3430e829b259a02ac2d58089026a20b442585df0175022600180da8003071c00180250152000460686870d1e483430592cd17c90006044806f0152024494880011d6e0a6c144870f07aa0612012c06f09b6009205bc003016d00960378025014e055c92e80d6815702a494980ab0a9501fe05a844500fd009605a86ed088a149429481130a5e019c012807f889e247c03f84a0804b009412d406787a64a4a02cc23310124aa2020c0530081011e34c86a10d4e011c1c58751012a0164492869101e22574ac482ed251a08243878ce701c20ce403340598086035200fc3ef00b2562400f404787d2011a05ec38f2b124a3417680eb0e1e2262023c6a70d420f8c021805911fa007a00ac015008d00060008046813b027402340ab8156011a059cd49008d02c61608046815b0b1c02340a78596011a03fcee70a5232da031c0ad0166018a01ac0971f1e00d2031c047015a03cc001807f0d1e018a03fc021012100d61f48034805b00840644027805a009a027c3eb07c6029a018c85301d20fc406f80bd05c2026a014c0cd00fd006e01880290036013a056c0ad016100fe01f8278817b00fc0cb4001817a0002079c03f034503c601f8aee8087010c00040ef82aa0002076c03f042e0002075c03f2575018e031800081cf00fc62e40e5807e1b72071c03f0c25038601f8aea81bf00fc22a40dd807e216a06dc03f29f5035e01f8c8881ab00fc42a40d3807e224a068c03f2c0d033e01f868a819b00fca7140cb807e5402064c03f28d9031e01f9478818b00fca3540c3807e5052060c03f14e502ee01f8c8c817300fc93440b7807e490205acf0f000102ce2b5800081631d0c00040af8e4e0002056c725000102a63918000814f00fc54e40a1807e30d204fc03f1181026e01f81bc813300fc604408f807e2dca046c03f1511020e01f8260810300fc4fd407b807e28f203cc03f147501d601f8a4080e700fc5bd4061807e2dfa02ec03f1705016e01f8c2e80b300fc61e4057807e28e2022c03f186d010601f8a2e806b00fc504401f807e2c5200cc03f17a5005e01f8c30800b000402383cd002e399c748801f058a0b2c72e8e55064609ac87a800501d60c0c00c90ab050a56bc7498e7f0c56196c48f91f311ba026200fc0170069006602083030f9e1f241474017800206ec01f8001008e3a4400f82c11cba0b1c72a826b059a0f0c00c877d0f461f349ae8e930e4e005c26980571c5a011473b8d410506479471f821d25761d0c1e9803b822614949f64019803200fc00080471d22007c1608e5d058e395413582cd198e0f3407280ed1c8e020c124958700fe2ec47168e771c7e01cc8ad4019800200fc02382c11cba0b1c72a826b059a331c01d8e91079a120c03a8019002e39ec29884471c5a0a0c08082492b0e01fc5d884711cee38fc315832f113d00d601a8057802e14c400c40358032005c0008e2d008e0f0c7338e91198e03bc03085291d1e083c01a8e5d057a061c72a8ea91d260c9c37184c1036e0bd417b88471cc100d60008e91198e120c73d84470e4e007c15082d31c86) (q (ReplayFast.packedGroup 4 0x2bd4004803300390036037821b0002014c119800d00b9002e0378003001e0e2c0b580010436012c00a822900c600a404180e501ce002c5e48bbb17ce00e4013400b8006002c8149027003e017200ac21b001e000400a8017046601a200bc0030716005a00ac0030436003c1c58001002a08cc00bc00700b900560028015000605ac098865b07ee008406140158006012c10d800f0002001409480150bc6212483480170cb601cc5df801f279d005e000821b0bc62124834802d0436567409e401582522f2438f804d25bd003e000806f00a62dc4006c003000f136c005400580de003c000801700a60054003800d00be00145b683f100c100160018001001e005c04a821b000e0054006801902d6020c0a4805f0d3a393c5068004801b086c02980110aa60032008c00300ee2e82006c16b00a60fbc0118009012a0034008401daa662e4a008c0030436178c049884b12a62e82004c0030496004404581c70e220e14174800904ba0664128806d0196034c266923100c603449ef84710dd90036001821b02d608a4119806100ba003409e806700220e1406c400d843651ec047400782d6014c0008007005200fc001800f043605ac000803b27be0034ad58ba100ba2e4c119845f1ed9001e001800f02d6000401d93df003a000c10d855d010a) (ReplayFast.packedGroup 2 0x10c0358003012e0f8c0008003012e01d403d800700121c7c0108eb711fa015c1f586030e1e01e4040802f0cb60012004c0030081001e0018034800b027ca8b805100f1000e001800700260012003c003001a01bc10d80010016014c008855302d6001401885e31096001c41683ef0036004410d805d07ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35853 : (runProg 6 (evenMask 217) (s35853,get4 s35853 0) p35853).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h84 h90 h93 h100 h102 h107 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35853 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3611,(R Z7750 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z710 7),Z4748,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u93 Z1583 93),Z5507,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2506 u128 128),(R (R Z6999 u28 28) u116 116),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z851 65),Z4934,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1833 36),Z5837,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2764,Z7154,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z368 71),Z4116,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u30 Z1084 30),Z5218,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2140,Z6778,Z2140,Z2140⟩,⟨(R u57 Z2946 57),Z7279,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z569 u28 28),Z4431,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u121 Z1277 121),(R Z5350 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6876 u40 40) u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3353,(R Z7484 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3671,(R Z7777 u40 40),(R u65 Z25 65)⟩,⟨(R u71 Z748 71),(R Z4791 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z5616,Z1614,Z1614⟩,⟨(R (R (R u114 Z2607 114) u116 116) u122 122),Z7038,(R (R (R u114 Z2607 114) u116 116) u122 122),(R (R (R u114 Z2607 114) u116 116) u122 122)⟩⟩,⟨⟨Z287,Z3880,Z287,Z287⟩,⟨Z917,Z4958,Z917,Z917⟩,⟨(R Z1920 u102 102),Z6713,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2830,Z7184,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z428 65),Z4236,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1132 7),(R Z5263 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2188 u122 122),Z6807,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3033 57),(R Z7327 u40 40),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z590,(R Z4539 u102 102),Z590,Z590⟩,⟨Z1372,(R Z5381 u90 90),Z1372,Z1372⟩,⟨(R u126 Z2384 126),Z6894,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3415,Z7584,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,(R Z7818 u40 40),(R u1 Z41 1)⟩,⟨Z787,Z4837,Z787,Z787⟩,⟨(R u1 Z1674 1),Z5649,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2652,(R Z7072 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),Z4000,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1001 84),Z5019,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1997 7),Z6740,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2858,Z7215,Z2858,Z2858⟩⟩,⟨⟨Z481,(R (R Z4272 u90 90) u102 102),Z481,Z481⟩,⟨(R u71 Z1171 71),Z5293,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2236 107),Z6832,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3107,(R Z7383 u40 40),Z3107,Z3107⟩⟩,⟨⟨Z629,Z4635,Z629,Z629⟩,⟨(R u84 Z1428 84),(R Z5412 u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u107 Z2433 107),Z6921,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3470,(R Z7616 u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R (R Z7846 u40 40) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z807,Z4887,Z807,Z807⟩,⟨(R u36 Z1725 36),(R Z5750 u102 102),(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R (R Z2688 u20 20) u50 50),(R Z7113 u40 40),(R (R Z2688 u20 20) u50 50),(R (R Z2688 u20 20) u50 50)⟩⟩,⟨⟨(R u71 Z332 71),Z4056,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1046,(R Z5193 u90 90),Z1046,Z1046⟩,⟨(R Z2080 u102 102),Z6758,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2878,(R Z7246 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z529 107),(R Z4307 u90 90),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1217,(R (R Z5316 u90 90) u102 102),Z1217,Z1217⟩,⟨(R u36 Z2262 36),(R Z6858 u40 40),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7448 u28 28) u40 40),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z679,Z4702,Z679,Z679⟩,⟨(R (R u93 Z1499 93) u125 125),Z5471,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z6966 u40 40),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3524,(R (R Z7695 u28 28) u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3618,(R (R Z7754 u28 28) u40 40),(R u1 Z13 1)⟩,⟨(R u7 Z719 7),Z4771,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1589,(R Z5601 u102 102),Z1589,Z1589⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z7020 u116 116),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3841,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z859,(R Z4939 u90 90),Z859,Z859⟩,⟨(R (R u36 Z1843 36) u40 40),Z5847,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R Z2770 u125 125),Z7159,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z387,Z4203,Z387,Z387⟩,⟨Z1105,(R Z5236 u102 102),Z1105,Z1105⟩,⟨(R (R Z2161 u46 46) u58 58),Z6786,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),(R Z7286 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z575,Z4451,Z575,Z575⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5366 u90 90) u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2323,(R Z6881 u116 116),Z2323,Z2323⟩,⟨Z3373,Z7508,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3677,(R Z7790 u40 40),(R u65 Z29 65)⟩,⟨Z758,(R Z4796 u90 90),Z758,Z758⟩,⟨Z1638,Z5629,Z1638,Z1638⟩,⟨(R (R (R u114 Z2612 114) u116 116) u122 122),Z7042,(R (R (R u114 Z2612 114) u116 116) u122 122),(R (R (R u114 Z2612 114) u116 116) u122 122)⟩⟩,⟨⟨(R Z296 u102 102),Z3884,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z942 u20 20),Z4983,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1931,Z6717,Z1931,Z1931⟩,⟨Z2837,Z7195,Z2837,Z2837⟩⟩,⟨⟨Z440,Z4243,Z440,Z440⟩,⟨(R u7 Z1141 7),(R Z5267 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2220 107),(R Z6813 u40 40),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 Z3048 121),Z7337,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z594,Z4559,Z594,Z594⟩,⟨Z1379,(R Z5394 u90 90),Z1379,Z1379⟩,⟨(R Z2396 u102 102),Z6898,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3427,(R Z7591 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R Z7824 u40 40),(R u1 Z45 1)⟩,⟨Z795,Z4860,Z795,Z795⟩,⟨(R u65 Z1692 65),(R Z5713 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z7078,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z4012,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1008 84),Z5033,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2013 71),Z6744,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2863,(R Z7222 u40 40),Z2863,Z2863⟩⟩,⟨⟨(R Z489 u90 90),(R Z4284 u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1182,Z5297,Z1182,Z1182⟩,⟨(R u107 Z2240 107),(R Z6837 u116 116),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7391 u40 40),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u93 Z641 93),Z4647,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1438 84),(R Z5416 u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u107 Z2438 107),(R Z6927 u40 40),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3489,(R (R Z7625 u40 40) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3808,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z811,Z4899,Z811,Z811⟩,⟨Z1765,Z5772,Z1765,Z1765⟩,⟨Z2738,(R Z7126 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z336 7),Z4071,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1051 93),(R Z5200 u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2089 57),(R Z6762 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z7255 u28 28) u116 116),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z540,Z4320,Z540,Z540⟩,⟨Z1222,(R Z5322 u90 90),Z1222,Z1222⟩,⟨(R u107 Z2272 107),Z6862,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3317,(R Z7456 u40 40),Z3317,Z3317⟩⟩,⟨⟨Z685,Z4715,Z685,Z685⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5485,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2484,Z6976,Z2484,Z2484⟩,⟨Z3550,Z7714,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R (R Z7759 u28 28) u40 40),(R u1 Z17 1)⟩,⟨(R u7 Z725 7),Z4780,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1594 93),(R Z5606 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u121 Z2544 121),Z7024,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z263,Z3860,Z263,Z263⟩,⟨(R (R Z888 u20 20) u50 50),(R Z4945 u90 90),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1879,Z5863,Z1879,Z1879⟩,⟨(R u126 Z2807 126),(R (R Z7165 u40 40) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4212 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1118,Z5242,Z1118,Z1118⟩,⟨Z2173,Z6794,Z2173,Z2173⟩,⟨(R u121 Z2963 121),Z7301,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z580,Z4456,Z580,Z580⟩,⟨Z1358,(R (R Z5371 u90 90) u102 102),Z1358,Z1358⟩,⟨Z2336,Z6886,Z2336,Z2336⟩,⟨Z3382,(R Z7534 u40 40),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3712,(R Z7801 u116 116),(R u65 Z33 65)⟩,⟨Z774,Z4803,Z774,Z774⟩,⟨(R (R Z1654 u94 94) u128 128),Z5635,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2623,(R Z7051 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z304 7),Z3974,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z947 84),Z4988,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6724,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2849,Z7202,Z2849,Z2849⟩⟩,⟨⟨Z459,Z4250,Z459,Z459⟩,⟨(R u7 Z1148 7),Z5274,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2224 107),Z6821,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7347,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z598,Z4571,Z598,Z598⟩,⟨Z1389,(R Z5399 u90 90),Z1389,Z1389⟩,⟨Z2409,Z6904,Z2409,Z2409⟩,⟨Z3439,(R (R Z7595 u28 28) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,(R Z7830 u116 116),(R u65 Z65 65)⟩,⟨Z799,Z4865,Z799,Z799⟩,⟨(R u65 Z1700 65),(R Z5728 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),Z7083,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4023,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5039,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2021 71),Z6749,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2868,(R Z7233 u40 40),Z2868,Z2868⟩⟩,⟨⟨Z493,(R Z4296 u90 90),Z493,Z493⟩,⟨(R Z1205 u20 20),Z5306,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2254,(R Z6842 u28 28),Z2254,Z2254⟩,⟨Z3211,Z7416,Z3211,Z3211⟩⟩,⟨⟨Z653,Z4666,Z653,Z653⟩,⟨(R u93 Z1484 93),Z5435,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2443,Z6939,Z2443,Z2443⟩,⟨Z3501,Z7639,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨(R u1 Z825 1),Z4922,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1814 u100 100),Z5786,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7133 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),Z4084,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1067 93),(R Z5205 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2117 121),Z6767,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7268,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z550,Z4353,Z550,Z550⟩,⟨(R u84 Z1226 84),(R Z5326 u90 90),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2280,Z6866,Z2280,Z2280⟩,⟨Z3326,Z7467,Z3326,Z3326⟩⟩,⟨⟨Z696,Z4731,Z696,Z696⟩,⟨Z1560,Z5492,Z1560,Z1560⟩,⟨Z2491,Z6986,Z2491,Z2491⟩,⟨Z3568,(R Z7723 u40 40),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R (R Z7764 u28 28) u116 116),(R u65 Z21 65)⟩,⟨(R u71 Z740 71),(R Z4784 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1604,Z5612,Z1604,Z1604⟩,⟨(R u121 Z2551 121),(R Z7030 u40 40),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z270,Z3864,Z270,Z270⟩,⟨(R u84 Z902 84),(R Z4950 u90 90),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1897,Z5868,Z1897,Z1897⟩,⟨Z2825,(R Z7172 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z421 65),Z4226,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1126 u94 94),Z5246,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2183 u122 122),Z6802,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3020 57),Z7320,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z584,Z4467,Z584,Z584⟩,⟨(R Z1364 u28 28),(R Z5377 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2346 u125 125),Z6890,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3388,(R Z7568 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R (R Z7810 u40 40) u116 116),(R u1 Z37 1)⟩,⟨Z782,Z4833,Z782,Z782⟩,⟨Z1659,Z5645,Z1659,Z1659⟩,⟨Z2633,(R Z7058 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z309 7),(R Z3986 u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z969,Z5013,Z969,Z969⟩,⟨(R u7 Z1992 7),Z6733,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2854,Z7209,Z2854,Z2854⟩⟩,⟨⟨Z470,(R Z4256 u90 90),Z470,Z470⟩,⟨(R u71 Z1163 71),Z5288,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2232 107),Z6825,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7360 u28 28) u116 116),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z623 u29 29),Z4584,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1393,(R Z5408 u90 90),Z1393,Z1393⟩,⟨(R u107 Z2428 107),(R Z6912 u40 40),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3446,(R Z7610 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R Z7838 u116 116),(R u65 Z69 65)⟩,⟨Z803,Z4878,Z803,Z803⟩,⟨Z1706,(R Z5744 u102 102),Z1706,Z1706⟩,⟨Z2671,Z7094,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z328 71),Z4042,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5049,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2076,Z6753,Z2076,Z2076⟩,⟨Z2874,Z7241,Z2874,Z2874⟩⟩,⟨⟨(R Z519 u43 43),(R Z4300 u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1210,Z5310,Z1210,Z1210⟩,⟨Z2258,(R (R Z6846 u28 28) u116 116),Z2258,Z2258⟩,⟨(R (R Z3234 u61 61) u64 64),Z7437,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z664 30),Z4695,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5463 u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2454,Z6959,Z2454,Z2454⟩,⟨Z3517,(R (R Z7650 u28 28) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3828,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z843 65),Z4929,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1826 36),Z5829,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2755,Z7145,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z364 71),Z4103,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u30 Z1078 30),(R Z5211 u102 102),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6773,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2939 57),Z7274,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z557,Z4364,Z557,Z557⟩,⟨Z1235,(R Z5345 u90 90),Z1235,Z1235⟩,⟨Z2295,Z6870,Z2295,Z2295⟩,⟨Z3339,(R Z7477 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z703 u94 94),Z4736,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1579 u29 29),Z5502,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2501 u128 128),(R Z6994 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3575,(R (R Z7743 u28 28) u40 40),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R Z7751 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z713 7),Z4749,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1584,Z5508,Z1584,Z1584⟩,⟨Z2507,Z7003,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z853 65),Z4935,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1834 36),Z5844,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2766 u125 125),Z7155,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4191 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1088,Z5219,Z1088,Z1088⟩,⟨Z2151,Z6782,Z2151,Z2151⟩,⟨(R u57 Z2947 57),(R Z7283 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z572 u28 28),Z4432,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5351 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6877 u40 40),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3355,(R Z7486 u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3672,(R Z7787 u40 40),(R u65 Z26 65)⟩,⟨(R u71 Z749 71),(R Z4792 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u30 Z1620 30),Z5625,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R (R u114 Z2608 114) u116 116) u122 122),Z7039,(R (R (R u114 Z2608 114) u116 116) u122 122),(R (R (R u114 Z2608 114) u116 116) u122 122)⟩⟩,⟨⟨Z290,Z3881,Z290,Z290⟩,⟨Z928,Z4964,Z928,Z928⟩,⟨(R Z1921 u102 102),Z6714,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2833,(R Z7186 u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z430 65),Z4239,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1135 7),(R Z5264 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2216 107),(R Z6808 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z3045 121),Z7328,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z591,(R Z4547 u102 102),Z591,Z591⟩,⟨Z1373,(R Z5390 u90 90),Z1373,Z1373⟩,⟨(R u126 Z2386 126),Z6895,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R Z7588 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,Z7819,(R u1 Z42 1)⟩,⟨Z788,(R Z4856 u102 102),Z788,Z788⟩,⟨(R u1 Z1675 1),Z5650,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2655,Z7075,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),(R Z4006 u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1002 84),Z5020,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2007 71),Z6741,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2859,Z7216,Z2859,Z2859⟩⟩,⟨⟨Z484,(R Z4275 u90 90),Z484,Z484⟩,⟨(R u71 Z1172 71),Z5294,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2237 107),Z6833,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7388 u40 40),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u93 Z631 93),Z4639,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 Z1429 84),(R Z5413 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2434 107),(R Z6922 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3471,(R Z7618 u40 40),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R Z7847 u40 40),(R u7 (R u1 Z99 1) 7)⟩,⟨Z808,Z4888,Z808,Z808⟩,⟨(R u114 Z1746 114),(R Z5752 u102 102),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2719,(R Z7116 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z333 71),(R Z4059 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1047 u29 29),(R Z5195 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2081 u100 100),(R Z6759 u40 40),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2885,Z7247,Z2885,Z2885⟩⟩,⟨⟨(R u107 Z532 107),(R Z4308 u90 90),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 Z1219 84),(R Z5317 u90 90),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2265 u43 43),Z6859,(R Z2265 u43 43),(R Z2265 u43 43)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7449 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z680,Z4704,Z680,Z680⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5472,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6969 u116 116),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3545,(R Z7707 u40 40),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R Z7755 u28 28),(R u1 Z14 1)⟩,⟨(R u7 Z720 7),(R Z4773 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1590 93),(R Z5603 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7021,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3854,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z864,(R (R Z4941 u90 90) u102 102),Z864,Z864⟩,⟨(R (R u36 Z1844 36) u40 40),Z5848,(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R Z2771 u125 125),(R Z7161 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4204,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1108,Z5237,Z1108,Z1108⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6788 u40 40),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),(R Z7290 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z577,Z4452,Z577,Z577⟩,⟨Z1341,(R (R Z5368 u90 90) u102 102),Z1341,Z1341⟩,⟨Z2325,(R Z6883 u116 116),Z2325,Z2325⟩,⟨Z3375,(R Z7510 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R Z7798 u40 40),(R u65 Z30 65)⟩,⟨Z769,(R Z4797 u90 90),Z769,Z769⟩,⟨Z1640,Z5630,Z1640,Z1640⟩,⟨Z2613,(R Z7043 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R Z297 u102 102),Z3885,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z943,Z4984,Z943,Z943⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6718,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2840,(R Z7197 u40 40),Z2840,Z2840⟩⟩,⟨⟨Z452,Z4244,Z452,Z452⟩,⟨(R u7 Z1143 7),Z5269,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2221 107),(R Z6816 u116 116),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z3055 121),(R Z7338 u40 40),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z595,Z4562,Z595,Z595⟩,⟨Z1381,(R Z5395 u90 90),Z1381,Z1381⟩,⟨Z2401,(R Z6899 u116 116),Z2401,Z2401⟩,⟨Z3428,(R (R Z7592 u28 28) u40 40),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R (R Z7825 u40 40) u116 116),(R u65 Z62 65)⟩,⟨Z796,Z4861,Z796,Z796⟩,⟨(R u65 Z1694 65),(R Z5714 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z7079,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),Z4018,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1010 84),Z5034,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2016 71),Z6745,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2864,Z7226,Z2864,Z2864⟩⟩,⟨⟨(R Z490 u90 90),(R Z4286 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1184,Z5303,Z1184,Z1184⟩,⟨(R u107 Z2241 107),Z6838,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7404,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u93 Z644 93),Z4654,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1439,(R Z5417 u90 90),Z1439,Z1439⟩,⟨(R u107 Z2439 107),(R Z6930 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3491,(R Z7626 u40 40),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3818,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z814 1),Z4901,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1791 u43 43),Z5773,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7127,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4072,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1054 93),(R Z5201 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2093 57),Z6763,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2914,(R Z7260 u40 40),Z2914,Z2914⟩⟩,⟨⟨Z546,(R Z4327 u102 102),Z546,Z546⟩,⟨Z1223,(R Z5323 u90 90),Z1223,Z1223⟩,⟨(R u107 Z2274 107),Z6863,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3319,Z7461,Z3319,Z3319⟩⟩,⟨⟨Z687,Z4716,Z687,Z687⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5487,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2485,(R Z6977 u40 40),Z2485,Z2485⟩,⟨Z3551,(R Z7716 u116 116),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R (R Z7760 u28 28) u40 40),(R u1 Z18 1)⟩,⟨(R u71 Z733 71),Z4781,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1595 93),(R Z5607 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u121 Z2547 121),(R Z7025 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z267,Z3861,Z267,Z267⟩,⟨(R u84 Z891 84),(R Z4947 u90 90),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1885,Z5864,Z1885,Z1885⟩,⟨(R u126 (R u114 Z2809 114) 126),(R Z7166 u40 40),(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4221,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1121,Z5243,Z1121,Z1121⟩,⟨Z2175,Z6795,Z2175,Z2175⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7305 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z581,Z4459,Z581,Z581⟩,⟨Z1361,(R (R Z5372 u90 90) u102 102),Z1361,Z1361⟩,⟨(R Z2342 u125 125),Z6887,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3384,(R Z7550 u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3713,(R Z7803 u40 40),(R u65 Z34 65)⟩,⟨Z777,Z4828,Z777,Z777⟩,⟨(R (R Z1655 u94 94) u128 128),Z5636,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2625,Z7052,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z305 7),Z3975,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z948 84),Z4989,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6725,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2850,Z7203,Z2850,Z2850⟩⟩,⟨⟨Z461,Z4251,Z461,Z461⟩,⟨(R u7 Z1149 7),Z5275,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2225 107),Z6822,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z3059 121),(R Z7348 u40 40),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,Z4579,Z599,Z599⟩,⟨Z1390,(R Z5400 u90 90),Z1390,Z1390⟩,⟨Z2411,Z6905,Z2411,Z2411⟩,⟨Z3441,(R Z7596 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R Z7833 u40 40),(R u65 Z66 65)⟩,⟨Z800,Z4866,Z800,Z800⟩,⟨(R u65 Z1701 65),(R Z5729 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),Z7084,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4030,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5040,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2022 71),Z6750,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2869,Z7234,Z2869,Z2869⟩⟩,⟨⟨Z514,(R Z4297 u90 90),Z514,Z514⟩,⟨Z1206,Z5307,Z1206,Z1206⟩,⟨Z2255,(R (R Z6843 u28 28) u40 40),Z2255,Z2255⟩,⟨Z3231,Z7419,Z3231,Z3231⟩⟩,⟨⟨Z654,Z4667,Z654,Z654⟩,⟨(R u93 Z1485 93),Z5436,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u107 Z2444 107),Z6940,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3503,(R Z7641 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3825,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨(R u1 Z827 1),Z4924,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1820 36),Z5788,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2745 u61 61),(R (R Z7135 u28 28) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z4091,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1072,(R Z5206 u90 90),Z1072,Z1072⟩,⟨(R u121 Z2119 121),Z6768,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2928 u128 128),(R Z7270 u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z551,Z4355,Z551,Z551⟩,⟨(R u84 Z1227 84),(R (R Z5341 u90 90) u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2281,(R Z6867 u116 116),Z2281,Z2281⟩,⟨Z3333,(R Z7469 u40 40),Z3333,Z3333⟩⟩,⟨⟨(R Z699 u94 94),Z4732,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1574 u29 29),Z5493,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2493,(R Z6987 u40 40),Z2493,Z2493⟩,⟨Z3569,(R Z7726 u40 40),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,(R (R Z7766 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R u71 Z742 71),(R Z4786 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,Z5613,Z1606,Z1606⟩,⟨(R u114 Z2592 114),(R Z7032 u116 116),(R u114 Z2592 114),(R u114 Z2592 114)⟩⟩,⟨⟨Z271,Z3866,Z271,Z271⟩,⟨(R u114 (R u84 Z903 84) 114),(R Z4951 u90 90),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1911,Z5869,Z1911,Z1911⟩,⟨Z2826,Z7176,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z422 65),Z4227,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1127 u94 94),(R Z5258 u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2185 u122 122),(R Z6804 u116 116),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3022 57),(R Z7322 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z587,(R Z4515 u102 102),Z587,Z587⟩,⟨(R Z1365 u28 28),(R Z5378 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2347 u125 125),(R Z6891 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3390,(R Z7578 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,Z7812,(R u1 Z38 1)⟩,⟨Z783,Z4834,Z783,Z783⟩,⟨(R u1 Z1663 1),Z5646,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z7061,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z310 7),(R Z3988 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z997 84),Z5014,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1993 7),Z6735,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2855,(R Z7210 u40 40),Z2855,Z2855⟩⟩,⟨⟨Z473,(R Z4263 u90 90),Z473,Z473⟩,⟨(R u71 Z1165 71),Z5289,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2233 107),(R Z6827 u116 116),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7365 u40 40),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z624 u29 29),Z4587,(R Z624 u29 29),(R Z624 u29 29)⟩,⟨(R u84 Z1425 84),(R Z5409 u90 90),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2430,Z6916,Z2430,Z2430⟩,⟨Z3447,Z7611,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R Z7843 u40 40),(R u65 Z70 65)⟩,⟨Z804,Z4881,Z804,Z804⟩,⟨Z1712,(R Z5745 u102 102),Z1712,Z1712⟩,⟨(R u36 Z2672 36),(R Z7097 u28 28),(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z329 71),Z4043,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1023,Z5052,Z1023,Z1023⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z6754 u28 28),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2875,Z7242,Z2875,Z2875⟩⟩,⟨⟨Z522,(R Z4303 u90 90),Z522,Z522⟩,⟨Z1212,Z5311,Z1212,Z1212⟩,⟨(R u36 Z2259 36),Z6849,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3255,(R Z7439 u40 40),Z3255,Z3255⟩⟩,⟨⟨(R u30 Z666 30),Z4696,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5466,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2461,(R Z6961 u28 28),Z2461,Z2461⟩,⟨Z3519,(R Z7678 u40 40),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3829,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u65 Z845 65),Z4930,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1827 36),Z5830,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2757,(R Z7147 u40 40),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z365 71),Z4112,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1079,Z5212,Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z6774 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2940 57),Z7275,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z559,Z4365,Z559,Z559⟩,⟨(R u57 Z1239 57),(R Z5347 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R Z6872 u116 116),Z2310,Z2310⟩,⟨Z3341,(R Z7480 u40 40),Z3341,Z3341⟩⟩,⟨⟨(R Z704 u94 94),Z4738,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u93 Z1580 93),Z5503,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2503 u128 128),(R Z6995 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3579,(R (R Z7746 u28 28) u116 116),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R (R Z7752 u28 28) u116 116),(R u1 Z6 1)⟩,⟨(R u7 Z714 7),Z4750,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1586,(R Z5598 u102 102),Z1586,Z1586⟩,⟨(R u57 Z2518 57),Z7016,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z854 65),Z4936,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1838 36),Z5845,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2767 u125 125),(R Z7156 u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4192 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u30 Z1090 30),Z5220,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6783 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7284 u40 40),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z573,Z4439,Z573,Z573⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5363 u90 90) u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6878,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,(R Z7491 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3674,(R Z7788 u40 40),(R u65 Z27 65)⟩,⟨(R u71 Z751 71),(R Z4794 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5627,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R u114 Z2610 114) u116 116) u122 122),Z7040,(R (R (R u114 Z2610 114) u116 116) u122 122),(R (R (R u114 Z2610 114) u116 116) u122 122)⟩⟩,⟨⟨Z294,Z3882,Z294,Z294⟩,⟨(R Z938 u20 20),(R Z4980 u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1922 u102 102),Z6715,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2834,Z7187,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z431 65),Z4240,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1137 7),(R Z5265 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2217 107),Z6811,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z3046 121),Z7331,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z592,(R Z4548 u102 102),Z592,Z592⟩,⟨Z1375,(R Z5392 u90 90),Z1375,Z1375⟩,⟨(R u126 Z2390 126),(R Z6896 u40 40),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,(R Z7589 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R Z7821 u116 116),(R u1 Z43 1)⟩,⟨Z791,(R Z4857 u102 102),Z791,Z791⟩,⟨(R u1 Z1677 1),Z5652,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2656,Z7076,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),(R Z4007 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1004 84),Z5031,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2010 71),Z6742,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2860,(R Z7217 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R Z487 u90 90),(R Z4276 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u71 Z1174 71),Z5295,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2238 107),(R Z6834 u40 40),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7389 u40 40),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z632,Z4643,Z632,Z632⟩,⟨Z1430,(R Z5414 u90 90),Z1430,Z1430⟩,⟨Z2435,Z6925,Z2435,Z2435⟩,⟨Z3472,Z7619,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z809,Z4895,Z809,Z809⟩,⟨(R u114 Z1758 114),Z5770,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2731,Z7117,Z2731,Z2731⟩⟩,⟨⟨Z334,(R Z4060 u90 90),Z334,Z334⟩,⟨(R Z1048 u29 29),(R (R Z5197 u90 90) u102 102),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6760,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z7252 u28 28) u40 40),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4311 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1220 84),(R Z5319 u90 90),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2269 107),Z6860,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7451 u28 28) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z682,Z4707,Z682,Z682⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5481,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2481,Z6970,Z2481,Z2481⟩,⟨Z3546,(R Z7710 u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R Z7756 u28 28),(R u1 Z15 1)⟩,⟨(R u7 Z722 7),Z4774,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1591 93),(R Z5604 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7022 u40 40),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3858,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z885 u20 20),(R Z4942 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1871,Z5851,Z1871,Z1871⟩,⟨(R u126 Z2800 126),(R Z7163 u40 40),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4210 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1112,Z5239,Z1112,Z1112⟩,⟨Z2164,Z6789,Z2164,Z2164⟩,⟨(R u121 Z2961 121),(R Z7297 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z578,Z4453,Z578,Z578⟩,⟨Z1353,(R (R Z5369 u90 90) u102 102),Z1353,Z1353⟩,⟨Z2330,Z6884,Z2330,Z2330⟩,⟨Z3376,Z7518,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,Z7799,(R u65 Z31 65)⟩,⟨Z770,(R Z4798 u90 90),Z770,Z770⟩,⟨Z1649,Z5631,Z1649,Z1649⟩,⟨Z2619,(R Z7048 u40 40),Z2619,Z2619⟩⟩,⟨⟨(R Z298 u102 102),Z3895,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u84 Z944 84),Z4986,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6719,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨Z2847,Z7198,Z2847,Z2847⟩⟩,⟨⟨Z453,Z4247,Z453,Z453⟩,⟨(R u7 Z1145 7),Z5270,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2222 107),Z6817,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7339,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z596,Z4564,Z596,Z596⟩,⟨Z1386,(R Z5396 u90 90),Z1386,Z1386⟩,⟨Z2404,Z6900,Z2404,Z2404⟩,⟨Z3430,(R Z7593 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,Z7827,(R u65 Z63 65)⟩,⟨Z797,Z4863,Z797,Z797⟩,⟨(R u65 Z1695 65),(R Z5715 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),(R Z7080 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4019,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1013 84),Z5037,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2018 71),(R Z6746 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2865,Z7227,Z2865,Z2865⟩⟩,⟨⟨(R Z491 u90 90),(R Z4288 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1197,Z5304,Z1197,Z1197⟩,⟨Z2242,(R Z6840 u28 28),Z2242,Z2242⟩,⟨(R u126 Z3207 126),(R Z7409 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z647,Z4655,Z647,Z647⟩,⟨(R u84 Z1440 84),(R Z5432 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u107 Z2440 107),Z6931,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3498,Z7629,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3821,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z817 1),Z4903,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1805 107),Z5780,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7130 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4079 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1058 93),(R Z5203 u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6765,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2920,Z7265,Z2920,Z2920⟩⟩,⟨⟨Z547,Z4339,Z547,Z547⟩,⟨Z1224,(R Z5324 u90 90),Z1224,Z1224⟩,⟨(R u107 Z2275 107),(R Z6864 u40 40),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3322,(R Z7463 u40 40),Z3322,Z3322⟩⟩,⟨⟨Z689,Z4723,Z689,Z689⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5490,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2487,Z6978,Z2487,Z2487⟩,⟨Z3563,(R Z7718 u40 40),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R (R (R Z7761 u28 28) u40 40) u116 116),(R u65 Z19 65)⟩,⟨(R u71 Z736 71),Z4782,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1597,Z5609,Z1597,Z1597⟩,⟨(R u121 Z2548 121),Z7026,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z268,Z3862,Z268,Z268⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z4948 u90 90),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1893,Z5866,Z1893,Z1893⟩,⟨(R u126 Z2813 126),(R Z7168 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4222,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1123 u94 94),Z5244,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2177,Z6799,Z2177,Z2177⟩,⟨Z3018,Z7307,Z3018,Z3018⟩⟩,⟨⟨Z582,Z4463,Z582,Z582⟩,⟨(R Z1362 u28 28),(R Z5374 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2344 u125 125),Z6888,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3385,(R Z7557 u40 40),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3727,(R Z7808 u40 40),Z35⟩,⟨Z779,Z4830,Z779,Z779⟩,⟨(R (R Z1656 u94 94) u128 128),Z5643,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2626,Z7054,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z306 7),Z3976,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z950 84),Z4990,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,(R Z6726 u40 40),Z1977,Z1977⟩,⟨Z2852,Z7204,Z2852,Z2852⟩⟩,⟨⟨Z462,Z4252,Z462,Z462⟩,⟨(R u71 Z1158 71),Z5276,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2226 107),Z6823,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7349,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4582,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1391,(R Z5401 u90 90),Z1391,Z1391⟩,⟨(R Z2423 u43 43),Z6906,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3443,(R Z7600 u40 40),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R Z7834 u40 40),(R u65 Z67 65)⟩,⟨Z801,Z4867,Z801,Z801⟩,⟨(R u65 Z1703 65),(R Z5730 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),(R Z7090 u40 40),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4035,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5041,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2023 71),Z6751,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2872,(R Z7236 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R Z515 u43 43),(R Z4298 u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1207 u20 20),Z5308,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u36 Z2256 36),(R Z6844 u28 28),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7427,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z657,Z4668,Z657,Z657⟩,⟨(R u93 Z1487 93),Z5439,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 Z2446 107),Z6955,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3505,(R Z7645 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3826,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z830 1),(R Z4926 u102 102),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1821 36),Z5820,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2746,(R Z7136 u28 28),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z362 71),Z4094,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1076,(R Z5207 u90 90),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6769 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7271,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z553,Z4359,Z553,Z553⟩,⟨Z1228,(R Z5342 u90 90),Z1228,Z1228⟩,⟨Z2287,Z6868,Z2287,Z2287⟩,⟨Z3335,Z7470,Z3335,Z3335⟩⟩,⟨⟨(R Z701 u94 94),Z4734,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1577 u29 29),Z5500,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2495,Z6988,Z2495,Z2495⟩,⟨Z3572,(R Z7741 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,(R (R Z7768 u28 28) u116 116),(R u65 Z23 65)⟩,⟨(R u71 Z745 71),(R (R Z4788 u90 90) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u30 Z1608 30),Z5614,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u114 Z2596 114),(R Z7036 u116 116),(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨Z272,Z3868,Z272,Z272⟩,⟨(R u114 (R u84 Z906 84) 114),Z4953,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1914,Z5871,Z1914,Z1914⟩,⟨Z2827,Z7182,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z424 65),Z4228,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1128 u94 94),(R Z5260 u102 102),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2186 u122 122),Z6805,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3029 57),Z7324,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z588,(R Z4523 u102 102),Z588,Z588⟩,⟨(R Z1366 u28 28),(R Z5379 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2377 126),Z6892,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3412,Z7580,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R Z7813 u116 116),(R u1 Z39 1)⟩,⟨Z784,Z4835,Z784,Z784⟩,⟨(R u1 Z1666 1),Z5647,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,Z7062,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z312 7),Z3998,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z998 84),Z5016,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1995 7),Z6736,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2856,Z7211,Z2856,Z2856⟩⟩,⟨⟨Z477,(R Z4264 u90 90),Z477,Z477⟩,⟨(R u71 Z1167 71),Z5290,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2234 107),Z6828,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7372 u40 40),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),Z4623,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1426,(R Z5410 u90 90),Z1426,Z1426⟩,⟨Z2431,Z6919,Z2431,Z2431⟩,⟨Z3454,(R Z7613 u40 40),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3795,(R (R Z7844 u40 40) u116 116),(R u65 Z71 65)⟩,⟨Z805,Z4884,Z805,Z805⟩,⟨(R u36 Z1713 36),(R Z5746 u102 102),(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨(R u36 Z2674 36),(R Z7102 u40 40),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z330 71),Z4044,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1030,Z5054,Z1030,Z1030⟩,⟨(R (R Z2078 u100 100) u102 102),Z6756,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2876,(R Z7243 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R u107 Z523 107),(R Z4304 u90 90),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u84 Z1213 84),Z5312,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u36 Z2260 36),(R Z6851 u40 40),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3257,(R Z7442 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u30 Z669 30),Z4698,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5469,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6964,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3521,(R Z7690 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z194,Z3830,Z194,Z194⟩,⟨(R u65 Z847 65),Z4932,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1828 36),Z5833,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2758,(R Z7150 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z366 71),Z4114,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1081 30),Z5214,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2128 121),Z6775,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2941 57),(R Z7276 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z561,Z4367,Z561,Z561⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5348 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2313,(R Z6874 u40 40),Z2313,Z2313⟩,⟨Z3351,(R (R Z7481 u40 40) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z705,Z4743,Z705,Z705⟩,⟨(R u93 Z1581 93),Z5505,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2504 u128 128),(R (R Z6996 u28 28) u40 40),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3609,(R Z7748 u28 28),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3616,(R Z7753 u28 28),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),(R Z4768 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1588,(R Z5600 u102 102),Z1588,Z1588⟩,⟨(R u57 Z2522 57),(R Z7017 u40 40),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3840,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z856 65),(R Z4937 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u36 Z1839 36) u40 40),Z5846,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R Z2769 u125 125),(R Z7158 u40 40),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z386,Z4195,Z386,Z386⟩,⟨Z1103,Z5221,Z1103,Z1103⟩,⟨(R (R Z2159 u46 46) u58 58),Z6785,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),(R (R Z7285 u40 40) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z574,Z4443,Z574,Z574⟩,⟨(R u30 Z1305 30),(R (R Z5365 u90 90) u102 102),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2321 u61 61),(R Z6879 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3372,(R Z7507 u40 40),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R (R Z7789 u40 40) u116 116),(R u65 Z28 65)⟩,⟨Z754,(R Z4795 u90 90),Z754,Z754⟩,⟨Z1637,Z5628,Z1637,Z1637⟩,⟨(R (R u114 Z2611 114) u122 122),Z7041,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R Z295 u102 102),Z3883,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z940 u20 20),Z4981,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1923,Z6716,Z1923,Z1923⟩,⟨Z2836,(R Z7192 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z436,Z4242,Z436,Z436⟩,⟨(R u7 Z1139 7),(R Z5266 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2219 107),Z6812,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7335,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z593,(R Z4551 u102 102),Z593,Z593⟩,⟨Z1377,(R Z5393 u90 90),Z1377,Z1377⟩,⟨(R u126 Z2393 126),Z6897,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,(R Z7590 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R Z7823 u40 40),(R u1 Z44 1)⟩,⟨Z794,(R Z4858 u102 102),Z794,Z794⟩,⟨(R u65 Z1689 65),(R Z5710 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,(R Z7077 u40 40),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),Z4010,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1007 84),Z5032,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2012 71),(R Z6743 u40 40),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2862,Z7221,Z2862,Z2862⟩⟩,⟨⟨Z488,(R Z4283 u90 90),Z488,Z488⟩,⟨(R u71 Z1175 71),Z5296,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2239 107),Z6835,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7390 u40 40) u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u93 Z635 93),Z4644,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u84 Z1437 84),(R Z5415 u90 90),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2437,Z6926,Z2437,Z2437⟩,⟨Z3473,(R Z7623 u40 40),Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z810,Z4896,Z810,Z810⟩,⟨(R (R Z1760 u100 100) u102 102),Z5771,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2735,(R Z7123 u40 40),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z335 7),Z4063,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1049 u29 29),(R Z5198 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2083,Z6761,Z2083,Z2083⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7253 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4319,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u84 Z1221 84),(R Z5320 u90 90),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2271 107),(R Z6861 u116 116),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3263 u125 125),Z7454,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z683,Z4711,Z683,Z683⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5484,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2482,Z6975,Z2482,Z2482⟩,⟨Z3547,(R Z7713 u40 40),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R (R Z7757 u28 28) u116 116),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),Z4777,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1592 93),(R Z5605 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7023,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨Z247,Z3859,Z247,Z247⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4944 u90 90),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1874,Z5852,Z1874,Z1874⟩,⟨(R u126 (R u114 Z2803 114) 126),(R Z7164 u40 40),(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4211 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1114,Z5240,Z1114,Z1114⟩,⟨Z2171,(R Z6791 u116 116),Z2171,Z2171⟩,⟨(R u121 Z2962 121),Z7300,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z579,Z4455,Z579,Z579⟩,⟨Z1355,(R (R Z5370 u90 90) u102 102),Z1355,Z1355⟩,⟨Z2334,Z6885,Z2334,Z2334⟩,⟨Z3378,(R Z7520 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7800,(R u65 Z32 65)⟩,⟨Z771,Z4800,Z771,Z771⟩,⟨(R Z1653 u94 94),Z5634,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2620,Z7049,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z302 7),Z3915,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z945 84),Z4987,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6720,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2848,(R Z7200 u116 116),Z2848,Z2848⟩⟩,⟨⟨Z456,Z4248,Z456,Z456⟩,⟨(R u7 Z1146 7),Z5273,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2223 107),Z6818,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3057 121),Z7345,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z597,Z4570,Z597,Z597⟩,⟨Z1388,(R Z5398 u90 90),Z1388,Z1388⟩,⟨Z2405,Z6903,Z2405,Z2405⟩,⟨Z3434,(R Z7594 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R Z7828 u116 116),(R u65 Z64 65)⟩,⟨Z798,Z4864,Z798,Z798⟩,⟨(R u65 Z1698 65),(R Z5716 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),Z7081,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4022,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1017 84),Z5038,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2019 71),Z6748,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2866,Z7231,Z2866,Z2866⟩⟩,⟨⟨(R Z492 u90 90),(R Z4295 u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R Z1203 u20 20),Z5305,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u36 Z2253 36),(R Z6841 u28 28),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z7413 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z652,Z4663,Z652,Z652⟩,⟨(R Z1443 u90 90),Z5433,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2441,(R Z6936 u28 28),Z2441,Z2441⟩,⟨Z3500,(R Z7638 u40 40),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z823 1),(R Z4921 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1808 107),Z5784,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7132 u28 28) u40 40),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),Z4083,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1064 93),(R Z5204 u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2115 121),Z6766,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7267 u40 40),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z548,Z4352,Z548,Z548⟩,⟨(R u84 Z1225 84),(R Z5325 u90 90),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2278 107),Z6865,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3323,(R Z7466 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z693,Z4727,Z693,Z693⟩,⟨Z1553,Z5491,Z1553,Z1553⟩,⟨Z2489,(R Z6980 u116 116),Z2489,Z2489⟩,⟨Z3564,Z7722,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R (R Z7762 u28 28) u40 40),(R u65 Z20 65)⟩,⟨(R u71 Z739 71),Z4783,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1598,Z5610,Z1598,Z1598⟩,⟨(R u121 Z2550 121),(R Z7027 u40 40),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z269,Z3863,Z269,Z269⟩,⟨(R u114 Z897 114),(R Z4949 u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1894,Z5867,Z1894,Z1894⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7170 u116 116),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4224,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1124 u94 94),Z5245,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2180,Z6800,Z2180,Z2180⟩,⟨(R u57 Z3019 57),Z7314,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z583,Z4464,Z583,Z583⟩,⟨(R Z1363 u28 28),(R Z5375 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2345 u125 125),Z6889,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3386,(R (R Z7559 u40 40) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R Z7809 u40 40),(R u1 Z36 1)⟩,⟨Z780,Z4831,Z780,Z780⟩,⟨(R (R Z1658 u94 94) u128 128),Z5644,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2632,Z7056,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z308 7),(R Z3985 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z952 84),(R Z5010 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1990 7),Z6731,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2853,Z7208,Z2853,Z2853⟩⟩,⟨⟨Z467,(R Z4255 u90 90),Z467,Z467⟩,⟨(R u71 Z1161 71),Z5285,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2228 107),(R Z6824 u40 40),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3071,(R Z7358 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z621,Z4583,Z621,Z621⟩,⟨Z1392,(R Z5402 u90 90),Z1392,Z1392⟩,⟨(R Z2427 u43 43),Z6911,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3445,Z7606,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R (R Z7835 u40 40) u116 116),(R u65 Z68 65)⟩,⟨Z802,Z4876,Z802,Z802⟩,⟨(R u65 Z1704 65),(R Z5736 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,(R Z7093 u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),Z4038,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5048,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2064,Z6752,Z2064,Z2064⟩,⟨Z2873,Z7240,Z2873,Z2873⟩⟩,⟨⟨(R Z518 u43 43),(R Z4299 u90 90),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1209 84),Z5309,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u36 Z2257 36),(R Z6845 u28 28),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7432 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z663,Z4670,Z663,Z663⟩,⟨(R u93 Z1490 93),(R Z5461 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2451,(R Z6957 u116 116),Z2451,Z2451⟩,⟨Z3506,(R Z7649 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3827,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z840 65),Z4927,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1822 36),Z5821,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2749,(R Z7140 u40 40),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z363 71),Z4095,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1077,Z5209,Z1077,Z1077⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6772,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7273 u40 40),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z555,Z4363,Z555,Z555⟩,⟨Z1232,(R Z5344 u90 90),Z1232,Z1232⟩,⟨(R Z2294 u100 100),(R Z6869 u40 40),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3337,(R Z7472 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z702 u94 94),(R Z4735 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1578,Z5501,Z1578,Z1578⟩,⟨Z2498,(R Z6990 u116 116),Z2498,Z2498⟩,⟨Z3574,(R Z7742 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3663,(R Z7771 u40 40),(R u65 Z24 65)⟩,⟨(R u71 Z746 71),(R Z4789 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u30 Z1609 30),Z5615,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u114 Z2605 114),Z7037,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z285,Z3875,Z285,Z285⟩,⟨(R u114 Z909 114),Z4956,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1919 u102 102),Z5872,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2828,(R Z7183 u40 40),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z427 65),Z4235,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1129,(R Z5261 u102 102),Z1129,Z1129⟩,⟨(R Z2187 u122 122),Z6806,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3031 57),Z7326,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z589,(R Z4535 u102 102),Z589,Z589⟩,⟨Z1370,(R Z5380 u90 90),Z1370,Z1370⟩,⟨(R u126 Z2380 126),Z6893,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3413,(R Z7583 u40 40),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R Z7815 u116 116),(R u1 Z40 1)⟩,⟨Z785,Z4836,Z785,Z785⟩,⟨(R u1 Z1672 1),Z5648,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,(R Z7063 u40 40),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),Z3999,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z999 84),Z5018,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1996 7),(R Z6738 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2857,(R Z7213 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z479,(R (R Z4271 u90 90) u102 102),Z479,Z479⟩,⟨(R u71 Z1169 71),Z5291,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2235 107),Z6831,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7378 u40 40),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u93 Z628 93),Z4631,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1427,(R Z5411 u90 90),Z1427,Z1427⟩,⟨(R u107 Z2432 107),Z6920,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3469,Z7614,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z88,Z3800,(R Z7845 u40 40),Z88⟩,⟨Z806,Z4886,Z806,Z806⟩,⟨(R u36 Z1723 36),(R Z5748 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2683 36),Z7107,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z331 71),Z4046,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1044 u29 29),Z5056,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6757,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z2877,Z7244,Z2877,Z2877⟩⟩,⟨⟨(R u107 Z526 107),(R Z4306 u90 90),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1215 84),(R Z5314 u90 90),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2261,Z6856,Z2261,Z2261⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7446 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z674 u46 46),Z4700,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5470,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6965,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3522,(R Z7694 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3831,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z849 65),Z4933,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1832 36),Z5835,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2761,(R Z7153 u40 40),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z367 71),Z4115,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1082,Z5215,Z1082,Z1082⟩,⟨Z2136,(R Z6777 u116 116),Z2136,Z2136⟩,⟨(R u57 Z2945 57),(R Z7278 u40 40),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z564,(R Z4427 u102 102),Z564,Z564⟩,⟨(R u121 Z1276 121),(R Z5349 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6875 u40 40),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3352,(R Z7482 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z707 7),Z4746,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1582 93),Z5506,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2505 u128 128),(R Z6998 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3610,(R (R Z7749 u28 28) u40 40),Z3610,Z3610⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35853 ok35853)
