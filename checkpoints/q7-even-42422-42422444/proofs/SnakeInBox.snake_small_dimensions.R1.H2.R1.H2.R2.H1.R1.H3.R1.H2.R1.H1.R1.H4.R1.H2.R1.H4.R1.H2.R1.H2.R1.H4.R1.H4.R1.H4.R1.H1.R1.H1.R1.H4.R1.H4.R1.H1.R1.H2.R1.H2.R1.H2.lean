import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s29031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (node (lf 15235063971) (lf 981868288764755992) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1103475376321282056) (lf 1630279) (lf 1630279)) (node (lf 132506789404901) (lf 7305658332095684329492) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 352267) (lf 810742499986800684) (lf 352267) (lf 352267)) (node (lf 102266259734699) (lf 8855464070661142249516) (lf 102266259734699) (lf 102266259734699)) (node (lf 8707854109071898132676) (lf 1103496268653133856) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 974899) (lf 1071939182069006358) (lf 974899) (lf 974899))) (node (node (lf 46732801122323) (lf 1116992772206690358) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140480991253) (lf 8043618185729653817398) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530389) (lf 1103496271203270726) (lf 119311307530389) (lf 119311307530389)) (node (lf 3547567) (lf 7305793452179133595690) (lf 3547567) (lf 3547567))) (node (node (lf 12550627475) (lf 1035953265466703883) (lf 12550627475) (lf 12550627475)) (node (lf 483381) (lf 8412697194487219961932) (lf 483381) (lf 483381)) (node (lf 1859683) (lf 5534689831825006821388) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 1044953874765250640) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3408241) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 6715425585324827770924) (lf 125906229436579) (lf 125906229436579)) (node (lf 15637995657) (lf 1103473177566429196) (lf 15637995657) (lf 15637995657)) (node (lf 16712081641) (lf 828750302432985110) (lf 16712081641) (lf 16712081641))) (node (node (lf 647179) (lf 94565113888779) (lf 647179) (lf 647179)) (node (lf 130303739125901) (lf 9150404814656219037748) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 1103509463061299236) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 118757993611296) (lf 2040053) (lf 2040053))) (node (node (lf 14295670933) (lf 1116994971229945914) (lf 14295670933) (lf 14295670933)) (node (lf 11437512780695877238806) (lf 8855392018564662329398) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1540295950055555094) (lf 1103512766159634536) (lf 1540295950055555094) (lf 1540295950055555094)) (node (lf 3293455) (lf 118760006991920) (lf 3293455) (lf 3293455))) (node (node (lf 120957017735316) (lf 1117024658043895920) (lf 120957017735316) (lf 120957017735316)) (node (lf 12819325103) (lf 9150566961834990714964) (lf 12819325103) (lf 12819325103)) (node (lf 1603338648727339076) (lf 8781316788803793485836) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3227975))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 8412535047308448284716) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 1103490770289606676) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 101165136478230) (lf 1957999) (lf 1957999))) (node (node (lf 2214731789) (lf 954862082686615563) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 8855355988668131672116) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 1103490771766001706) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 972888581192892452) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768329) (lf 981901273039798283) (lf 18143619768329) (lf 18143619768329)) (node (lf 9076653868811560468630) (lf 1080963973644107830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120960977617098) (lf 7231799291609604079624) (lf 120960977617098) (lf 120960977617098)) (node (lf 3293467) (lf 108863999950918) (lf 3293467) (lf 3293467))) (node (node (lf 10805829783) (lf 8412526029114077249560) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 1026940568922259546) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 7453232280287582666764) (lf 61029942616103) (lf 61029942616103)) (lf 3260753))) (node (node (node (lf 1122439) (lf 819738698689216523) (lf 1122439) (lf 1122439)) (node (lf 101166211170440) (lf 9150503889449974857772) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388921925) (lf 1103509462121775126) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856716849) (lf 7674737329858134196246) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 1116991672695062580) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 8486511179185817124916) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 134704134553680) (lf 6107603027) (lf 6107603027)) (node (lf 16577847487) (lf 1044936279760633894) (lf 16577847487) (lf 16577847487))) (node (node (lf 101715094446217) (lf 1026940568519524363) (lf 101715094446217) (lf 101715094446217)) (node (lf 1531963) (lf 8486511182484352008250) (lf 1531963) (lf 1531963)) (node (lf 6510338127) (lf 8560036922513145774088) (lf 6510338127) (lf 6510338127)) (node (lf 3260715) (lf 7453376426261984362564) (lf 3260715) (lf 3260715))) (node (node (lf 1319065) (lf 8486340027006813945880) (lf 1319065) (lf 1319065)) (node (lf 11953940561512599404548) (lf 9150666047623862812768) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 135805726941351) (lf 7453376395475658784780) (lf 135805726941351) (lf 135805726941351)) (lf 3490139)))) (node (node (node (node (lf 548869) (lf 3228009) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 8486511163792654336024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893165251) (lf 1103489669972656136) (lf 13893165251) (lf 13893165251)) (node (lf 16175145191) (lf 118757188304916) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887797105876965343236) (lf 837764092583575563) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941055131685) (lf 9150620983040286703660) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 1103512761327796256) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1666396739890462770) (lf 972870988335497242) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10182981044251920580612) (lf 981886982408585274) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973625493) (lf 837769593363054646) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002018649834406036) (lf 1103512763877933126) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260681) (lf 8781541985277836836906) (lf 3260681) (lf 3260681))) (node (node (lf 120409073901723) (lf 1080989262411497483) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564735) (lf 1008918473831350348) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 6124985642184786214924) (lf 6913024067) (lf 6913024067)) (node (lf 3522871) (lf 1071984269159415912) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597587) (lf 3506545) (lf 1597587) (lf 1597587)) (node (lf 12148056197) (lf 8043591158634331406380) (lf 12148056197) (lf 12148056197)) (node (lf 15638143173) (lf 1103486371706159116) (lf 15638143173) (lf 15638143173)) (node (lf 58830516477995) (lf 7305649325995941199894) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187975) (lf 1116987274648551468) (lf 1187975) (lf 1187975)) (node (lf 129753983303820) (lf 8264979113515059462196) (lf 129753983303820) (lf 129753983303820)) (node (lf 13893198023) (lf 134702523793446) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 972888580924456992) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 981896874993221643) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091751) (lf 9150566945342316298294) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950553) (lf 8559919828922833928200) (lf 16711950553) (lf 16711950553)) (node (lf 3277077) (lf 1071965570347876400) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 7822194189957278826520) (lf 1302559) (lf 1302559)) (node (lf 12752191648) (lf 9150593983432754987092) (lf 12752191648) (lf 12752191648)) (node (lf 1603338648727093284) (lf 6125012663782550487052) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3195211))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 7527109346167288709164) (lf 15503581351) (lf 15503581351)) (node (lf 99740291179273090748661770) (lf 1103509461987557396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833839) (lf 936849887629803542) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473609) (lf 1008905281637974068) (lf 3288473609) (lf 3288473609)) (node (lf 12819226791) (lf 8412670159695316156468) (lf 12819226791) (lf 12819226791)) (node (lf 15101206733) (lf 134702925594672) (lf 15101206733) (lf 15101206733)) (node (lf 25233924214) (lf 7305676356389798494246) (lf 25233924214) (lf 25233924214))) (node (node (lf 1261025489527685128) (lf 1026937269984591883) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12416639129) (lf 8412634134196832010298) (lf 12416639129) (lf 12416639129)) (node (lf 15101305051) (lf 675614717204676616) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 118761215950928) (lf 3277089) (lf 3277089))) (node (node (lf 12819095703) (lf 9150395792063801491480) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 9150621008329054142554) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 972870987395973132) (lf 56631493189671) (lf 56631493189671)) (lf 3424597))) (node (node (node (lf 1122313) (lf 954846689523597323) (lf 1122313) (lf 1122313)) (node (lf 127555698213000) (lf 954857686116761644) (lf 127555698213000) (lf 127555698213000)) (node (lf 1495239061920104516) (lf 1103490770692259866) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 13577312605488242360368) (lf 8781541974282720559126) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1812127763) (lf 837769590141796363) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 8486529193584326639668) (lf 12282405043) (lf 12282405043)) (node (lf 6107586627) (lf 134706147819630) (lf 6107586627) (lf 6107586627)) (node (lf 1949886) (lf 972891879862042662) (lf 1949886) (lf 1949886))) (node (node (lf 119309428007049) (lf 1117012563415990362) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638576115755) (lf 1026922976736215098) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332689952801) (lf 101164196954120) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506477) (lf 972888583474593862) (lf 3506477) (lf 3506477))) (node (node (lf 10805780625) (lf 8265060162915189489688) (lf 10805780625) (lf 10805780625)) (node (lf 14295802051) (lf 9150666049822886068324) (lf 14295802051) (lf 14295802051)) (node (lf 9076870068535266394278) (lf 8560199054298754662412) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375457)))) (node (node (node (node (lf 286739) (lf 3391851) (lf 286739) (lf 286739)) (node (lf 55528894275589) (lf 8486529178191163850776) (lf 55528894275589) (lf 55528894275589)) (node (lf 14564253893) (lf 134704671031304) (lf 14564253893) (lf 14564253893)) (node (lf 1908967) (lf 972881983049285652) (lf 1908967) (lf 1908967))) (node (node (lf 13758505101) (lf 954857684640038923) (lf 13758505101) (lf 13758505101)) (node (lf 24741897609229) (lf 7527091336166825705524) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 134702523777060) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 7453376403172240179226) (lf 2007219) (lf 2007219))) (node (node (lf 14295408787) (lf 1026922978682372154) (lf 14295408787) (lf 14295408787)) (node (lf 1098979476296204436) (lf 8043699250522946633782) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6376022087) (lf 134704671621200) (lf 6376022087) (lf 6376022087)) (node (lf 3195149) (lf 8560199070791429079082) (lf 3195149) (lf 3195149))) (node (node (lf 10805797005) (lf 1080990363466727526) (lf 10805797005) (lf 10805797005)) (node (lf 12819325087) (lf 9150611993433217990732) (lf 12819325087) (lf 12819325087)) (node (lf 15369789635) (lf 7010429357724455305228) (lf 15369789635) (lf 15369789635)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3473779) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 810742498040643628) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335753) (lf 1103509461450686476) (lf 14564335753) (lf 14564335753)) (node (lf 1630361895557480490) (lf 828753600967917590) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433735) (lf 819754091852234763) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 8855274923874838855732) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1103492970520854566) (lf 1712209) (lf 1712209)) (node (lf 974951) (lf 7453250307880231714852) (lf 974951) (lf 974951))) (node (node (lf 6715326495144419672198) (lf 1035940071326973963) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802102669463) (lf 8855446061760190873654) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 5682272789415183171592) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 127557845188656) (lf 3408153) (lf 3408153))) (node (node (lf 6375612447) (lf 774702705905336344) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1035944469642133588) (lf 4765294659) (lf 4765294659)) (node (lf 130307497435301) (lf 693631314737446924) (lf 130307497435301) (lf 130307497435301)) (lf 3375437))) (node (node (node (lf 13221666949) (lf 119855827861515) (lf 13221666949) (lf 13221666949)) (node (lf 11208532105) (lf 8412553061706957799468) (lf 11208532105) (lf 11208532105)) (node (lf 120410282221763) (lf 1103475377260806166) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194319) (lf 1071957876451164182) (lf 16175194319) (lf 16175194319))) (node (node (lf 5436219409) (lf 1035926879402246196) (lf 5436219409) (lf 5436219409)) (node (lf 1369121227842879504) (lf 9150539922645040398388) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 132505178579089) (lf 134704133701680) (lf 132505178579089) (lf 132505178579089)) (node (lf 1121531563521933528) (lf 118758396264486) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 119307280507029) (lf 116555346771979) (lf 119307280507029) (lf 119307280507029)) (node (lf 12416622745) (lf 8265096210403906191418) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 720650710391455752) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 127557845844072) (lf 3162407) (lf 3162407))) (node (node (lf 1297054836638023696) (lf 8412535036313332006936) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1613893) (lf 8486529217773582450784) (lf 1613893) (lf 1613893)) (node (lf 128108608643271) (lf 909804095509233676) (lf 128108608643271) (lf 128108608643271)) (lf 3359063))) (node (node (node (lf 1188963496369373188) (lf 1026904286984699928) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 58827831894059) (lf 8486484153190006341676) (lf 58827831894059) (lf 58827831894059)) (node (lf 130306155323595) (lf 1103472079396962336) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507192074449) (lf 972891878788300822) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013707411) (lf 981884783385329718) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 1035926877456089140) (lf 12550856883) (lf 12550856883)) (node (lf 14295916691) (lf 134702925856830) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 891806189405732906) (lf 3227907) (lf 3227907))) (node (node (lf 7969822190145161576584) (lf 1035951068658057312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 105015911276715) (lf 8855473085556978401338) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556703776) (lf 118759604944904) (lf 193520556703776) (lf 193520556703776)) (node (lf 3244337) (lf 8781587036667273412678) (lf 3244337) (lf 3244337))) (node (node (lf 2617548835) (lf 9150503878454858579992) (lf 2617548835) (lf 2617548835)) (node (lf 15369609413) (lf 1117024657037197418) (lf 15369609413) (lf 15369609413)) (node (lf 9076870067985174806694) (lf 675621311187435540) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3539307) (lf 1106053) (lf 1106053)) (node (lf 12148056227) (lf 8855473066865280729112) (lf 12148056227) (lf 12148056227)) (node (lf 15638077639) (lf 1103463281961631756) (lf 15638077639) (lf 15638077639)) (node (lf 16712016101) (lf 972891878654083092) (lf 16712016101) (lf 16712016101))) (node (node (lf 918828891648401540) (lf 1026915279751708683) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3288702989) (lf 8412535051706494795828) (lf 3288702989) (lf 3288702989)) (node (lf 6375989323) (lf 1103492970386636836) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 828753601639006240) (lf 1859795) (lf 1859795))) (node (node (lf 117108257235077) (lf 102263641948218) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307581975) (lf 8855355989767643299894) (lf 34638307581975) (lf 34638307581975)) (node (lf 6375923735) (lf 134705745428584) (lf 6375923735) (lf 6375923735)) (node (lf 3162383) (lf 108863999754288) (lf 3162383) (lf 3162383))) (node (node (lf 14832378005) (lf 131948912394251) (lf 14832378005) (lf 14832378005)) (node (lf 1564855) (lf 9150666036628746534988) (lf 1564855) (lf 1564855)) (node (lf 1035953273856082082) (lf 7674512144379207122956) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 7527091331768779194412) (lf 1368103) (lf 1368103)) (node (lf 1044949476048404616) (lf 1103473178103300116) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15906676941) (lf 747680007824130070) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695919) (lf 918833285130780679) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 8265060178308352278580) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632502292496) (lf 1103509463195516966) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130791) (lf 1044925280483147812) (lf 16712130791) (lf 16712130791))) (node (node (lf 819742003734659206) (lf 1080976068271767563) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 9150611981338590085174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275482) (lf 6272568599774962565128) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162395) (lf 1044942878038360132) (lf 3162395) (lf 3162395))) (node (node (lf 4228112407) (lf 6862999526919656341528) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 9150666041026793046100) (lf 5033746499) (lf 5033746499)) (node (lf 9003074083391570215076) (lf 972867688861040652) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539277))) (node (node (node (lf 73735) (lf 774702701744422923) (lf 73735) (lf 73735)) (node (lf 12416491657) (lf 9150422824656682041388) (lf 12416491657) (lf 12416491657)) (node (lf 119860593524939) (lf 1103490770423824406) (lf 119860593524939) (lf 119860593524939)) (node (lf 1080995317645164718) (lf 7674728322658879438870) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10805715081) (lf 98963160465419) (lf 10805715081) (lf 10805715081)) (node (lf 1369155862660481040) (lf 981883681927544884) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 132506252353681) (lf 134706147213360) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007277) (lf 909828290939273254) (lf 2007277) (lf 2007277))) (node (node (lf 101715094462601) (lf 1117009263874179083) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515673) (lf 8412697184591615311930) (lf 1515673) (lf 1515673)) (node (lf 1810645) (lf 972867688592605192) (lf 1810645) (lf 1810645)) (node (lf 3326247) (lf 972888582937722942) (lf 3326247) (lf 3326247))) (node (node (lf 1319071) (lf 7822257240352062128152) (lf 1319071) (lf 1319071)) (node (lf 55531042086981) (lf 1035951066711900256) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 936849886958714892) (lf 131407143526599) (lf 131407143526599)) (lf 3359067))) (node (node (node (lf 1187977) (lf 83569997447179) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 8412724198492798189612) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871693) (lf 1103486373048336416) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507124990160) (lf 118757322899478) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14161207443) (lf 1035927978913873974) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1116991671688314932) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 134704671522884) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 891813892698193962) (lf 3318163) (lf 3318163))) (node (node (lf 10404368998033136959498) (lf 1080987064931844192) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 104466155454618) (lf 9150666026733141884986) (lf 104466155454618) (lf 104466155454618)) (node (lf 123709823844512) (lf 1044953869933412360) (lf 123709823844512) (lf 123709823844512)) (node (lf 3391797) (lf 8781587038866296668234) (lf 3391797) (lf 3391797))) (node (node (lf 6644097059) (lf 8855392002071987912728) (lf 6644097059) (lf 6644097059)) (node (lf 125908377247941) (lf 1103466580228128776) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642343) (lf 720657307461222420) (lf 66528037642343) (lf 66528037642343)) (lf 3424613))))) (node (node (node (node (node (lf 90117) (lf 3408231) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 8855419023669752184856) (lf 11476983971) (lf 11476983971)) (node (lf 6912794691) (lf 134699301601288) (lf 6912794691) (lf 6912794691)) (node (lf 136904835916005) (lf 972868788909555732) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 614411) (lf 810742494416699403) (lf 614411) (lf 614411)) (node (lf 102266125508770) (lf 9150611975841031946284) (lf 102266125508770) (lf 102266125508770)) (node (lf 8117504253868195217548) (lf 134704671227936) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811091) (lf 8781695096670051434518) (lf 811091) (lf 811091))) (node (node (lf 46732801155093) (lf 918836583665713163) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557072917) (lf 8264979114614571089974) (lf 3557072917) (lf 3557072917)) (node (lf 121510599237781) (lf 134704671539270) (lf 121510599237781) (lf 121510599237781)) (node (lf 3178761) (lf 972885283060613162) (lf 3178761) (lf 3178761))) (node (node (lf 14698111123) (lf 125353386131556) (lf 14698111123) (lf 14698111123)) (node (lf 483373) (lf 981896876067078220) (lf 483373) (lf 483373)) (node (lf 6913040483) (lf 5682263784414951669772) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 1071975472529522768) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 6862999537914772619308) (lf 12148121765) (lf 12148121765)) (node (lf 14564335813) (lf 1103475376589717516) (lf 14564335813) (lf 14564335813)) (node (lf 1974505) (lf 972865490508840982) (lf 1974505) (lf 1974505))) (node (node (lf 647199) (lf 1080958477629521964) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 7527109350565335220276) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 1103512761596231716) (lf 14027448523) (lf 14027448523)) (node (lf 2007269) (lf 8560172043696106668064) (lf 2007269) (lf 2007269))) (node (node (lf 7822230218758660702340) (lf 1116994970222805003) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503480342) (lf 9150539923744552026166) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101272277) (lf 5460866824533992112136) (lf 15101272277) (lf 15101272277)) (node (lf 3326223) (lf 118760409694256) (lf 3326223) (lf 3326223))) (node (node (lf 120957017735308) (lf 6641602569237720039448) (lf 120957017735308) (lf 120957017735308)) (node (lf 12819308705) (lf 8412724220483030745172) (lf 12819308705) (lf 12819308705)) (node (lf 1603338648727339044) (lf 5682272791614206427148) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 819749697295401004) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 1103496267847827476) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 891795194289455126) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 3288473613) (lf 981883680853491719) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 9150503893848021368884) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595533) (lf 1103496269324222506) (lf 132505178595533) (lf 132505178595533)) (node (lf 2039929) (lf 972891879727824932) (lf 2039929) (lf 2039929))) (node (node (lf 18143619751945) (lf 1008922873824018516) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416639157) (lf 1116992771199942710) (lf 12416639157) (lf 12416639157)) (node (lf 120960977617050) (lf 7305586267904576503816) (lf 120960977617050) (lf 120960977617050)) (node (lf 3178785) (lf 1044943977549987910) (lf 3178785) (lf 3178785))) (node (node (lf 12819112095) (lf 8486313005409049673752) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 8855464095949909688410) (lf 15235326147) (lf 15235326147)) (node (lf 57731273252903) (lf 828755799320117260) (lf 57731273252903) (lf 57731273252903)) (lf 3342673))) (node (node (node (lf 1237127) (lf 837753102634795032) (lf 1237127) (lf 1237127)) (node (lf 127555698213028) (lf 8043735273822407524396) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535388921869) (lf 1103472078994309146) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454063665) (lf 972886381230080022) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 1116991671687872523) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 1008905279691817012) (lf 3959873587) (lf 3959873587)) (node (lf 745555) (lf 16443441336) (lf 745555) (lf 745555)) (node (lf 2015470) (lf 1071957877524906022) (lf 2015470) (lf 2015470))) (node (node (lf 119307280490633) (lf 1035947770123173978) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228341803) (lf 1008908578226700346) (lf 4228341803) (lf 4228341803)) (node (lf 6510338079) (lf 7453250292487068925960) (lf 6510338079) (lf 6510338079)) (node (lf 3309867) (lf 7674755369545411149892) (lf 3309867) (lf 3309867))) (node (node (lf 1319057) (lf 837753100688637976) (lf 1319057) (lf 1319057)) (node (lf 11953940565910645915652) (lf 9150621013826612281444) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143297191) (lf 972886380558991372) (lf 131407143297191) (lf 131407143297191)) (lf 3162463)))) (node (node (node (node (lf 155659) (lf 3309929) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 1008889886529028120) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 1103490769484300296) (lf 15503777987) (lf 15503777987)) (node (lf 16175145191) (lf 891813891221798932) (lf 16175145191) (lf 16175145191))) (node (node (lf 81000834017446539126980612) (lf 918828887084204039) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288703019) (lf 1116987273641803820) (lf 3288703019) (lf 3288703019)) (node (lf 8707854109071898083468) (lf 1103473179177041956) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023669) (lf 1044919782925008922) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190675) (lf 981886979388424203) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098979476296319140) (lf 8855274924974350483510) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9002984002601856041108) (lf 1103496271471706186) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293449) (lf 7674755355251759988778) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868947) (lf 1117018060974129252) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732412989545260630046) (lf 9150593979034708475980) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181459523) (lf 6272559594774731063308) (lf 7181459523) (lf 7181459523)) (lf 3522875))) (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (node (lf 15369412773) (lf 8264952087519248678956) (lf 15369412773) (lf 15369412773)) (node (lf 14564237449) (lf 1103490769752735756) (lf 14564237449) (lf 14564237449)) (node (lf 1630363545429098570) (lf 7674584207470803320854) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302673) (lf 1116987273641295883) (lf 1302673) (lf 1302673)) (node (lf 129753983254668) (lf 8412553066105004310580) (lf 129753983254668) (lf 129753983254668)) (node (lf 16040714443) (lf 1103486373450989606) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 972891879459389472) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691175955) (lf 1026932874287022156) (lf 3691175955) (lf 3691175955)) (node (lf 105015777091735) (lf 8412724203990356328502) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272217) (lf 666607514862911496) (lf 15101272217) (lf 15101272217)) (node (lf 3162391) (lf 118760812396592) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 8043555118842196099096) (lf 2214846491) (lf 2214846491)) (node (lf 1556640) (lf 8486529211176512684116) (lf 1556640) (lf 1556640)) (node (lf 130307497681061) (lf 6272586616372495335436) (lf 130307497681061) (lf 130307497681061)) (lf 3244363))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 7822257251347178405932) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385788735498) (lf 1103469879702585366) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503521126143398363182) (lf 118759605059606) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5435957257) (lf 1008905279020367883) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 8486457135990288580660) (lf 16040452263) (lf 16040452263)) (node (lf 16174948557) (lf 134703328297008) (lf 16174948557) (lf 16174948557)) (node (lf 25233924200) (lf 972870989140803622) (lf 25233924200) (lf 25233924200))) (node (node (lf 88520954929301) (lf 1035944471588290644) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711622839) (lf 918836585679126586) (lf 16711622839) (lf 16711622839)) (node (lf 14832853205) (lf 8559964864919107715080) (lf 14832853205) (lf 14832853205)) (node (lf 3326241) (lf 114361558089808) (lf 3326241) (lf 3326241))) (node (node (lf 1318945) (lf 6863008534118911098904) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1080983764853407834) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 8560054939110678544396) (lf 61029808136231) (lf 61029808136231)) (lf 3473749))) (node (node (node (lf 9739988966106397196292) (lf 981868290710913048) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555698196616) (lf 9150539918246993887276) (lf 127555698196616) (lf 127555698196616)) (node (lf 1495239061920104460) (lf 134704671178778) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1657386792259289136) (lf 7674755344256643710998) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5570224147) (lf 918834384642424843) (lf 5570224147) (lf 5570224147)) (node (lf 12550840499) (lf 1026919678201331764) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 1103489673596534846) (lf 6107586579) (lf 6107586579)) (node (lf 3162371) (lf 118758396641318) (lf 3162371) (lf 3162371))) (node (node (lf 6789122479188201341064) (lf 1117012562409111563) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638576050203) (lf 8855464078357723643962) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818512) (lf 118756382998536) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522861) (lf 909835982688829510) (lf 3522861) (lf 3522861))) (node (node (lf 123705863905425) (lf 8412634115505134338072) (lf 123705863905425) (lf 123705863905425)) (node (lf 15369543875) (lf 1080990361923174502) (lf 15369543875) (lf 15369543875)) (node (lf 8781695141208057757862) (lf 8781559983183671934988) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3408225)))) (node (node (node (node (lf 548883) (lf 3441003) (lf 548883) (lf 548883)) (node (lf 10773132750418740527108) (lf 1026904285038542872) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15637995717) (lf 134699301978120) (lf 15637995717) (lf 15637995717)) (node (lf 136905372803301) (lf 7453376399873705295892) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11610988677) (lf 981879282806915083) (lf 11610988677) (lf 11610988677)) (node (lf 3020251149) (lf 7822239241346715402292) (lf 3020251149) (lf 3020251149)) (node (lf 6376005711) (lf 1103486373316771876) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 7674737332057157451802) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283283) (lf 1026922976333217803) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 8412634131997808754742) (lf 1499191) (lf 1499191)) (node (lf 6376022039) (lf 1103509466014089296) (lf 6376022039) (lf 6376022039)) (node (lf 3244301) (lf 972891880130478122) (lf 3244301) (lf 3244301))) (node (node (lf 14832378011) (lf 1080990361923141643) (lf 14832378011) (lf 14832378011)) (node (lf 1564859) (lf 1035940071595622476) (lf 1564859) (lf 1564859)) (node (lf 15369789603) (lf 7231790286609372577804) (lf 15369789603) (lf 15369789603)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3506547) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 8855247897879028072492) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638143113) (lf 1103464382010146836) (lf 15638143113) (lf 15638143113)) (node (lf 16175177957) (lf 7305658333195195957270) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695879) (lf 837768490630152199) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 9150422829054728552500) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 1103496269055787046) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798647) (lf 972870989006585892) (lf 7986798647) (lf 7986798647))) (node (node (lf 711652314142883974) (lf 112159246598220) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015642841239) (lf 9150593966940080570422) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 5903633718300100444168) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424537) (lf 130856380121136) (lf 3424537) (lf 3424537))) (node (node (lf 2080595991) (lf 8855211858086892765208) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 8855473099850629562452) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229124) (lf 8781343810401557757964) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3391821))) (node (node (node (lf 13221798021) (lf 123154362793995) (lf 13221798021) (lf 13221798021)) (node (lf 15637733541) (lf 8486340038001930223660) (lf 15637733541) (lf 15637733541)) (node (lf 120410416439491) (lf 134700241125398) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175194287) (lf 972881983183503382) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731940489) (lf 1035926877187244043) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 8265123228703135580212) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16175079633) (lf 16443441200) (lf 16175079633) (lf 16175079633)) (node (lf 1121531563521933496) (lf 855785095410728998) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88520954929289) (lf 1080980467862077524) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622837) (lf 8412670162993851039802) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 828750301493461000) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 130856380727406) (lf 3211559) (lf 3211559))) (node (node (lf 10625756950164884619280) (lf 8855256894083166552088) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 46734412128323) (lf 1026943867457142880) (lf 46734412128323) (lf 46734412128323)) (node (lf 135805726957799) (lf 118756651433996) (lf 135805726957799) (lf 135805726957799)) (lf 3408215))) (node (node (node (lf 1188963496839159814) (lf 1026904284635267083) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 90067113590792198824411146) (lf 981879283881033772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 1103473178908606496) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057856721) (lf 936831192174034966) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14161191059) (lf 981884780365135883) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 8855473082258443518004) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1103509464806129726) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 909820588183650346) (lf 3252619) (lf 3252619))) (node (node (lf 7969822190145161560200) (lf 1035951066443415563) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015911211163) (lf 9150620990736868098106) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890961617) (lf 8560172030501967134728) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309873) (lf 1071975471858434118) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 8265096191712208519192) (lf 2885984291) (lf 2885984291)) (node (lf 15369674949) (lf 1103458883646619656) (lf 15369674949) (lf 15369674949)) (node (lf 1908841) (lf 828744804740546580) (lf 1908841) (lf 1908841)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3162479) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 9150620972045170425880) (lf 15369281699) (lf 15369281699)) (node (lf 14027382921) (lf 1103464381473275916) (lf 14027382921) (lf 14027382921)) (node (lf 16712016101) (lf 118757188681748) (lf 16712016101) (lf 16712016101))) (node (node (lf 139275) (lf 1035922481355735084) (lf 139275) (lf 139275)) (node (lf 11068262641749675245580) (lf 8486322028001467220020) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731147) (lf 1103496268921569316) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7305658338692754096160) (lf 1859763) (lf 1859763))) (node (node (lf 117110136316053) (lf 102261695397899) (lf 117110136316053) (lf 117110136316053)) (node (lf 11437260579116744491030) (lf 9150503894947532996662) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1540295950055653446) (lf 134706148081774) (lf 1540295950055653446) (lf 1540295950055653446)) (node (lf 3211535) (lf 114361557975088) (lf 3211535) (lf 3211535))) (node (node (lf 14832377997) (lf 136348502524010) (lf 14832377997) (lf 14832377997)) (node (lf 1564847) (lf 8265123246295321624660) (lf 1564847) (lf 1564847)) (node (lf 1876069) (lf 972858892767887372) (lf 1876069) (lf 1876069)) (lf 3293509))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137507) (lf 7822239236948668891180) (lf 56628540137507) (lf 56628540137507)) (node (lf 1044953874094915720) (lf 134700106907668) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15906676909) (lf 7305676347593705472022) (lf 15906676909) (lf 15906676909))) (node (node (lf 927837191354318982) (lf 918833285130780683) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468971) (lf 8412634130898297126964) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540220432) (lf 1103512761730449446) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712130743) (lf 891813892295540772) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 1117004866834595916) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 1035927976967716918) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558295504352788506) (lf 675614714117668872) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195163) (lf 909835988728627270) (lf 3195163) (lf 3195163))) (node (node (lf 6375596055) (lf 7527082313574408159256) (lf 6375596055) (lf 6375596055)) (node (lf 6644359235) (lf 8412724223781565628506) (lf 6644359235) (lf 6644359235)) (node (lf 9003074085041038983332) (lf 8560027917512914272268) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178833))) (node (node (node (lf 188423) (lf 810731499300257799) (lf 188423) (lf 188423)) (node (lf 15637880997) (lf 7822338316140471222316) (lf 15637880997) (lf 15637880997)) (node (lf 119860459299010) (lf 1103496267982045206) (lf 119860459299010) (lf 119860459299010)) (node (lf 1974385) (lf 882787996645490710) (lf 1974385) (lf 1974385))) (node (node (lf 14026940553) (lf 1080962875676033076) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 8855419039062914973748) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 134703329247300) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007261) (lf 936849888703545382) (lf 2007261) (lf 2007261))) (node (node (lf 119307280507017) (lf 1008926172358901850) (lf 119307280507017) (lf 119307280507017)) (node (lf 2039993) (lf 8855419042361449857082) (lf 2039993) (lf 2039993)) (node (lf 1810637) (lf 828753600028393480) (lf 1810637) (lf 1810637)) (node (lf 3162411) (lf 972891881472655422) (lf 3162411) (lf 3162411))) (node (node (lf 15100813471) (lf 8043618169236979400728) (lf 15100813471) (lf 15100813471)) (node (lf 46734412128261) (lf 8855473106447699329120) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407143526567) (lf 118759604977676) (lf 131407143526567) (lf 131407143526567)) (lf 3391835))) (node (node (node (lf 1253513) (lf 1080947480969019403) (lf 1253513) (lf 1253513)) (node (lf 102815948431523) (lf 1008900881645305900) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724033677) (lf 1103489671583268896) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124957392) (lf 1044953870872936470) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12013756563) (lf 100064618692662) (lf 12013756563) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 9150666023434607001652) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 186922681647172) (lf 134703328510020) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326211) (lf 936849888971980842) (lf 3326211) (lf 3326211))) (node (node (lf 85232590957989897410068490) (lf 1117015861950873696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155389082) (lf 8265096220299510841420) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709823778976) (lf 1044909887320735752) (lf 123709823778976) (lf 123709823778976)) (node (lf 3473717) (lf 118760812560458) (lf 3473717) (lf 3473717))) (node (node (lf 11208532131) (lf 9150539907251877609496) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311429) (lf 1103469878763061256) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642341) (lf 828750302298767380) (lf 66528037642341) (lf 66528037642341)) (lf 3457381))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 9150566928849641881624) (lf 12013887651) (lf 12013887651)) (node (lf 6912860231) (lf 134702523547656) (lf 6912860231) (lf 6912860231)) (node (lf 15638257893) (lf 747678908312502292) (lf 15638257893) (lf 15638257893))) (node (node (lf 1155085) (lf 819749699241558060) (lf 1155085) (lf 1155085)) (node (lf 102266259726498) (lf 1035922479409578028) (lf 102266259726498) (lf 102266259726498)) (node (lf 8707800064226900869260) (lf 134700912590880) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811059) (lf 720660609083113498) (lf 811059) (lf 811059))) (node (node (lf 46732801122309) (lf 954865384644313146) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387137825643986964) (lf 8412553067204515938358) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311307415701) (lf 134703462727750) (lf 119311307415701) (lf 119311307415701)) (node (lf 3211529) (lf 7453376411968333201450) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 125351439925259) (lf 14698373275) (lf 14698373275)) (node (lf 434221) (lf 9150566957436944203852) (lf 434221) (lf 434221)) (node (lf 7181475939) (lf 5903624713299868942348) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 127557845188702) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 7527082324569524437036) (lf 11611185285) (lf 11611185285)) (node (lf 15638077637) (lf 134699570036748) (lf 15638077637) (lf 15638077637)) (node (lf 2040041) (lf 720658410059857942) (lf 2040041) (lf 2040041))) (node (node (lf 647215) (lf 1080958476085461003) (lf 647215) (lf 647215)) (node (lf 95119165653132) (lf 7822257255745224917044) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448519) (lf 1103475378334548006) (lf 14027448519) (lf 14027448519)) (node (lf 2007253) (lf 7453376406470775062560) (lf 2007253) (lf 2007253))) (node (node (lf 1237015) (lf 954875280248963148) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 8412697182392592056374) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 6272523563778688778248) (lf 16711885013) (lf 16711885013)) (node (lf 3195157) (lf 909835981346619440) (lf 3195157) (lf 3195157))) (node (node (lf 120956615032972) (lf 6862963498122637312024) (lf 120956615032972) (lf 120956615032972)) (node (lf 12752191648) (lf 1008922871877861460) (lf 12752191648) (lf 12752191648)) (node (lf 13134550210374361710628) (lf 7305586270103599759372) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342663))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 8855256905078282829868) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979607107) (lf 134704671129620) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856929871) (lf 118757322522646) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5435957261) (lf 981883683873701940) (lf 5435957261) (lf 5435957261)) (node (lf 12819226795) (lf 8043735278220454035508) (lf 12819226795) (lf 12819226795)) (node (lf 15101206735) (lf 1103509463463952426) (lf 15101206735) (lf 15101206735)) (node (lf 206716307161192) (lf 1044953871812460580) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1261025489527685140) (lf 1008922871206674443) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12416639157) (lf 9150666024534118629430) (lf 12416639157) (lf 12416639157)) (node (lf 120960977551514) (lf 7674521149379438624776) (lf 120960977551514) (lf 120960977551514)) (node (lf 3211553) (lf 1071965575314260038) (lf 3211553) (lf 3211553))) (node (node (lf 10671579287) (lf 810731502924365848) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 9150612001129799385178) (lf 13624729795) (lf 13624729795)) (node (lf 61029808365639) (lf 7305676342096147333132) (lf 61029808365639) (lf 61029808365639)) (lf 3375445))) (node (node (node (lf 1368199) (lf 837753097467133963) (lf 1368199) (lf 1368199)) (node (lf 127554490237064) (lf 8265096202707324796972) (lf 127554490237064) (lf 127554490237064)) (node (lf 42336231399437) (lf 1103473178505953306) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662138960) (lf 891795195900248086) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1812111379) (lf 837769590141796359) (lf 1812111379) (lf 1812111379)) (node (lf 3691405347) (lf 8855446060660679245876) (lf 3691405347) (lf 3691405347)) (node (lf 680003) (lf 16443179102) (lf 680003) (lf 680003)) (node (lf 16510730430) (lf 972886382303821862) (lf 16510730430) (lf 16510730430))) (node (node (lf 119309428007061) (lf 1035947767908483083) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840795) (lf 9150593969139103825978) (lf 3959840795) (lf 3959840795)) (node (lf 12913153249393756454942) (lf 972870987127537672) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3375405) (lf 972891881875308612) (lf 3375405) (lf 3375405))) (node (node (lf 15100813457) (lf 8855274908481676066840) (lf 15100813457) (lf 15100813457)) (node (lf 11953940565911115702276) (lf 1080989262411546724) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 135805189808295) (lf 8781541968785162420236) (lf 135805189808295) (lf 135805189808295)) (lf 3277151)))) (node (node (node (node (lf 286731) (lf 3342697) (lf 286731) (lf 286731)) (node (lf 55528894275619) (lf 8855446045267516456984) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 1103492968507588616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712016103) (lf 118759605043220) (lf 16712016103) (lf 16712016103))) (node (node (lf 9887797121270329483274) (lf 918828887084204043) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 26941055131661) (lf 9150666019036560490540) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1103475378200330276) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 118759605092378) (lf 2007267) (lf 2007267))) (node (node (lf 117108257235091) (lf 1008908580172857402) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098979476296319124) (lf 9150422830154240180278) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002017000365523092) (lf 134704671572042) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 972888581595545642) (lf 3326217) (lf 3326217))) (node (node (lf 981886983952621714) (lf 126452897759334) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325111) (lf 8486529206778466173004) (lf 12819325111) (lf 12819325111)) (node (lf 7181459491) (lf 666609713886167052) (lf 7181459491) (lf 7181459491)) (lf 3309885))) (node (node (node (lf 873787397950718084) (lf 3391859) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15369281669) (lf 8412526040109193527340) (lf 15369281669) (lf 15369281669)) (node (lf 15637979273) (lf 1103496267310956556) (lf 15637979273) (lf 15637979273)) (node (lf 1630363545429098538) (lf 972867689532129302) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433745) (lf 819754091852234759) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 8486340042399976734772) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1103489671985922086) (lf 16040714439) (lf 16040714439)) (node (lf 991351) (lf 1044953871544025120) (lf 991351) (lf 991351))) (node (node (lf 3691241495) (lf 1026932871938015243) (lf 3691241495) (lf 3691241495)) (node (lf 101717107859607) (lf 8486511180285328752694) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711884953) (lf 828743704423596040) (lf 16711884953) (lf 16711884953)) (node (lf 3227927) (lf 1044946171204288560) (lf 3227927) (lf 3227927))) (node (node (lf 2214846487) (lf 8264916047727113371672) (lf 2214846487) (lf 2214846487)) (node (lf 1507488) (lf 8855464092651374805076) (lf 1507488) (lf 1507488)) (node (lf 130307766132901) (lf 7305604284502109274124) (lf 130307766132901) (lf 130307766132901)) (lf 3260747))) (node (node (node (lf 13221601413) (lf 98965106622475) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 8043618180232095678508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813212455107) (lf 1103472078725873686) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175194343) (lf 101165136855062) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288604689) (lf 1026919680147488820) (lf 3288604689) (lf 3288604689)) (node (lf 16040583343) (lf 954862084163272756) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 134703462531120) (lf 14027432081) (lf 14027432081)) (node (lf 136905775456441) (lf 101166210220070) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84122774184073) (lf 1035944469373550603) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416639129) (lf 8855355991966666555450) (lf 12416639129) (lf 12416639129)) (node (lf 14832853197) (lf 8781325793804024987656) (lf 14832853197) (lf 14832853197)) (node (lf 3178789) (lf 1071971072872398928) (lf 3178789) (lf 3178789))) (node (node (lf 53328528793625) (lf 7527091320773662916632) (lf 53328528793625) (lf 53328528793625)) (node (lf 15235375299) (lf 1117012562409242714) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 8781415867995595816972) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490133))) (node (node (node (lf 9739988966106397196292) (lf 981868287690473483) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1400875) (lf 8265123224305089069100) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 134700509937690) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507192107241) (lf 972888580253368342) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 954863185621057590) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 8855464075059188760628) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 1103490773108179006) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 1044953871946678310) (lf 3187075) (lf 3187075))) (node (node (lf 7969714099905612644488) (lf 1026943869403299936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 32439015923739) (lf 9150611983537613340730) (lf 32439015923739) (lf 32439015923739)) (node (lf 193520556818464) (lf 1044909887320358920) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178801) (lf 8781560015069509140550) (lf 3178801) (lf 3178801))) (node (node (lf 15100813465) (lf 8486421091800106762264) (lf 15100813465) (lf 15100813465)) (node (lf 125908377182403) (lf 1117019159479009382) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076843046387410583718) (lf 1071975467966119948) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440993)))) (node (node (node (node (lf 548899) (lf 3457387) (lf 548899) (lf 548899)) (node (lf 10773348923200854310916) (lf 8855464059666025971736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13356277897) (lf 1103509461182251016) (lf 13356277897) (lf 13356277897)) (node (lf 16175145189) (lf 7674737328758622568468) (lf 16175145189) (lf 16175145189))) (node (node (lf 13758472325) (lf 1008900880973791243) (lf 13758472325) (lf 13758472325)) (node (lf 3288703013) (lf 8043600170231632674868) (lf 3288703013) (lf 3288703013)) (node (lf 7449747535) (lf 1103489671851704356) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 972891879056736282) (lf 2023635) (lf 2023635))) (node (node (lf 12147957909) (lf 1035930177937129530) (lf 12147957909) (lf 12147957909)) (node (lf 34638307680295) (lf 8486421108292781178934) (lf 34638307680295) (lf 34638307680295)) (node (lf 5570617367) (lf 1103512764549021776) (lf 5570617367) (lf 5570617367)) (node (lf 3260685) (lf 1044953872215113770) (lf 3260685) (lf 3260685))) (node (node (lf 10403094669) (lf 1117019160485757030) (lf 10403094669) (lf 10403094669)) (node (lf 12819292335) (lf 8855473095452583051340) (lf 12819292335) (lf 12819292335)) (node (lf 15504007363) (lf 7305577262904345001996) (lf 15504007363) (lf 15504007363)) (lf 3178821))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 9150395803058917769260) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044953874766020804) (lf 1103469879568367636) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16175177933) (lf 7674593214670058078230) (lf 16175177933) (lf 16175177933))) (node (node (lf 1433759) (lf 837768495797583924) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 7822338320538517733428) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395921) (lf 134704671277094) (lf 53331750395921) (lf 53331750395921)) (node (lf 974903) (lf 8560054952304818077732) (lf 974903) (lf 974903))) (node (node (lf 819738705199775878) (lf 112157300195339) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015642742935) (lf 8486529194683838267446) (lf 105015642742935) (lf 105015642742935)) (node (lf 50033349713947) (lf 6051207670890045292552) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490073) (lf 891817192172601406) (lf 3490073) (lf 3490073))) (node (node (lf 4228112411) (lf 9150359763266782461976) (lf 4228112411) (lf 4228112411)) (node (lf 5570601027) (lf 9150621005030519259220) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041039229092) (lf 972865489837752332) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457357))) (node (node (node (lf 7231862348606289805445) (lf 126452897726475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416508041) (lf 837764095804915756) (lf 12416508041) (lf 12416508041)) (node (lf 981897982156300482) (lf 134702523662358) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16040911055) (lf 8560145016600784257046) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 98963160465415) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 8412697181293080428596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 15101206673) (lf 16442441776) (lf 15101206673) (lf 15101206673)) (node (lf 1121531563521802424) (lf 882806693175001126) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 101715631349911) (lf 1080980466318344203) (lf 101715631349911) (lf 101715631349911)) (node (lf 12416622745) (lf 8855392020763685584954) (lf 12416622745) (lf 12416622745)) (node (lf 1843421) (lf 7674566185375712411656) (lf 1843421) (lf 1843421)) (node (lf 3227943) (lf 127555697705054) (lf 3227943) (lf 3227943))) (node (node (lf 1297089471455674384) (lf 9150404799263056248856) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 55530505150531) (lf 8855464099248444571744) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777095) (lf 1044912086343614476) (lf 131407277777095) (lf 131407277777095)) (lf 3424599))) (node (node (node (lf 1122437) (lf 1035911484024225799) (lf 1122437) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 8855419034664868462636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 1103475377931894816) (lf 130305886871749) (lf 130305886871749)) (node (lf 1085498367919587536) (lf 8560226081394077073430) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10403111059) (lf 1008906381149601846) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 9150620987438333214772) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 1103512763341062206) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 118758664699946) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 123154362876000) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1080966172667363386) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709622460577) (lf 891787499318853640) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326257) (lf 1071965570348073030) (lf 3326257) (lf 3326257))) (node (node (lf 2886000675) (lf 8412670144302153367576) (lf 2886000675) (lf 2886000675)) (node (lf 14295801989) (lf 1103463281693196296) (lf 14295801989) (lf 14295801989)) (node (lf 62129454243941) (lf 972859992816402452) (lf 62129454243941) (lf 62129454243941)) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3244399) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 1116976278525526040) (lf 99517413499043) (lf 99517413499043)) (node (lf 15638143175) (lf 1103469879031496716) (lf 15638143175) (lf 15638143175)) (node (lf 1908965) (lf 828747003898052630) (lf 1908965) (lf 1908965))) (node (node (lf 647185) (lf 1035922479140667403) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 819754095341912116) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 134704671260708) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 7453250305681208459296) (lf 1728691) (lf 1728691))) (node (node (lf 12147925125) (lf 1080966174210916410) (lf 12147925125) (lf 12147925125)) (node (lf 11437512784544503578662) (lf 8265096208204882935862) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1540295950055653398) (lf 134705744511070) (lf 1540295950055653398) (lf 1540295950055653398)) (node (lf 3244303) (lf 14497022000) (lf 3244303) (lf 3244303))) (node (node (lf 14832279693) (lf 136347495776267) (lf 14832279693) (lf 14832279693)) (node (lf 1564831) (lf 8412697198885266473044) (lf 1564831) (lf 1564831)) (node (lf 55531981545509) (lf 666609716973174796) (lf 55531981545509) (lf 55531981545509)) (lf 3342661))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 8043600165833586163756) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044953874766020744) (lf 134702523645972) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15906480301) (lf 7674611229068567592982) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187857) (lf 954862082686615559) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 8486421107193269551156) (lf 4228243495) (lf 4228243495)) (node (lf 12396716473473078771728) (lf 134701583302698) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023655) (lf 936849888569327652) (lf 2023655) (lf 2023655))) (node (node (lf 18143619768341) (lf 1117004865827602443) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076626847213796245654) (lf 8855473083357955145782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733373595) (lf 828744803935240200) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244315) (lf 936857586492899398) (lf 3244315) (lf 3244315))) (node (node (lf 6375858207) (lf 7822230218754297856024) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 9150593986731289870426) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 828753600296828940) (lf 1892455) (lf 1892455)) (lf 3211601))) (node (node (node (lf 319495) (lf 810731504870522904) (lf 319495) (lf 319495)) (node (lf 15637717129) (lf 8043699245025388494892) (lf 15637717129) (lf 15637717129)) (node (lf 119860593516738) (lf 134704671146006) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129856913489) (lf 8560172038198548529174) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027071633) (lf 1080962874132037643) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 9150566944242804670516) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 134703463465030) (lf 1728595) (lf 1728595)) (node (lf 1941725) (lf 118759605190694) (lf 1941725) (lf 1941725))) (node (node (lf 119309428007063) (lf 1008926169741606923) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622809) (lf 9150566947541339553850) (lf 16711622809) (lf 16711622809)) (node (lf 6510338139) (lf 7305658325498614562824) (lf 6510338139) (lf 6510338139)) (node (lf 3195179) (lf 118760007254078) (lf 3195179) (lf 3195179))) (node (node (lf 15100813471) (lf 8264979098121896673304) (lf 15100813471) (lf 15100813471)) (node (lf 55531042021381) (lf 1080987063388291168) (lf 55531042021381) (lf 55531042021381)) (node (lf 127008828350631) (lf 1044936278015803404) (lf 127008828350631) (lf 127008828350631)) (lf 3440987))) (node (node (node (lf 106507) (lf 1116976279532273688) (lf 106507) (lf 106507)) (node (lf 837765199746654370) (lf 9150593961442522431532) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 130306155323533) (lf 1103490771094913056) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506990739664) (lf 1071975468637208598) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 14161240211) (lf 1080963975187660854) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 7527109351664846848054) (lf 1482805) (lf 1482805)) (node (lf 186922681647124) (lf 1103509465208782916) (lf 186922681647124) (lf 186922681647124)) (node (lf 3482023) (lf 118759605223466) (lf 3482023) (lf 3482023))) (node (node (lf 12550660251) (lf 1117015860944044043) (lf 12550660251) (lf 12550660251)) (node (lf 102816283967642) (lf 9150539935839179931724) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709555343520) (lf 1071931485487611912) (lf 123709555343520) (lf 123709555343520)) (node (lf 3506485) (lf 1044953874362597450) (lf 3506485) (lf 3506485))) (node (node (lf 11476967587) (lf 8265123213309972791320) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 1103472077786349576) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621357445551800420) (lf 972865490374623252) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3506533))))) (node (node (node (node (node (lf 286725) (lf 3178857) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 8412724187497681911832) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 1103486371437723656) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257893) (lf 972870987932844052) (lf 15638257893) (lf 15638257893))) (node (node (lf 9887652990688889487364) (lf 819749693805658123) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1417261) (lf 8855473077860397006892) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 1103509462792863776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 679987) (lf 828753601236353050) (lf 679987) (lf 679987))) (node (node (lf 10182836929063844724740) (lf 954865381221548043) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 99517816152213) (lf 8486340043499488362550) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 1103509465343000646) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227913) (lf 972886382572257322) (lf 3227913) (lf 3227913))) (node (node (lf 102815008776339) (lf 1080989263955099748) (lf 102815008776339) (lf 102815008776339)) (node (lf 173726729928748) (lf 8412724216084984234060) (lf 173726729928748) (lf 173726729928748)) (node (lf 7181492323) (lf 6051198665889813790732) (lf 7181492323) (lf 7181492323)) (node (lf 3506487) (lf 130856380121182) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 15369347237) (lf 7822230229749414133804) (lf 15369347237) (lf 15369347237)) (node (lf 14027366537) (lf 134702523580428) (lf 14027366537) (lf 14027366537)) (node (lf 61030076604459) (lf 8560009908611962896406) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 1116987273641295879) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129753983303844) (lf 8043618184630142189620) (lf 129753983303844) (lf 129753983303844)) (node (lf 16040730831) (lf 134701314867238) (lf 16040730831) (lf 16040730831)) (node (lf 2007221) (lf 7674737335355692335136) (lf 2007221) (lf 2007221))) (node (node (lf 30238650343447) (lf 954875276826345483) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 8855419040162426601526) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564368537) (lf 7453115184498247565320) (lf 14564368537) (lf 14564368537)) (node (lf 3227925) (lf 118760543928368) (lf 3227925) (lf 3227925))) (node (node (lf 120957017686156) (lf 7527046284777389129752) (lf 120957017686156) (lf 120957017686156)) (node (lf 1556664) (lf 8855446078252865290324) (lf 1556664) (lf 1556664)) (node (lf 1603336999258325028) (lf 972859992279531532) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162443))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 15503515811) (lf 9150404810258172526636) (lf 15503515811) (lf 15503515811)) (node (lf 99739700883462732043010058) (lf 134700107284500) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929839) (lf 891813891356016662) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2214731785) (lf 981883680853491723) (lf 2214731785) (lf 2214731785)) (node (lf 16040452267) (lf 8265096207105371308084) (lf 16040452267) (lf 16040452267)) (node (lf 16174948559) (lf 16443179056) (lf 16174948559) (lf 16174948559)) (node (lf 206716307161192) (lf 828755801064947750) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1261021641035644936) (lf 1026937272333533268) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1515703) (lf 7822338323837052616762) (lf 1515703) (lf 1515703)) (node (lf 990912328639266970) (lf 972859992011096072) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244321) (lf 936859785516154954) (lf 3244321) (lf 3244321))) (node (node (lf 12819095707) (lf 8855247886883911794712) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 8855473103149164445786) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365607) (lf 7453250294686092181516) (lf 61029808365607) (lf 61029808365607)) (lf 3391829))) (node (node (node (lf 1630343) (lf 918817891967762443) (lf 1630343) (lf 1630343)) (node (lf 1044936279761125512) (lf 8412670155297269645356) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535388872717) (lf 134702523695130) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792662138928) (lf 8560181045397803286550) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3422724115) (lf 837769595309211702) (lf 3422724115) (lf 3422724115)) (node (lf 3691405331) (lf 9150593965840568942644) (lf 3691405331) (lf 3691405331)) (node (lf 679955) (lf 134705745166440) (lf 679955) (lf 679955)) (node (lf 2015422) (lf 7674755353052736733222) (lf 2015422) (lf 2015422))) (node (node (lf 119309428072601) (lf 1080983766396960858) (lf 119309428072601) (lf 119309428072601)) (node (lf 3959775259) (lf 8486529196882861523002) (lf 3959775259) (lf 3959775259)) (node (lf 1843297) (lf 8560054936911655288840) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 1071975471724216388) (lf 3391789) (lf 3391789))) (node (node (lf 1843361) (lf 9150422813661565763608) (lf 1843361) (lf 1843361)) (node (lf 13758931139) (lf 1117018059967381604) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266394310) (lf 972888579582279692) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3359083) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 9150593950447406153752) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027382981) (lf 1103496267042521096) (lf 14027382981) (lf 14027382981)) (node (lf 16712016103) (lf 101165002637332) (lf 16712016103) (lf 16712016103))) (node (node (lf 11611021453) (lf 954857688062918700) (lf 11611021453) (lf 11611021453)) (node (lf 3020251173) (lf 6863008549512073887796) (lf 3020251173) (lf 3020251173)) (node (lf 5436465227) (lf 134701180649508) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 101165405290522) (lf 2007251) (lf 2007251))) (node (node (lf 12147925139) (lf 1008908577555300363) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 7822338321638029361206) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834291348) (lf 1103509465611436106) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178765) (lf 909820589526040618) (lf 3178765) (lf 3178765))) (node (node (lf 10805797013) (lf 126450951569419) (lf 10805797013) (lf 10805797013)) (node (lf 12819325103) (lf 8855464088253328293964) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 828743704692031500) (lf 15504023779) (lf 15504023779)) (lf 3244351))) (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (node (lf 99517413499013) (lf 8486313016404165951532) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638143185) (lf 134704671064076) (lf 15638143185) (lf 15638143185)) (node (lf 1630363545428901930) (lf 8560027923010472411158) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695889) (lf 819754097288069172) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 837768493851426868) (lf 3288719403) (lf 3288719403)) (node (lf 1071971074416656582) (lf 1103490771497566246) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8121147447) (lf 828753601907441700) (lf 8121147447) (lf 8121147447))) (node (node (lf 84022336846697872777953286) (lf 1035940073541779532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802102669479) (lf 1008906379203444790) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454554264) (lf 972858892499451912) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293463) (lf 118761215098928) (lf 3293463) (lf 3293463))) (node (node (lf 4228128799) (lf 8412490000317058220056) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 9150611997831264501844) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 7453178237092054122508) (lf 128108474179749) (lf 128108474179749)) (lf 3342667))) (node (node (node (lf 11074183301) (lf 102263641554955) (lf 11074183301) (lf 11074183301)) (node (lf 12416508069) (lf 8264979109117012951084) (lf 12416508069) (lf 12416508069)) (node (lf 120410416455883) (lf 1103473178237517846) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192058063) (lf 1044936278686892054) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5436088337) (lf 1026919677798285323) (lf 5436088337) (lf 5436088337)) (node (lf 62125695688749) (lf 8855392017465150701620) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353741) (lf 134703730999344) (lf 132506252353741) (lf 132506252353741)) (node (lf 136904835801273) (lf 891803990382477350) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 101715094462613) (lf 116557293109332) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515701) (lf 9150503897146556252218) (lf 1515701) (lf 1515701)) (node (lf 1810651) (lf 5903651732698609958920) (lf 1810651) (lf 1810651)) (node (lf 3195173) (lf 14497022046) (lf 3195173) (lf 3195173))) (node (node (lf 53328528744465) (lf 8264961083723387158552) (lf 53328528744465) (lf 53328528744465)) (node (lf 8338874188302428700867) (lf 9150666044325327929434) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 101164465389580) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539285))) (node (node (node (lf 1188959098322862084) (lf 1008889888475185176) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 58827831877675) (lf 8412697176895033917484) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 1103509462390210586) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192107217) (lf 909809594409762838) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10403094675) (lf 954863182198259723) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 9150611980239078457396) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 134704671473726) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 1071947978162028582) (lf 3195139) (lf 3195139))) (node (node (lf 7969822186296669536392) (lf 1026943867054456843) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11584834533905444192282) (lf 1035930175990972474) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1585320401457250336) (lf 891813890416492552) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211569) (lf 972891882009526342) (lf 3211569) (lf 3211569))) (node (node (lf 1335331) (lf 918817893981454360) (lf 1335331) (lf 1335331)) (node (lf 14295867589) (lf 9150666050922397696102) (lf 14295867589) (lf 14295867589)) (node (lf 9076870068535266164902) (lf 6124994653782087483412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611185315) (lf 9150611964845915668504) (lf 11611185315) (lf 11611185315)) (node (lf 14564335815) (lf 1103512759717183496) (lf 14564335815) (lf 14564335815)) (node (lf 16175145189) (lf 972888580119150612) (lf 16175145189) (lf 16175145189))) (node (node (lf 13758734477) (lf 1026915282100977708) (lf 13758734477) (lf 13758734477)) (node (lf 26941055082509) (lf 8264961099116549947444) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1103490771363348516) (lf 5302214727) (lf 5302214727)) (node (lf 2023603) (lf 972867690203217952) (lf 2023603) (lf 2023603))) (node (node (lf 14295441557) (lf 1035930175722176523) (lf 14295441557) (lf 14295441557)) (node (lf 30239992635415) (lf 918834386655871030) (lf 30239992635415) (lf 30239992635415)) (node (lf 7986733127) (lf 16443441246) (lf 7986733127) (lf 7986733127)) (node (lf 3326221) (lf 1071975469979385898) (lf 3326221) (lf 3326221))) (node (node (lf 10805747853) (lf 1117019159478976523) (lf 10805747853) (lf 10805747853)) (node (lf 12819292319) (lf 9150621000632472748108) (lf 12819292319) (lf 12819292319)) (node (lf 15504007331) (lf 7453151215494289850380) (lf 15504007331) (lf 15504007331)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 6863008545114027376684) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 972891882010476680) (lf 1103472078591655956) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16175177901) (lf 972868789043773462) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695903) (lf 837768490630152203) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 8043699249423435006004) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192721) (lf 134701315244070) (lf 62128917192721) (lf 62128917192721)) (node (lf 2040055) (lf 118758262046756) (lf 2040055) (lf 2040055))) (node (node (lf 819742003801809030) (lf 1080976069815566412) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 135802505322647) (lf 8855464076158700388406) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275530) (lf 6124994647185017716744) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522841) (lf 936856486981271620) (lf 3522841) (lf 3522841))) (node (node (lf 6375596059) (lf 6715425574329711493144) (lf 6375596059) (lf 6375596059)) (node (lf 6644342851) (lf 1117009263874359380) (lf 6644342851) (lf 6644342851)) (node (lf 9003056068993060733092) (lf 7453223273088327909388) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3490125))) (node (node (node (lf 1105927) (lf 774702707851493400) (lf 1105927) (lf 1105927)) (node (lf 15637880999) (lf 8855274919476792344620) (lf 15637880999) (lf 15637880999)) (node (lf 113263389532354) (lf 1103486372377247766) (lf 113263389532354) (lf 113263389532354)) (node (lf 16040911023) (lf 7305793441184017317910) (lf 16040911023) (lf 16040911023))) (node (node (lf 14026940557) (lf 98965107064884) (lf 14026940557) (lf 14026940557)) (node (lf 1369155862660497424) (lf 8486484157588052852788) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16174948497) (lf 134705744511024) (lf 16174948497) (lf 16174948497)) (node (lf 1121530463204868280) (lf 891813892429758502) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 119307817394327) (lf 1117009264881107028) (lf 119307817394327) (lf 119307817394327)) (node (lf 16711622837) (lf 9150539925943575281722) (lf 16711622837) (lf 16711622837)) (node (lf 14832804045) (lf 972865489569316872) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 7453376422963449479230) (lf 3309863) (lf 3309863))) (node (node (lf 10625756950164884619280) (lf 7527109335172172431384) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042021443) (lf 9150612004428334268512) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 891813890684928012) (lf 128108608413863) (lf 128108608413863)) (lf 3490135))) (node (node (node (lf 10268844169) (lf 1035911486239457304) (lf 10268844169) (lf 10268844169)) (node (lf 90068884532267569981440010) (lf 9150566939844758159404) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713566560397) (lf 134700912214048) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990184) (lf 8781587010278994346006) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12013723795) (lf 1026920779659116598) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 1080962874132480052) (lf 12550824099) (lf 12550824099)) (node (lf 1744981) (lf 1103490773510832196) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 1044928579018031146) (lf 3293443) (lf 3293443))) (node (node (lf 10404224882845061103626) (lf 123152416636939) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 104466155454634) (lf 1116994970223198266) (lf 104466155454634) (lf 104466155454634)) (node (lf 123709823844560) (lf 8560181037701221892104) (lf 123709823844560) (lf 123709823844560)) (node (lf 3375413) (lf 972891882277961802) (lf 3375413) (lf 3375413))) (node (node (lf 3422871587) (lf 954846691000483864) (lf 3422871587) (lf 3422871587)) (node (lf 15369543813) (lf 1103464381204840456) (lf 15369543813) (lf 15369543813)) (node (lf 66527500755045) (lf 8559964871516177481748) (lf 66527500755045) (lf 66527500755045)) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 9150666008041444212760) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564253833) (lf 1103472078054785036) (lf 14564253833) (lf 14564253833)) (node (lf 16712081641) (lf 720658406972850198) (lf 16712081641) (lf 16712081641))) (node (node (lf 385035) (lf 94567060553772) (lf 385035) (lf 385035)) (node (lf 130303739125925) (lf 8855256909476329340980) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 134701181026340) (lf 7449731143) (lf 7449731143)) (node (lf 1108019663920054450) (lf 972870988738150432) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14295408773) (lf 1080966172666970123) (lf 14295408773) (lf 14295408773)) (node (lf 11437512784544503578646) (lf 8412670160794827784246) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1540295949250248726) (lf 134706147213406) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 3260687) (lf 127555697705008) (lf 3260687) (lf 3260687))) (node (node (lf 87971266199692) (lf 1117024657037197319) (lf 87971266199692) (lf 87971266199692)) (node (lf 12819325111) (lf 8855419056655101018196) (lf 12819325111) (lf 12819325111)) (node (lf 57731139018789) (lf 8559955859918876213260) (lf 57731139018789) (lf 57731139018789)) (lf 3162439))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 8264961094718503436332) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044953874766004360) (lf 1103486372243030036) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1080994217999302828) (lf 972870988067061782) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1140957193) (lf 954862086109429812) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 918833287144243252) (lf 7449468967) (lf 7449468967)) (node (lf 14027448525) (lf 134702523826218) (lf 14027448525) (lf 14027448525)) (node (lf 2023607) (lf 972886382169604132) (lf 2023607) (lf 2023607))) (node (node (lf 13745439023113) (lf 981901276059746388) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 9150620988537844842550) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 7010438362724686807048) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 118760544862278) (lf 3277083) (lf 3277083))) (node (node (lf 10805829787) (lf 8264952076524132401176) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 8486529214475047567450) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616135) (lf 7305658327697637818380) (lf 61029942616135) (lf 61029942616135)) (lf 3244369))) (node (node (node (lf 581639) (lf 819738704125280280) (lf 581639) (lf 581639)) (node (lf 15637880969) (lf 918828889097732140) (lf 15637880969) (lf 15637880969)) (node (lf 1679437) (lf 134700241502230) (lf 1679437) (lf 1679437)) (node (lf 62129856913457) (lf 7453376400973216923670) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 936836693155217544) (lf 1116991671687872519) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3959857203) (lf 8412724202890844700724) (lf 3959857203) (lf 3959857203)) (node (lf 696403) (lf 134703731900490) (lf 696403) (lf 696403)) (node (lf 16376496348) (lf 101166210596902) (lf 16376496348) (lf 16376496348))) (node (node (lf 119307817394325) (lf 1026940570868416602) (lf 119307817394325) (lf 119307817394325)) (node (lf 16711622809) (lf 8412724206189379584058) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034719) (lf 747672311242735624) (lf 53332690034719) (lf 53332690034719)) (node (lf 3244331) (lf 1044953873557291070) (lf 3244331) (lf 3244331))) (node (node (lf 10805780625) (lf 8412553050711841521688) (lf 10805780625) (lf 10805780625)) (node (lf 11953868503918561476612) (lf 1117015860944126048) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805726941383) (lf 7305793435686459179020) (lf 135805726941383) (lf 135805726941383)) (lf 3473755))) (node (node (node (lf 221195) (lf 1116976278524854283) (lf 221195) (lf 221195)) (node (lf 95669055742114) (lf 8486529189186280128556) (lf 95669055742114) (lf 95669055742114)) (node (lf 130305886822541) (lf 1103492970118201376) (lf 130305886822541) (lf 130305886822541)) (node (lf 974947) (lf 1044917583902130198) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 1080963973643681803) (lf 1220629) (lf 1220629)) (node (lf 3557187605) (lf 7822257256844736544822) (lf 3557187605) (lf 3557187605)) (node (lf 186922681532436) (lf 1103492972668338246) (lf 186922681532436) (lf 186922681532436)) (node (lf 3514795) (lf 1044936280029069354) (lf 3514795) (lf 3514795))) (node (node (lf 14698143899) (lf 1035953267681312868) (lf 14698143899) (lf 14698143899)) (node (lf 855786745484361882) (lf 8265123241897275113548) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1013430876934635680) (lf 8781695088973470040072) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3522869) (lf 1071975472126869578) (lf 3522869) (lf 3522869))) (node (node (lf 12013838499) (lf 8412697165899917639704) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 1103473177297993736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621361844068098150) (lf 828753600833699860) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p29031 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e660328f98849b019412646d18d421b42284c6a50a1104c60318130826f018c09b413980c604e209ac063026904ce03181328b671a8c2d945bb8d4616ea2dbc6a30b6d16e635185b88a1f1a94287450b8d4a142a283c6a50a0d1436352850c861b1a9c18643118d4e0c42185c6a706151b4e35086d28dab1a8436a506d829e41b27e0c6a71f813e360328f8ca1830b3482950358e8e074280cc6390dbd401e03181c102aa04c2035d06b00d51e3e0e08063029640620a9c0630382054c098475d8ab606823abc2b3019a0b423aad0350eb901ce0648072881b019c206438b857a01740da838b0eaa401a3a0c7410ead1d563aa88350f1d1ebe3c887ae8e73211439c4fc3a00e09bc7e150bf80fa030c14b803b010d1bde00b86f70ead42f6071813d025d42ee01483fea17301940e0832d026142de0e080baa16b00ac1ff471f8cc612f2120c05d0481029e38f80a6a1671eec25c50b18a5615fa857c4a501751e863d0808a8e53207c39450ad8cc212ea855c6230cf942a63cf8702a14f198416b4803905a200a844c3b9211140c681880a6a14b0adc80347a9908e1ea2851c07f057a1c6602c80a70e322114381806f000e402a850c6110bcd413682681d6800b0c64002509f899a02ea847d08f08b9427604b848aa13700c404550998192125c3795039891e016481c509780b2101a84ac0c9093a170c3795093814e1c6442287bb09754246012845ca11f009405d508d893a1bca845c2c705091c8e39180a6a0fb016483e50898c4e112a843c5691f65421681487be8de70164379508383960eaa396c1410e59420638c80a68e0f1c1c41a907f8ee20b5a83ec0a70e322114381806ea017402c120507b850e0a02416c849105a1a22838c05920e10e2e1b5838aa0f340a43b85077828241d6063907380b201ca838c03500d5405e02c902c8e5f016401b806c802315a425e400580b200143f38757047e00440039016800b0164385872f000940c68188244a0df15740e9501d802e029c80e86ee8ec71f9c3b14799906a1e62836c0ed20a11e963c887a48e831f9c3a047a18f42029a38dc71b014d407e1b580a7203e05da7d9c0a7097a3ecc38c506ba09a0742834c059017e021c0369067a0521c4a832c4e30aba14e2139c08104e51cb602c80c7035a0744097872d0e8d418e3e187910e2d418610182c305091bde3f386f69ffb13847fe505f9f9e15b23edc8490fb520ee41e883a8e431c8405347c790921f1a82ec347074d416e0f383aaa0b317dc7d1505788f6026282ac0dd20a7129c05d505180c607241958130a09f20d43aa504d8e8e40a641a87068eb705040e846ed84ea1d6c3769028a0971d7481a82d2a093197c16b4711908e1c42823c6230ced41162d190118d1240443fa5043908e1d72818d0310ea940ee0f383aca05f017481d47a18e3221143874751809a026237cc7510eae1bb437c87030f4640ba38ec71d014d1bce05387190e3a1bb437987030f4240be817806ea08320d43d0503f8392018c1958136a07b1d5c3f387a2a07707d412050398772101a002c06b000a04ba16ac2d5014d40de04382d10e2240d6423876ea067128c05d472d906a1cb2818c8350e390b5639082d50ee71be43b9502f8012101a395c8450e5540b60358825814e2094381473f903e1cfa7e1cfc305a1404e8098750a05706cc09750298eda0b42813c8450ea11cee423873aa04b0aac1629020a0470aac810c1fd05091e7e422879ea03f1cec80ec8470e35406e06681d1014e20943a1501981da04c280bc12f00d640563959013908a1c0a3a2c1d1020e1d14392c8470e494046425882aa01f1be43ab500d83ce15ea408c8491021402e3ab80a70df21c82804c2c50501401e0fa823ea00b03d40c6500385a2029c3b68825908a1c6237ec6fd104940061158b8e8f131a941f785570a0d1c0638087889fc7156c7f14fff8d42149430686d09ffb13f437fc7cd0d921bfc4204ffb90721de642487789ff31a9c174830c9fef1aec350834b0da90806100802c9feb1f2427e478190961e027f9c07b08793fc6094831e9fdf1a841ad86d4905f20bc34447c9907a1f227f6c0fd01f61a7a39ac6ff0e693fae3e287d990961f6230fc6a10c3e1b427f4c7c50fa3212c3e84fe786f20dec17b827e9fcb081c163827e9fc7078c04881a29fc31ad4094851c9fbf1a347d54fdd858a09f27edc2c304fd3f662ab863907f212027ebc4e109d63f561ef80170f2a21143754fd38d8a3f462b58fcf907620f43f64fcd89be13ea0ffc1ff03fa0df27e5c37906fa3f260fe8fc7858a09fa7d8c39306f12e661e28fb0972b12a41e2845c971f1a9c1a7830a971b2e345c785f50bf62e5a5c7cb990bee2e525c6cb91171e17e45c64001800e000415882411f8b0b4c7e1c751108a1db27e0c2eb06153efe059802c840307fc100869e8fc721143f14fbd8aa6122a36bc5290dad3eee31e86de9f730e4c5b24fb78d421b5a7dac6a10d6e1b527d9c8450f753ec625484549f5f08d4110802c9f5b18f43478fab8ab61b7a7d4c2c705013e9e101827c9f4b110c3174fa38d8e168c7d0c8390fef21243fb4f9f8d1e18f47cec5530dbd3e6e221853a9f33178c7c64f9781e603f40d04f95898a135405d4f938d5a1b227c8c6af0d913e3e27784f100593e3610182c304993e2e2ae84e30a6d) (ReplayFast.packedGroup 6 0x150c1c18185122d1ee6090830e86df234c4b99121010602048a1896506de150434a86e70dc60b34320898f0cb218bc25388130aee20ec2948f93132d0dbe4c089311326020c040898f06de1904255862f0cb2204c166883b0dce1aa43c5c6b70d92265a1b7c07f0106020437186e90d521adc1c489970f721e2c3648839102218c4342836e8f73020c03e808110861ee440c86c5226f11ac32e862e9303264c4c091370dc526064c08541089e264c32c82cd0dce44de34586a90d6e452c4cb49818d2a1b9c37182cd1302113c32c49818d2a1b9c37182cd0c8213744c0894d010602044c786590c5e129c40987c909f60f4489b84809303234c4b989930d4a13b48a286a90d6e265c4c086c710721ecc8a4914b126126062fd89810a460fcc283514b931e452c409883b0dbe18e44c085fb0d89452e89c901913014526041807d08d612c48a3c5230aed451627685410dce1b8c16684ab0cb1450e03f8083225b138c29d512180fe020c2a4855112ca446c4a648d3a24201fc041898f225a1b7c35386a50d221a8c469894d13020e0489c8917102e3ec43f0818522362592896d12d00fe020c04091431032205c3c587e10a9e259429d86870dce0e241b75143931e44b404180810c5e44f632086e286df0dbc89e513185d60dda890d12d010601f48988993224218d43198637102e24c44c087b708da0f648a1894c8c3f149430f5143913a0e0c1c2891711a60bac1c981210dca0ddc1879141858e44ee0fe827ea26344b4898913aa27f020c03e912ea277020c040913b130218ec44e898f0c5e19043728383227b0e4c48b513b931e44e60418081223d44c6896808300fa205c3db9131226f18f444e8383122e44d61c986e6a26720ec409512da25a1adc4cb86a9010601f489a89170d9220e43d9881122420e0c8998992a26b1adc4cb86a90d2e01fc7d8912b030a2592899c89d0c7a44c6498912f896611aa896c6b7132e1aa4345807f224e2594895d0652253448c3ee51278a9e1b7a892c1cb0751448e41d86c8a23b020c04086412239448604180810c6626044c7911f8b0a18c288ec62f131d446e270853aa23301743d19041201e1c740068240a22f035405d4fe39fc602ea401c8030b9d44561dc9113880e42a40375111806e443e064806ea21b15540d3510b9bd6172c6f0415381ea054a884c63d0911441e0d7806aa09706e418c812e9cdf031401e8467011539b614481f32095397e7368e6f093a105c72f5105805203c4079840d203f17642ef869e8793156436f43c7864e0cc41e483c70d3d0ae604082b9203d440e8098240a06340c41205101901e1f7429b50ff8ca21b8a87ed013047d43ee24987f2a1f3018c0e480baa1ef00c4233806d0e9b419c04442138e9a084a85bc063216d43d605f803100d943ce298817aa1e318d436f50ef8aae1b7a0bbc36b036a05da876c39101751bd63a486f4a1d703b409c50c18392018c86050e9848200542034f7f806e01aa7bdcf7f09423dea873c46701114396381806e8ce719cc36f50e385461b7a870c66321bf1c1c03750dd8e0e41ca7e2c2b10b82197c7e28240a1b7009c11b50d98cc60b5a394c7290de9435e2de840ca1ab0d840bb50d380de429680990a4a1a300d403750cf8b5e09a2866c5c321970ec420350c98b063e8a863c4d30cf94316265867ca0970abc82582749fbf0fc431c8fdf0b65430e3eb8688a0af035c82b50bda05241ca85cc14100d542b60d58143006601aa376c081051207cc376509ba02a01b21e0c3c307821a7a84cc1b70fe540ae03690152055425e06482af006a0a240f9827520161d7a84ac2b12113030c01d82971fad42061689069a0161dc281ec141205540de122833fa01e1c2c037433986721a5c19f5031a07a101a805d02900dd01ce02c80729f8701747e146ed855e1bb27ebc07d206d1e8603e87a090970174805484980ba40c2274c4e91fad211e06890ac908b020c84c483d8562425237cc05f0df120d606584b88023124c008483385660b5a418c083211120be03e9068905706b485e48278922425a40fc07d21351b5e35086d680df0164037407180b201c2036c05900d905de03f8176847f017411f408b80fa022a13ac08104e905e603f817882f701fc0bd440780be101a043c07d010d1126041844884870174121424580ba0912097c05b025d111e0418446811301f4044408d80fa023240dc4b308d109de04082768897020c225481582aa42e2407c83d105d1f5641e87d48f0b20f43c24733907a1cca3fcc83d0ff11ece42487b28ecf21243b346f1906a1bc2404c83510111c9e41a87268fe7211484046eb908a1baa3d3c84510351e4e42287a68f171e4c3c5477f8f261dfa3b5c7930ed51cde3c987368fe31fcc3f847e18fe61f823ebc7f30fad1f363f987cc8f6f1fcc3db480d904e2052402c82710091ed641387b48ff7209c3fd46fb90961bea400c84b101d1f9e42588008f231e4440647c38f221f0a3cec7910f390e1e3f3838690171f9c40547e5903e1f923a4c81f0e911bbe42386ee8f2f211c3cb474f908e1d3a344c8330d111e3641886888df720ac34443878f1a0e1a00bc6fb002d1bd637a80168de31bc400b46ef8dde005a375c6eb002d01ae063805900d5429602e90a4a05703a402d902a9fff1ae47ff45b58d4616d2187c6a7061d)) (q (ReplayFast.packedGroup 6 0x43ae09b90eb02e54a1e1448756a50b12ac16386588df33fbc37c52838bf617e45b3528189be147a93fc5510a1120be018882ea4fb07c415e823ea4f713b42a152798d3e0f0493bc597005949d61c08b6ca4e70ecc23084469fb7080c7ed5271a34e0a12937c0f520a149b60fd824c9f670acc06886631f6547be355858323de1b1a906c5cb241949ae2ad81a6a4d318e43518f9ca4cf138427d51a184e61d8c8d04dc180fa020c6e05265869a23d2931c6391f5515ce2b986de800b06e400242b7857e0adc7845261810207d4377525f8182022292ec5b324b71a642865259a31219923d0c2910f41495e2ad850ca4ab41340365253852e022a928c58f0b65493e41f86caa49b07c411f524b83ea212a817c2b7205d075e0d681d6a4930e0449052238d7e488a0fbc1f903ee1bea923c6c50df620da922c58f0b6917be3538faa800b0af400245eb8bde1a4c2f552439df20a3478c5241a3de1b2a84ec63d213948fe0f89216a4571af4915511381660094889523d8a961b7a91dc8a911c2083c4c551138c6a115a7f7c015000e444a43bc6b70da51b3e1ad86cf1fde189436986b910ee3d04032923b1dbd21de29688769fd31e5c3824d5f8b061682367c6251fde1b3c258806700c248e4292843907a20d6c36986a90d723d046af8fe92477170c7aa4fe991f2252c26f81291fd148e635d923786961b4a91ac63b0dbd48ce08184fe9fdf1b3c258806700c2189421e4e97a0f20b4a6acce2d1ab2050474b46cf86b61b3a7a7c6b71fdd3d2e3cb83de8d9f1b3c7a74e21827a34f26fdcdfb0282050c6f94dfb9bf604fc71046cf86b61b3c71cc06500c209a26afc13b00ca018c03080210032357c71c813f1dbe38141a981228d9f1b3c2178f4a9e83019c7a052318032008c31c863d046d48be2a78185034148b63f48fe0a457019c032864d0bdd48a61c983aaa44f21741c08862a44b241445a810310c5488e0328063073e0bc41a04fe98a3a3fa427d522180ca018c174833ca43f019c032921d8b1e17b23f4c7d10fd1486e26f92191fd23f8290cc10322c9485e158884a8df31be4120521581f603c40d05213850a0bc41bc5211838a056c099520f83e2483615f8240a01712e480587bea417111c1ef87ab8f321eaa904c3bf08a9481e0728178a40b1afc37252038a6605ea900c3cd0d3d052e0a58132a3ff01441ff8505087947f607c8138a3f71a9c7dd51f9834644348fbc0ef031947d625583cd08ad47ce0ed8ffaa3e320343ef51ef90721fdc2d051ed8c9a47ae35e86e2a3d31aac36251e78a4a1e228f2c6850609478e2c285a09ff715542bd477b8d7e0e6437346818bf61a043fd85a30cfe1a143638ffb06091a063bd883f060a1a043635179838645e28f0c35b0da5477e36e91dd834606840248098a39f163c8e751518b0a4544315411385de044c18751db8c86161c31551d98c7a025c15451d787d60fdc01650bb803642ea411c7f9104547563bc8304a3a7088c15251d184460c42881d10300dd473e30285b2a39b1adc31286d2a39707b41d651c98c821ba28e3c689238b1f3427d51c38f9a1a22243c55b090d470632086e4a37f1b7415451bd8b0a168a8ddc6af1ff946e62218536a36f138427e4ff18d6a3fc28dac4430c6146ce2768546a3631b740d151af8ff616828d6c031222b125c88a4701863e1c0436351ab8d5e0c7c421c6c90e031c0442151a983c20ea28d3c205040e1a7a8d2cf8b234715743ed87eb0ad9468604082af0e41467e02e81f10dd5467604184990fe5466e15e81bd0e3946660e180baa32f138429c51958bf6464e2d491919f421b1a8c7c5850b4d463623184611b25462e33391898dfa20fa8c3c8390f8e13f2191c0dd01aa366218dc31b0d020c8a8c2c6271cd9460e0188463011146062998446a2ff013c091517d8bc6093238ac73f0e2a02228bdd085097545e616280baa2ef038c0748d82a2eb03ec0c651738dde1c128b8c05300591d5615782d10eaa09ca13ac2af03e60a2413a516f893e16fc203516d838a03d409c516b871a0bc41bb51698ab6025c0d351678b06168a8b2c4df09f941162c19044a2c70d6c7db516184460c2a8aec11522b9457e08d915d86a20c328adc5510a0d45661f885b2a2af13b428346d586ba1b528aac61b0b65454e0f38578a2a316848a7c7f910254536319867ca297035c04c51498a9613b428451458f8e1fdc2d0868309f54486276850ca23b18542d94ff58a9a025c6d8c1850349368e1158310932f0fe42dc499390761b124c7c6a70dbd26062a7896492e71fac2b54965830a150a4a6c07f0106446c27089319fea1f72469c8390d912276351901890ab164c2c8802c8f1712c42b544d9896215c20f5c4ed0a8107960f581e50fbe20343ee883b010602044c786310cfe1e2c37144cf81060204317436f8d161b7a0f5c1e50fbe203488e41e580fe020c0f284dd03d614ec4b241eb86de234c4b981e50d2a1b8c32886530dce448442a807f00fa13cc27a840d09b2151422b84cf0af6070c88b80bb1b6236b40f585190266368a26cc6950dc61b9c0e384d883cb01fc04181e5129a446c4b2836f11a625cc89088550a8605fc26c86e30d16227226cc6530ca202ec0ed84d90af5245e32980ba83cb1a9444e41db83ca076c05d489d86de234c4b991210dbe450c31b8965113a) (ReplayFast.packedGroup 6 0x18bc36b893d1122247c305888700fa02040418dc70ed2026c001809f050e18ec14f89891b6e374489c82d3102e1dc43db902908da167c6f4806f1a4e10cc6f3460b912201fc03e8083123e36bc0408dc70c6e3f6c6e0860b01720a041b986e9010601f4336864f095a37a40f285c31bc1182e448891f00fa02040418dc70c6e3f6c6e086d70dba1b6404d800d1a4a182c33786731bd637a46e883851f89349603e80810106371c31b807f1b5e02b4140837312cb078c1d5460b80fa020c3058de100ce25944a8c6230cf5182e03e80810106371c31b8fdb08023704041807d12a2349c03089652216079430585ea92cb18dc03f807d010636bc0408dc71f520b1c1b980bb037e0eaa4a8c09b0142027c041807d0df2170c3118de8923f1b5c317891f110e1b5c317891f11221da422f86dd00fa02044a88965094612ac2548dc500fa02046e68d250136003c001807d010201bc38186230f3e45bc6e5496591221b7436b876908be18bc48f89511d1611624a8c07f00fa3f6c4b280b9095612a413f82810056081c22d81850a8636a46d98dad0d2a25424b2c45908ae00ac1e58965050534966928dc304be19ea4a2c01d003e225613f80b908ad224e2e586f891231b5c3178f2d1122035c36e80d50af624f46b180830102224c7878f0b1d3a15a444a4893815a48a41404891927a358c443876908be026402487510dba01fc0418633070a251444c8eb12272224c40b87e10a76446c26e850d11213ac60c285449ac71da436e86d90136000c04f808300fa0204143863b0c6e438c15089891d623bcc89c881705a61edc3b8846d2052167c0378f111ac610cc7864f2d8dae18bc3b4845f1e5a02bc22c808f12ba3a2a796c76908be247c04c801d003e116c22b80b904fe3a2e4a2899d8dba264e0c285430d3a0df24aac6230871247e49e876908be1b74041807d0c7618dc4c49139102e1edc23683d912aa0e0448f88cb08b212ac1c986e8927b0e1449e496f8dba451a4aec0ad015e09fc015845692a3172c2f881e4927b266431b88a090f312cc2b5462f8dae18bc43c89770c5e1da489f87b512a21fbc259893c92a30e0448d494587020e14444493da452072c2b849278d2e0dda43cc6d70dba454c317852312a214a4295899d10f2243e35686ff24312296450863b130922561c288948f6312c4806462f87020e143d8863b11120e4c04180810dd21b9c32086a90d7a1adc31781e51156204c2fc89928f630e043b4807f010601f404087b10c62205c3db87e1227e11b423584b1121e44b4452490f92de23ae0f38ffa914b1b741ec88a5121e25744a288cb830a49ea452c6dd2019216634b8fb08f63161c2c281e512261dae35e91348ed31da431d86390f611da63b4892d0c7a0e1444c47698ed21dac42c8635110f0e1445248598ed61ec61c2888c8ed718dc31e89388ed30e143b5863d126a44e4409883b0f921ec449e85fb07021b1c357876920ba23aa3d8cf4f0a4a14b4493921910cd1dae44688a12272204c40b883b0f921f843b588ab0bf60e0436388890d521abc355888703ca0e4c1a3824b06770bc419d476b8ed62244312921910b214b41af8fb68ed701fc04191e709ba13b429d88928ed30e4c481460f8c1e21da36bc76b11ba1b5c89b88cf0ed222ec31e888311b244e42c288132532456a3b4c769226e233c041807d08d61ec44008e8a8ed344dc4678f2d0ed62374041807d252222ec25988cb22861ed423683d107b21da446052918dae1dac46e86630c7a220c46c91390b0a204c8adc2950ff2168a8a1c83f0dae1dac46e866309621b748a151378ed6237436b86dd010601f431c88d9117644dc409881710761edc89f846b119612c433191438aee14a447186ad0d8944de3b588dd2253020c040862f23b619048f581e49e5b1dac46e86d7010601f404088c71e5a22ec89487df0f6a11ac330880d226d44a68a188c69e5b44a446588c71e5a230429186dd099215da796c07f0106446c3ef880d1e5a01fc041911b0fbe20343da876b11ba1b5c03e808108d6198489bcfa511b144a6463808322521f7c7c551298ed623743da880d227e3cb645d8639119e3a2e89c88d8903344a47c5476b8dba020c03e86350c66236445d88cf2272205c3db87e108da4a5c465876b1f16231a3b5c6dd11b218cc4679139102e1edc041807d0c6a22ec23683d911820f44409883b09da141c2928f9311c51da6291915a8ecb0d6c43b46d780fe020c03e80810dae237431b86350c66220c46c88bb119e44e440c88170ed61edc14d838308d611b445b84b10b3e188c33d8f2d1d1612ac0c284588daf020c04088d90eca079436b87690c5d1b5e3b281e50dae204441086670ed319048f547658dae236404186432522476a36bc8d9010601f404085f32532233c31d8639110622ec3b2829b0706082c45b876903ca476c2fc881711c61edc1ad913f0dae232a3b4c6391176020c03e80810b1e16dc1e8846d0f622004317864125291d96041807d01021d943b488010f6e44da94cc5f30bea17ec0f2929911c54a5e03f808307a20f644608523252e141a94dc60f25331ae48f0529789ba13b429d88c6a2b713b48ad52958d7a4a4e1c986e4a40b0e64902529190222084333528fa2661b22946c69b0bd94a2e3359189a3121b2a2b7c1cb0add4a260a18033220d))) (q (q (ReplayFast.packedGroup 6 0x1fb441c87c709f611842ae856a888b0e142708a391116297c44682dd0d5e448c36487dd107214ec3e3882d088a13ec27e858d02020414375879507c14cc62c785b6a64b0e141c9877b147e1abc33c930113591806319860090334a7499293310ef64acc2218385103228ea999c6330b754cc694e838514b54c9694e93248a774c5c29d532f9f222a4a996c7b50f953f467e886c8a61b068498681a4a65713847cd532983260eaa993c22d0b75456630e9158a64b0e14532532385ba1abc18e53218b96485a98fc44f09014bfe4b98ac49f0b081c97f4ead9f023ab42b48f84a6234bec1bb52ffa6224bfa98ec6b7226925ce832855d12e54c6e34b9134a633138c7f0531782ea4be298ac5870c8618b2989c18f07554c260308067015202cc9845311816209fa987cf91153d4c360f18098a617419455b530989b610e294ec3f325394c1e97d8378a60b4bbc284530387264c060f083aaa5ff4bec016837d83020df20bed2b103024ac4978817d02654bf68328a76a5f70bdc17c802ca53b4a7497cc85922694bde1c983a8a53b1564977850d031e48a2244d29d09114bd68e0862a9fcf0e4c7f3837b25e70b1c37252f185e20e7c35f92d106814bbe34a9134a5db1a8c31986dea23b18cc88e52eb877e115a974c38514f94b9e25992e588864b8e2ae89731f154b862928f4ea5bf156408b85270a1d4b76025896501314b1e08b92c6a40316cc90085baa3cf18e48f352638d46498a94fd29f0d8d0a7e0ba853a8317153c4a2829f0c72062a96dc7dd0faa3f8222dc3bf08b54aae3ea87dc9d3b3a7495552d9a53e1b2a40cc6af10314b5e31b86dea5a33f6c1bb5191832a14321bec37d1f8e0de2228d2d108a2464496ac6a50c6a43ba969d05f0d914b46465845092df134c4b752cf8b26086c2da52cd87a2463a965c5270a114aee2a584ed00a64716027850ca323116425184ab12a10dfe178837e933b46448f14451933a0e4c95d86e908a24b2a3fed1e3238a1ff2965c4ab08b14aee1c986e9098612ac32992bb08b9114631a8450a5930f647f552c783c2069a962c10309f929ee1c28a7aa58729cc1c28ad8a5830e1454552bf870a29da469c2dd105a234a95ec3d9228929be1c28a6e88a311448ec52bb805609fa95cc68b0d1a179a95bcfad08b14ad628c8d9c933b249c31b863513394aae1c984c2a46f202c3d15179a5561ff282cc52d1e9d267636e829f13391f9e3f388369f97160c355905887f70b7435986fa83bf185c33e418b8a9a062c2278185128a150c34c869d1f960de42dc82c508ee0fec13f81a303be008c8bc52018d363f2a0efc0910346077c0d246bb8d76188491b49938d6e1b8a4a2c54f132522561e59200853f22544a2829f030a068c0d281e102454ace1c28a68a5630bc41c68378a55f1a542a14895804e00a444a52ad8bee47a2955c7cd09fd18062c786010b693eb62518fac831713d40c58542a553128c22b52a787b2370a952c39f20b94a8e1ec8fcca5430f142548456a4071a741bc49278a9e4032268c227054d130e49386e688a311449018e9d08a2130c22884d0a53f20e43ed8f8aa53b1174251848a9f9f3f3c3624339868e0ce2901c0970ab6480c94e818d034a068c0f0917f05554a760138029050a02e422e529983ce3732901c0b5016e480a94bc1e709923fea4b9c7db12e54a561c08b76a52300a400f8122a51f203488f5025804e0632261c0970ab6130c155845d204a00a41d581e103b245fc0c681a4a4c30b741825091812e3bca7fec02524c1134613c84d08cf3040c7fe44d189a219e42619090a50312c441552738d5e1b1a268c0970ab612ac22e8025077e20ac26880bb0dbe05f434881a303860de20efc1df02454986059845ca18b03740d14679812e156c33c84c308de1344862817d0175497e34586e2a4a712c433252518b0e1aac92352118f9a1ff2103c20703fa16d2901c285005611728fcc6ab251e476a8f7c5f923d1479e1f891cea3371b1427d85f307a216ca8bec68709f9456e2fd8666a29f20ec365514390721b2a74ec3931d3944de3019250a25b204441086649fd7138488d8feb09f544160689092a18b1b7c245869109a243b41bc44c389863eb6255867888a311442a680971f5a44140d2854309ea0aac0fe804f218944167d6845103064412875d0eb02e1441604b91050555442e01180b1050944160fe8225218943de35086de9f5b15340c28fad0a8540360c2900ca1cf203c4098630a18b0a14058802ca14f181c2da509d899a037a806c5430d1e1b7a805c4cb0c2a0fc421c4fd7837e02ea7dbc6170b693e9e1b786e69e5b1864788c2270b753c3e8a785a29e1720e43624ef3844e0aaa758c2c70cf53a7637486e70d7a4a12745c6b70dcd37ae0e58de987120eaa6e8c0cb201537362aa91f8857306d415c4dc781863f5a6e1c5f723dd370606890a69b6f01748cd4db3895a4412423c495108d36be3569280807700ec9294dad80ba49826d4c1b72405368e06290e69ac700e40434d278c6a4312692c0c521ed0046067801092bb03344194831892e20c249ec54f1d61232e2a588ca923f123c93948918072497a415c55b2139052e0e0814a903f03d490847698bea459a339c2cb22f919b61a78da28c9f016c415462f817e207a305c2c31f4d0a7e4ae89450131027e02582368137) (ReplayFast.packedGroup 6 0x3e8200bd31b0e52005c53d8a770e521114465801702fa16141c28a6d147e138c4614a77802e1ca498e92e88de3165493b437d8b2e1bc200bc72906fa29dc5718975002e156453e4a778b0a29dc1c9837704da1ab4364883910222b5e8e4862c94fb0484898830e94ef1ca498e8ae70e524c742228121061e15644bd837d226129c63568a768e531ca4356872914e229de7d881752255237e46f85a294e3299c3948445119629f47d8839302fa0ddc52f827f258615643528585070a28f446184dd234e1af45388a771b8529f656c85850ab23ec41c9817d06ee2a541368f9110721fdc40893370c821b9434a86bd15ae17dc2d08a7787a24c4c286472982fa29dc98e8a671f6205d453e81750a62138c3944a7d95424bfc1c99301139129de222931d14ce232c53e8a7694cf11140908a66a26308a410c91311f1e0fa42865131843208a40164fa58d82092c2ca840b0bd93e861ac83ac94cf0d3c18644458316005c7d08a6714f22e8c968818b05d611141c9818522622eec7d281fd1f820c3c1a180ff23762caa533cfa1002e062c2228175030a299c959817d25823f9c59252c18d5e44ac53752b387260bac8988fa503fa0c3c07f91650f9a210436486a92269299e0c5801714ce4acc1c28ac8a567062c00b8445030a2e740ba83931f4244c47d281fd1f820d0c58f86af2255493e7ed82649f43005c98e818b15062ebc7d091a1870a2bba7d0c18b263a2f5c1758445072645740ba81852262285c5e28fa509c207f47e0834325b62ce2787d063097129f61c28adc91bf1fec9274213a33e07c410948219e1e20843fb8811051f46f4147933691a73e843654819855e468229cc38515a1005e0be80170a724d2c40c84df11a6237c1c28a3e91bf230c2c28a7a91a714e426f844502fa005c9a588190d5a45b41c9931d15c62a5c2c293010a5e26fc0948f931ca620e441684c3062a3f6c71b4819a63a29f41c28ae68a73005c532934b06770e14563401782fa0cec29c934b1032005a461c6af11a52066222818502ea1ab489592c309be1ab42c288d3070a28f200bc17d088a06140ba86ad002d0f7637483d784da19043164017a2562b6454a858509be0e4c46188c71f2220e43e38811105a459427d82db05ca039c1ec83d707ba0ddc00b826d0f5e18b4318849b088d14e619d817d088a06140ba931d269614e426f87298e5216149604729870a4bf49978a468a732b7447188df15f22a8426f855d20ca161435a92db103214e43ee83d707ba04ac3e4880f0e52459219dc17d088a06140ba934b268a4acc978417d87261afc0be834906754ace9598585070a298c51d84e320ca4cbe99f87dca5e32b14271855d0d5a419429c87dd024a20ec978932ea6970e4c17591311f4a07f45c75345888a06140ba931d14d60e1456882eb22ba05f49a28b22a693135c33d53478d8a3e867d091bca68b2e8497f89faa687188c13253418d6a0b7434452ab92ca02ea29cd2ab0a714b461c28ade86770bc4968833a86fb009c1be533f85ba1ad4407533d82ea06828f0c62123c14cee173882c94df29bc56a50db809e436a787c5850cce0a2c14a8f0f266d4ce61e885a6a66f161431651cd86ae473299ac44f0a894aae955851ca13f12fc84f5329a2364c968f8862a903320648cb51b38ab206148d9530f89be1ff2985c55d0ad94bfe27192db8aba4b6c83252f587b2499c90885a8a5bb0f643fe529d8342068c916c04902454806358919b89be471a891c633223a108c33e4fe78d5a44aa7d2c3932262297c13f4f858ad211aa0c5c88b263a062a569c6411325297e16386e8948703e409a4a39a45a15aa455c6bd0dc9229e05b84da911b4aac7c5488b85d6400242cc22b0b6d20a622083d1090120663ee87c924cd1e563f888288ceb138c2ae8fe0896b093c2f643d38886476a149c3f70b6d062e94e8293030a153c0c585448527498c1e98293156e2b4c56e83930ef6111454a84b51f222b6c42084b30fe2420c2b84293a53a0f4c33a8ad109c22be49318ac3088628d457383930a761bd43ef8afb0f6a203425991db08d62bd414986bd23823e9233ad26307a64a743ca877b10322164270888b088614ec3ee87df0fb620ec3e487b50fd613f493380ff07a219d498784b308d615c404281cb034e1b7489a86930d52466a445ca91088a1abc0ba86c910721f6c9854859956a11140ba84b5159e12cc97f4819957e11140ba84b515ee12cc4b9472985ca1ca40834795a53a2ae45638ae308861384222853b0fbe203425a8ae523b61dac57044b5872612d23afc103236d1bd61c986330c2a19d41fb83eb1f0a130a33ac3930c664bb430a9329240112d699492ec888b21647f343db8ca2131c33a43d3a4c6111495f929d070a29ac53e877b148e0b745458a610886138429d87db0fd61f743e488ab114e499c27e83db07a6040c08087d50886157435a851d25c615b440781ad096a07442c686f48de3091c2f64445a53a498c222838514c629cc3bd8a3d05ba1abc36488390726137c3e3882d09fa13ec2c0858701fe040c1e88a71135618148e781e10b6e1b7496e81a684e707cc378875f04e519fe128843a888b498c2cd8819264a0e143bd84450f2a1f743ef9123101a19fc35486af1486110c1c992f48f2b13843ca84430a751e561c284e114861abc29d91230d92)) (q (ReplayFast.packedGroup 6 0x250c26f8daf0a3a127418a834d020249947274101862a149c4a1835712f61b1441f86fd10721fdc41b885300c6015c1a68e4f06aa059c0b281f71192389c6fb88c3018e00cc08083bb1bdd0d3631186110c3a25e44b8896d0b92172c3b485a10cca00d48b9431586ae25ec03180611a7a352c1a6835504b610a430e88f5119234d46a0896d0b3a230a0a3cdb7062a051c17191351219051e30489711c46100c1af85cb0b9236dc11d8357080a14bc437897b0d5a1b144208735107e1bf441c87790fee018c41684dd09ce138c4ad854b028e199c69f80c9018e19a40a2897901fe188c28684231ce934fe429806300ae34fc6f78033006e0c142d288c912da18741158e2e8ccf214c033806100ae12c43338d3f1bde00dc2d2896d0c3a0fcc21c4d3f806a467c872414780c601840a38d4b01fe10a428646678196033c0a443158c1225c4711840306be172c2e48db704760d5c4bd86ad0d8a20fc37e88390fee20dc429806300c2015c72386230c3a25e44b687691b86199c332804301a20b9c6a6806f0e061bac273933a85cf1e04031806100ae1b847298315063e34fc1738dee862b0c5437d4e5380c601842738511233e43946a44e479d061b8472a8e7f062a1444416460986ae25ec35686c5107e1bf441c88110fee019c03180610c22399c6a586bd06ae25ec304897900ca184403385eb0c82487c2f6896d0b0225d446f85a10cca42c401a8491225536de03188f51b6e25c430883471c9d36de47a835712f61ab4362883706be36dc71185c91c8e0d1c0328063067a0b6c37d4e479c46018c2888e4d244624341a283811191388e1ab897b080a1ab436288370fa220fc402806700c6399c28f842f0c461a0c7218e6112f219842e64db78d7e23d2202c06700c61014731473186b2391a202d37d06b24df41a7806100c60d7c9be87311192351c71180c710a6015c1a388f51b6e06bc15e81d50e8e1d0c814904f0fe601bc20293709b6f0b741ab91ab12f51cc603180611a8e21bc42983a3069e0d1c72988c911ea391418a82bd01921cc46fa803300de40a473c849d1b6d1cc60e580ff032e05146d38731211247529bec0631c9545ce1ec8dd086bf018c032835712f61ab4718835f069e23221afc35712f60d7c1a388f49bdf45cc037435f85ba210c190435780ca018c010801926fa0d7c71b852d0a4a21bc4a1937f06ae232409181031bdd4dfe1af806500c64df4718435f8c4a48e41af88f4a6fb4df447a862524714df69be835f8d9e019c28c812910de0d7c2968f3ea6fb18941ad806700c6393c72385c3253625c28c3d1870d894dee99b820b04da0a9a9bcc6370ced4dde352869f0a020c3a9bad11d07a20fcc7e689428c13182491553738a4e250a99ac63b24b616e2978c3f3090949f61e884b108711bde0f886f724f9370615a8dc0a2af025c9784fc38a9a4cd27d2c6111f49349e3118d269e5b18ec79649978c72265a01dc0c30075358e0608d628307153c0c14fb78c763eda242c54b22ad052e076814a84e309c47e14483890a1b742415371800e09029b6d2c103152cee0f38b3b1ff549662a4857a9677134c9b68b41096219045378b4326e22cec2fc925923dd4dc635e9370a31346243325371898a23ec26a936fa6c21b9a9b6c6e9098a23ec26a9360a6d71af432b86e4a6d316cc96791d6a6cf1904332536585de0c3248bc651122d4d8e2278540a6c30e741cd80baa6bf38346b8813f1c954d7604782aaa6b7034c04c43ed8b220fb42d94d3b828604f469d53598e761c122f0c5e10d3d44360f3910ca5a31b042f6411387fa044a812c4ed09e206327dbc593043e16d2103c20705093bd60df818c9d67069c0d180ef22fd388602881229bf7164c7594d53805a0604983410f846a043a696cdfb1aa638846964eb787da13bc2864eb38c663eda6e9d02504f9372677e8f1d051a376a6dccdb91dea374c1488eb69b7336e414482971b9136e66dc828d1d65060e0c192d0a6af07140994da3807a368a9aac1fd05054d4e0e280f502614d460e3818c9bfb0efc0164a4f870a0e045274d5787022d72697cd571bfa34bc0a08df49aaf355c6a381431c45355e09e813f1aad4d3e1c08b6487970f2c22a534d89ea153c974854308ae060c7df534b89c6137c5d04faf82fe150a087cfaf05ea043c18642b981ca0ae29a2c4ed25d14cbe087802c85eb0bb4177802c82270fb408942f385e60bd282bc04d20ad0bd617a802c82270484089830f05da00b298dc5591f1e00b40888508890f025c243531385f61a7a97ec0f101e61a7a979c17525fd4bc62ad9108a5d3153c2a052db85be0b745814dcd81de068a0edc1db0176023c6e652d189ea150a961c5c90df543b61c790eca583155436f52b3811e0aa293bc019004a018403383ff086d454e2aa9152a3e345b40d04af38bee17ec57951bb8aaa15da898c297105d44ae2308dd0a1631614315508f8956423a7d0c4d311d529f60948e4a94f72a341078afa8a7314e45354a79a0221da253bc585265d29be2948f4e94db062c533c1e7245128fe26490b0904317d4321882087430e8497983768e5315642844445a3e23e6a0c5c0170316111453c8729002e062c2228a7914ce4b42394c2eb25a1111698d8a67031611144658729002e29c453747298316005c98e8a8323420bac533417d83c2) (ReplayFast.packedGroup 6 0x15c4b182b702db0e0448a40578d521afc36488390a2614642ae831700ae08ec0b68381120905b6031806103c2045c293816c84771a5415b893f0ab2045c96540578f8e1a548b283bb0476015c42883811302213a11dc69511e22604082c38111cd015e08286a905ba04ec033806100ae0d641a68d6f047601c441687030b121baa1ddc0eb01c613f218bc6bf062e0eec2ae88f087770c5c2ae812910d50c5e35f869513020e04431812911cd0ade34a898083ef1afc35e82e702020d1435485630aba158418b88f912c60b747c991ab106e1e0419081f709be144415b894a83ef0af43e8851f03ee1bec1dd9030862f04042ae834505ce1aa418b86c9106e1e043e8851f08e20b7419085c9118511c635486bf0d9220dc47884710df6161c47d44718d7e1a5416f898111cd0c5e08085610aba158c1a286c300ce018c34186870a22398c18b82b70e6214ba18bc06700c6398c35f86a90d2623c47c991ab107e0e2440286e90c8217342f985f70bf2257c8918966856f019c03180611a86019471986bd0d161a5405980b100ae00942a585410dbe444c74e865908ae442c22f847508e211e49188e3b056e395c7308da51c5200dc06587a085cf04041a2868b0d2a1af446882e70aba231418b84df117e152c2a086df0882444c46d91f911ad0c5e08082e7068a1aa403280630d9220e441f8837100a1bf43c083170ade38dc35f88af0d7a2344354869306420c6c34283890dd219042e785f30bee17e4466912311b515be3e886a90a3e1fdc2b085630d7e22bc35e88d1109a018c02b823d0b9617242e18e470c3a188c46688db0b46456c33280d1052a400a18bc6a90d7a234435f88af0d9220dc0338519025221742b7831706b2171437086fb0b8e3d122b7c12910ba0d641a642e78d7e22bc1a281010d52019c032806305ce15bc7728e33025221747c98527106e22fc3e884df0a3515be080834505ce1afc45786a90d9220dc3c0856f0d0e1454190456f8d520d1408086bf115e1b2442087f1106e1f4441c87c700c601847f0885d0ade22fc8b2856d01fe072c2ce456f8d520d1408086bf115e1b2441b87d11fc2217417380650a4e3baa173c6bf115e1af4468884d0d52018c030823b0ade100c2e585c90b861b1441c88370fee18246a48e791d02391c30e8623085e10a446688db1ce6396c2d184b7006e0b9a304c515062e1bea2b7c6bf0ade22ba2e2c06702520c6442e83591e6915be03380631cca3d04094835910b90d161a286b711c10d162e2834486af0f448b2843701fe12c42b7816c868b0d1435b86bf1202199c09d89570d52019c032806306ae3b94719812d0c123b5a333c95700c6008400c887d024614bc09481031be90d5e26f806706b2199c8b287c50fa2147c18c83571e69199e031806101fe07840b5460980ce01840328d5d02ca059c7008e9b020a01aa2e2c3450d6e171435e85190c1214bc1ac8357235118264ca80b3016201940318e370b96170c73e8e7b0c4619622e2c3450d6e1afc48086bd132a255c26f86a900ca18243e9851d0a36171477583190b963d743708f868b8b0d1435b81010d7e24044ab84df0d521af44ca86090fa6146c3f5921b10fa0b742b681cb0cd21f1433392c30d52019470281650df60ea42e286e11ddd199e0e5887d00c6018433346698396486c43e806300c24594333c0ff0b39182690d887d00c601843e3916501fe07842cec35902d5101693e856a868b4b84345806500c2006401183450c4609942ac86df0c6e18cc11b4345868a1ba41abc39324910d1635e80b30162196219ec1e102e30d640b841478c4638e2080c06500c204040a38971067a2324308834511ea04a4437835504d10d16360834524410cf60a3897106ae23d403380650c224b441a3833c86af01940a3897100ce0d5c4bd8611020204a4437840512da1ab4030922b0d7a25e42f689750bf616044ce83d1118610ec26f9372880b051c4b886070d7a487a1a6c06700ca0c5676b82678a323b7a0a3c10106ae25ec1a688f5025221bc2ce860911920b740a3896d080a49444ba414786ae25ec356859d062a019403085831f46082c0a382668c131674080834d11ea04a4437831506ae25ec033806500c20d54133820b04563b847a1896d0b92237a2cec101069a23d4094886f062a0d5c4bd806500c217dc4b6859d119208ac1aa82668b3b04041a688f5025221bc1ab897b0bee25b420285f912f21ab416e86c9107220dc3e393750b021bea202c4df09c6250c4ad852725e10d361a3834c867b0194031869b0d260cf21a6c06500c209a418ac31511ea17cc1ab897b0d5a1b1c41c86230c3a1fdc4bc896d0ed2082c174834d11910d7e16f86fa85d30ba45c7434da4460e044864315820204a44378359062a01940308260862b17cc1ab897b0d5a082c36388390c4618743fb89790ed225b20a3c10106b20d1c437812911e90406080814712e104061ab8405062a14bc4bd86ad0d9220dc3e888390f8e04041af806700c601842fb85f90b82170c4b689791cd2147c805937509ba138c8fa834c828f1af40a38100869b256c2a58540862b04041af840506ae25ec35686c9106e1f4429389431b5e170c4b886bd028f17cc1ab897b243e25b42fd922b12f10406202835f06ae25ec35680630d8a20e441f88370fee1bf43e881470a4e)))) (q (q (q (ReplayFast.packedGroup 6 0x18e42d94f878c6e43da7bcc4e308864cfc409862a9ebb15649764f418aae0fe492d89969e6b0f648f14f0b941e12cc4f84e819d022b42398c6a10d4a1a9c57d873117713bbe11c85ce9dd71b648554ee58bee286274dc4ab0a813a5e35186a71d072bcc57485f915d93a061ec8ac29cff032c0648cd0848707c41214e79830a4ac2504c017141139d604b89f09ce70e14733c0d105a1399618188809cb740442d04e578562090272acc151ca7096c6024e47a15201c22a3c9090a8d38e623b83fe9c67032c3974e2f88c637425dac5f914292ece5d789f3977217d45da49cf8262009c12649ad86b209a2329c6530ced05ce1ac81e102e5222e5d685f717651ff626b867c8e63040c50f460f869e0e9a303c1bf25f10bce321873123b5005e3038a0723da283494d8a0f0bf60bcc35e8347069e26fc7178385107e26b41c080172526277200bc0170c0e281c320864f14150f2635283c885e70bcc3078a0e861f4bf401642f39416181c503858523da28342fd8017003a27741c089bf0d4e1dec36f85ef139e15642a789e90d5e0b8c4f989fd07b2138480891e2803b0e4c1d34017803a18f43038a0705e6005c4ee42f3803a18f41c189ac843b469c13f401d8c0e281c4f4801d13e60f6410e84df0c0e281c3fe8a0a845f4514785421da3da28343038a070bf64a6c507401d93d2007426e84ed043a26fc50589fd0c0e281c2c2844323d619048588813267e273c952888a843b00748f6860702020484117869d0dba143c18780531f1e087431f422f89e213bc34e86990d7a4ddc31f821d045e00b200ed1ed141a181c50386bd003a3ffc50783f507d217ec1e886d9020238cc179869f0b024902719c5fb139e1abc4ce8a0a803b1b6435e81011c72007401585970d3e0bb497d8e329c731b74283850d0a4a044436e850d020238e408f802c9c73283c50585950c0e281c8f68a0d0bf61af420583cf08821ab43628839102242c432090a09c6726fc445c38113b908c631d82312489181e2c786070b6a26b41c28383137e222c4ee4e2fa4e6273a2dac2270c7616d2712c1b3035606dc7124e0580b238126aac0c91aa9388e5178aad04de2bc26aac0cd01a23552702c05b00be350a699c1b3035634ca49fc0c90cc624fa0eac56903a9380602c80c9055e029a6fbc02b00460074988497b92f641c26f8c6a524791eae356855d1fa51b3e2ac86ce88930ecc22487ab07c137be022935a9b6f012c8a54dab89c646e26bec6390b7503ce07780f30a8535d62ac850c9ae30b1c82a4d6f8db606826b5c5c31209224e24f88929abb02fc0374d4b84da05d41b5837b16ad3526343851e9a8335c40a08e4a9a7f16c436f4d3d9ad605047224d3b81d205e2695d1a704f92e3e0d690b894e30a3415782d092f741e416849798b861be24bac3b9092e101a4b8c4a325d525b651989678702295a289c5131a7634aa4b1c77312b9257e040807f1b55256e0f982890ea91bb66c68d870dda362a4a1c081055e0a24801493f855e0b5a2bfc427085615fa3cec79d0e2d24760e081a0923303d49ab490d808e048a484c4a9078a10323acc5c1241e1d643c885fc920b4464203800f002a212a47ac4a1092a15aa478c58f214d239e02d805d0641237e31b82a6919315242a148c5829e22fe0768134916b072409b48af8f8e4862442d0ed074d220635590c890df0d1c134486b81923a5c0374863859649b242ec053216a08da429c48f097521461c08a48909f014c11b410b85ea00b4085830c909b154426991469047046c293850a8f43153c87b47878cca208c2d0473188c21992367cf8f0a0d1a1694d835b0c3648e47c682628cd30d0c7fc466781a2124c801464f8b0a1fec406937b0b451826896862a8b93014c6fe45c790364cb47e645c58932124c2508f788b3b066c36f458981a20b4c25d87c30ee915be01980e5018e05e49ac806c8a27050c0a08df0868b152c93d41058c4a1d9202bc0571e9e144a02bc1050d6a015c08085130d9e1574371858902520d144628525117e167445a856f0f061f1c7e683d10a9e43dc2e283831101171631e863701621834984459d80ae44d21a2c5890252015c36786e7071204042ae86b505ba0c7c3c187870f8e1cd490c83450a4a24fc2ce81450702072c91789048b3b015c1c091352449144e289858980ae44d49134513820a1ad402b81290a2623847c988370f0215be3739135071222d4171831e8a27015c2898381226a2482289c10505ba04a402b91ab07121b9a082c057226a1dec08288ae88eb0fcc31d91ce88e3031c327803321350d1601080190a4a14b409143179302061490142e78416099211dc0e309ce14720fbc23d0b9d05b61c2888480af0d1408082e70d7a015c345869503ee05b42a792e90dbe11048898381122a24748fc891882db1aa435e86bf0d9221043f8883704760e24370856b0ada033c082878105ba0c7418f816d062e05041ddc1ad069b41ac839431780ce01846ba85cb1af908ee35486bf0d9221043f888370fa215b40e583a906b20e0443188e726322422058c0b3016218dc32c41f78d7a015c17383450d521a2c34b810125f20e4c0ba86e9056e07dc11d855914e224fa11dc0b30162196496b818a83ef1b2441c88410f8e1f6c3f891970ada072c90c92f706b221aa02bc2e702020d140fb86bd0aba) (ReplayFast.packedGroup 6 0x6a415880cd083636542e192cb12094e168799377a25a348a99dc5191b2943ce87992659b3e10bc6cd50f3a1e6031c6c281c11b02367428c9068a1e742341608d8903524c946ca85c3120a0af49328d90a02b4054839506f838607246c281411b010afe15f906ea11b367424e9069a64a3652815c28508ba0d8487947579212365a160c1a90582361485b81bf0386348c6cd8d831b3a364403f8d8f049e36346c380c9056600d4961875685830b049c647579b32105c6ca849d20f90b063ab81411b02363c196824f1b0e00d40e28d8300fe36340e48d91056636741608da1018e06a483492871b163e347cc85bd211a36523abcd8d0eae405e06680c912f7361485b8d228eaf02d46c78255049e348c6c3902b0e161dcc99d8d9112f636040e08d85250e1d5c6c58287270925ee6c78255267636441598d2320561c2c3b98d9d12f6093c6c390171b420b4428c82891b2a3e646c5533b92f607249328d811b2a405c6d093770ce549960e4933aa0930ad4824502b80e636324bdd1971b0e363482a8d23006a0c4c064806d0e061cac9c38d8f065a3604815897b24ca360a9c3c1c30392071c6c293871b014b0e249907c8583366c83d938f1b3e0b046c281c11b024e4c6ce42c1a0f64e3c6cf8d8f0582095c6c442c1a0f64e3c6cf81411b0210746ca80c7035201640e48d91058207146c1807f0e3a41049c884292586101a9c8c5cb27214e4e28c9391883a36529c7c1a9271e362415f85c1272236046cd81411b0a06fc0e18d831b3a364403f83191092032c6cc8519082e36529c8c2bf035207046c280c720dd4e3e02c81a9202e4e046c081c50382360c6c2807f018e4e0e3f9876d27054e2e20b8d98a02f4e2c0e18d85202e05049c6d0551a454e2e82a8d23271601fc6c181bf1b0a05044bd538b9a46364416081a91b1e093c6c68d871b3a032401a84a120f94e260648d8ca02f41546ce84a1038e360c0d48d23018e4e0480b5387a07a360a4bdc0b51b1a348c6c882b3018e465c6c3897b050e0a246c59385840609fa9c1d0491b19405e28c90171b294e0615a8d8ca02f01fc80b803726ff366c2088d92a6fb032c83e5377a6ee4dee2f19374a6ef00ac9b89375a56a36529b9c5e326e312b4206535b839204e2210c4211b3d48de6c983b1246d42de3ac905584aa363a3accd9b0eb2107c6ca47599b3636742158d930eb236248968d9f01b201842e183b1093a101c3d19041201e1efc8178d8b058e4ad46c081c1216e41542558d991b2e3634805c0d10cc6214a3acc7590856366a3acd12d1b3e36246d0900b24461d62805d12d2246367a3accd8720161d629acc41f1b35485e04081f5242d44163309104a6af360419ac3351b214cee95a8d80a67304ec0a081311b014b4628c92d082a706ec0db81b11b02360c6c28153001e348a843c493210d4cb66cc9325882e366a98cd2231b0d404e8098d9aa61306bc15987f2a5e305546c7501382ba363a122d013048945c61588d8ca217124c6ce43c1878245c286fcd8f065a36024e7c1f10562124402f80d1095636746cb8083139e36140d88569242e1fcc2e187bb1b3e124425c842d2319273e041849100be273c3d19041201e1c7411f81bb036e0c4c6c081531b05273e1dc912d080e170c6cf400f80be3634068803500de1c0c813800f1b120ac40f89243047e368418984ab1b3a365c8ce81bb036e36048b68d82801f3634068803500de1c343e187030f3e123400785bd21be36842558d9d1b2e020c28c8d811b36055c4e78919066a360c6c881b52215003e24680d12072365c2558da10cc2003c25e52e1806a4a32968c1391b014b2e24e8d9ca5870ec46c9528d819601ba93ec2b31b211c7e068871ea2e71e9c6cf912d22e6348a29ec2c709564a1422b8459005614f496b827ea4f70a241695273865a363a007c827001e158c6ce52378b7e402c8b792370bf949960df8d84a4b70ca46c7524b8102492a913d243244d49162e5849f2082413c2038015802a4832921c0d124830afc449523d88de25c2915c65f0b8207bc00681f51b160b1414283731b06367425081b7109541ee2508d9c9f8f197c2e0884b010201fc0068d8b1b063f141b982c520f5212e158805d10960b540f781f5050e3f1c6c5506f8b82440c83752279a46488e12c8d8ea43f360c907c1b71b39440e001800d2205480e8398d22a3ab45146c7400f8762364c004800f0922034415a8d9b085641f469147a79b8216fc15a866109221db43d3864aa1bf363415a80d11126362486f9197849e363a86fcd8d056a19840688d87006a437a8b9c2b501a2224c6c4914784ae363a8a2d1451b0a401c07a8d83036a0e8c6c851458356360c1ac9352a25b097c6c751238cbe363288cc08f034d43fe87f80ba8eb7031c3ad4faf8a9e3eba889c55b0901442e159907ca1cb0ec48b750c99a42341c2e58cb8a173014c1ff4e39809a1a8c35283bf1c71214e2308852a0df0afc38c506383661cfc3a4906f02f132be65785c10b863422657ccbb0b7e32ba498d063097514de27089310a6d180630090b5849a0992855c4b30ae13bce31d8ef2a14f110c99285369f5718f47d550a18d2e1a6c2f350898b0e138c1fd50798d3616da835d2431bad40c612a85eca0231a5c946500b9b0e167c6c94ff9805600a417d4fd389ba1a0c99c8d749f47)) (q (ReplayFast.packedGroup 6 0x6ec6ce417b84ee36441bf802926b2103469185bd1b36104420b841d1b1e364c6cc8d9f006e1d5c8858d8d02f6198c6c4907d0bc60ca433d88fe84ef00546c0837f005206e420685bd26b2348c6cd8411082e10746c98d991b3e442c01b875702f636346c486630bc641f433d824b11fd05ee8818848814f0c6411f4015805209dc6d082bf002a4dc46ca4015802a09dc6d082cb1b12029c1638d8b03ea0dfc6c682410b86367c1668d911b1e03d46c1836b202e096c4ad8d86814f005413b8da10596362402e80f51b060b346c882c71b160dac6c69017014e02e403f837f01c200a43a9904f0e7605ec38e42bf802a09dc6d082cb1b120b1c6c581f51b1a405c1668d91017203d46c180f901ee0dfc60c85bd203e365448f8741048109de6c682771b120afc691805901ea360c00a82c91b220b0c6c5836b202e029c03f837f20f61c843b9901712b641243ac42bf81ea360c00a82771b120b246c882c31b160dac80b895b04a2361a13bd017014e03d46c1807f1b3a128413b8d2306ce365415f85c108410afe80b82be86cf405c2e582bfa47e4c6213bc0a700ba03d46c1807f06fe1c8480781bf04ee36542e5920d1092001c189902d027604da13bc0a701ea360c03f837f20fa0afc01b8d9f0826364a053c0f5243d005607a8d83241e00840df80150176029c6c2832306ce36846c68661092a02f413b8d910bb6362407a8d8300fe127c42540a786ce368483d80f51b0606ac24f844b1b2e00840df8015017602f42ed8d8900ba01fc1bf80e10052009c053873f249640ac6c5449f893e36542258d970b7a242224fc3671b4200840df8015017602f42ed8d8901ea360c1bf85cb093e1742225c3671b4200840df8015017602f42ed8d8901ea360c1bf849b089636542e585d18ba236140d589048ba302f485b88931a45112e1b38da1093600840df8015017602f413b8d910bb6362407c80f706fe00a460c840d0b7a1af434f85d11b3e448c325881d209e09049158d8c86cf00840df8015017602f42ed8d8900ba03d46c1807f01f20dfc0708029004e36740db87ad1b2e12648ce80a70eda1cfc6d48361050a362c92585bd0cb2196c16b8d8c802b176c6c486f3002a362c246805d01ea360c03f837f06ce365425484ad1b3a365c6d081b70a66189c39187af08950d9e2ed8d890de600546c5848d00ba03d46c1807f06fe038438d8da1095636746cb81b7014e1cfc1b38da88e37123407a8d8306fe172c907924a8de703d437993891a451bce85b819e802b09dc6c880151b1e0cac8a24015891a176c6c4805d01ea360c03f837f014e1c8438e873f201e410438d8da10de612a46ca85cb002a123420346f381ea360c03f837f091a176c6c4805d014e1cfc07080270de5112e246844b07720ecc9bf8d948ec310446cd471b81c2009c25586f39b3a1bcc6cb427781ea360c07b80e1004e0e2413b871b0e7e20c425587611b39247e0da837f01c200a41b5924b02f705ec24b853108ba365a418c0f51b0600a407b80f90e361cfc1c480e1004e36743d687619b2e36a41b587608f5b117422b854d0a851c6e13b871b01ea360c0da85db1b12017403f837f014e3674249849d265a365238dc021037e02f43ab80bb094e366213bc0f51b0606d41c480f701c2008401381bf1b4209dc05e87570176366425284a31b2a36746cb85330e361eb4418876192f6362a38dc7571b3236742518d970a661cfc0bc42779b421c6c07a8d8300fe0dfc0da85db1b12017483d87230f5e367413b85cb0b8236546cf89090832365c2098d990a66247c6c9471b9b4216f413bc0f51b0606d41c485db1b12017407b837f004e25ec6c581f506d61c6c13b86271b2e492c0148021037e123424a8457213e366238dc07f06fe03843b090430e7e1c6c0bd849f093614c46ca8b951b2d25ee1bc82848bb749cc2ed45e5806a41f22edc0f901ee009c60c824d0bb636542eec5dd0bca1a7a2edc0f901ee009c12680f51b060dfc82a8d232712483c2ed46f39b520d8414245db9832176c82a8d231b42127c2de807f0de51d666cf82531b0d178601080db215d0dfe1bf93811b410dfe156802706fe0a146c582af1b190dfe156802122e200a400d802718324bec1bf85db049a0e7c93e8d8c8bb7176c2f0437fa2e20ab401380f901fa36049bd824d073e484c1bf45d587463612160c1b1210d08f62ea89088387020414482d4837f43cc6cc910b037e348c86693591b2906fe0df8d8521e636643ab82c11b12070c03f80030016360c0e281c71b0236440a0909b2095070e0df8d8521e636643ab823d058236240d487191b3a0af46c881c9038e41bc6c08d8322ee41cc8318708837f43cc6cc8757047a0b046c481a90eb206fc0e18d231b06428c6c847578196033c4bd423da19a365411e93591a4508f63ab82c11b120af411e8d9120de40549c347578b7a366c8668d95035210446c9803720fa020c3ab50cda1e6366495a8d81038236140678491038a360c03f81a90582362402e81c91b220af43f987bb1b3a15a48668d230972117c05387e5016e159429885331b2e41f490480371b2543368798d9909224ad46c081c51b0601fc0d482c11b1201740e08d85019e07246c882bd0e3a41046cd84330856367c8668d92a2e345c46c450f39b1a4e146cf90f31a4642dc6c282c11b12) (ReplayFast.packedGroup 6 0x3c05e80a11a46363415f8003001a43f488741c3806e0da483e8703001a409c11f4153802a06fc8098132801f003c0e18d9c801f09dc6cc8271001e36540338d8d02a6362415880a11a46405c0df837f1b160dac6c9803706d241f438580830ee6365c25480bb058e37046d0436b86fe362c138800f1b2a019c6c681531b120ac40508d23202e01640df836b0e3a020c6cb84a901760b1c6d0849f0b7a440a24fc00f1b2a054c6c4841303ca17046cf437f84e236340a98d8905620284691901700b2020438e836b8142348c13b8d9920520da46c9800f0ec236521b4c037251909de007906884e3366c0078d951b3a124c9c5400f801e028c138400f82a636240078d9904ee363415880a11a46405c37c42c382ae04ca13bc5c324c909c66c681531b120ac40508d23202e09c42de92cb0df109c60078d991b1a054c6c480a11a4649942e181e5107a3672007c4011b1a054c6c482b10142348c80b81bf2486003c2488da10df216f42e18d9f04e2362c16380bb00c6360413b82bf0106365c3119284857f01643f9871d20fa1c0c827800720e604a411f427182a636240508d231b1a490c6d08401001e09c46c882cd057e09dc87c8d80857f054c6c481f5010212440508d231b1a0ac480b8059002a06fc3f9871d0e06413c839823f027604a415f427182a636240fa8081092202846918d8d0562405c02c8015037e09c43f9871d0e06413c839823f02760c6415fc1331b0109c60508d231b1a054c6c482b1202e00540df81b91b0209c411f90270e0641cc09d813284e306e46c0831323a9054e0a982cb1b42363415f8d990cc212541618d8b01020b246c882ad00ca405c0508d23066a361c0fd91731b2a36740508d2300b200540de92c30fe600bc3dd8270866b00d41449080857f054c1618d8b059636846c690170142348c8a38d9f0cbe465c6c38e6d066a189c3b88d97205248f41b5415380ca06fc0a98d992066365c1b482bf1b290da60a98d9900ca06fc85742bf9b3a054c6cc806524ca36340508d23037e02ec2538da10b7e0ad40e1884482a701946c681bf228e367c05d82bf0de636543d38153049a367428c90de857f02846918d9f1b1a405c00a81bf06d236542f184a91b4236746cb824b048e04e415f85e086d316f40508d231b1a198c80b87a71b4212ac6cb90390f461dcc49f82d91b160a1c7ed4335855e49ea15fc1bb1b0109d699c8d848487090c01a833e84e300b41de83c51b26214c6cb4159856a1c72050cd8d244605646d080610142366406d81bf04ea129405d8d87093e44b46cf865f055a405c85b8d850b8207c41208fc5209e0a243b88d8b12ba0b146c84159a25a01840508d9901b606fc13a84a50176405c00a82cb058e0b346c48d8b1b22488c6c382630dda256c1388313063236040ac813084eb02846cc80db216e361403081bf1b2a09d415f8da1094e02ec16582c7059a36246c58d91205e413c3b8928726310afe6ca80a11b3244b46cf865f2446109c91b427581b644b46cf8061037e170c2df8d891b420b2c82940a1893e44b46cf8663216e36140508d8104ea1dd43e180111b3909d685b8d85002a25746c88d8f02b24142101c2b10922170c38f87bf2082413c87440a18562405c8968d9f216e36140d680a11b2a12446b540a18406028485b8d85035a0ac402e912d1b3e198c80b90871b390286158912d1b3e020c050800d1b2e0f14254871f0f7e413c86b8240840742dc6c285691b3905ee24890ca801f36546c4817b1b0e003c6d092430f4e0dfa0bdc2b100be1d5c2468015037e489c6d084ab1b2e367404181c3120a1c843f985c3201e1c0c6cf92d106260afc0bd41c3836206ec6c285d11b01003e15884ab1b2e36740418757091a02e40df89cf1a4600d4007907d036236120a9cda10956365c6ce83b9010607bc02f8757091a00540df823903f6080c6c38d8b055e0a240a981c30e421c7440c86630ec6410413a84070c524b4428b85110a32200c6c083690669054e05c81bf0c96054a379cd8d0cc6405c25684a91b42365c37981fb0406361c8c28d8a8de712a46cb8d9d095a368480b8015049a192c2f0938c8c9706ec0de93568bc3016404182b5091a441483e918d005e0ef47df45dd817a01ba2edc15d0265174600a81bf25e204ca225c1b12339005600a8d9c884307d4990437fa6ee367a0bdc25d1a45005600a8d8102f64cea124d0d91b3d05ee00a8d8100b60dfc60c8421089605ec6c485e30bae36846cf85d11b0601fc0d99383084205ec6c48249004206fc05e8757017612946cc45d181f603f42ee417b82f600546c083190ba236446c781ad0ba917466c685d11a46112c21085bd06fe405c88187188ba305ec00a8d810ba2127c0df8421089600546c090b71b0a06b42ed85e11b321d5c2de8c191b1e096412f8d8d1b0e367c91f8fc700fe36846c185df0bb23fb22edc5bd04920b146c68d891b16405c90b45d19b220c6424fd0551b11112e992910b1b311086014840d094a36643ab80151b02016c2468d9d03760dfc2548d9701061fcc381817b0252366c208841f1b261cbc691417b802a360402d837f02f6123425484a5095a36746cb8d991b4206ec04187570e461f0c6cd8411083a364c6cf865d10a50dae8888d92857f0afc0374367a21e0afe003823e82f700546c0817b04ef))) (q (q (ReplayFast.packedGroup 6 0x2bdc5188757091a195425684a715e20d9c3bd91e9153a20e441f87c70fb61bf42e88abf0f122b3426f91871f9a01041e88435086e04bc2c1875904be0074557412f957e0d740ee8ae315d611240978f8b15b128c632081dd15c60d7457b839b0cae2bc41b391e9107e1bf42e88abf03ba2b8c518855d0dce2b64345883a9463077457186ad21064b4a3abc35d0cb21d5c4e288d714620e4c9558a5983b20eaa518cf93106e1e0455786f911ff0e241cc88fe8eaf1af446b83590dce1d5c1d6483190620d9a4e7c271103125ee0f183ac92df1a942ab843e9077153421f47fd8c6618543fe47afa6f21ebc28b472f8d6e4782366d05f1f250d761ae83ab12ca076446b89170dd10d760ee88190c6e235c1ae8ad90a9e1b7c347868b201a4ba47d6936f0dc64d7495981fd21150d760ee88190c6e2b8c2ae835d0ad64c2c25881cb0a2e0eb43978af90d9a4782397c1dd15c624fc1e48acc86bb138c0ee8ae30aba1fb441d87d507322a747f089c503c20eb47c8835d15f110fe0ee8fbb103104be2a6863923ce0fc432c84bf263d04ae0658af1138a1cbc381879f02f610fc2938acd07a212c403489c509be0774571896f15f21ab4065872f0e061cac7c98839106e1f1c3e891651b5e146c0718563025604ba21fcaf1096201a41e88611087d25be296860d087d04ae065872f0e0a1c944e2803700d212c41e88f93107220dc3e387d10c2210fc2938acd1b5e45940958106927f137c35686c925a620e441b88410f8e1f443f891651f9a147411d856b008206b409e8107019e1c9c81a483190622bda48fd1ef0d8a20c4578483d907a2062285c11907ea142a47fca9d11e30b8c7f845a18c3a1682449c63d0791214e8c586c6909703fc99e483d95ee0d9c2fd883c9093187478847198c3a1c62418c5fb23ce2baa0f5c485247a07aa3d8c6a3246907762aa81dd0f6214a457c47b18f6220c43bd8a9c9063077429589c51f2220dc3e88129106236bc2918acc9063077442586410a562714094883115ee3e4441b8781107e1bf420088490cca0e2437085f30bf60d9c18d8aeb04724872425c83115ee077437491eb15e247bc41b87810af214ac4e2457987123fc41718393155d077641888d70aaa15e42bb84b103ba21241cd8f9490932bdc74586e90df22be432083672311211625381c2907b0924575483194de2be48f6881d15e218cc31a896f15d62afc9538acc903b188c863481994620e0c0c58aae89a318ec268480389a614ba3d7c4a7074e0eb406e81c28f4f185c2da479d8c3648e23c3ce991c6205046ad476385920932222c443088a18aa1a1c39906850d261a4839923511d861c08a588eb707a41d6475985c620b23abc1e926c11d0624884ba8e7f00f41ef879d0111052602d805902911cb657d872387022de22b7c1430add1c8635e871b8caa1b8a38cc3f11af91c56184917e8df31af437346f78b3e01c4379cfe907c51bb624c91808c97068c02481a08c53013c02581a48c0b0164158902c8bcb09bc98a45e18c6e37c20efc6dd03bd17763458fba8bab00ac14140c1807a030438a81788ba312cc33245a38fee1de48f285a28b434da4967885523ae4c9a28bc6370cf91446800861d20f112961ec85a08527163c3028292893f1b2c0a287351081121e31e82aa86870d0c1d340a1814237546dd82891b950dfe2648fbc86d717d42c1878686cf2bc42fc8af6865f18ec2dc43258ab214242118d74864718dc1e442bf87062aa213bd1f102d509d631e818a84e318f424342498c76089c478423f892606f43f941c3859a46620acc0cd02b1054e07183190ded02860508ef705223ae2050c297051a3ad200ac4732296007c954400f819e43ea006c04d1bf9002e6c681531b024dd400582b31b220abc6c582b51b420ac46c4925b1f31002e007800b001a442c191400d80160284007908d01bd002e00580a11a46054c6c0800d1b1e05042ea400d8016054c6c080a11a46003438480150e9236140dfc1ad0eb500561d18d8e801b003c05e80a12405002e6c6800f017a0284691805902a636046c881b9001a1c7482787f30e06002c6c4831906cd002e00581531b0236440dc80a11a46016400780bd001a1fcc38181bf1b26070c01780351b0e07ec00780ad015202846918015049a16f40168dfd077a365c4228d948387054c6c08d91037202846918059001e02f400687f30e0609220dfc0a11a4600dc0df400d801636440a98d81001e02a400a80810106000c0068d8b1b2e070c6c381fd0b92364c0df8703204e029c8cb8d88837f003c05e80a11a4600540df836900da0c8c13a41c382a636046c881b9001e02f40508d23041608fc6c2832304e2362418c8d9b038609942148d9284e3003c6c8823f1b0a0c8c0508d23000602f46c7825721c2367a11fc0a11a46000c0a98d810282441a005cd91047e36240058d9302a636046cd841126e909260508d230bba003a005cd8d04e2002c18981531b02003c0508d2304920c8c3968d848493003c05e8d8f04ee1c2c3b98257049109de05083691a4509c60a98d810372003c05e80a11a4601643f987030e8609dc13883691b2509de0a98d810372003c0508d2306461d6c6c2427182a636040dc80a11a46003c05e80a9002a30646c78325065e09c42f28d8684e307ec1e0423f8626054c6c08d910372) (ReplayFast.packedGroup 6 0x1b2441c877900ca018430e826504d2082c113835924c20e14447810310ad1dfe29388448167019c03280611b222384490835910fa22a44c587ff0efe2684105923b04ca17cc30889950b0602cc21b884512ae040c252882b127502ce4c5806100ca099430889950be6364447083d11abe1fd4400895507de492449d80b3004a266c22b91db2366110c4b44955804a006424383fe91533644470806500c218741328227070a22a23bfcd9112420d1c480835900ce0194030802500420064011859b0ffe26843bf8611087a10e41328845109e0ffc091923122d2156c1d18fa68fff019c030802312aa188c6c98517109d1dfe4ca86b311c20b7443e8d950ed241143ff84dd0efe498407f810312ae211439449219b2223841c0801d124136461a78d91115200741c189208f7304843dc869d1ae9049e09381bd2355368621491129a57018c03081e11a55364603280611b21367e1758a8c922b152c890491192223f2c48a4d9da04e1c0c88748538bf2214a6cdc63b0791214e35588529b33190c03b48538c86214a4c8c991232a25fa6cbc3d1090936562fd85f51329364e03280612685121e04b84869b1f1f2c2fa8d8e9b23088c1304d8f8b0646ba695c11502d522060d881d2908b148c02b452d824235d434e830c8a5314b42948056904717e4440475b89be491a1bac6430cc905be34f83751a55046e1ac875a8217046c1a8810b00c2018c0b7410ba2be1a741a88d8f0215142e16288448217142c08583e91045363e176915e9b1b18e41fc855724b903f607e930c8a1f15642874d8b8c86362631586649b0f118c3174d859eaa3d0c28c8e4e9b0719743318f329b0341841534d6b8db615da6aecd5d1bb203446e74d5d8186031478d4d4f8702292a225c569089534ce22192c89a63148c2a8850e9a473e3c2864c1988164282411cf8f10452be634f84f589ea13cc016437f8c7a0dfa57bc125035a38940dd8e8495e302040418f0c95d7125433084bc95c7161c32190a687af0e7c8b583d70dc9256e3558643255a29c44408853107e256c37e80d10cc92b666998d4f035a34c2566c1bb0ccd2afe2558456955f01fc84c444b891e033c22590b28c5711843154a9d8d4a43ba546c39306ed29c68f791332629206e1ec881a94bf06c40dd8e26861f0184023830e947f002c703828d1c1128c67c1865f1e5d273e6df8ecf051a3b224e2ca89151a25be2fa8a8292bf00cc063814300d9247e04082af0e39235e31d861511ae3edc8eb44a587b245e425248ff8d2e1a6c2f44489812e18f424448d9896619aa46bc5b310aa08cc2dd48d583e607c4765489da3ea1502422c6970d221a74938483d81ee4d6a41dc69b0d2e1a748d39061211617a2418cb5d10330e0456e41eb8a9607aa3aec0dd1089144611585108adf06ac2b740a7857a029a3abc0c314e11d160408e00893f009c24f450b8a4e142a36ac63d212117762a985dc8587070416146d18a924d8a343c0311ab915e631193488ac718dc15544b780fa257a0e2c1c52009127e00d934c887f0e6c52f435d8aa628fa100c04f040108ee1b980ab015a4d446e980ef223108be08f81110de107761ec822e825f160c95185f524221292095cfab031501de03b8af906ba2bdc0ee8ae302562afc259823b0aba3a2c3bd8ad9153a10fc4e288b5025204bc566854b0a4a07ac738412f82562afc21f89c5025e1f1c3bd8a9d00ee2be435b9135155e0b8c35a81dd09be3f34951882d07a22bac40c85810c76455221fc07720b22be211dc07715f21adc11d89c50a5a1b5211dc1dd15c60d7457b84b30ad61fb43ea807715f210fc11d85f324722a742928fe109be2b3211dc1dd15c60d7457b84b30ad61fbc37e823a887f0774571835d15ee12cc2b587ef0dfa1fb43ea878500ee2be435b86d11fee17cc54e85d11fc2190434383678dca0e247f8423b80ee2be40ee8ae306ba2bdc35b81e9a27a1742097c07715f21adc89a8aaf1d161e0c47f412b80ee2be4350855b087d01de09780770d1e04ac41d8abe82570774571835d15ee12cc41e812a825f1ab40ee8ae306ba2bdc56c812f157e20c448f87ab107212c43ed8f8b088207744e7412f83ba2b8c1ae8af709661d5a03bc1dd06ba20f403b86ad06ba2bdc362883f0dfa04ac55f936706cd04ae0ee8ae306ba2bdc35686c510821fc42b5877b153a15842b18571106e1e0441f86fd11aa23642e8866b0c820ad4066857880ef04bc35681dd15c60d7457b84b3157e247c2a688390f8e127c4e28527159a137c7e6823b0ef6150454e8e9d089e2abc3ac80770b062274575407783ba2b8c1ae8af709662afc4e288d715e204ac35e936f03d201dc5fd843e84770774571835d15ee1ab42598abf123e20e43e389c50a4e2b347e6883109be461c02088370fa212dc2b4851d047606b43a2449f86ba2bdc0ee8ae309662afc09786c3027625bc29744498252127a097c12f240a2a7435681dd15c60d7457b88d511b2112455f84b30eba1b1441f883710821bf43c087f10ba219ac2b5857111ea0ad406685630af31fcc37487430af207423aec35d03ba20f23abc1dd15c60d7456c883d0f55112635681dd15c60d7457b8831123e20e442087db0fe21e2456684df230e03fc2248ad9261641940e581750eb9112609783678a9a497c21f412f8c821ab40ee8ae306ba)) (q (ReplayFast.packedGroup 6 0x25a6025804f034d2596135832904c913be1f985510a4617cc2dd84ef0a0d0fb62ac85f30c7236346be811107d913be27784f1122d212631d884892b718ec9604957945e0e0c0c58aac92ab0e141c0818b14a5252e4a58a330316254e1c18ab0929f2b0403b844315b5252e1c283810316295a48bc22d043600b247ec6c910721f1c3bc917d060916ee2db85bb0d3223f22d9c0ad0172136a1f6c5f307da1a8c2d986990d26245a4a3ceb104fd25163ae83a68c4b0fa4312493b8a921b7a49bc01b013124ce5748a11121e2eaa497c1d90a9e05fc8ee492b898e135c05d49258a821b6c34f4921812202ea48bc2010a1923fe32088fe8da3150436888eb08a64aa21a0c2f125620e7c48c834082e701ec08b852702e524460ba81851fce2f0a32bc6570caa02ea480caab070628b21cbc397017523f636e850691f70d648e542eb85d60d3c8b048f9812e156c0d148f78c6a17ba476c34f23a123862a991fa82db156c0b648dba34e0a0a137c26f21cd235e191818a91a3155c7dd46f18d7a1bc434f48cda1160aa2454c1c1026d228e2ac9305031e4be21ebc6bf07ad0a861c982a1245206441bd45098ab2452428484f100c1227e70785191c15226e1578ec6912f4d440c680b5016e069632c86e880c301840d241cf839e400a447cd3d1d4119a60908668910b0e4c43ec3ab12ca07643b486e890e34bbc74e854080330064691485f80323f5a42bc01915f113d600c84f48403006410048558032235a117c019045d1d7600c875c8f5f00643d746f180321bc2006c01900190f0600c83c08b9300642e441c38032070a422c01921fd208e00c92aa9003006442a47ff80324dba367c0190d9d1fd600c8d708f2b0064988477f80324d823bec01911091da600c89168b4300642d046cd8032354a087c019021d1a0600c90ec8c4b006498d42f580320bd2089c0190225076e00c81da8b97006484f45a580324c1a2b9c01924f114a600c91d6887b006488b436d80323f8a05dc01901750d4600c8f94805b0064016433d80323e3a19cc55d0d990b167dd8a6c8547160c3588a78853f0a1484582c50dc905b604b9157034a110414f41478b0a110c27083d91a664a8c8e387cb06da4a3a085c44322a1040622183d924ce1f2c4068ad3216102c600c86bd23d61c843738641059a494c8f940a9a57a450a033d1350d161a541c986f90dd2130c97c85490a824b0474e86350a7901963ca85d080c700644a2898104f613d2030cef5034d015e00c811d265d009607681328033006401285291e9d009600c862502d9008e1d883de8033018c00c806500c226b200cc06300ca01841348025068e0064480805700c6018403282650416454c43e802511c21dfc4ab810324c21df43e692188033018c030806504ca0094058801900ad00866f48ff08033008c2648019004a00843bf81230152443404c82a30ae61a2c35686c910721fdc01184c909a6006401280210efe048c10580630152019c032910d0ae6026414e86910d1a1a8c2f68101119a234474b916682030e04546891080c7008c217806300c20cf401280b1a2a6015a012c0b300463644080816d0be60d3c25880251f9e15c40e583ac804702c401180b3869e40ea058c0230166019c0328061020202c421b843d07a217cc1a7861d0c4609841058025028e0fbc085806300c21b1441c88410fee1fc42d4898710e224ac6a090aa828f18741a785f3028e0ce48c989468673018c03086c510721fdc3e384fb09fe1a0c07f85a526be21c2012c6a924420092058c023016210a40b6c06500c20d3c13440b1804602c40a3c3511a5502c62978023069e14b2012c6af0d56184447c40238166008c01280b106b21dfc475852e8163019c0308437087a0f4430e8611119a370c468402580ca01841348261028e1874308820b11b6233441188d0804702cc012806500c601840118347067209a4130838d0c3a184410583811221008e011806500c202c43bf88ed02da09a413081470c3a184410588fd11ee208c47c416d80ca01841ac885f020605b413285170416089c47e868111ed05b62f9861d0c4618441c088f711fa23e44ad88fa8163019c0308437087a0f4430e861111ee370c47c402380460d1c0b6402380ca018400c802304d2098430e8236804b02cc0338061004a10f430e806100ce10f430887ff0be610dc1e886af0d9220fc40288390fee0b742e592770ab21da405891e31abe2632058c6a500c6261c4bf86df0162260c92885870c86173428a8e7c8ed3225c1c28dc31135172e0308067087a18443ff85f3086e0f4435786c910721fdc2e58897070a357c44d45cb80ce0194243827123b2082c12d928513223cfc76e85cb1ea5009605986af0d9220e43bc806700ca018401280210032008c3bf87f50ed210e4132826907fe082c11b83590e2a025c138855b070249840d29225030a3ff23b4c6af0d9220e43bf87ff107e1bf440887f70be618442148801128e254c4a583850ed2160c4478dc30416121c4928d8b129d200635786c9107218442f987ff107e1bf440088451056215c44bc385112d215e1c288a311360e044ad889e908b24dc497892b0702256c49948018c2217cc40887c7257a261c4bf88010416096c1c0801d12212006032806104c20d644388103258a13fc3418d8b13051fd63bf80b30d5e) (ReplayFast.packedGroup 6 0xbae059811d049208841e8818b045e1dec4c586af0dfe3f32117c22f144e09de1c18aa4845f0e146a7422181660a4c124858f023a1a8c3bd85f307e613bc2ac93310316086c19e801902220bec35e869e816708bc47d82c905d602cc117827717b615ec16d888a816708bc47d82c9045e0bac05981e70d5a0b6c1c883a10d9220e44088511071e08821d0c77b14b216dc4e94391967a2bb2175c22f14ce0baa1c7d05b071e0e441a88ffa85d70b24175857325050bae3bd85fb04ee25fc11788fb05b61abc421852085b7148c8a94277816608ba104c247041108be164877b045e0e845988b4104ee252c54f838116164c0c3bd8a9f07022c2c4e984ff05b6232c59342db8d5a1b2441c87db0aba3e2c6d58fd108822c64258827084ef08bc1d082c90ef62cdc5a0858515e617cc1a782eb14a2263452c86ad04ee458426f8bad05b6470a1d0c22f05921dec2fd8b2b07422a641c08b0526061dec2fd8a9913a20fac27fc90f14b10fae3bd85fb0a3e232c59243a1845e1dec2fd85f9166a17cc353834f05d62c141c183eb148105b61e8816c845f05f411741158ef60452117c2c9045e162c58f8bdb1f2220e441b87c70fa20e842fb8beb0b0a13fc741838111862dc426e867513022f1a27fc5f7059213fc1758b7089ff17dc3618383150e29444768223111603fc24384ff07b22e321d0c2c9045e162c5ed8b1f1f2220dc3e883a116d616547418b3d0cea24441a28bc28bd70abc6e345958592162c11783a105d62daa1d0c77b0be60e0c1c08a8107422b4a2c5c2c9045e17ec2fc8a1117a23e4441b87d10ae64a0c33a8bbf0b16232c499458b845e0b242b982eb250515ce2fc85fb0ef617cc1c1838114fe3a0c1d0c34f04462914131802b070f1d8c1d343558742208a117c2c906aa08bc35786c9070e20e440885110ed608822b0c6c9106e1f4433a422185921abc36488370f0220e440887790fee16f42b082dd0702239c4f28b75130e16145aa88c309ce138c5ad8af924c208441104561859201dc4e38ab111e20e241b186bd23824cda1c3c2c906aa08bc2de86af0be62f945ea8a150bfa2bb47c8880705ba0e0441c8837204e2dac4088781025224447f88321071208e415e8241205e0de40fc88ff0c5908be1aa86af0bf6139411786c9107220dc42087c70f021fc42908387140e27d48b2851f01fe27fc7fa922f13d6072c85543878b7a0d542fd84e5050e08bc35786c9106e1e042908361070e0b742b0851f0ae63fc41c483168ae7243c5ce4561921e2e8a1c3c6af0d9220dc3e888390f8e2b7c4e08ac9070e04a449f8fcd0f4636bc2b090ca8a4314841c08b53121e277a290c58b138108be1aa85fb045e281c4e0838113be147c46589fe8a3f0df419c422f8bf61dac117437d839648a2117c6af0d9220dc3e887810ab21a94272858b05ba0e045af8129064208e41be86bd045d0df6200851f0a42137452b85411f764a82117c3810d4a17cc1be90110bda17ac84586990b02165411791d91aea230c1fa857309c6127c5ac458b955623c41c486f889cb062c48043558be61b0c3538a51069e14bc17583550bf60fac164864b13660e0c4f242eb85d6062a1aac34f0d4e17cc1aa83eb91da458441d83ad032e474a1aac64b0a5909de31e83ea846b0d640f0827684431e040948ff1064207c415e82410ea61bbc2c584e50df505ae055892e822b45741aa811500f607841d2883d02d5048609087b91aea08d4110464b8ef6291453e8029026916de3bd890f153d15ee4878e828a23266489c898887ef14442aa81e71fbe006c11683f70c9616dc349889d0dce0e4c44b45118aaa1ec435186df03ce3f7c28882f50246009c07791df015a01e485a42f583ce155417a910c8a2315543d881e71fbe3acc17ac09901ae15ea177c69b05da0bbc2948858823b19b48008511023a0bd2695c135117e13c493f4d23826e22d40e083a897b73b9450a43eb869e1a9c11182eb22c220ec1534171a1d607240b842f587d60bd25d6cb3725462c62104c27b04110a4e116829286bb07b41ae4b3d975a243c50a48718a9621c258fcbd50bee2f6a57cc0ff06064b3448a4af38ef62cdc2fb8b3c95a72bcc5764a8f894e1b8a52cc77b164217ec58f4a53856221aa3cac3ef09150b2616485f30f2a0b242f985170592131c529877f14b129e635786ab1669295e2ae8b588f2b135c28b45a59b0209920c3c02900361e542d28279030e02ea529c6370be61da433b467b898e194433d43db873a2962164c5f30592077e31983db0ffa1dfc976865303be28b61d581d912550b267d0877b23da062c51682c9069e2402516d1ed0ef617dc164834f13410b262f982c9074e01e4516839d0ed129461a783e8935f13848dc452d93be0e0c4d742c984d609a493682c9074d0fa6090852d061a0fd41f482f49317262c1c18381144129164c182290432015a4c1c30b0622047417a405780ae0bd418649019306240251bc04f005928b61ce85f307360fe6495867a84df0b8c13743ed87f20fb244ec693113926b61c0838514a526864aa89568443088419e499b888644ba4b3c953070a259a4caca9f13230e04585495392a628ca4c6ca4507062c2a4c5ca8f070a28da4c3c1030d9223f441c859f0f8e48ca4c1c381070a29424bfcb0507022a6244ec699113a1b8a33fc67f2439))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24fc3ed87c7046a03fc9148381070a29348db8a4a846b079c2aa910d034237bc0ba823514ce0e1449984e31f36296c3af89a6926729744998a62927f09dc3578967070a16ec49f4633870a247213bc5bb00ae259c05986af0d8a20e43ed87c70aaa079c03b896f14ce25fc425863304ed25fe1c18aa6846b155411a496f944e28943198a2892cf079c47680b30d5e1b1441f86fd00ae05ac92c80670962259c33286410dd225161cd8350927f29cc534867911f626c2197c559065e192499a49338c6624be1c08a4c90a32144527895512431af40f44285887e2214142491d87022952425ca2507062a8a319d32b109646da15fc2bf1455144e54b8a9f15222a6c03b8513152915ee15a80cd0362400a28fc57b0c2e18cc6fd8653229a109c28f45bb8c3a0fcc29185ba92230a5c6eb48a78156229a47fc08f2189215e2e5848a9003200442b48f5969e110c5ae48ed8c661854863488b940a110c4f84859894e1ba237ccb91178a110c5f342c98d7a1b8c32a86f90ffe0e8c16447638c524c321e1cba917ae2f7c1e1930e87d31ad41f4470187062a1237bc9f90cea2e7a226cb0115fa113458445138b0e144a327d1c90ba1183e1cd936a8bcf1abc17187008a5b2d345b580a916a9144e321844309661822244c4df25b9113622191f88813157449f43e9a18619d21f3c3a30dd1066621a843b094606621e7c0b5016e0e740d2406580ca42aa1e1cba907b22e2a1e0c55b09110e3e25586e2869f0fd448a43438a2637e46a8813f1c3d0c4636288390f8e1fdc9a3916717264a8c5d8430d885a141a185c6f709010c1e59b85f916690bbe4d591b713510ba67d780ba85074d4c0d0425da3fa407a115c0290f5908a627a854284471a5434983ce843317d4327419981b6136a00fc01f0056215c22c414791162ee208ac5f5143d015e1a1834f207604541a782e9043208a402b834f028e1af417491cd07d225ec2978223074e06641cd839d0615088e31183a70cf61dfa0ccc147069e1a5c18682e9044608ac353863f0dbe06641d64147869e0ba410c822900ae0d3c1748219239a1a9c01483e912f614bc3ff8409151e0bbc1f383c307820c1c22681470c4619ea0a3c34f12f60ba411191cd07d214bc1778751071e08641418d9f04561a9c31f86df0a9e09747a880b3171a37240a3896f15110976297820b0be609749af831110b21ab49a3852c889b184417585e6862327ec50b8a1b13e204bc50f430f83763a3a185c3e70b960bbc48484091242120a177c43504ba10da176c42b085209a2174c34f0d4e0ba4188830b0d2e1a6c17688f5061e0bbc307862304c61d8c3268c1885df1a9c1a7831106161a5c34d82ed11ea0c3c03c82ef0d3a3f04373839b0ffe0eb42048199032e263c476863f07ce11341e7414797722d145f48b79179e2fbc5f886b3028d23d61a7830b0d2e0ba4176826b04c218443b186e691db49c415246279efa189c78a48bf9d4635cc0a08e5c9087062c42145ef8c7217ba44ec9450759225e20c85f08efb1dfc1d5428384fe0a0c05680b90ef921169be907d017e37622e0c8450b82170c7a248459dae16fc77143a9873621120b8c171075121664fb8a1314024bd44f746278c4e3e22421c9e7070626d2005c0330062002a1c3c38704d120f631c8a9c81f703ec7c48f310cc23e0241dc0dd09b51fa63f486749053394472486611c8112962fa858309491f9e2a787b087fb0ff408f89148f731f9c36347a38fee20448f1882921611d4e88f93370766126c9054119870201da086cf41132e043408c88008dff2bfc58280a915f91bee54980a9152119ae25985d1215621e433588f5056a06c480d45a1846600620b6d1b724ce03fc0b644eb8c761682139c4eb04e50aee5a48b5914ae36aa139d1392162447c15d82728def242421b467f8b0a396a336c6411155192e1c488aa8c93047c088880083bb2b1c0ee8ab88c0b0924113863b054e3e3430e82628c0328ec8db8a3c8b6f0ad40e745958c8617422c7c08f0175162e09b916d117e24722bdc617266507de2c3864903ed044e11581128ae727ac33a8b8085df187417745298ab60b121d0c0d115d5075634c83a08243033c0ea411382260482285c54f1b61127e014849e86e30dc42854521866620f21a5c34b074d054e02e81528a3f185c30044ff806a1bda277c0c90c09102e0749062866b0abc19a43f78712352a1f5c0cd2611003e0d8800e87430f343d641d583620752087c10f13050e462ad8234871f22fc9b2813485eb3d9479186611ecd014602883fe85d719543ff42c9812249aa149c1291a923fc2110c611206210e208ecacf07022d52078c383070a2ac2059c17d01e217cc16480b3023a0a4c11080b3023a0b243bd85f312963edc2da86d5109216441e883f30a52127c35686c9107220dc3e387d11f9a2e7c59089f90cea2e9a110c0f10be60b24059811d04420a4e3bd84ef07ed08862fc80f1016604743bd85f31342089c7db85b5109213443498f8d04ca10ac21380fb226a422a07dcd83146103c6059822101e20a4c12491e7023a03ec09182f481f703ec07ed14b11d503ee0f385551b9a4432078c22101660a4c12485f30d860bac99891cf043603c4016840b0a5e1af433f40f18dba02cc8f380fd01f603c498640fd8166479c2c786a30d7a1b7434f92fd01f9) (ReplayFast.packedGroup 6 0x7498081cb024e05cc32781cf237a478c1798a0904270c0c22441cf9416112489a82eb0d7a2f620b9c6cb1072204441b8781257a07dc1c99229003a0f9c320893f25f2130c0ba826d266e1922093c1270c9e2cbc2c291e305e636243368b2c824f072c5988b4107ce15c42c291e30c8218aa00bc6cb107220fc37e88370f024af40fb838510821fc43d981cf0d5e0b744738213024e0e0400b412790f223642e890ab227e049a00bc8370f0220fc37e883910221fdc5b1858523c60bcc6c48b610c8205cc35e8367002d084e3fb838105ba1e045ba91bd060605cc4f28ff11bd611220e7c38513220e0447488e51606073c5844159851e1b2c41c87f7107e1bf441b878101524af40fb83850fa220440ac836107264c0418b82130d5e0b7447382db0c9e2e6c5d28585237a478c22188c304220f5413942db8dee2e9a109cb210c9e2c720acc6cb107220fc37e88370f024af40fb838510821fc410986af05ba239c16d838116a2241c0ac42db8b360e0429642138b360e0437f41f783ce23ec82d922907120e0416d8aff13b2077616e8ff081d70a3c05483850b3603ac0ee83850702062c52441dd83ee077452d41f783ce0e0452492f706b2243c4d340eb851e166c05480eb03bb18fc1e440eb8d9603ac41c415990f223642e890ab024f049c33540eba57a0e141c08a6d149502a614786cb107220443fb80a90792077403b8585237a478c105815915822a44075839305420a94136862d14e219044558abc81d71abc1e8804307920a1c36b8559106e1e0441c8aa305c61d6426e83b50a1a045c4dd81f707560e242f3831d01d6084a0fbc0ff039611220acc28f0d9620e43fb80a90792077403b91bd0416161414386d7102205cc35682db03ee05641c982a107ba0a920acc6cb10721fdc8f18585050e21043f888370fa21e0441f86fd10220c6c1798d8902b2190417188e7039e26fc570864b11e10c6e36588370f0220e440889c7156223c41c4836315ad07de54f88ad039e2a5a0eec0a907920a3c2cd863e824f128409385b682b32aa44dc88b310f223642e890ab0942072c0e6815907560e240948293248a0c6a054c28f0d9621043f888370f0220fc37e880510720df4143864d0df6169435781dd0af622e445d867b072648a43b581cb00ee2af42ca83170ada15c40fb80a90abe199a33dc28f0d9620e441f86fd106e1e041be864d0df61abc0ee85a510821fc4143857b156a1fdc3ad80768af71ecc95e8879227e23642e890ab117a12842bd464d83ce23ec82d9229071219345488aa311e226ea326d2bd15262a9447889bc86fb0a3c36588410fe220e432686d10df616941c186af03ba0df40c58aa286fb4af4855837d154919363268a250706299c551464d83ce1b2c41c92bd144e0e0c9148aa48c170e044eb457987022bf2273c8c3008608341da84e71fa90cd642087f1107e1bf441c87b3227e19aa17cc381134902a656280a9156d04c69a9813105f20de2142d06d24de068211ac235050a063214fc1fd053d0a3e7d08885051e0c8c311867b10fa0e243bf80790af2190432686ad0d8a20e441f88370fee204440283351316255416e91ab0b060fec28a85cc866b01dc2c291bd266e082c7118eef04c90a3e14782e78c6e188c33d85170ca6135c3bf8a2c851f3e8444286230cf60cd41c4877f00f215e4320898b0d5e1b1441c88370fee20443c0828f070a4c8c48e823905ce46f2147c6d1051e01da19ac6c3110a05f41d383ab03b214bc09b8f5f13163cc473d83191dda182c12782551e2a3b1419a8d78912b237c44a856292cf1a3c2a0452b8252179a183c83f0dfa07a20f6c77b060d05c60f6835900f614ac0b8459791e22ac22cac6c5133a20fc2ca86fd0c86456a15fca4f057d08a62a7822883ef1acc0fb42098b2e08220eac4ab03a90a4e35a829285ef016c56642eb8bee39920a9c6bd05d500fe01f81528583033c160420985ee0822060c1ab01810cd6064833492b7068c0d3895781de4d4249fd2ef130124de95786e292671bf45af8b6b0ba22d222d2c5a515811d6e2c28f350eb62a441718aa2912b0e4c13c83ab0c0e10f4328885912a121467e58a84909328ac7f38a288da328940548a268c8b28845118a2f144e0b8c2c1875a839f12cc365928b107e210437e87f10cd6174443c90ab0c8e19140d881ce8c932f747f38bca85d3155436882e88c670e045a845bb93d219e45bf45a581522b3a2cacabd07b22b2a28fcff911290d7e26f835e8a271a643248d74823b04741cc905d023911362ac92c6850b24dc94c42778c6601da11ac1e70aaa4772103c83f0dfa062c13b894a823b047402b80b3040e0a1411a87e70b762654124851307021134583432f84da29c2142cdfb046a0a1446f4235823a081c02b818b1315081e3518555246a047402b8a67131504762ca811d07e60cba08ec8510b2a18ec11a84d10a3e081c2d982c7023a212431d861d0b4a10ac07d411d81661abc36388390f8e015c08e884907a23f32103c61d040d21462ca85bb8c761a8c36f82ab033648a22cac23503161abc02b80b30d8e20fc37e851f0b2a252c1c282770b7a21422cac51f0316015c05982bf1096254c490827784ee0e041c28a4f12aa29542ca8a4884ef01dc15f884b0b2a255a11ac6a312b616ec05986af0d8a20e44b381e704ee)) (q (ReplayFast.packedGroup 6 0x7de76b849d1dbd077630186d2839f3c2c50f41b38c76164c10f85b8831b121c08e417384da4c520acc6a11f55054e2ae90a6821b043408e4149846e213c8e24131a3464192054c3ef1056455c25880a8824f188c1fc411f871a0d2a04fc09f023e0fd46ba4117823e0d3a07dcafb0bea2bd2073c0e7146a0e0c55940e7870a1d82054c44125c5024e13d8df680eb1a447d540558126089403a83f5023e015204fc6250d9d025604b855b22d203ec0d140618ab645a40d180ef1c420dfa01fd0670d0d006602b80178166005c2ad803f0d4a3eec01f80170d4a14a404f80190dce1a5436588391022078c0ec83ef24ae04440cb827700c2082c05480bb0366156c2838095085e10c437482cb04c902a642c81cf012b120c0cb92568033027c0f180190d7a054c3714019807e1a9400b855b21e214a404f81e10d9620e440887f703b204dc0f1877f091a40241d1839b07120fbc2e580190d2a1b8492b85070222063c0cb812704ee018425b81591aba120c41491e300861104254805b2162447c6c286470866250c78d937d1ad1006604f81d9002e0e6c01f85cb07de078c3bf838f090600fc00b809f03c61dfc356855b03c21b2c42087351072076409b83a303960f2427b845f012a065c23f84790a1a006426e81ef0dc612b408b80e70b0a234c054882d02920c0442d4117913e37ca073c077070a0c0c42840a98d9620e440887f70b0a234c8f19139105a010c0738fd507660ec479d409f8756027c35e8017007e1a94294809f073a0f2408b902502e602a43bf8079026105ce2ad847f2321045e1ce839b0e360db204fc03f0d4a005c2ad90f10d9620e43fb83c90a520e7404f838909ee117c08b8d5f22ce010c2c186ad107e1bf4402883904ee049c321885314e20dd40fb85cd055e034401182d10ee61e6a093c8370f0220e44b6838503ba165c54f4117906e1e044d689c3153623c455640a98ab649ac0d18111204a063422792e8813f156c08b844d034211fc8129256807f005c2ad803f0c7a0dbc89a855b012318f41b791d9053e121a01fc0170ab602440f181d9007e18d43b4836f07521b9201fc03f002e156c1b780910dce156c1b786df03c60e8c3bf925f19ce338c54784ab1b4100fe04880a9002e09d409386cb1072210440887f1007e027c13b82bf02e606ce22091c9216105ce1e881cb09b2120a04fc7f723c609da01fc09103b2078c00b81e10152049c13a83a70d8614bc09b86cb10721fdc0d980bb0c1e1ab441f86fd1022065c23f847d08f205cc206802b075e175457886e9013e190433988d5007e07dc4a586450cca24741c080d10eaa4cda0fbc811070a0a2499b8076807f39147908e09007e3b420d9c2750172216414081b30322084c0e7c0b9089e07da0d9c1b304ea02e414088591f86073c0fb821389060f442d491e3041601dc6dc891c83ef423c37441cf88fe05ca0d9c4ad0dd1049e00b80a904ea02440f083a32012049c0c781910d8614bc7068dc91bb63bf478e80390bd5049e04881e30efe123400b80a907460784093409f8d9620e43fb88d322ce027a0acc159061e38720acc1b3036e3932093c27520121b0c29788b51c963bf47468f1d00b606cc04082af0516400c06180d11bb611f47a440fb81de388204fc70116dd02461d58393073a02a400b855b075a05f409386d90c6a0564048847f08fa11e43bf81cf050a1b0c2cd81f703424a7407f9291004e3e5c90a894b013e14bc10986550c2203ea109d0090d8614bc57886cb1072252c41b87d10f021f1c24683890b36166434f86e1095e0bd407d840104be084c0ee82ee8427356444780431aaa084c149860084270a241678e3f1d3e35940d6907c83ef402414286c302ea06549a89175004e00a47cb852f03ee195430880fb0c4e19220fbc6c30a5e1b2c41c90090b36166434f86e103ee34bc12f80fb0c4e3ab45ee41f783ba0be442441dd90220e1403b89b9138e17944e141cf81221dfc3618fc3032a14bc9748695059213cc371937102e710dc12f843482b30e4c2ad817d073a49ac0d180ef121a38840c6815902621dfa0acc44f09064ba434a8a8e824f005c1d583930ab60dbc1ce839b024e02443bf8a8f0d9620e437186410f4609da093c55b24d6068c0778126813f027c759413181224272093ce2110ad03ae4bf8a2881534a5c00b40618ab21b2c469883900ee1fdc2d185a901fe0f4448a8060802f02a414786cb106e1f443c0883910221fdc0758017024e05f409884f7079205641c992290542072c0b986af05ba239c0e781dd0b0a46f48f191391186082c1068211054a09b4274875283bb27bc33a8449170603fc28541cf93d22e2410991bc82e720443fb8b19162e46f410582a504da4cdc538864111562c520acc57907020b7436588370f021abc47384f710721fdc4818b4b0b0a46f427391e2826305f436186cb107220dc3c080a9002e049c1c288410fe21f1c0ac839324520c5c0e581d9026205cc35782dd11ce073c2b8856d0ed644d497c84c306223e34345852f031e064c18186df1c2238247018df5013606e41588666839f16ec5bd4173961e27343af8b1082b305641c08b4682b30e0448789d6824f079c47d905b24520e241c089d703ba2bf200bc0a9051e1b2c42087f1106e1e0441f86fd107220443fb92bd03ee056400b83932452) (ReplayFast.packedGroup 6 0x3a1c7188ed3066645b211ec4671e1e368a0e2cedf05323b6c0908edf03620a6476d856909261d0c3f1856481a7000c06a80d30a420e92069c2991db63b7c06a8e990ad2034c05e8e310f0e075c3a3902900f105be20f8ed681e7000c34d86970d3a02b46548287051a05bc7634079a0ea356a01fc5fd05de17fa00fc4950695000e14c8edb015e02ac0568edf0926000c2b48e991dba036421e8d5b1b7a3b3400f8ed7007e107414c8edb017a3b84343866322f500fe001801f1dae02ac05680af05323b6c76f85691d3210f41d48dbc803f02ac05680af05323b6c76f85691d3210f46de80791db203cc05580ad015e0a6476d85691d3210f46de8ecd003e02ac05680af05323b6c2b48e99087a36f406c8d5b007e18ba03cc2991db615a474c8ecd015602b4057843d1b7a03646ad84930772118c03c8d870e1e1e4c2ae844680f302b400fc287052e0a34757913b1d8d000e76f80791dae000c6de801f1d3203640e283d51db1071606c8d5b00620a6476d84931ba203ce14c8edb015e117c23392eb1da9007e03e805f05323b6c24980bd0362007c160800f0e3a1eec11e84b91ab6119c76a8ecd0cc610b4770401f81e60a6476d84931d9a0acc1578ed31d8e007c3de87a90e220e8476c83b908c61bb422385191d0e14c4718837303890e8614c8edb017a02b41d0803b1d5e44ec143808c8743117c23383a0803f0a6476d80bd015e32a425c84bd0e3e117c231865b1dc2007c76c43a19daa0efc55f423d80d2072c0559029071a43d2079cee31d9a01f402f82991db6124c05e82b50cc20e8416087bf0f763a6481487f3155e03640dd8e871ab638c487a813b1231000e03c8ed700be3b7c14c8edb01aa3b3474c80031db2020c0798ee3056a198416040f39db2034c6ad82991db63b7c11e80f31da908f62498037225503ce76c808301aa3a64766805f05323b6c0798ec7055e0b04331823d1dc103ce0268ed901a6356c14c8edb01e60f2c14e90cf046d0f2e6ad92e11d5d03ce14c8edb092602f405780ad0e061c343cf87c3207212f42de865b0cb1000e76682991db6124c05e80030e061c343cf87c301e612e41d083af08be2afc771400381aa3a640d88ecd00be0a6476d8493017a02bc6548003097212f438f83a108be196c7708ee3003e3b1c48f83cb208203ca00fd1f5157e4a142e9801e87970ec476a823d88523b72079c2991db63b341d08ee3092602f425c845f23ea12f432d80d51d3206c40698d5b015e02ac65488270a3216f471892851d8e1d143f285650a620f2c22a869f00521afc09c400381aa3a640698d5b00be0a6476d8493017a1eec0018ecd015e32a415982b51da63b8c079845723ea1b8400f40f381a6356c14c83f51db501e614c8edb1dbe124c03c83dd1db20f140798dbd01a6356c76682b5047a3b8c3df8abf20520fd623b83f481e73b7c03c83dd1db20a6476d849301e61c5c3e1823d1d9903ce76f807907ba3b641e284131ab603647668e99056a0abc7718ec7157e117c5ca803b112215347578dff01e607f451b441387ba3b6414c8edb0926104c7664435a09a43d2209c23d0f7e0fe6814868687bb0a6476d849307ba1efc3de90290e223b3414c8edb05660abc76983f91b7a368c76a8687082a356a1fccec705323b6c0698d5b25c23abc14e8fc887eb0da476a43dd85323b6c05e84b908c23b541ee8ecc80f30a6476d8edf092601e46de80d301aa356c76683f50e3e08f47708ed908260a0476a43f59ab6016474c82991db6124c05e87bb0007000c557813b0f0e0f9e48c8e86800701643df87bb2052003c001806c847b0a6476d83a10e3e3b8c11e8ee080f30a6476d8edf092602f403c8e9901b2356c766803100de374438684670f863b541eec71f08263b821eacd5b00620a6476d84931c5d01e603e82991db63b7c24983d500f2003a1eac2991db602f43dd84b90753119c76a84111db901e602c80791ab5056e0ad8e308533035c06d8dbd1ab60ea414c90f4876b08dc76342999dba037474c80d71b7a3b3414c8dff082e0ed214cc7050e220a646b143b59dae02ac76f85191c62054401243a981b6356c06e8e9901560e3609d878702860e321c7d02922210e360128dfe86ff06c476f406191c2018214fcc490dbd01860f380970c7a154c1ae829f00c10df6113811c83030e343bd8b3f00ae2bd416e837d16e60dfc5f686e70d2e1a2c35482b7151a3ec47d58bc904da06045cb84e30886439c2c284eb17c50e361be839316e50df61c0837c86ff2a241c2837d80ae2bd21b6c05700ed0d9e2828e2086530ca47c640fb81f62bba0a9c4e302a50d3e339802b26e50d36063834c8697197425d431b968a005c59b41dd8d7207720c6c227031908ce1ad86210f5d087e2a884850aee25c49a2402d8466087c0164317801601b2188c3f312290a3e24e828e861f0e044f3430da542447430a8591255210e2180c05f0106125c38e42f98562493217ac29705a10bce2fa83e085df1dec00c42eb8c4607f416d84d3128d0b6e0c59354846f07f402b8236859f05d43b142198c860862164c20f00ae2a8214fc4c90f290a4e05986c6851f032415889788503123c230883484f700cc88a427781a20b54849828708be37ba13ad0e30ec509ce31c8f9c844b1c6408e421388660c32103c2070d8d006e013801b046d))) (q (q (ReplayFast.packedGroup 6 0x31e03c8ed5017e36f40cb8e99032a3a1c0d5801f0ace030406c8d5b006e031c92a4079817e36f40cb8e99032a3a1c0d5801f00f2103c0a684271ab505362b380c1018e074c3a38749205205348388eae829b415c14e8ecd1d8e07dc3a24079817e36f40cb8e99032a3a1c0d5801f0ace030476d80cf03a61d1c8148079017e36f40cb801f085615f205fc01f0ace05346ad81511d3202fc06090f50e123b7c3a4888082a3079c00f414d85da05340618ecc829b007c2b38edd02a238c40a68431083e3b6c76b8491047905362b380c11ab6349476d85751d3205340eb41519dba007c2b380c11dbe011c6ad8d251db615d474c81b1086905363a3902921e9011e291804681a7081476b401f81a603040a8845f003e11cc6de814d1daa00f40b180d91ab5058e87a80bf0e990546069801f0946000c26d81511b7a030476e84311ab620bc1438ecd052e0a3475782eb1d8d007e0a68ed5003e058c0238d5b006e3b6406081511b7a43d405f84650e9905460b18edd01da054400f80572459058e7188edd04ea034a0afcd5b018201c20a6c0d3021f108c76e40d3821e3b72023c0ed008e0534069410f9db6043c0af816302a23a646ad8e3104023b5c2088ed51dbe030471987090e92033c2b481d68403043c0a882048293356c06090bc821f3b6c00f810f0292356c20f8ed700ae243407682048297033c06081d7047a1d2c6de87c304ee12e20a4c0c102963b540348e991a4a36f40ca8e87035605220a5ce99029638c402b8332829710ac6ad80cf01820eea087cedb02963b54215841108523b6c6ad80cb1dae03040cb8dbd006243d438287110112460c22f8ed9077e47fc08783330409052e0a58d5b083e10cc76b8ee1076212440cb8dbd007a119c6d18121022a1c4c0bd879905e5052e06081971a4a36f20a4c0c11efe356a00fcedd09ee052476d85010a0a3b540a5845f003e356c20f850304263b8476b8527022a05ec060852507da008c31a867c822b41043df8ecd01a2198c3a0402380462ed450b40238bee045200fc0c11952032c01b8e330e0a1c343cb87c300460f7c1f28ed7075e0ecc20e8ed91dc2242400f859f1dc63abc6d985df0401052e2828ed502923b6c27b80c1061a3b5c1d883150696356c01b814b1c650d2e06085250a4e27c42818501042602cc77043158a0a3b541868ed70922017c281850108ce36f40cb80491d320654743807f03560c546ad821304ed0c560d580c11efd0c3629285270a0a3b5420e8ee1061a119c2308dbd1db22e640ca8344861b030405989f082973d2c38241499dba05240a58527085e14947708ed9018202cc4f88a1d08864d14502414982960524954420584ce38c20a4cedd0862356c06084f7040a3b540a58003094610bc77084171dae0ec427f8eaf09b60c3428185010056015c1918148840b141476e414b88be052c74c8edd09ee10c42828d5b1daa031c01b80c1082e01b476b87050f2e008a0a5c14b1c62081413ac4170629081625f80030f121a543ff40c19dba08140608edb085e09a2102c0c11db603662188edc818303640608e99032e37fc1028d5b027e38c40e0813b026d098e0db8ede840b0364060834b040a3b8474c8ed70922017c0c8819b032e17cc1318ecd01a237fc74380e5195209d422f8edf036e07f21a5c34b06cf107c76e434b9dba0cde20e8268826f1dec09b433381da0d9a176ced504fb10ac76e4121818a24c404440d99dba03641768ed481b336f40908d5b06d203643824121824208162198edc82433b846de8467018a3b3433181210976124c76f41218f7a03663888da2818304ec06c8d5b024238c409e8edd1bfe107c215804708623b5c76a8edb076212442198057019e3b841028e8701d209f46de8467047a368c0e280c10ad21c5c29b82999d9a1f0c805427d824238c409d813d1bfe03646ad80471dba10ac76a84311db6107c76b83b100ae033c1028e8701d201fc2198491035a016c0fe82778006117c04c8ee11d9a098c3318277053a226a0fec07f1dc23b34131866304ee12ec15982af0f7a3b4c763873b03fa0a7486a8fdc840b03bc091819509ee36f40e2c4670e7d048609d891901b2356c09d81211dba03ce079841f1dae017c2188edb092210cc77080f91d0e06ac0e58edf0ad2071476988b5066e10ac2198d7503421554369852e838b01fc7d98ecc824303b409d80f38ef604d206cc06903961e1c06c81c92249036603481cb0719034e02b8122815701640d88493123e40a483a40038006034c6de40039dbe000c74c82991db615a424980bd015612e43e08749024102ae14c8edb08ce3b540e282991db602bc22f846324123b62001cedf000602bc05580ad087a36f476683331bfe0d2c39e80d9050e0a340798ec71d0e06dc102827d01ca435206cc34b0e2602ac05680af087a36f406c8d5b0062071414c8edb017a39bc6c3808b1daa3b6422f920886970ccc6ff80ab015a02bc21e8dbd01b2356c001902921ea04fc718834b1db90cce76f818f1d0e06dc00180ab015a02bc21e8dbd00fa03646ad80311d9a0a6476d8edf0926211415982af1da60dc476341c58a62000c0698dbd038a3a6406c8d5b1dba0ccc1a58e31074234ec1b98e8687430fe439e43739d9a03646ad80f3031e20bc09f8dfe869703dc16143339dbe000c0db81bb037a) (ReplayFast.packedGroup 6 0x3d741918900822b0e140a6405b8a4e148c02a8a0d05de3d7450340558a46149c02a8f93107e1bf40598a0b1412015c321858723f20dd4058805b096208e408a8a0700320e0435f834113b9045622085270a463f641c089e913ba110c8d989fc80ab149c3568055022a052c02b80b102ae0e140a441578a4e02cc362883f0dfa015c05888391022148c1c08665096205440ab89ed13ae161c6cd83d7003227aa0abc3ef105505460588385031626920a6c0570161052e2938055022a148c02b80b10d4a0e140a4864313da23444d041498d4a27bc46889b0822b02cc35686c509661eac02b80b10702196c08a8a0110e2278a08ac83f0dfa1744321887506690156356805501661b1441f86fd124101563568527022a015402b80b10aae1a941628381026f0bbc4ef40558a4e02cc36288390fee27ac4f78019237a015c10580b1070a0e044d389d71f4a01541cf82090d990456291852723ce11d402b80b10316182a087ca8f09b502c605889c124c601e603c89c101630bbc08289c880f302c44e3810f1392047411389a30dea01e2087c0b10e5e271a058c0b113921d94058861b139102c60598115021e02c4357877b136d02c6363883f0dfa02c2087c0770d86270c53888530516268c3bd810e822b26ec4df885b01660cd4365410f939200641be89c0820f041c24c84a11ed9041e7b5849b1ee903ee193813481e7222c50e40f191ea2dda06cc2c91671034e069854d0c6a1b7c353845081a718d42a686df0a9a259a066c8b50dcd030637182350d2a0ba200bc01712a6063406c4017802e034c06080d8802f005c05986cb10721f6c56780cd15b613844a7853a81a702cc06680d90d4609cc4a78017159e033456d84e10a76453c3ee40cd81b21a8c0698ae5019a03c449d863b146503360698ae50a92033406c811d030a07fc314822881a7033406c811d0ace089c4a540cd81b2033431c86a30daa4db2066c0d90daa254a00bc01715da03340c6894a819b03340698adb0a46087a069c0d301b32bb400bc77b002d034e2a881e70792138c0668ac10f6201dc05986cb10721f6c7cd817523be068c06b8ffa819b1a947d58a330a5203c2063c6ad01661eac94f84b108823f62060c6d5129501e61c189b880db13840b6405b8d561ee42e7404d9d0603ea00ec04d00ae2b1c1ad801d0c6501365d4877b009a00645d1404d97520134532837d009a1b54532404d80ae0cea023d3531486150a022c52f1a3101068528686803f1aac05982068027053c38a40039dba007c6ad801300063b640608417083a104476d8ee11daa38cc14c870c803f3b7420f80139dba004c74c80d30382055c09b40139dbe004c76d856900063b64060801f1dae010476a804706ce356a00fc01f1daa01060208edc803f000c76c8edf00263b6c2b480c1008e007c6ad404180263b7c76d8569019e06c4060842b02921d1c0e9401f803e3b7a006c95d07d61db2001c0031d32010476d80cf01823b7c0d8856903a6003476a8edd01821d1c8148e331ab605bc060800d1daa1d1c8148e331ab63b7c0018e99003f3b7400f80c700f214640798e308083000c74c8013819a3b72001c01f1bfe003476a80411dba000c65480131b7a011425184730aea105c26d8ed7086210bc770805b1dc60134872405b8cde1672026cd5b0182391a022cedd1db6011402683371dad0136060800d1daa01146ad8e332052032c02c8edd04ce38c402681c11d0e01fc131849100061c7415680bb09563b8c15a8ecc808b004c6de800d1daa3b74001841f08663b5c770805f07621244022811502b6101c2e084ab03863b4c76680d103223a1c0da81fc808b3b740098dbd008a107c76b849100be10cc0c88e8700fe098c13b4013803e3b740068dff00b6004c2188d5b1daa0104060816308be052a02dcedd009a38c476f805b00da146476b406d882e3b7202dcedd009a38c476f81bb003e37fc02d807d001a3b5402080031db6031428c84931dae12a442f841f055a20940af400d801a36f40878012809b03d4161400d877e3b7400f8dff018211dc026827d1ab600cc2118edb019601b43828725001a0ffc27b85270212038c07283e71c61003676e8429000611dc3a88fb7001a11dc0c1845a802703641348ecd01b2356c009810700a603042d7882f050e0a341da4107829a036600f8dff01b2039474380e31c6201ec48c40d99dba041c6ad8edb018a007c6ff8039010a030418b80d9105d041e21580139db63b546d187130e4e03046928d5b003e37fc01c8edd002613e40ad810702de368c389879920821c3c233807d00be05441d8817b07c21bac358820d0bea0b84822415b803e37fc07180e51c62207c74340139b461c4c39380c500720714009810882a312442338120829b356c75780c122623b320a5c01f1bfe3a1c6ad80e50182000c76a8d251db63b7425184170aea136c76b842f076243d477087030f3e1ce48b782631dc605e43378531256d03663828725070a041a066c0cd0862356a066c0d90e121d24060837f0199036600f895f1bfd033676680cd03a1031e28c8079123238c205fc53302f101e628c815b1db9011e71990850501007e00f8567018202fc6de8049032e065474c8e8700fe06ac03c8ed5018e3b6c06781d30e8e40a47198d5b1dba107c0238ed7086638c402f84910295)) (q (ReplayFast.packedGroup 6 0x3ee52180fb0d3d05460588101870204020a3c26d151904f6152906104c9033e07f802300ae01340818117019e02cc09e81470ab206840ba815117c204c45e7922f0e4505462ac81a1123205420a3c1170ab2060401185f5034205d448c814717ae054669885232376109c6974147830217d40118131178a24543bd8147167104f601180ff00ae013408180cf0166045c011818100ae013409e815117d2160c0f382dd17c2055c5e788cb0e45055e97f80550a6a0fa20a8c181022e008c2fa81e717ae051c48a81571789051e0c085f500ae01341e883ef171a42ac25987eb0fda1ecc1c087d508d22db433a844123662f1209ec13d0ef62ce209ec1810bea1dec5a240cf8046015c0268103022e03fc0e5813d0286051c0ac877b0ab2033c8a48151035d033e0e5877b038a1ab402b804d0046033c48a81cd0bee17e40f68bd50ac22f0a0e6c9150ab206be01182ef03da2f445df92f30341033e20884230856350c6a28491019e0bbc0f686c905ba20dc8d58781035e0c842e182bd120907162ac828282b3072c0a381810ab205640a882830396060401180a909da24541928411085635147028d43019e12442df85c31a9a34dc7c68863068634e469a8663128607345f041518e52143c521815082b306040e5802302b2071428781519a8e392c12a8150838b07142158915015107161a38d2c82b315640e589190341051e698877b028d05466a38e37082a170c73141478a461544695857f1a8d045e3bd8147176600642fc8baa8047008c50c8a11022b17ec0c041018202030453781368203278c08a810113c1045609b811513be180c8f681dd13ca045c31d8d9b04621b5489b89d913ae0f440fb41178ace054208ac567026e04544eb81590c1a073a08ac137038a12247ff89d8820304dc35b811513b6138c2ae811713be074c4eb810115c6276430f89e4822f04544ed855d09c6161c08b89e515c6275c1f885ef03a1045e09b8993022e19040a989d683a704dc0ac89a510420e144f288f7016104562a781150f6204dc2b38619039f21dc0a8c13706a6054208ac54f026e1a844ef8115134a3eac7c389d713ca12cc321812f06d627640168d96838b17cc09b81c5005a458a0e2c0570162074c06081cf038a277a0e9c1cf03a6277a0fbc9e30ace171c0a884430fce276a0e9c567026e05bc0a841d18ace04dc7968150839f04dc0e889e50bea073a0e8c9e30b0a276409b80570d7602c44e584df26821f3469392a313ad073e94d89e0826f279c09b89e700ae02c41c2818d134907161c289a5036b15543d841b3827e11c20b1c03102c50316062918281f703dc07d41ab802e2bea0c3c6a3100105fe01a8d9d05f105ee30b93790a2e3edc31d87fd10aa05fc0bd87b082ff1ff428b9379094e1dfa0bdc4a70756061c0cd88cc82f30e04060415f82da2b9c0af818d05de2b7a0b6c16d15ca08cc0af416d80ee1dec0af816d15be05e4573824909a20cbc570417982be05b456f816f89a2089c342416d80320414573406d8f8e1f6c036415f83160afa0add35d054a1b7411d91b0818303045af877b00ae0afc302818d06b62d92060c05715521dec1778b6520b20d6c0608e8a822f184c265914c81834b6c4ee8b0307123fc43c188af003a14947da40b9936a28d40818a6a80cf079c92c84d500ce1df205bcd7b1aee35b46bf8d291ace358452f849d00fa1082033c11700ce02e405780b703ce496426084a70181045e08b88eb02fe251482d41178a9223242a2893709e63e7c55f411389564d1206ccd9915f502a629280a901b2072c02b8add2452355a06cc5250152015c56e92bf0a4a03640548bcf005a148c35288d1177a2e1485587eb0fda1fdc399805715ba1dec5948d9b02522f140a28bcd01fe0c0c2c28fd3267d02a629280570a46044c44980a915ce2e2c271838116ca3ee46cd8bd70ef644d45ef8b330d2e1aa42c2844305ba0ddc13690e68153044c08b80d91126015c0549317026102a6292815b070202a457d415b81e246920abc7e92615053602b8148822f036429280570a46045c57d80a90293062c07340a98a4a148c57380a915864b9c03b41178396036429281170226156435283c91f7648a41c08149169e12cc5bc4149a5c625cc0ba81a3054203c2089c1130a46062a089c5250225045e0e592290a4a148c9a7411380ae039a06cc3230a4a015c29188d701cd031e06c8a4680ab223433a402d8a4e00b4292805701620c3c29188d700a9018e1c289b480ab149c016852500aa287202dc1151369015629185270a4a00b4507805508824d1450280f30152210a02ac5270a4a00b42918a0f00ae018c02d88170fc23e2c02a40638a4e02c42918525005a283c0e792e30702054450289e7022e018a02dc525005a149c50f91db03021af48f38a17227a42c202aca0500ae02c4465830e805b044c293814900aa055c4e982f100b60bbc50a83f30d4a144c01685010d7e1a7a016c513029a156448a8d751d6e280c27880c71fce00b416741578a4e01540a486ad05de285405986c510721de41f9805701620b742ac8513029a082c1c28305136603fc0d985a0829b265c08e41138a4e01540a48113029a2852089c527029201544f28113070202c20a6c527029201544f28381016219a400c414b870205320a4c527029a0bbc29182fd11ae) (ReplayFast.packedGroup 6 0x2e540f58287002a1a7c07c853f099a430400583791f51002e1438dc91b72002c05281330382067a005c13b02aa053c005806b02c636d2014c4a1093a011c0258499020e0a1c00a802900d2105c78b8ded051a3cca034c047009600a414384a1093a126408380151bca3c241468f2880531234250849d0932041c034828712123d147b98119005600a413f80b50bb50466250849d002a3794018809d00de1c14388848d08ae117c04441079ef6105c0834069850e04040348d1b082e3422080c6950d8245b43d6802b005209fc05a813880d30a1c7ed80690d32225c2f44069850e3f6c080806911b504061e283cd0be101a64c0845c8097011c24e84a1009639f420b8e688097011c24c8e5f008e12740348e43050e012a034c04700d20a1c20c8417026e3912079c2c70439029638a830921b5011e24c849d0926128404e80a5050e011c7388e6b1cee398448480f3006e104472c40f38b7a178c71a833f0201011e1438047093a124c7b784991eee0f1468884a11f063d2404e80a3121204649b985bd0bbe17647ad8ee901e604ec0aa834d1d5503ce688891901f63a54189838b04863c4c8a08ec2808f0a1c24e8493008e3cf40ae903f20ba24640798e92828b00dc86940f3918a22a470a90ad1d4d011e0a28499092602740528411008e3d1c79b83c5121200dc9b985bd000601bc3819027048240bc0f88efb22823af2023c4110932124c04e80a5091a057407985bd0bbe17642f180471a163d8c77380fb006e0c4c81b4047891a124c24c80f30bc6057420e8b9525421534023806910dd051624c849d092612842468f4d0b8a3dc40ae80f3078a107448c87ad0d2a1a64521832d0bd104de09b8e3f051a0a246d380391c59012e0258e3b2282005471482971b49012e143828d051236947148039809605b2009c0851b720a34781848522221c0c39c8039147e03b400940398a62481c74489190276055401c8e9e826f4504927411f850e3da4793811f1bc60a5c1468ebf22823c1a08fc2870029046619581c90a420972080c241205e07c471e91411c5503ce0ae8909081a342c01483c7026900fe32d85bd007d00e601c81b100d5026e196808382ba4d4a040cf7914c101fe74d86e880fb1adc02b82b701cd018e2a6901880b7015c058805b00c60e04465813680eb147c22b4063943a018c03f8a0f140a03cc02d805701620e141c089b5026e15643d892a5142e27542718a771f15018e02d85570d4a015c0588fbb00c5016e02d808100ae025c2ad807d0882442404a81d901620404138863d0ab60e4c1b7807510b20d52040c07d088203cc0a5893d026d01f603e8a1f00ae02c41c08885026d01f650e808104da016c03f89fb141e015c058807d1026205c3fc87b7070204dc04182791de6285c04d881b13e1026e2ad863d090e3acc10581d9231e0f4442b408380fe283c042912f1ce901f650e911f262a01f450b408180b6134402b80b1070204dc4fd8a1d142e16141c98a8d06f61a5c0ba86e50c824ca40c28a0480ff015c533815080fb09240c0405580aa01f414980550d5e01fc3bd8057116101fe02a86ab03ca1abc1c0877b0ed623a203ec8391022074c03e851100fe015c04081d100aa39e400c4081828a026c493407f90721f6c02a807f0106015c04081dd254a006408f8960810320e43ed881100ae015404081190031020603f808112c2261496a892d1f361a0c8da4119902244e4952811883bb1f6c03f808303da07741c081f683bb1f6c483838103d901f602b81dd107220443d9805500fa063437a407d91ba221c31d808300fa020436a8939133211b431883d10b0e473c0f241dd9072015c0fe81dd00ae22241c288b683fb18ec02b87db00fe020c1e487e703da0e0448381f7a236242a0f6c07f010607b20e9c77b107207dc02a8019130a015400c81d3050e20e40fb88a50d464b0441c87b3010601f44bb912f0daa24d20fbc8112251074e02a80191072204404081d3262a133c0f2864103ee22641c186bd2526244a0fbc81101024c540f291e700aa047410580571022133c3208081262a07940fb88830d7a0e043728393111107de40884cf0f661d9c041807d01020a6c330838508d622ea0e9c1d3114107b6460911b118d074e1c2836c83a3204489c811882db11cc8a541198232246a0a2c9130702233a08fd11b1291015602a8a6f00ae238c08f83810726248a08fd05b00ab07440b68055023e21fc0a29303124505160e8816d00aa0e040e9411f82da074402a896b00ae238c04d811f0792256208fc1031299015602b8f4f20b205140f680550a4a21a202ac1ed03ee0e047a780830a4a241c08f805511dd07de7a78525118107b604d81ed016207dc45d855b21ed07de041807f2592233c3ce8055116107b6041807f22361f7c3da87dd0f923fac1e887e109c21a8403e875f0702219408f812b10c2219c964912f10e621ec88e858126810516463905910da05144a0809b07910516350808300fa040c90c83810f961f3c48587b50e6e047c4798129243604ac0a28f85125105b64be805702da0e0498e80c083bb0e041c1888283a7015c47141d180ae0744471893f0702248a0e8c05701361e820e7c395072d07362a68fba82f305e40af41c587020c141178103026d024e049818a835f195c8f541a1987a1b7a0acc68106f1)))) (q (q (q (ReplayFast.packedGroup 6 0xc6c50a8675178501d685585731625018e1d5802d8ef6011c03181e100ae0e8c1c981e3071200640128091005a020c36188a90a5e338c7d58381153229f403c402d80ae0784059877b008e1b2c42087f1106e1e0400c81cb004a224c03a807f005a00a419c8b2b0a56030203fc1cb0a12063c0bc81511d1a15b452b838106ca3fc454c40758166015c023877b00320094042807f2285018e1c980470ef60064012805700c602bc03a8085012e024435686c9107201fe3d987db00fe0e0406082bb16d102463b4895080ff01fc0af4083960a2aac5ac8b5313be1abc33c407f95aa005c03b899b157501d6012839312b61b741c9839b204646fa031c0250efe0eb404780df04b2056a023c8eb00c601d401281e72452011c262877c80eb0e7482d40638ef6006402b905b07262402012c075127e018c012877b003202cc03f86950d161aa435e86c5107220442a792e925ae11041c0810680ff01d449f806300fe02cc3bd8019004a1b9c37186410106190405980670e42194453c86c5107e0e0449940838a9e006449f802500ce1dfc0f1808f223203fc1c080c1160a2d2435782dd0d8e20e441f87790dfa0c142e8820b0ac62daa03ac063127e01d403fc54d012101d63bd801900ae009449f8aab15320b8c357807700ce057c05980750d8a20e402b8ac91576137c416858715d247b435e8307002d01d602b807700c61dec00c893f004a1a942f09345002e11048fc8ae90d7a1c8403a4063927e00943bd801900ae2402012c063004a063403f816b01e901fe031811d00fe086c012807b0c3a0d641c3407f8692009603f86a3224e16c401286c30a9e16b403392630a5e4bb4116821b09ea019c97492a10331018e351806280ff1a8c031811c804b009441e811c804b152c3d880670316152c35180251a7e1212012c311021a13b47d78025005a0444931854b0f621874282935501664aec7ae84f70d46166c02b821b0ef6245c04c82fb075e096412786f1030e01fc04183a30dc202f445f9345068a4a840ca80b7006e1bcc037407f80ce01fc1d5883b031e151c21c410d821a1a8c89385b125bd026627b818d0d46166c0339263224e25ec1fe811d013216c42d682db0166127c48b83af1dfe3ce46ee803d07c61e6c3b987571e3d020e1a383930efe060c1ac839d035e0e6c1c480190d86015c0418113268a00b42208453024e02cc3658839106e20443c08119122e089208cc107070223c454c410796d62d9c8ed8b688107019c297407191860edc01b80710e06020c2c68a12820306241bc40fb8d620d7a07ccbb70302161c5be8bb7236a2e8207bc15f03d2212a07ac11b035d015602b8538801b015400640f380aa3f52075c05505ed034e02a84ee801f015400740b580aa08fa056c0550581028e02a901c813f015483e409b80aa467a049c0550ddd020e02a86ea80d701543f9404180aa1c7201cc05505a900a60148039008204145e74041805200e4020872f178a01ac42688d716ba015c40c406b979a16145d091ed0302015c56e808316521afc035408385ba48041ec8d27170901ae02b91351061010630a81de807300e4020805702f61bd401580ea80d300c4529404180ae22143bd801915aa0e045ac40398ef600645e1805715b60e140c68a74805300e40148040808f02b405781da805300a4023818d07020bbc5ac404b8d2e2a3421f86bd07260692023d135254a006434b86bd151a09b40c68bc114e22efa020c029020a2f340208b5d0726299c04992a516520b7489a86950d2e1aa435e8a8d030209b42c393151026203c9a580a9013d01061c08028807300a4536802b870a24ba014c10500ae2b7401482ef15a900a63bd805715ba498c02b8ab701662a5435786c710821fc441f86fd0056057c2e8864102fa02c485581cb0dd248a409480288057015c0158a2900ae079c914897e8057015c3bd818d00322b52014c3890bce2a9a00ac01505220a5c65e4015991a0a34647400b808e012c014800b093a123424c8069082e00e40ae80150d2a0cc4041822b0269005624e848d093201a420b8287007200ac00a806b02ba010404d832d03aa03ea020c48d093a1264034841700720a1c015801500d6057402080fb0656417204ec659015a1ffa020c49d091a12640348417050e00e40158015139e48f404e81d501060c4c05a80a300823bc205acdc5028a377a051c48d093a126403491f508be105c143802b247a0274018828d1e021d34888406b985633041468ccc8057105c7f282c71f5209fc7ed802b08ba2afc0699285085e01aa01cc2871e3200e48a0801512223aea035c1010bd900e678c82871df241ac14480391d7501a603484171e7501a60ae84171e4a01a407080f701f203d40768e911c2601ac19888a9215a3a92035ccff050e1a7c7f28f05051a378406b905721823d847ab8177071e1cf2034c15d20a2417409a400b89320a1c0058d0d1e5601a46f380d70146430470b8f5925123aa40098f0d05123b046db819b00d5028e14380691bce3434024819d229601ae23e86de80d30a1c14b828d1d824504786401383821fd2005c49d0932047c051800b19a6338c1438b95002a48f461782970026450464e400b893a126408f8909050e005424683c50146177c005869d0f5a03cc6e483591231002e91e92a1083217647d185df08be) (ReplayFast.packedGroup 6 0x15601b80351929011635086a50089012e0078702808f4d4c94e402d849213440b981808057030c17a401f84ae338a00ec01f003a019c023802d0d6e1afc00b86bd030200ac036934b0d2e012c00e86bf02e1012e00b805b24320e043e587c5101a0fec59d8b45161a051c98a40479f420072016c6b7003a015c0168fa1035500b635b86bf002e015c03b802b15de1af40c0801d00ce2b74550806d26961aa42fa8643005a0d7402d8047105a1e0c7f8838920b5011e02b86b70d7e005c0158aef003a019c56e86bd030201dc32185f5005a2a842ee82e314da2aca016ce8102162b0a015c01d11da007c03380570d6e1afc35e8181269600ac5f881ab168a161c1fd87c5243205c402d402b805649a400e402b805a007435b802b036a2a2a015c6b7003a019c016934b0d7a060402b86bf0d52011c0158a34808f190c2c38067008e0b743c6880d262a09b426880810051011e0da8a46805b007403386b726961af40c088ed00ae1afc3548697070a2a8456e80d900ee161c9348ac30886111413781751f622aca00fc6b7002e007c02a402b8d26011a00fc01d036a007403380570d6e1afc35e86a9002e06049a58ad116462ebc2c182dd105a1a243c687830fc2203400f8bb715a20b745d088fb0bba016c5be80f91fe20fdc7cd401f8d6e005c02a401d802e007c00e868b039a01f200ec01f00561adc35f8693003a2c8c58d804b005a2ce2025c6b70d7e1af40c0859b0b060f64951812f0f961f145a287fb01f6169c586820b112a031a00ec6b70d7a0604025801d1716018c5f0805f025e2f5a031c063003d012e00f804b00c71a2c03e8637224d012e015801f0d6e1af40c0805700be018c15b84df07021cb40258b6c80c71adc5d78b7d0d6e1af40c0802b13e62ee45db864300ca0e040e5922916ad017e00f8693005b011c03e401f803e1adc9a586bd03021afc349802d16462ccc5948b1b0aba017c27d87c50fb226bc5a1405f87a20f6459c911d16862b8c5a2402d80521a5c35486b70d7a0604015934b003e017c0168583267e1f74832817505ba15748808fb1070203c2016c02900be00ac16e801f0d6e4d2c35e81810d52157401686f900da440202fc02b003e1adc9a586bd03021aa4349801d177a2e2c02f858717bd017e16e91c707a20f645eb911d17c22f7c3218f78803f1adc9a5802b0d7a060435f801f003a018c3e2921909fa016c07f807b0721007e35b86bd0302007c036802b0d7e1a5c02f8b23165201d416f8b0d05fe45943e287d920ca05d47d840758d6e1af40c0801f00da017c35f8b23165215749a580570d5220b48e391010fa60f44220851b0802088c1e0814880db160c2c38be680bf00ac35b805726964d043eb87cd267e204c3f687dd05ba007c35e81810d5200a42ae83e91f16419428d851d00b61104074840100be100c092806d1a4e01d403c863d029101d622f802b0d6e1af40c086a900fe045c03a407f80f61aa420291c680f310bc6d0406d80f6117c01586b70d7a0604354806d0be6188c03a8357238d01d65dc8baf176e4c54151867f03e60844079406d8f163fca00fc693003d018e5998bbd21122f7a025c58305ba4d0415187cd06064592015c6b70d7a060402b815f15a200ac0d5802d15de012c51a882100ed012e35b86bd0302015c577804b07a204bc561928100ae1adc35e8181025e2b0c31e868b00c61fbc2b5855d039a2b72031c21900ed012e6c78fcc805b1a4c01680478c3a16d2016c6b7029900ae02b86b702921adc02b8ad10d7e2a840af86bd03021aa434986970f4e18dc577858300ee349c3118ac31d0219f433b8653233624ac32086e105c6054c559810115b900960f081e7020a005c0158025226900ae08280170c0e0e4c0e5852f0ef61ba489a84c325f21dac45486950d161fd40ba853d03164ba4442818f03260a1c3d880290056033c09883c2805737d47048e111c32386c15980ea804b0adc45180a90a5d005e016818d005a498c00b401f8c72456200bc02d0056007c1ce8017023a009411680fd2531007e82d801782fa007c371802d023a00ac10d822d008e0e64025839d0416005c3fe876880971a8c02b83c90ab20cf42d885ab0a1a4bf498940178166015c3658839107e1bf402580f7002d012e3bc86c3038a0b744c54047803e1b9a015d135003f011c016802b023a007c47686bd004a15545338969079e03f4025404783ce007a015c02d24d2007e059802d003e3d7435f86bd004a015c931818b1316268415f822f005601dc42580470706102455340479452110c96c402b816600ac1c082dd070a13849288a54803f1af402b89a1005a498c00f402d87b6011c3bd801900ae00b4272404b834647dc0d3402d805a009402580630dce2a3c03681e30efd01b6547839b0176023c4ad86dd00da4d72031d135009700b40318393110a216402540638ef6011c0be805701661aa4031802d0962006401286c5106e1f440bc8fd114ae0e0454c8ad50cea01e2036c39b151e4084959877e80c700b4258877b0032011c7d5868b0ab644d4449809701660094365883910821fc403185710396256c3734063977601b400e402d8ef6011c016806303c2015c0f181cb0166006401286c30dce024434586bd0d963eac41c8837108220443e887f100ea2eec5ea8b8717a60f4c5e8407580ea)) (q (ReplayFast.packedGroup 6 0x1a8c10582ef13ea1ab447e402782ca334a002c01319a2300c0048ca71cfe00141ac8cc6800b008c00c87090e921c0c02c802718a600146648cd30d4a1a84663852f0ace075c1d18c76804f246466380271add008e00c87050e221c0c02c8cc7004630ec0a18c77004f0e8c66482bd016a3352011c13b0d461a943539291004630940188da30112332c22f8050804704ec35286a7245a065c0768c770282314a00cc6a30d4a1a9c1b48ccb21a21a1c0379073191e3094019813b1876331c0529291012e0142004c00900260064668803900e2008c14480271985008e00980090032008c6898039049e1b6402f82a70ef63e3201cc01300323382011c25719c1006600c8009007200ec02a8023004f0d1c7c6402384ae0104032802706b21a8c35086a50d4e008c0678c37032e01240918c7101da050462640278ef602cc35086a30d4e01341078be90cc6197466c82cb049a009c1ac86a30d421a9435380cf245a30ea032ccd719420a2466240558076095c01c8013003239fc00486d9068e3e34153805f19ae328402a8cc480bf1a8c35080b3138900ee01c8013003239fc004877b1f1a00ec6638c91197e015686882af0e161dcc733403b807200243bd8f8d1922331c1448cbe80731dec12781fb04a600241c340198032093c60240198012015460a80b30d421a8c6018013181e198c5f4899f0d4e013406886d904d62ff403c8a7b041e0aac1538e391f1a30344b2832d091e301c5fb82b3037200e2004c00900be18440098065003200242de86d91a2601fc69085e31a0e10e4673824f0075019600c80090026019403e85d70bc6344c690807f80fe32841278ce680ff00d433082b5052a21aa03ec01300ca39fc1238019001216f435186a70c22344c68392b90872124432083d1109e3fbc6508035221e1c0c382879f0e9e25d46878e391fb63314050909722a20852032c00900bd00ee1558ca11c7200d48878d0f215240e200cc0090c22335a004c0190012093c663401980760024601801319a216f464792e10e16092c405801880770024601801319a2032c2f985bd0db2197466c85e3199a10e401d824f191e4b8401a8705222a1c446678e39184a0aac7ed8041010d00ee66380098b7a004c03280090cbe198c68a85e3002617cc68084391cfe01c401a90d1222a1c146858711095638e4616803b08be4baa004c0650b7a004c125807d056a01fc12780191cfe16f440387910f3e1c3403790d1001201c465188270bc6325a03fc07d056a16f403280130496338403f8ce9100e1e442f1879f0e1a33749468009104d01f62de80650026092c03e407f8b7a006203ece7f00fa00662ff80190bf901f6404907e80e3326c1278ce080cb16f400b8c110026303c33186a30d421b6435385ff17d2201c3cf8c05049e2ff403c8a7b08220aac6058e3912ea303200fc5f50229004e00986d9003e497c253806505560a9c06b807080f32ff42cf8c0880e31a2c373868120c1019600f8fdb24be1a2c373875d003e01f425386410472004c125806501ae1ffa032c68b0dce005c36d86a30d1a1a44350868f00822a2c5238a8300ca1e0c40890b10882069c0d18a6d124a255a032c6a1002e1a9c51a82dd0d161b9c1c486b50639010600a8c25183e0a24611401f803e17cc0098264803f007c0238417085e341c35086a51a3a146463081c924be0b341a8852f02ba339a00fcc11008e004c68c8c9d084a106467c8041003e32d2020c03519a6443c3818d03076240a40648059056205fc04d831301c2345c24e935b008204b462e405f982a015612b8c04808f1a2c373404380aa30240218bfc8027017c009824f0d16096c346840f0bda1a8400b8181008e129c04e4047995e4322009c04700be004c03285f30d1a1a2c35080711816093c2f6807917fd01c60388cf70be61a3434586a1049e17b46568079802e01d62e1818080e317cc36d86a30d421a94353807f049e033c0268017030201d438a80a501de0a1c47f807080eb31042e18c3880e31a443508181195e129c0ac8071199a170c65340718d461a8406491110e161dcc16c85f524e90196009805f0d461a9420b8c1119a633e406491110e161dcc0328c45049e029465a828705620b42032ccd322221c14392803700b21a8c35086a7019e16f40328c5d027e038c02d80b102121dec17784f900e22742032ccd30db6093c2c58cb5062601d2023c35900bd004e0098419082e3462009c05f0db61b6403280790876335c67e8d07006e0ec4041829f010231840ae824f00261c14887401399ae032468386db0d4a1a9c65c92411a42004c66290d31b5a0c4c0709007008d004e3508013002e321c0a1805a8107335c06486a30d4a093c0b280a519721c54143910f01c21c146d68711198a021c14e8c308103341c28c8d1c80ff1a3434584b480f3096c02f406580be096c60a405f80ca301466d807904a6339c2078cdd00be16f42df8ce900fb129c165865880bf336c2078cdd198e032436d86a30d4a1b64353805f21720efc66f827b12ea06843d292910e1a04ec039405f998e032466d846f00be46b466f407980ca336c212826880eb0ac4122910e80cb22746638c0519d2019467391110e061e7c872806d99ba105c6714065980a227412980030832331c0648ce924823372031c1ad0145017e66d847b184d) (ReplayFast.packedGroup 6 0xacc435800b013d00462078cf8801f103c67c8cd322224304385896319dd0026002800100120eb40f084c7075a03741d381cf1a4500266728c55000a146403640079822304c0038bf7000a105c28c8c0a800f001400086a10d4a001c4018c10800f30140ae8c10800b3bac000c00106b20042000c011000e004c0008e7f000a002400a800f006601bc3858773004639fc019806f0e161dcc00d8c7318e20ac4015401b8d42006a011c6a704b6008c3318c871972050c1588e730161008e3508c810037050c00cc01700b5003e00a8011000e004c0008e7f000a1a94353800f04b600646408c4322fe03b462d81ad02820d3200cc6db0d461a9436c86a70cc6321c14f917f014a3acc076829d18c233140a080ab1a39003e00a8011000e004c0008e7f000a002435286a704ca18440078c730036322c61c806f0e0a1c4485f8c21245a03b45c78c4e801f0ac400c86611cfe003c1d58c7100b21b6c1428c4d193e012c83b400f8562016436d90d1212a1c0c384870b0e921dcc1d5828505a20a2400781bf1912307463a928518fe32148ce8c35032a2bda007cc4b001e317a00cc6db1902326c01a83ab050a2e3c62d40158026005435086a503ce14bc6884015800e001433180150c22079c0224015800a001c33086630022004c0008e7f00b2002400c802300de1c0c00a8cbb05620e8c67a80b51a3d005673f806f0e0a1c443818739002a322c01790bf007500be64586a10d4a1b6435390bf1842064463280e5005e32941538289007100be9428cb1196e06dc05f40159cfe01bc38587730e060164158802f002a00c460f8c370e72064463180e5007a32349428c99193e06dc8ce403d82ee0e8c6494031856239fc015c29505a10056158806f0e161dcc382871100560052017c06f0e0a1c443819027005e425400ac087002a03149428c98805f065c60f81f102fe0c4c1d1803c80331b6c36c825b19720064381868700de30c40198197053d0066158825b00b2347424980b5155e01ac6798c6f037649bc63040118026000473f8005001205f4670800305621b6c36c83ad19ca124c00887030d0e01bc6138033032e0682008c059155e01ac63381bb12323152003c019075a006435086a70356004c0008e7f000a002435186a500220ac41a3835907560b5c18d83890ee20b74814904f21a201bc0038033006e395c93086b30eee1e0418f907718e230d463d9291014a025485c40119cfe32cc6398359003601bc38687c3002232da00dc6a30d4a1a9c0178033006e00c401a8c39195a30846458123032a029447c90ba8033004c0008e7f000a002435186a10d4e00641a383a306360104143801b19560acc16b877120521a1c03780330075006e35186a705620b5c3b89029209e4344343806f000e00cc01e8c37187e006c18c90071865010673f805905b21dc43b69029209e1a1c0378007006600ec158803d188630fc05a8c46807b1e3c0cb8c1b014e30a201dcc21032e30e2011c033006200d461b8197183d006600980011cfe0014004826100060ac400c813b21b9006635086a703561b6c36c8019034200cc1c28a5280331a8c35286a7009e048c00d8197050e01a4613400180462fd400c8001181200140048bff056201740098c0f1826124c0568bfb032e2fcc233803d0241008e00c8023002e1cc2011cc110046059c6024023803200140048bff056201740098c0f17f602b460940198026303c0008c090032303423086d90db612040028663182a00245ff82b100ba301412d8bfd004e2fd40118bfb0896304a013c6a30d421a9435383031576005c740402397fa00140048bff032e42545f94019800a004c6078663182a184400c89091815006636c80010db6004c011848b000a303c3318c150c22198460b9285180212ac0048bff00ba0344248801901aa065c0e18bf5180e064415c8bf88033000460483b10026303c24880270db21b6c011848b000a198c60a86110cc2305c9428c0100322ff41448009054e010c5ff81f50562017406886a50d4e00ec5fa922d032a03840768ad9014500ee35086a50d4e00e600b80b8804f000400c8043001209845ff80050026303c3318c150c22198460b9285180207d460482b100ba0344013841d02ca059c0ae8c0b17ea2fec5fb84910762038c0314027804600140098c0f0cc6305430886d900021b6c18540238032002413080050026303c3308c170956000435086a506b2116495080670a5e10da00cc0050026303c3318e548003004c60780050002198c0138c148003001400c805300462fcc01c800917fe0ac40098c0f01a21a8c35282d30ede1c4401d82170002117c23190bb0b923032000c6d90046004c607800501a200645f98053007200245ff82b105a61dbc38887750f8600ec15485890116211c2478001182e30342de928480771a9c35186a510ba117c04640398d460a1c14682371801008e00c8e550046004c6078e39181a123c00c800500122ffc15880d10d461a94331858905a6117c3b890b920820ef460585c312e9009e72980188047006402980050d460a1c11b828b18010066004826508523042002c01319a2300c73f80190e0a1c443818009194e008c00280ff198e009c01c8c8f04ca00d466986a50d4e10a420e8ccb199a368c1d88c250136038491640398d4a1a8402d86a70162))) (q (q (ReplayFast.packedGroup 5 0x1dfa003c009000e002c002c005001b0094914400796da0e04003400b8726018401283aa80132a0c02b91a0800f015c57740018002147a002c0010255000e7d58001a4be000400182590002001c21986d9086219f4215841f000605a400280170db61a8c346868b0d421a943538221019e335c6508009017201949428297090237bc61840098002001c21986d9086219f400286a30d42000c0b4868d08561a2c20f8221019e33f46898ca1054e20ac942802708c2343a003c0090006001c0004009802e000c00085f3001209540054009802e000420d84150be61b6433e86a30d42334c0068c9c800b005c00180010d461a8436c800904aa00146698c9d1a32002c20d84150cfa00366888cf90cc6167c5f4400b996a3464346868b0d42340c2f68074800b000c00286a50d4214bc000843111d50016000816900090026001825f0001001e12f8d18800b0584622400380021a84352800319c601ec2974003913a000436d800319ce10cc2bb4003998e227467080050ace000435186a10cc6001c20f842b19ba336c101800304a232442cf80b317d1001e44e8d6a800b1b6440e40018012001c02c80050002196c35086a50db2135c005842f082e108c33b800d19aa33ec6828d1d019200dc1d891110e0a1c2c8148773101600fc0078c5f100605940b38c47190a038c0d981ad12ba024c1898cf10d6a14540f782e5059a09344958cb7038e0ac40fc8c6d060244042b7400f99aa43044198cf0801b1a8435288030db210bc33b84170cb604ec0ae8167001a032400780730e121c2c3b9880b007e004462c8c7d12ba33b4166892b038e102c634401180e61c2c3b990290192016424e828f0a32313c62581b112ba247c62b832918a1003e0088d06801b333428c8c528017003c00580050002132c004800700b2196c35186a50d4e345c6698cef1a06032415981bd093a01ac38180130ce210ec68c90bb00e60a3c037800d027632d401985191906388440a8c328027000436c9046801f002c000800509ae1b6400786230cee341c68e90c100231464630400f8016001400084d70db217cc33b90c118ba345c28c8d028017001c0028001081e002c0238cf90db2106433b82cd098e135c0e1892b0352071c66984cb0db61a3c2a18b99006e1b6420c867722221c0c3958c5d1a2e320c6868c6b0282126481e80d306260d3c65a400b80021b6400284190cee103c26b80070cb643040058cd519f633c406482b30e0e4442005c0010cb6001400384d70db2106433b800f081e131c0058ceb199231e4064911103821c2c4118773055a0b5a005c0010cb600140038125037a004401b8cd30192) (ReplayFast.packedGroup 4 0x1fb43c287eb102200041b08057070200c431d800700221614006862d06c61dec00a400d80ae00d40d580010c8200349028389002b23c401340138fb600242ae8dab00210036320864300821b92004c057001a00240af400d87020006002803f0012015c006802b004600d400d8011018212cc0008033003e161c32187cb02fa006400a80131b3600e400b800f0c121104005401582061d7c25280290f62001a000c011001a008c01a801b018212cc016804300261564003858500ae00ac3bd817d006e005400c8157001e0002021c0070b0a015c01592a309be1f349a0877b002900b606087b125ca00a200fc6fd101a00cc1ba801f005a001a020c6bd006500be0af802f0355005e003801f002d00fe02b8030801700fc005403d807a000635e86e30016195400040298a9e00a201fc54b005100b60b7802c805f12cc017403d8882476c019403b870200ba01ac885006900e60608153004500d63978057006900de16f82dd002900d61738030802f0e0400d4007802e001a016c017005900ce00b81808063005c073402f802e2b0a015c0171565009e00b8aa0804b005c5684023802e2d3a00dc01716f1005600b8b0c8027005c5ab40018002115a008c01700ae01dc94a800580120012007c4ed0051002e2a080288013416c47584d5098a)) (q (ReplayFast.packedGroup 2 0x15c0178025004e137c51c81290aba392c73886e30dce00a41d185b3114e043c54780db0b1e196475986110279001e0be800100ae00ec0058783000e006400083810012000401a8057035642ac0e5877b004e0b8c010400b8ab200041b0803500ae2044009800f070206ac008800b0ef600f2003c3c90032) (ReplayFast.packedGroup 1 0x82800500ae00c4001800106c2015c0188001070205f400c80070012159c297801d0ef603340008361006a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29031 : (runProg 6 (evenMask 217) (s29031,get4 s29031 0) p29031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h64 h69 h78 h84 h88 h96 h100 h111 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u107 := (R u43 Z2189 43)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s29031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z4879 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,Z5982,Z1765,Z1765⟩,⟨Z2693,Z7100,Z2693,Z2693⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4190,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5300,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1971,Z6330,Z1971,Z1971⟩,⟨(R u57 Z2941 57),(R Z7291 u111 111),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z450,Z4362,Z450,Z450⟩,⟨Z1296,Z5423,Z1296,Z1296⟩,⟨Z2166,Z6634,Z2166,Z2166⟩,⟨Z3339,Z7660,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z631 78),Z4675,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5726,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2507,Z6884,Z2507,Z2507⟩,⟨Z3572,(R Z7844 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3827,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z5193,Z899,Z899⟩,⟨(R u100 Z1854 100),Z6050,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u84 Z2710 84),(R Z7192 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4239 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1112,Z5325,Z1112,Z1112⟩,⟨(R u7 Z1997 7),Z6394,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7440 u44 44) u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z485 78),Z4414,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1365 u28 28),Z5470,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u43 Z2214 43) u44 44),Z6710,(R (R u43 Z2214 43) u44 44),(R (R u43 Z2214 43) u44 44)⟩,⟨Z3388,(R (R Z7701 u44 44) u88 88),Z3388,Z3388⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4722,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u127 Z1594 127),Z5766,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6900,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),Z5216,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z6142,Z1871,Z1871⟩,⟨Z2825,(R (R Z7238 u28 28) u88 88),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z336 7),Z4275,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z5370,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,Z6466,Z2058,Z2058⟩,⟨(R u121 Z3059 121),(R Z7553 u44 44),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z551,Z4559,Z551,Z551⟩,⟨Z1393,(R Z5503 u117 117),Z1393,Z1393⟩,⟨(R (R Z2342 u111 111) u125 125),Z6756,(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3447,(R (R Z7751 u28 28) u111 111),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z736 71),Z4793,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R Z5824 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z6965,Z2620,Z2620⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3991,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1017 84) u88 88),Z5266,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1925,Z6226,Z1925,Z1925⟩,⟨Z2888,Z7273,Z2888,Z2888⟩⟩,⟨⟨Z387,Z4306,Z387,Z387⟩,⟨(R u57 Z1244 57),Z5398,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),(R Z6550 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3255 127),(R Z7595 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z586,Z4627,Z586,Z586⟩,⟨Z1447,Z5567,Z1447,Z1447⟩,⟨(R u43 Z2406 43),Z6816,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3522,Z7797,Z3522,Z3522⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4821,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R Z1735 u36 36),Z5850,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2657,Z7016,Z2657,Z2657⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3795,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,Z4884,Z859,Z859⟩,⟨(R u100 Z1792 100),Z5998,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u100 Z2698 100),(R (R Z7124 u44 44) u88 88),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R Z269 u14 14),Z4199,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1077,Z5305,Z1077,Z1077⟩,⟨Z1975,Z6346,Z1975,Z1975⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7339 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z462 u14 14),Z4390,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1328,(R Z5427 u117 117),Z1328,Z1328⟩,⟨Z2185,Z6650,Z2185,Z2185⟩,⟨Z3355,Z7672,Z3355,Z3355⟩⟩,⟨⟨Z641,Z4683,Z641,Z641⟩,⟨Z1553,(R Z5734 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2521 57),Z6888,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3579,(R Z7851 u44 44),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),Z5200,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1858 100),Z6066,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2738,Z7208,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z319 71),Z4246,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1126 u88 88) u94 94),Z5333,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u71 Z2016 71),(R Z6410 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R Z7475 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u43 Z503 43),Z4523,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1372,Z5486,Z1372,Z1372⟩,⟨(R u100 Z2285 100),Z6729,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3417,(R Z7717 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z705,Z4774,Z705,Z705⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5772,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6919,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),Z5224,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1894,Z6162,Z1894,Z1894⟩,⟨Z2838,(R Z7252 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u7 Z340 7),Z4286,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z5376,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2067 100),(R Z6498 u88 88),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7571,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4567,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u96 Z1426 96),Z5536,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u126 Z2377 126),(R Z6761 u111 111),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,(R (R Z7759 u28 28) u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z748 71),Z4797,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5830,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,(R Z6978 u44 44),Z2629,Z2629⟩,Z3710⟩⟩,⟨⟨⟨Z141,Z4011,Z141,Z141⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z5273 u117 117),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6266,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2903 u64 64),Z7277,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4315,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z5403,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2100 57),(R Z6566 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z7623 u44 44),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z592,Z4642,Z592,Z592⟩,⟨Z1458,(R Z5573 u117 117),Z1458,Z1458⟩,⟨Z2463,(R (R Z6829 u28 28) u88 88),Z2463,Z2463⟩,⟨Z3533,(R Z7819 u44 44),Z3533,Z3533⟩⟩,⟨⟨(R u96 Z801 96),Z4852,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1740 100),Z5860,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2661,Z7025,Z2661,Z2661⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z4889,Z884,Z884⟩,⟨(R u100 Z1846 100),(R Z6014 u44 44),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u100 (R u84 Z2702 84) 100),(R Z7141 u44 44),(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u78 Z288 78),Z4215,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1082,Z5316,Z1082,Z1082⟩,⟨(R u7 Z1984 7),(R Z6362 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2953 121),Z7377,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4398,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1340 u94 94),Z5456,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u43 Z2200 43),(R Z6674 u44 44),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3373,Z7676,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z680 78),Z4698,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1582 96),Z5741,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u121 Z2541 121),Z6892,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3839,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,(R Z5204 u117 117),Z908,Z908⟩,⟨(R u100 Z1862 100),Z6094,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7217 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),Z4255,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5337,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z6426,Z2030,Z2030⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7506,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z540,Z4535,Z540,Z540⟩,⟨Z1377,Z5491,Z1377,Z1377⟩,⟨Z2295,Z6748,Z2295,Z2295⟩,⟨Z3433,(R (R Z7728 u44 44) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z714 7),(R Z4780 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z5779 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2605,(R Z6929 u111 111),Z2605,Z2605⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),Z5229,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1902,Z6186,Z1902,Z1902⟩,⟨(R u127 Z2859 127),(R Z7256 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4294,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5380,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2072,(R Z6514 u88 88),Z2072,Z2072⟩,⟨(R Z3118 u128 128),(R (R Z7584 u44 44) u88 88),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z576,(R Z4575 u117 117),Z576,Z576⟩,⟨(R u96 Z1432 96),Z5544,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u126 Z2386 126),(R Z6782 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R (R Z7764 u28 28) u44 44),Z3498,Z3498⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4807,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1712,Z5838,Z1712,Z1712⟩,⟨Z2642,(R Z6986 u88 88),Z2642,Z2642⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4026,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1038,Z5287,Z1038,Z1038⟩,⟨Z1953,Z6294,Z1953,Z1953⟩,⟨Z2910,(R Z7283 u44 44),Z2910,Z2910⟩⟩,⟨⟨(R u65 Z421 65),Z4338,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R Z5408 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2119 121),(R Z6590 u111 111),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,(R Z7636 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z597,Z4654,Z597,Z597⟩,⟨Z1484,Z5578,Z1484,Z1484⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6844 u28 28) u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3547,Z7826,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z814 1),Z4857,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1750 100),(R Z5869 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2665,(R Z7042 u88 88),Z2665,Z2665⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3809,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z892 84),Z4895,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1850 100),Z6030,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u100 Z2706 100),(R Z7163 u44 44),(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R Z296 u69 69),Z4231,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u30 Z1090 30),Z5321,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1992 7),Z6378,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),(R Z7413 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z481,(R Z4406 u117 117),Z481,Z481⟩,⟨Z1358,Z5461,Z1358,Z1358⟩,⟨(R u43 Z2207 43),(R Z6694 u44 44),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3382,(R (R Z7690 u28 28) u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z691 78),(R Z4711 u117 117),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u127 (R u96 Z1586 96) 127),Z5750,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,⟨(R Z2556 u117 117),Z6896,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,Z5211,Z917,Z917⟩,⟨(R u100 Z1867 100),Z6118,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u126 Z2815 126),(R Z7224 u111 111),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4269,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5366,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u36 36),Z6442,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3046 121),(R Z7520 u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4543,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1388,Z5497,Z1388,Z1388⟩,⟨(R (R Z2318 u46 46) u61 61),Z6752,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3441,(R Z7746 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z722 7),Z4785,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z5786,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2611,(R Z6955 u44 44),Z2611,Z2611⟩,Z3679⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3983,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),Z5233,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6206,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R Z2874 u117 117),Z7267,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4299 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5393 u117 117),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2076,(R Z6530 u88 88),Z2076,Z2076⟩,⟨(R u126 Z3204 126),(R Z7591 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z580,Z4583,Z580,Z580⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5560,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6802 u44 44),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3506,(R Z7783 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R u96 (R u78 Z787 78) 96),Z4816,(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1729,(R Z5843 u117 117),Z1729,Z1729⟩,⟨Z2651,(R Z6996 u28 28),Z2651,Z2651⟩,Z3733⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4035 u117 117),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1051,Z5292,Z1051,Z1051⟩,⟨Z1960,Z6314,Z1960,Z1960⟩,⟨(R (R Z2928 u88 88) u128 128),(R (R Z7287 u44 44) u111 111),(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4350,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z5413 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,(R Z6614 u44 44),Z2145,Z2145⟩,⟨Z3326,(R Z7645 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z621 u14 14),Z4662,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5584,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2503 u111 111) u128 128),(R Z6879 u44 44),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3564,Z7836,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z827 1),Z4865,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1755,Z5966,Z1755,Z1755⟩,⟨Z2671,(R Z7071 u88 88),Z2671,Z2671⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3786,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),Z4880,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u43 Z1779 43),(R Z5986 u88 88),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2694,(R Z7103 u44 44),Z2694,Z2694⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4191,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5301,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1972,(R Z6334 u44 44),Z1972,Z1972⟩,⟨(R u57 Z2945 57),Z7292,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z456,Z4379,Z456,Z456⟩,⟨(R u30 Z1305 30),Z5424,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2175,(R Z6638 u44 44),Z2175,Z2175⟩,⟨Z3351,(R Z7663 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z632 78),(R Z4678 u117 117),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5728 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u57 Z2509 57),Z6885,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R Z7845 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),Z5194,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1855 100),Z6054,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u100 (R u84 Z2711 84) 100),(R Z7198 u44 44),(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R u7 Z315 7),Z4242,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,Z5329,Z1121,Z1121⟩,⟨(R u71 Z2007 71),Z6398,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7466,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z490,Z4415,Z490,Z490⟩,⟨(R Z1366 u28 28),Z5471,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u100 Z2279 100),Z6713,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3390,(R (R Z7708 u44 44) u88 88),Z3390,Z3390⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4768,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u96 Z1638 96),Z5768,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6901,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R Z5218 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1879,Z6150,Z1879,Z1879⟩,⟨Z2826,(R Z7241 u88 88),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z337 7),Z4281,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z5371,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2059,Z6474,Z2059,Z2059⟩,⟨Z3071,(R Z7557 u44 44),Z3071,Z3071⟩⟩,⟨⟨Z557,Z4562,Z557,Z557⟩,⟨(R u96 Z1421 96),(R Z5504 u117 117),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R (R Z2344 u111 111) u125 125),Z6757,(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3469,(R Z7752 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z739 71),Z4794,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z5825,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2623,(R Z6972 u28 28),Z2623,Z2623⟩,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3994,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1018 84) u88 88),Z5269,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z1928,Z6238,Z1928,Z1928⟩,⟨Z2897,(R Z7274 u44 44),Z2897,Z2897⟩⟩,⟨⟨(R u1 Z389 1),Z4307,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R Z5399 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R Z6554 u28 28) u44 44),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7596 u28 28),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z587,Z4630,Z587,Z587⟩,⟨(R u30 Z1449 30),(R Z5568 u117 117),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u43 Z2408 43),Z6823,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3524,Z7803,Z3524,Z3524⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4822 u117 117),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R Z1736 u36 36),Z5855,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2658,(R Z7018 u44 44),Z2658,Z2658⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3799,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R Z4885 u117 117),Z864,Z864⟩,⟨(R u100 Z1794 100),Z6002,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u84 Z2699 84),(R Z7130 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨Z270,Z4209,Z270,Z270⟩,⟨(R u30 Z1078 30),(R Z5308 u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z1976,Z6350,Z1976,Z1976⟩,⟨(R u121 Z2949 121),(R Z7351 u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z469,Z4391,Z469,Z469⟩,⟨(R Z1336 u94 94),Z5428,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2186,Z6654,Z2186,Z2186⟩,⟨Z3357,Z7673,Z3357,Z3357⟩⟩,⟨⟨Z644,Z4686,Z644,Z644⟩,⟨(R Z1574 u32 32),Z5736,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u57 Z2524 57),Z6889,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z905 84),Z5201,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 Z1859 100),Z6074,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7210,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4247,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5334,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u71 Z2019 71),Z6414,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z7479 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u43 Z509 43),Z4530,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1373,Z5488,Z1373,Z1373⟩,⟨(R u100 Z2286 100),(R Z6737 u88 88),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3422,(R (R Z7719 u44 44) u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),Z4776,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),Z5774,(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128)⟩,⟨Z2593,Z6920,Z2593,Z2593⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),Z5225,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1897,Z6174,Z1897,Z1897⟩,⟨(R Z2850 u63 63),(R (R Z7253 u28 28) u44 44),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4287,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z5377,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2068 100),(R Z6502 u88 88),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7574 u44 44),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z573,Z4570,Z573,Z573⟩,⟨(R u96 Z1427 96),(R Z5538 u117 117),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u126 Z2380 126),Z6762,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3475,(R (R Z7760 u28 28) u111 111),Z3475,Z3475⟩⟩,⟨⟨Z758,Z4799,Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z5832 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z6980,Z2632,Z2632⟩,Z3712⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4018,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1022 84) u88 88),Z5275,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6278 u44 44),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7278,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4327,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1268 121),(R Z5404 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),Z6570,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3317,(R (R Z7627 u44 44) u111 111),Z3317,Z3317⟩⟩,⟨⟨Z593,Z4643,Z593,Z593⟩,⟨Z1461,Z5574,Z1461,Z1461⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6835 u44 44) u88 88),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3534,(R Z7820 u111 111),Z3534,Z3534⟩⟩,⟨⟨Z802,Z4853,Z802,Z802⟩,⟨(R u100 Z1741 100),(R Z5863 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2662,Z7026,Z2662,Z2662⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R Z4890 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1847 100),(R Z6018 u111 111),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2703,Z7152,Z2703,Z2703⟩⟩,⟨⟨(R u78 Z290 78),Z4223,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u30 Z1084 30),Z5317,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1986 7),Z6366,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z7378,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z476,Z4399,Z476,Z476⟩,⟨Z1341,Z5458,Z1341,Z1341⟩,⟨(R u43 Z2202 43),Z6682,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3375,(R Z7678 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z682 78),Z4699,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z5743 u117 117),(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,⟨(R u121 Z2542 121),Z6893,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,Z5205,Z909,Z909⟩,⟨(R u100 Z1864 100),Z6102,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u126 Z2809 126),Z7220,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4257,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z5338,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,Z6430,Z2044,Z2044⟩,⟨(R u57 Z3033 57),(R Z7508 u44 44),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4538 u117 117),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1379,Z5492,Z1379,Z1379⟩,⟨Z2310,Z6749,Z2310,Z2310⟩,⟨Z3434,(R (R Z7729 u44 44) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z716 7),Z4781,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z5780,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2607,Z6931,Z2607,Z2607⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3947,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1000 84),Z5230,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1908,(R Z6190 u88 88),Z1908,Z1908⟩,⟨(R u127 Z2860 127),(R Z7261 u44 44),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4295,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),Z5390,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u100 Z2073 100),(R (R Z6518 u44 44) u88 88),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z3119 u128 128),(R Z7588 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z577,Z4578,Z577,Z577⟩,⟨(R u96 Z1433 96),Z5545,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u126 Z2388 126),(R Z6783 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R (R Z7765 u28 28) u44 44),Z3500,Z3500⟩⟩,⟨⟨(R Z780 u14 14),Z4810,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1717,(R Z5839 u117 117),Z1717,Z1717⟩,⟨Z2644,(R (R Z6988 u44 44) u88 88),Z2644,Z2644⟩,Z3718⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4027,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1044,(R Z5288 u117 117),Z1044,Z1044⟩,⟨Z1954,Z6298,Z1954,Z1954⟩,⟨Z2916,(R Z7284 u111 111),Z2916,Z2916⟩⟩,⟨⟨(R u65 Z422 65),Z4339,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),Z5409,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z6594,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,(R Z7637 u88 88),Z3322,Z3322⟩⟩,⟨⟨Z598,Z4655,Z598,Z598⟩,⟨Z1487,Z5579,Z1487,Z1487⟩,⟨Z2491,Z6861,Z2491,Z2491⟩,⟨Z3550,(R Z7829 u44 44),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),Z4861,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1752 100),Z5954,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2666,(R Z7043 u28 28),Z2666,Z2666⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3818,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),Z4896,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1851 100),Z6034,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u84 Z2707 84),(R (R Z7167 u44 44) u111 111),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z302 7),Z4234,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1099 u54 54),Z5322,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1993 7),Z6382,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7416,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z482,(R Z4407 u117 117),Z482,Z482⟩,⟨(R Z1362 u28 28),Z5462,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R u43 Z2210 43) u44 44),(R Z6698 u44 44),(R (R u43 Z2210 43) u44 44),(R (R u43 Z2210 43) u44 44)⟩,⟨Z3384,(R (R Z7692 u28 28) u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z693 78),(R Z4714 u117 117),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u127 (R u96 Z1588 96) 127),Z5761,(R u127 (R u96 Z1588 96) 127),(R u127 (R u96 Z1588 96) 127)⟩,⟨Z2560,(R Z6897 u44 44),Z2560,Z2560⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z5212,Z932,Z932⟩,⟨(R u100 Z1868 100),(R Z6126 u88 88),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u126 Z2816 126),Z7231,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4271,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1145 7),Z5367,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u36 36),Z6446,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z3048 121),(R Z7524 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z546,Z4546,Z546,Z546⟩,⟨Z1389,(R Z5499 u117 117),Z1389,Z1389⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6753 u88 88),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3443,(R Z7748 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z723 7),Z4788,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1675 1),Z5817,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2612,Z6957,Z2612,Z2612⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3985,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1011 84),Z5258,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6214,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2878,(R Z7269 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z367 71),Z4302,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z5394,Z1235,Z1235⟩,⟨Z2080,(R Z6538 u28 28),Z2080,Z2080⟩,⟨(R u126 Z3205 126),(R Z7592 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z581,Z4622,Z581,Z581⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5563,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6808 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3517,(R Z7787 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z788 78),Z4818,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1730,Z5844,Z1730,Z1730⟩,⟨Z2652,(R (R Z6997 u28 28) u44 44),Z2652,Z2652⟩,Z3735⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4039,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1054,(R Z5294 u117 117),Z1054,Z1054⟩,⟨Z1963,Z6318,Z1963,Z1963⟩,⟨(R (R Z2929 u88 88) u128 128),(R Z7288 u44 44),(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4354 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1282,Z5415,Z1282,Z1282⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6618 u111 111),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3327,(R Z7647 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z625,Z4666,Z625,Z625⟩,⟨(R (R Z1497 u94 94) u125 125),Z5710,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z6881 u111 111),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3568,(R (R Z7837 u44 44) u111 111),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z840 65),Z4866,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1757,Z5970,Z1757,Z1757⟩,⟨Z2677,(R Z7072 u28 28),Z2677,Z2677⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),Z4881,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u43 Z1782 43),(R Z5990 u28 28),(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u100 Z2695 100),(R Z7104 u111 111),(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z247,Z4194,Z247,Z247⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5303 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1973,(R Z6338 u111 111),Z1973,Z1973⟩,⟨(R u57 Z2946 57),(R Z7304 u111 111),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z460,Z4382,Z460,Z460⟩,⟨(R (R Z1312 u28 28) u58 58),Z5425,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2177,(R Z6642 u111 111),Z2177,Z2177⟩,⟨Z3352,Z7667,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z635 78),(R Z4679 u117 117),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5730,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2512 57),Z6886,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,(R (R Z7849 u44 44) u111 111),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),Z5197,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1856 100),(R Z6058 u88 88),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z7199 u111 111),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u7 Z316 7),Z4243,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1123 u88 88) u94 94),Z5330,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u71 Z2010 71),Z6402,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7468,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z493,Z4514,Z493,Z493⟩,⟨Z1369,Z5482,Z1369,Z1369⟩,⟨(R u100 Z2282 100),Z6719,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3413,(R Z7712 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4770,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),(R Z5770 u117 117),(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R Z2584 u58 58),Z6910,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),Z5219,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1888,(R Z6154 u44 44),Z1888,Z1888⟩,⟨Z2828,(R (R Z7244 u44 44) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z338 7),Z4282,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z5374,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2061 100),Z6486,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7562 u44 44),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4563,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1422 84),Z5506,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2345 u111 111) u125 125),Z6759,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3470,(R Z7753 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z742 71),(R Z4795 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z5826,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2625,Z6975,Z2625,Z2625⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3995,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1019 84) u88 88),Z5270,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z1931,Z6242,Z1931,Z1931⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7275 u111 111),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4313,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1250 57),Z5400,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R (R Z6558 u28 28) u111 111),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7614 u44 44),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z588,Z4631,Z588,Z588⟩,⟨(R u30 Z1453 30),Z5570,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R Z2425 u63 63),(R Z6825 u44 44),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3527,(R Z7808 u44 44),Z3527,Z3527⟩⟩,⟨⟨(R u78 Z799 78),Z4823,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1738 u36 36),(R Z5857 u117 117),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2659,Z7021,Z2659,Z2659⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3800,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z873,Z4886,Z873,Z873⟩,⟨(R Z1817 u107 107),Z6006,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u100 Z2700 100),(R (R Z7133 u28 28) u44 44),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R Z271 u14 14),Z4211,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1079,Z5310,Z1079,Z1079⟩,⟨Z1977,Z6354,Z1977,Z1977⟩,⟨(R u121 Z2951 121),(R (R Z7358 u28 28) u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z470,Z4394,Z470,Z470⟩,⟨(R Z1337 u94 94),Z5429,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2187,(R Z6658 u44 44),Z2187,Z2187⟩,⟨Z3359,(R Z7674 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R Z651 u69 69),(R Z4694 u117 117),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u96 Z1580 96),Z5738,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u57 Z2525 57),(R Z6890 u88 88),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3603⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3835,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z906 84),Z5202,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 Z1860 100),Z6082,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7211 u44 44),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4253,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1129,Z5335,Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z6418,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7484 u44 44),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u43 Z512 43),Z4531,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1375,Z5489,Z1375,Z1375⟩,⟨(R u100 Z2288 100),(R Z6738 u28 28),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3425,(R Z7721 u88 88),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z710 7),Z4777,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),Z5776,(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128)⟩,⟨Z2599,Z6925,Z2599,Z2599⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3911,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,Z5227,Z969,Z969⟩,⟨Z1898,Z6178,Z1898,Z1898⟩,⟨(R u127 Z2856 127),(R (R Z7254 u28 28) u111 111),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4290,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),(R Z5378 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2069 100),(R Z6506 u88 88),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3106,(R (R Z7578 u28 28) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z574,Z4571,Z574,Z574⟩,⟨(R u84 Z1428 84),Z5539,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2382 126),Z6763,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3488,(R Z7762 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z765,Z4802,Z765,Z765⟩,⟨(R u65 Z1704 65),(R Z5833 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,Z6981,Z2634,Z2634⟩,Z3713⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4019,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1023,Z5285,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6282 u111 111),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2905,(R Z7279 u44 44),Z2905,Z2905⟩⟩,⟨⟨(R u65 Z415 65),Z4330,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5405,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),Z6574,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,(R Z7628 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z594,Z4650,Z594,Z594⟩,⟨Z1464,Z5575,Z1464,Z1464⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6837 u88 88),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3545,Z7822,Z3545,Z3545⟩⟩,⟨⟨(R u96 Z803 96),Z4854,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1746,(R Z5864 u117 117),Z1746,Z1746⟩,⟨Z2663,(R Z7033 u44 44),Z2663,Z2663⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3806,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),Z4891,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1848 100),Z6022,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2704 100),Z7153,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u78 Z291 78),Z4227,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u30 Z1087 30),Z5319,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u7 Z1987 7),Z6370,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),(R Z7388 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4402,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1352,Z5459,Z1352,Z1352⟩,⟨(R u43 Z2204 43),Z6686,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3376,(R Z7683 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z683 78),Z4702,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1584 96),Z5744,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u121 Z2547 121),Z6894,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,Z5206,Z910,Z910⟩,⟨(R u100 Z1865 100),Z6110,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u126 Z2812 126),Z7222,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4258,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z5363,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2045,(R Z6434 u44 44),Z2045,Z2045⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7510,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4539 u117 117),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1384,Z5494,Z1384,Z1384⟩,⟨Z2313,Z6750,Z2313,Z2313⟩,⟨Z3437,(R Z7734 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z719 7),Z4782,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1668 1),Z5781,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2608,(R Z6942 u44 44),Z2608,Z2608⟩,Z3675⟩⟩,⟨⟨⟨Z87,Z3955,Z87,Z87⟩,⟨(R u84 Z1004 84),(R Z5231 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1919 u69 69),(R Z6194 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u127 Z2868 127),Z7263,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4297 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1206 u32 32),Z5391,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u100 Z2074 100),(R (R Z6522 u88 88) u111 111),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z3120 u128 128),(R Z7589 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z578,Z4579,Z578,Z578⟩,⟨(R u84 Z1434 84),Z5548,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6788,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3501,(R (R Z7766 u28 28) u111 111),Z3501,Z3501⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4811,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1718,Z5840,Z1718,Z1718⟩,⟨Z2645,(R Z6990 u88 88),Z2645,Z2645⟩,Z3719⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4029,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1046,Z5289,Z1046,Z1046⟩,⟨Z1956,Z6302,Z1956,Z1956⟩,⟨(R Z2925 u128 128),Z7285,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4342,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),Z5410,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z6598,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,(R (R Z7639 u44 44) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z599,(R Z4658 u117 117),Z599,Z599⟩,⟨Z1490,(R Z5581 u117 117),Z1490,Z1490⟩,⟨Z2498,(R Z6866 u111 111),Z2498,Z2498⟩,⟨Z3551,(R Z7831 u111 111),Z3551,Z3551⟩⟩,⟨⟨(R u1 Z823 1),Z4862,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1753 100),Z5958,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2667,(R Z7049 u44 44),Z2667,Z2667⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3821,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,(R Z4899 u117 117),Z895,Z895⟩,⟨(R u100 Z1852 100),Z6042,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z7178 u28 28),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨(R u7 Z306 7),Z4235,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,(R Z5323 u117 117),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R Z6386 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z7428,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z483 78),Z4410,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1363 u28 28),Z5466,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u43 Z2212 43) u44 44),(R Z6702 u111 111),(R (R u43 Z2212 43) u44 44),(R (R u43 Z2212 43) u44 44)⟩,⟨Z3385,(R (R (R Z7693 u28 28) u44 44) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z696 78),(R Z4715 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u127 (R u96 Z1589 96) 127),Z5762,(R u127 (R u96 Z1589 96) 127),(R u127 (R u96 Z1589 96) 127)⟩,⟨Z2570,(R Z6898 u111 111),Z2570,Z2570⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,Z5214,Z935,Z935⟩,⟨(R u100 Z1869 100),(R Z6130 u28 28),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u126 Z2818 126),Z7233,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z334,Z4273,Z334,Z334⟩,⟨(R u7 Z1146 7),Z5368,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u36 36),(R Z6450 u88 88),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7526 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z547,Z4547,Z547,Z547⟩,⟨Z1391,Z5500,Z1391,Z1391⟩,⟨Z2330,(R Z6754 u28 28),Z2330,Z2330⟩,⟨Z3445,(R Z7749 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z725 7),Z4789,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),Z5821,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z6961 u28 28),Z2613,Z2613⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3986,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1012 84),Z5260,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6218 u44 44),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2884,Z7270,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z369 71),Z4303,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),Z5395,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,(R Z6542 u28 28),Z2083,Z2083⟩,⟨(R u126 Z3207 126),(R (R Z7593 u28 28) u44 44),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z582,Z4623,Z582,Z582⟩,⟨(R u96 Z1439 96),Z5564,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u43 Z2402 43),Z6811,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3519,(R (R Z7791 u44 44) u111 111),Z3519,Z3519⟩⟩,⟨⟨(R u96 Z794 96),Z4819,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1732,(R Z5847 u117 117),Z1732,Z1732⟩,⟨Z2655,(R Z6999 u28 28),Z2655,Z2655⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4042,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1070 u69 69),Z5296,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1966,Z6322,Z1966,Z1966⟩,⟨(R (R Z2930 u88 88) u128 128),(R Z7289 u44 44),(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4358,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z5420,Z1288,Z1288⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6622,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3335,(R (R Z7648 u28 28) u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z628 78),Z4667,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5715,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z6882 u111 111),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3569,(R Z7838 u44 44),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z843 65),Z4876,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,Z5974,Z1758,Z1758⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7078 u44 44),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3793,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z4883,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1788 u36 36),Z5994,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u84 Z2696 84),(R Z7114 u44 44),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z268 u14 14),Z4195,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1076,Z5304,Z1076,Z1076⟩,⟨Z1974,Z6342,Z1974,Z1974⟩,⟨(R u57 Z2947 57),(R Z7322 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4383,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1322,Z5426,Z1322,Z1322⟩,⟨Z2183,Z6646,Z2183,Z2183⟩,⟨Z3353,(R Z7669 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z637,Z4682,Z637,Z637⟩,⟨(R (R u30 (R Z1521 u14 14) 30) u32 32),Z5732,(R (R u30 (R Z1521 u14 14) 30) u32 32),(R (R u30 (R Z1521 u14 14) 30) u32 32)⟩,⟨(R u57 Z2518 57),Z6887,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3578,(R (R Z7850 u44 44) u111 111),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z903 84),Z5198,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1857 100),(R Z6062 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2735,Z7200,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),Z4245,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5332,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u71 Z2013 71),(R Z6406 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7469,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z499,Z4515,Z499,Z499⟩,⟨Z1370,Z5485,Z1370,Z1370⟩,⟨(R u100 Z2283 100),Z6725,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3415,(R (R Z7714 u44 44) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4773,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),Z5771,(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6913 u44 44),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z947 84),Z5220,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1893,(R Z6158 u111 111),Z1893,Z1893⟩,⟨Z2829,(R Z7250 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z339 7),Z4283,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z5375,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2062 100),(R (R Z6494 u28 28) u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7568 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4566,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5532,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R Z2346 u125 125),(R Z6760 u44 44),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3471,(R Z7754 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z745 71),Z4796,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z5829,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2626,Z6976,Z2626,Z2626⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4007,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1020 84),Z5271,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1937,(R Z6254 u28 28),Z1937,Z1937⟩,⟨(R (R Z2900 u54 54) u64 64),Z7276,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4314,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1251 57),Z5401,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z6562 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7618,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨Z591,Z4638,Z591,Z591⟩,⟨(R u30 Z1455 30),Z5572,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2454,Z6827,Z2454,Z2454⟩,⟨Z3528,(R Z7814 u44 44),Z3528,Z3528⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4824,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u100 Z1739 100),(R Z5858 u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2660,(R Z7023 u44 44),Z2660,Z2660⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3801,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,Z4887,Z882,Z882⟩,⟨(R u100 Z1845 100),Z6010,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u84 Z2701 84),(R (R Z7134 u28 28) u111 111),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u78 Z287 78),Z4214,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u30 Z1081 30),Z5313,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1981 7),(R Z6358 u88 88),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),(R (R Z7359 u28 28) u111 111),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4395,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1339 u94 94),Z5454,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2188,Z6666,Z2188,Z2188⟩,⟨Z3372,(R Z7675 u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z679 78),(R Z4695 u117 117),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u96 Z1581 96),Z5740,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u121 Z2535 121),(R Z6891 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3609⟩⟩,⟨⟨⟨Z35,Z3837,Z35,Z35⟩,⟨Z907,Z5203,Z907,Z907⟩,⟨(R u100 Z1861 100),(R Z6086 u44 44),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7213,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4254,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z5336 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2024 u111 111),Z6422,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z3022 57),(R Z7491 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z514,Z4534,Z514,Z514⟩,⟨Z1376,(R Z5490 u117 117),Z1376,Z1376⟩,⟨(R Z2291 u107 107),(R Z6744 u44 44),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3428,(R (R Z7723 u44 44) u88 88),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z713 7),Z4778,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z5777,Z1659,Z1659⟩,⟨Z2602,Z6926,Z2602,Z2602⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3919,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),Z5228,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1899,Z6182,Z1899,Z1899⟩,⟨Z2857,(R Z7255 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z343 7),Z4291,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1186,Z5379,Z1186,Z1186⟩,⟨Z2070,(R Z6510 u88 88),Z2070,Z2070⟩,⟨Z3117,(R Z7581 u88 88),Z3117,Z3117⟩⟩,⟨⟨Z575,(R Z4574 u117 117),Z575,Z575⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5540,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6764,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3489,(R (R (R Z7763 u28 28) u44 44) u111 111),Z3489,Z3489⟩⟩,⟨⟨Z776,Z4806,Z776,Z776⟩,⟨Z1706,Z5835,Z1706,Z1706⟩,⟨Z2635,(R (R Z6982 u28 28) u88 88),Z2635,Z2635⟩,Z3715⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4022,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1032,Z5286,Z1032,Z1032⟩,⟨Z1951,Z6286,Z1951,Z1951⟩,⟨Z2907,(R Z7280 u111 111),Z2907,Z2907⟩⟩,⟨⟨(R u65 Z418 65),Z4331,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z5406,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),(R Z6586 u44 44),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z7631 u111 111),Z3319,Z3319⟩⟩,⟨⟨Z596,Z4651,Z596,Z596⟩,⟨(R Z1473 u61 61),(R Z5577 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6841 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3546,(R Z7823 u44 44),Z3546,Z3546⟩⟩,⟨⟨Z811,(R Z4855 u117 117),Z811,Z811⟩,⟨(R u100 Z1749 100),Z5866,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2664,Z7040,Z2664,Z2664⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3808,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z891 84),Z4892,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1849 100),Z6026,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u84 Z2705 84),(R Z7159 u44 44),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u78 Z293 78),Z4230,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1088,Z5320,Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z6374,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2957 121),(R Z7407 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z479 78),Z4403,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1355,(R Z5460 u117 117),Z1355,Z1355⟩,⟨(R u43 Z2206 43),(R (R Z6690 u44 44) u111 111),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3380,(R Z7684 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z689 78),Z4703,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1585 96),Z5745,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u121 Z2548 121),Z6895,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,Z5208,Z915,Z915⟩,⟨(R u100 Z1866 100),Z6114,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u126 Z2813 126),(R Z7223 u44 44),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4259,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5365,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2050,(R Z6438 u111 111),Z2050,Z2050⟩,⟨(R u127 (R u121 Z3045 121) 127),(R (R Z7518 u44 44) u88 88),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R Z544 u107 107),Z4542,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1386,Z5496,Z1386,Z1386⟩,⟨(R (R Z2316 u46 46) u61 61),Z6751,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3439,(R Z7743 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z720 7),Z4784,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1669 1),(R Z5784 u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2610,Z6953,Z2610,Z2610⟩,Z3677⟩⟩,⟨⟨⟨Z88,Z3982,Z88,Z88⟩,⟨(R u84 Z1005 84),Z5232,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6198,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u127 Z2869 127),Z7265,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4298 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5392,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u100 Z2075 100),(R Z6526 u88 88),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z3123 u128 128),(R Z7590 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z579,Z4582,Z579,Z579⟩,⟨(R u84 Z1435 84),Z5549,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2391 126),(R Z6789 u44 44),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,Z7776,Z3505,Z3505⟩⟩,⟨⟨(R Z783 u32 32),Z4815,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1720,Z5841,Z1720,Z1720⟩,⟨Z2649,(R Z6994 u28 28),Z2649,Z2649⟩,Z3722⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4030,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1049,Z5290,Z1049,Z1049⟩,⟨Z1957,(R Z6306 u88 88),Z1957,Z1957⟩,⟨(R (R Z2926 u88 88) u128 128),Z7286,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4346,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R Z5412 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2136,Z6602,Z2136,Z2136⟩,⟨Z3325,(R Z7641 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z620 u14 14),(R Z4659 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5582 u117 117),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6867,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3563,(R Z7833 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z825 1),(R Z4864 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1754 100),Z5962,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2668,Z7051,Z2668,Z2668⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z4901,Z897,Z897⟩,⟨(R u100 Z1853 100),Z6046,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2709 100),(R Z7191 u88 88),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4238 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1109,Z5324,Z1109,Z1109⟩,⟨(R u7 Z1996 7),(R Z6390 u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7430 u44 44),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u78 Z484 78),Z4411,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1364 u28 28),Z5467,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u43 Z2213 43) u44 44),(R Z6706 u111 111),(R (R u43 Z2213 43) u44 44),(R (R u43 Z2213 43) u44 44)⟩,⟨Z3386,(R (R Z7695 u28 28) u88 88),Z3386,Z3386⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4721,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u127 Z1592 127),Z5765,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2576,Z6899,Z2576,Z2576⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),Z5215,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1870 100),Z6134,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R Z2821 u117 117),(R Z7234 u44 44),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4274,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5369 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2057 100),(R Z6454 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7548 u44 44),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z548,Z4558,Z548,Z548⟩,⟨Z1392,Z5501,Z1392,Z1392⟩,⟨Z2339,Z6755,Z2339,Z2339⟩,⟨Z3446,(R (R Z7750 u28 28) u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z733 71),Z4792,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),Z5823,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2619,Z6964,Z2619,Z2619⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3990,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1016 84),(R Z5264 u117 117),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1924,(R Z6222 u111 111),Z1924,Z1924⟩,⟨Z2885,Z7272,Z2885,Z2885⟩⟩,⟨⟨(R Z386 u88 88),Z4305,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u57 Z1242 57),Z5397,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6546 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z7594 u28 28) u111 111),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z585,Z4626,Z585,Z585⟩,⟨(R u84 Z1440 84),Z5566,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2405,(R Z6815 u111 111),Z2405,Z2405⟩,⟨Z3521,(R Z7792 u44 44),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z795 78),Z4820,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1734 u36 36),(R Z5848 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2656,Z7009,Z2656,Z2656⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4043,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5298,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1969,Z6326,Z1969,Z1969⟩,⟨(R u57 Z2939 57),(R Z7290 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,Z4359,Z440,Z440⟩,⟨(R u30 Z1294 30),Z5421,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6630,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3337,(R Z7650 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z629 78),Z4674,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1499 u125 125),Z5725,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2506 u128 128),Z6883,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3570,(R Z7839 u44 44),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z845 65),Z4877,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z5978,Z1763,Z1763⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7097 u28 28),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29031 ok29031)
