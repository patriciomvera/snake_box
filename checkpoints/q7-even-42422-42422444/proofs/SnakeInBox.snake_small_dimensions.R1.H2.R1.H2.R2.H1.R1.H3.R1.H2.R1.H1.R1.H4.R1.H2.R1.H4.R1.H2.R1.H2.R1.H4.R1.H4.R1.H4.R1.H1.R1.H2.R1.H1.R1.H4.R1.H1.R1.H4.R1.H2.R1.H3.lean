import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s43053 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 90117) (lf 90117)) (node (lf 128104984289447) (lf 8486529186987256873000) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893198023) (lf 9150666036628746534988) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090831) (lf 7674737328758622568468) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3288473609) (lf 8412471985918548705304) (lf 3288473609) (lf 3288473609)) (node (lf 132503030849709) (lf 9150611975841031946284) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120901717) (lf 1071971068376105040) (lf 8120901717) (lf 8120901717)) (node (lf 16712130743) (lf 7674611231267590848538) (lf 16712130743) (lf 16712130743))) (node (node (lf 84122774184073) (lf 9150638986443679940632) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584825526706189451290) (lf 128655075131446) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12986944728738600452128) (lf 8560145008904202862600) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490077) (lf 7969885243834116915238) (lf 3490077) (lf 3490077))) (node (node (lf 12819095707) (lf 8265123215508996046876) (lf 12819095707) (lf 12819095707)) (node (lf 5973352517) (lf 9150666026733141884986) (lf 5973352517) (lf 5973352517)) (node (lf 66528037642343) (lf 7453250294686092181516) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457357) (lf 8191291225207982391364) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 11274616839) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 7527091331768779194412) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965201) (lf 8855473099850629562452) (lf 7583965201) (lf 7583965201)) (node (lf 62129856716849) (lf 8560009908611962896406) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7674638256168252833928) (lf 8264952076524132401176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282405043) (lf 119858847760436) (lf 12282405043) (lf 12282405043)) (node (lf 136904298930329) (lf 5903633718300100444168) (lf 136904298930329) (lf 136904298930329)) (node (lf 892989) (lf 7969741125347505913888) (lf 892989) (lf 892989))) (node (node (lf 50031738724379) (lf 9150359765465805717532) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 9150539923744552026166) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 8191327221019652587528) (lf 7181492323) (lf 7181492323)) (node (lf 3375405) (lf 8560226092389193351210) (lf 3375405) (lf 3375405))) (node (node (lf 123705863938201) (lf 9150638988642703196188) (lf 123705863938201) (lf 123705863938201)) (node (lf 12175328513094859710474) (lf 123159932829786) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 136904835916005) (lf 7674737324360576057356) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293535) (lf 8560262138778398425162) (lf 3293535) (lf 3293535)))) (node (node (node (lf 81000834017446539126980612) (lf 15033171975) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634470540) (lf 125355869110316) (lf 96768634470540) (lf 96768634470540)) (node (lf 51132995625029) (lf 8855491117547673960538) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175145137) (lf 7305766419586253045782) (lf 16175145137) (lf 16175145137))) (node (node (lf 116558702772373) (lf 116558433779736) (lf 116558702772373) (lf 116558702772373)) (node (lf 34638307581975) (lf 8265096207105371308084) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510321755) (lf 7305631303900850290696) (lf 6510321755) (lf 6510321755)) (node (lf 3449251) (lf 8781505950983259668512) (lf 3449251) (lf 3449251))) (node (node (lf 33537051025429) (lf 8412535038512355262492) (lf 33537051025429) (lf 33537051025429)) (node (lf 1663173) (lf 8855491097756464660534) (lf 1663173) (lf 1663173)) (node (lf 15638241477) (lf 8191020978444014092300) (lf 15638241477) (lf 15638241477)) (node (lf 3522869) (lf 7969930285327948841008) (lf 3522869) (lf 3522869))) (node (node (lf 15302230184) (lf 8264961092519480180776) (lf 15302230184) (lf 15302230184)) (node (lf 42336231399437) (lf 131956831289446) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076801099) (lf 7305586274501646270484) (lf 61030076801099) (lf 61030076801099)) (lf 3424615))) (node (node (node (lf 647199) (lf 1080992560946429963) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 8634031084182186917932) (lf 11745452199) (lf 11745452199)) (node (lf 16577667271) (lf 8855491123045232099428) (lf 16577667271) (lf 16577667271)) (node (lf 2023603) (lf 7969930271034297679894) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768341) (lf 8634031073187070640152) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557105689) (lf 8855464075059188760628) (lf 3557105689) (lf 3557105689)) (node (lf 15101321435) (lf 7969759126551875895304) (lf 15101321435) (lf 15101321435)) (node (lf 3326223) (lf 8781695102167609573408) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 131951865233436) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 8412670162993851039802) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 7305604284502109274124) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211591) (lf 8560199081786545356862) (lf 3211591) (lf 3211591))) (node (node (lf 126456052383911) (lf 136350717116456) (lf 126456052383911) (lf 126456052383911)) (node (lf 114362968211596) (lf 8855419052257054507084) (lf 114362968211596) (lf 114362968211596)) (node (lf 7315742821) (lf 7969714097152671875092) (lf 7315742821) (lf 7315742821)) (lf 3391859)))) (node (node (node (node (lf 286731) (lf 3539325) (lf 286731) (lf 286731)) (node (lf 15637749897) (lf 9150620980841263448104) (lf 15637749897) (lf 15637749897)) (node (lf 16040714439) (lf 8634058127770183745620) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994831) (lf 8191291198819703324692) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5436219409) (lf 6641602569237720039448) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833297) (lf 8855491092258906521644) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288921) (lf 5903588682303826657288) (lf 6510288921) (lf 6510288921)) (node (lf 2039929) (lf 8781415875692177211418) (lf 2039929) (lf 2039929))) (node (node (lf 119307280507017) (lf 7527028272577902870556) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015911211163) (lf 8043699250522946633782) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321425) (lf 7674728314962298044424) (lf 15101321425) (lf 15101321425)) (node (lf 3244321) (lf 8560226090190170095654) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 8412724189696705167388) (lf 14966841503) (lf 14966841503)) (node (lf 5973254153) (lf 125358016593996) (lf 5973254153) (lf 5973254153)) (node (lf 66527500754985) (lf 7453277316283856453644) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424597) (lf 8560262135479863541828) (lf 3424597) (lf 3424597)))) (node (node (node (lf 92369178460297) (lf 12080021511) (lf 92369178460297) (lf 92369178460297)) (node (lf 128655344107691) (lf 8633895976193365557292) (lf 128655344107691) (lf 128655344107691)) (node (lf 123709085556881) (lf 9150666041026793046100) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129454063665) (lf 8560036930209727168534) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 128654940913716) (lf 1482805) (lf 1482805)) (node (lf 52232909905995) (lf 7231799291609604079624) (lf 52232909905995) (lf 52232909905995)) (node (lf 210014640652382) (lf 7231916398394055458848) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 120407194837147) (lf 7822230220953321111580) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228309039) (lf 8412724203990356328502) (lf 4228309039) (lf 4228309039)) (node (lf 1876195) (lf 5534689831825006821388) (lf 1876195) (lf 1876195)) (node (lf 3506477) (lf 7674701315354766327856) (lf 3506477) (lf 3506477))) (node (node (lf 1008894837821505688) (lf 8264916056523206393896) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 129206509478091) (lf 131956025983066) (lf 129206509478091) (lf 129206509478091)) (node (lf 136904835915945) (lf 7969903243938975268876) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408225) (lf 8560289168072744091736) (lf 3408225) (lf 3408225)))) (node (node (node (lf 112711552868493) (lf 15704342539) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 136350985551916) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400632852) (lf 8634103170363527299168) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 974965) (lf 8781505945485701529622) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 126454038577176) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 8855392017465150701620) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321749) (lf 6272640657369000624136) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 8191237162221244547104) (lf 3227913) (lf 3227913))) (node (node (lf 85837127663781805736280084) (lf 8043618171436002656284) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1859787) (lf 116560715481146) (lf 1859787) (lf 1859787)) (node (lf 61029942616103) (lf 7231799293808627335180) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309881) (lf 8781623053369664536624) (lf 3309881) (lf 3309881))) (node (node (lf 56627600613411) (lf 7822257249148155150376) (lf 56627600613411) (lf 56627600613411)) (node (lf 100344827939109294114947140) (lf 136355548954736) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13355938164705535279146) (lf 6125012668180596998164) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3441003))) (node (node (node (lf 1433745) (lf 6862891440528599253016) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 8412697176895033917484) (lf 16040452263) (lf 16040452263)) (node (lf 14966907031) (lf 9150639029324633423974) (lf 14966907031) (lf 14966907031)) (node (lf 958565) (lf 8560262110191096102934) (lf 958565) (lf 958565))) (node (node (lf 1677910025) (lf 8412724187497681911832) (lf 1677910025) (lf 1677910025)) (node (lf 1405152774043533336) (lf 9150620987438333214772) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 14967070927) (lf 7231916385199915925512) (lf 14967070927) (lf 14967070927)) (node (lf 3162391) (lf 7969786164642314584102) (lf 3162391) (lf 3162391))) (node (node (lf 6375612447) (lf 8412634117704157593628) (lf 6375612447) (lf 6375612447)) (node (lf 1892551) (lf 8265123232001670463546) (lf 1892551) (lf 1892551)) (node (lf 131407143297191) (lf 8781343810401557757964) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342663) (lf 8781587032269226901566) (lf 3342663) (lf 3342663))) (node (node (lf 3288670247) (lf 9150503887250951602216) (lf 3288670247) (lf 3288670247)) (node (lf 6376005711) (lf 8634085144969901506636) (lf 6376005711) (lf 6376005711)) (node (lf 7584194637) (lf 8560036929110215540756) (lf 7584194637) (lf 7584194637)) (lf 3252619)))) (node (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 58827026571307) (lf 98967589650476) (lf 58827026571307) (lf 58827026571307)) (node (lf 6510223439) (lf 8634085149367948017748) (lf 6510223439) (lf 6510223439)) (node (lf 8855513644349823500462) (lf 8560262109091584475156) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11879456909) (lf 7527046284777389129752) (lf 11879456909) (lf 11879456909)) (node (lf 8855234388183685070992) (lf 8264961099116549947444) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16711885013) (lf 7453115184498247565320) (lf 16711885013) (lf 16711885013)) (node (lf 16712130793) (lf 7674701303260138422298) (lf 16712130793) (lf 16712130793))) (node (node (lf 119307817394313) (lf 8855193845887406506012) (lf 119307817394313) (lf 119307817394313)) (node (lf 104466155389082) (lf 8855355989767643299894) (lf 104466155389082) (lf 104466155389082)) (node (lf 123709622460577) (lf 7674737322161552801800) (lf 123709622460577) (lf 123709622460577)) (node (lf 3457315) (lf 7231979454286396899370) (lf 3457315) (lf 3457315))) (node (node (lf 87046200935750735069642768) (lf 9150593952646429409308) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 7047094281) (lf 136353133035596) (lf 7047094281) (lf 7047094281)) (node (lf 62129454227497) (lf 7453340366678639755276) (lf 62129454227497) (lf 62129454227497)) (node (lf 3359067) (lf 8560199086184591867974) (lf 3359067) (lf 3359067)))) (node (node (node (lf 106507) (lf 12214255627) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 8412553061706957799468) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322190992) (lf 9150593986731289870426) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13577312604388730732592) (lf 7231916392896497319958) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46732801155093) (lf 8412535036313332006936) (lf 46732801155093) (lf 46732801155093)) (node (lf 11363716799950764785684) (lf 8043699249423435006004) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12765570287955624935450) (lf 8559964864919107715080) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 2040049) (lf 8560081971703559094304) (lf 2040049) (lf 2040049))) (node (node (lf 119857371906203) (lf 8633886960198017777692) (lf 119857371906203) (lf 119857371906203)) (node (lf 105015911309471) (lf 9150593966940080570422) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 6272559594774731063308) (lf 1876069) (lf 1876069)) (node (lf 3244337) (lf 7305793455477668479024) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 6715425583125804515368) (lf 2886000675) (lf 2886000675)) (node (lf 15772278987) (lf 128657893703776) (lf 15772278987) (lf 15772278987)) (node (lf 136905372803241) (lf 8191291194421656813580) (lf 136905372803241) (lf 136905372803241)) (lf 3539297))) (node (node (node (lf 112161729937549) (lf 16643981323) (lf 112161729937549) (lf 112161729937549)) (node (lf 7449468971) (lf 8412634126500250615852) (lf 7449468971) (lf 7449468971)) (node (lf 14497259716) (lf 8855473106447699329120) (lf 14497259716) (lf 14497259716)) (node (lf 974947) (lf 7969876227838769135638) (lf 974947) (lf 974947))) (node (node (lf 10256632915856673923078) (lf 7822338305145354944536) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1107986125593821334) (lf 8634058110177997701172) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820701) (lf 7305658325498614562824) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 8560181050895361425440) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397525) (lf 9150422815860589019164) (lf 88521223397525) (lf 88521223397525)) (node (lf 6778626117) (lf 126456320278586) (lf 6778626117) (lf 6778626117)) (node (lf 108203214782563847118798886) (lf 7969669056758351577100) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473723) (lf 7969876249829001691198) (lf 3473723) (lf 3473723))) (node (node (lf 88859811120685952419553286) (lf 112161460944936) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 114912724082885) (lf 8486457149184428113996) (lf 114912724082885) (lf 114912724082885)) (node (lf 131407411765419) (lf 7969687075554907602964) (lf 131407411765419) (lf 131407411765419)) (lf 3375473))) (node (node (node (lf 1695919) (lf 8264843990133075312664) (lf 1695919) (lf 1695919)) (node (lf 62125695688749) (lf 8412724198492798189612) (lf 62125695688749) (lf 62125695688749)) (node (lf 122060287819926) (lf 720652914045222924) (lf 122060287819926) (lf 122060287819926)) (node (lf 991351) (lf 6125039693076896153626) (lf 991351) (lf 991351))) (node (node (lf 2214797333) (lf 9150593950447406153752) (lf 2214797333) (lf 2214797333)) (node (lf 1405189058061467672) (lf 102266795671606) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 53332690051161) (lf 7969786148149640167432) (lf 53332690051161) (lf 53332690051161)) (node (lf 3293463) (lf 7305766428382346068006) (lf 3293463) (lf 3293463))) (node (node (lf 4228112407) (lf 9150503880653881835548) (lf 4228112407) (lf 4228112407)) (node (lf 7047012421) (lf 8486529196882861523002) (lf 7047012421) (lf 7047012421)) (node (lf 9076843046387410583718) (lf 7305631306099873546252) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490121) (lf 8781695118660283990078) (lf 3490121) (lf 3490121))) (node (node (lf 7046766631) (lf 8634031081983163662376) (lf 7046766631) (lf 7046766631)) (node (lf 7449731147) (lf 8634103159368411021388) (lf 7449731147) (lf 7449731147)) (node (lf 7315497005) (lf 7231916391796985692180) (lf 7315497005) (lf 7315497005)) (lf 3449251)))) (node (node (node (node (lf 73735) (lf 10200743947) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 8633886968994110799916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7583965261) (lf 8634103163766457532500) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 7231844335302459260950) (lf 1974385) (lf 1974385))) (node (node (lf 14026940553) (lf 8412490000317058220056) (lf 14026940553) (lf 14026940553)) (node (lf 1466419) (lf 8633913994989921583156) (lf 1466419) (lf 1466419)) (node (lf 16711884953) (lf 5903624711100845686792) (lf 16711884953) (lf 16711884953)) (node (lf 136905708339416) (lf 8191291202118238208026) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 972861642219094152) (lf 7822194192156302082076) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094124061) (lf 8412670160794827784246) (lf 4094124061) (lf 4094124061)) (node (lf 1859683) (lf 8560199052099731406856) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 8781505956480817807402) (lf 3260711) (lf 3260711))) (node (node (lf 88521357631641) (lf 9150611967044938924060) (lf 88521357631641) (lf 88521357631641)) (node (lf 1663051) (lf 126458065109076) (lf 1663051) (lf 1663051)) (node (lf 8121098345) (lf 7674728317161321299980) (lf 8121098345) (lf 8121098345)) (node (lf 3490139) (lf 8781623065464292442182) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1155085) (lf 13690830859) (lf 1155085) (lf 1155085)) (node (lf 11068532865974057410572) (lf 112161729380396) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1080987069898653840) (lf 9150612001129799385178) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16175194321) (lf 8191147084731138834454) (lf 16175194321) (lf 16175194321))) (node (node (lf 117108525703317) (lf 102264782405656) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228309031) (lf 8633995059783214399540) (lf 4228309031) (lf 4228309031)) (node (lf 14899962010) (lf 7969687068957837836296) (lf 14899962010) (lf 14899962010)) (node (lf 3187075) (lf 7674701306558673305632) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 7527091322972686172188) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015844126878) (lf 9150611981338590085174) (lf 105015844126878) (lf 105015844126878)) (node (lf 13134604257418382426180) (lf 7305577262904345001996) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391797) (lf 7969885249331675054128) (lf 3391797) (lf 3391797))) (node (node (lf 15369347241) (lf 8264952085320225423400) (lf 15369347241) (lf 15369347241)) (node (lf 1679437) (lf 128658162139236) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465768) (lf 8781623033578455236620) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3457381))) (node (node (node (lf 253963) (lf 1080987063388209163) (lf 253963) (lf 253963)) (node (lf 11879702699) (lf 8043735273822407524396) (lf 11879702699) (lf 11879702699)) (node (lf 118761551593620) (lf 9150666047623862812768) (lf 118761551593620) (lf 118761551593620)) (node (lf 811059) (lf 7969885235038023893014) (lf 811059) (lf 811059))) (node (node (lf 12282175639) (lf 8043735262827291246616) (lf 12282175639) (lf 12282175639)) (node (lf 8120623157) (lf 8634085131775761973300) (lf 8120623157) (lf 8120623157)) (node (lf 6510338127) (lf 8560036922513145774088) (lf 6510338127) (lf 6510338127)) (node (lf 3162383) (lf 8781587015776552484896) (lf 3162383) (lf 3162383))) (node (node (lf 87971467575444) (lf 123155772080156) (lf 87971467575444) (lf 87971467575444)) (node (lf 15369609413) (lf 8412634134196832010298) (lf 15369609413) (lf 15369609413)) (node (lf 131407277777095) (lf 6272586616372495335436) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277119) (lf 7969885257028256448574) (lf 3277119) (lf 3277119))) (node (node (lf 127005875314855) (lf 125355600674856) (lf 127005875314855) (lf 127005875314855)) (node (lf 114362968260804) (lf 8265123241897275113548) (lf 114362968260804) (lf 114362968260804)) (node (lf 130857655943338) (lf 7010483405318030360596) (lf 130857655943338) (lf 130857655943338)) (lf 3482023))) (node (node (node (lf 2214731789) (lf 9150287705672744402968) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 9150593961442522431532) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 972868786829590566) (lf 1777753) (lf 1777753)) (node (lf 974903) (lf 7969714100451206758426) (lf 974903) (lf 974903))) (node (node (lf 2214797321) (lf 8634112137980363456536) (lf 2214797321) (lf 2214797321)) (node (lf 34638576115739) (lf 119858981978166) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332689952801) (lf 7231979435594699227144) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277083) (lf 7305793449980110340134) (lf 3277083) (lf 3277083))) (node (node (lf 10805829783) (lf 8486457122796149047324) (lf 10805829783) (lf 10805829783)) (node (lf 5436399625) (lf 8855473085556978401338) (lf 5436399625) (lf 5436399625)) (node (lf 62129454243941) (lf 6272640659568023879692) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342667) (lf 8781541999571487998020) (lf 3342667) (lf 3342667))) (node (node (lf 11879653543) (lf 8486511172588747358248) (lf 11879653543) (lf 11879653543)) (node (lf 14027448523) (lf 8855473095452583051340) (lf 14027448523) (lf 14027448523)) (node (lf 7584211047) (lf 7231979442191768993812) (lf 7584211047) (lf 7584211047)) (lf 3187075))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 128104447402121) (lf 9150611973642008690728) (lf 128104447402121) (lf 128104447402121)) (node (lf 14966972619) (lf 8265123246295321624660) (lf 14966972619) (lf 14966972619)) (node (lf 132507192090799) (lf 7969885233938512265236) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5435957257) (lf 8486258962213521129496) (lf 5435957257) (lf 5435957257)) (node (lf 132503030849705) (lf 8634112148975479734316) (lf 132503030849705) (lf 132503030849705)) (node (lf 5973385241) (lf 1071975466422616152) (lf 5973385241) (lf 5973385241)) (node (lf 2023655) (lf 7969759136447480545306) (lf 2023655) (lf 2023655))) (node (node (lf 119307280507029) (lf 9150666008041444212760) (lf 119307280507029) (lf 119307280507029)) (node (lf 11584834533905444192282) (lf 131953610063926) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12986944727638820388896) (lf 8781505937789120135176) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3522845) (lf 8560181054193896308774) (lf 3522845) (lf 3522845))) (node (node (lf 14966579355) (lf 8634058096983858167836) (lf 14966579355) (lf 14966579355)) (node (lf 7047094341) (lf 116561923440716) (lf 7047094341) (lf 7047094341)) (node (lf 7584161895) (lf 7010555458514021908492) (lf 7584161895) (lf 7584161895)) (node (lf 3490125) (lf 8560226106682844512324) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2751668233) (lf 11274616843) (lf 2751668233) (lf 2751668233)) (node (lf 102266259734699) (lf 7822239236948668891180) (lf 102266259734699) (lf 102266259734699)) (node (lf 123709085573325) (lf 9150621005030519259220) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722695761) (lf 8781370837496880168982) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 8412526029114077249560) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 123157382692916) (lf 12550840499) (lf 12550840499)) (node (lf 1117015867454554264) (lf 6124994647185017716744) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 761917) (lf 8560036935707285307424) (lf 761917) (lf 761917))) (node (node (lf 85231410240267290920763402) (lf 6715425576528734748700) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148511) (lf 8265123229802647207990) (lf 34638576148511) (lf 34638576148511)) (node (lf 7181459491) (lf 8560262102494514708488) (lf 7181459491) (lf 7181459491)) (node (lf 3391789) (lf 8781587021274110623786) (lf 3391789) (lf 3391789))) (node (node (lf 123705863938193) (lf 9150666010240467468316) (lf 123705863938193) (lf 123705863938193)) (node (lf 12175328519692063694858) (lf 125358956118106) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 128108608659625) (lf 7969885229540465754124) (lf 128108608659625) (lf 128108608659625)) (node (lf 3318163) (lf 8560262142076933308496) (lf 3318163) (lf 3318163)))) (node (node (node (lf 81000834017453136398098442) (lf 15033171979) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1433647) (lf 126455380754476) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 9150639022727563657306) (lf 46734814781461) (lf 46734814781461)) (node (lf 132506789224625) (lf 7674701301061115166742) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 116560313385109) (lf 119856968712216) (lf 116560313385109) (lf 116560313385109)) (node (lf 105015642841255) (lf 8412670159695316156468) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241869909) (lf 7674566185375712411656) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 7305793446681575456800) (lf 3482023) (lf 3482023))) (node (node (lf 33537051025421) (lf 8855256896282189807644) (lf 33537051025421) (lf 33537051025421)) (node (lf 1859781) (lf 9150639002936354357302) (lf 1859781) (lf 1859781)) (node (lf 127558718603460) (lf 8559955859918876213260) (lf 127558718603460) (lf 127558718603460)) (node (lf 3178809) (lf 8560226095687728234544) (lf 3178809) (lf 3178809))) (node (node (lf 15302295720) (lf 8633895973994342301736) (lf 15302295720) (lf 15302295720)) (node (lf 51132458688525) (lf 136354877866086) (lf 51132458688525) (lf 51132458688525)) (node (lf 61030076604459) (lf 7674521155976508391444) (lf 61030076604459) (lf 61030076604459)) (lf 3457383))) (node (node (node (lf 647215) (lf 1117024657037197323) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 8855392013067104190508) (lf 12819226795) (lf 12819226795)) (node (lf 14564253847) (lf 9150639028225121796196) (lf 14564253847) (lf 14564253847)) (node (lf 1859763) (lf 8560226081394077073430) (lf 1859763) (lf 1859763))) (node (node (lf 1677910037) (lf 8855392002071987912728) (lf 1677910037) (lf 1677910037)) (node (lf 8120606761) (lf 9150611980239078457396) (lf 8120606761) (lf 8120606761)) (node (lf 123710025195679) (lf 8560054936911655288840) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522833) (lf 6494019617145101828134) (lf 3522833) (lf 3522833))) (node (node (lf 2214846491) (lf 136349911810076) (lf 2214846491) (lf 2214846491)) (node (lf 6912860231) (lf 8634031091878768312378) (lf 6912860231) (lf 6912860231)) (node (lf 131407143526567) (lf 7453178237092054122508) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227975) (lf 7969930293024530235454) (lf 3227975) (lf 3227975))) (node (node (lf 1035927981531660455) (lf 8265060171711282511912) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1695823) (lf 9150566957436944203852) (lf 1695823) (lf 1695823)) (node (lf 7315742797) (lf 8191075026037589147668) (lf 7315742797) (lf 7315742797)) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 128104984289417) (lf 8855491090059883266088) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040845519) (lf 9150566961834990714964) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994799) (lf 8560226080294565445652) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 82209907429036952849055752) (lf 6715389545532692463640) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 132503030800529) (lf 9150638997438796218412) (lf 132503030800529) (lf 132503030800529)) (node (lf 66526963769369) (lf 6272523563778688778248) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121147481) (lf 8191147086930162090010) (lf 8121147481) (lf 8121147481))) (node (node (lf 88520954912905) (lf 7822176177757792567324) (lf 88520954912905) (lf 88520954912905)) (node (lf 102816351084699) (lf 8265060179407863906358) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025113761) (lf 7969876220142187741192) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277089) (lf 8191327237512327004198) (lf 3277089) (lf 3277089))) (node (node (lf 1318945) (lf 8486511165991677591580) (lf 1318945) (lf 1318945)) (node (lf 7046995977) (lf 126457528238156) (lf 7046995977) (lf 7046995977)) (node (lf 7047274537) (lf 7969786150348663422988) (lf 7047274537) (lf 7047274537)) (node (lf 3473749) (lf 8781623064364780814404) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10201727113) (lf 12080021515) (lf 10201727113) (lf 10201727113)) (node (lf 128655344124075) (lf 8855256905078282829868) (lf 128655344124075) (lf 128655344124075)) (node (lf 132505178579089) (lf 8412724223781565628506) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992464) (lf 8781397859094644441110) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 46732801122323) (lf 7527091320773662916632) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094074931) (lf 131953475846196) (lf 4094074931) (lf 4094074931)) (node (lf 50033349713947) (lf 7305586267904576503816) (lf 50033349713947) (lf 50033349713947)) (node (lf 210014640652350) (lf 7305703374689027883040) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 120409073885339) (lf 8043591149838238384156) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309023) (lf 8486511180285328752694) (lf 4228309023) (lf 4228309023)) (node (lf 15772475619) (lf 5682263784414951669772) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 7969849220534656024624) (lf 3522861) (lf 3522861))) (node (node (lf 1008894837821505680) (lf 8486276985408123666472) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14698520779) (lf 136354072559706) (lf 14698520779) (lf 14698520779)) (node (lf 136905372803301) (lf 8191264172823892541452) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440993) (lf 8781650096957661364312) (lf 3440993) (lf 3440993)))) (node (node (node (lf 112711552966797) (lf 16107044871) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 7822338316140471222316) (lf 7449485359) (lf 7449485359)) (node (lf 102762974726246480931749908) (lf 8855464099248444571744) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958563) (lf 7305793441184017317910) (lf 958563) (lf 958563))) (node (node (lf 30238650343447) (lf 128653061865496) (lf 30238650343447) (lf 30238650343447)) (node (lf 855784546461073558) (lf 9150539922645040398388) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321741) (lf 6494001586253917896712) (lf 6510321741) (lf 6510321741)) (node (lf 3260681) (lf 8560172043696106668064) (lf 3260681) (lf 3260681))) (node (node (lf 85837127663781805736280076) (lf 8412553052910864777244) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 124258371551428) (lf 119859250413626) (lf 124258371551428) (lf 124258371551428)) (node (lf 57731273252903) (lf 7305586270103599759372) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 7305793463174249873470) (lf 3359035) (lf 3359035))) (node (node (lf 56628540153895) (lf 8264979106917989695528) (lf 56628540153895) (lf 56628540153895)) (node (lf 100344827939109294114947084) (lf 8043735291414593568844) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355929156955920744490) (lf 7010456383720266088468) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3457387))) (node (node (node (lf 1695889) (lf 85772107743256) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 8634058105779951190060) (lf 16040583343) (lf 16040583343)) (node (lf 16577716375) (lf 9150666050922397696102) (lf 16577716375) (lf 16577716375)) (node (lf 958549) (lf 8781623039076013375510) (lf 958549) (lf 958549))) (node (node (lf 48929945346057) (lf 8486511163792654336024) (lf 48929945346057) (lf 48929945346057)) (node (lf 1405189058061565992) (lf 8855491096656953032756) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 14967070879) (lf 7305703361494888349704) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 8560081975002093977638) (lf 3211543) (lf 3211543))) (node (node (lf 2080595991) (lf 8486421093999130017820) (lf 2080595991) (lf 2080595991)) (node (lf 15503843527) (lf 8412724206189379584058) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266394310) (lf 6125039685380314759180) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3408201) (lf 8191327250706466537534) (lf 3408201) (lf 3408201))) (node (node (lf 26940786663433) (lf 8265096200508301541416) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449747535) (lf 8855446073854818779212) (lf 7449747535) (lf 7449747535)) (node (lf 7584194605) (lf 7010528441314304147476) (lf 7584194605) (lf 7584194605)) (lf 3375481)))) (node (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 7527082324569524437036) (lf 58827831877675) (lf 58827831877675)) (node (lf 7583965263) (lf 8855446078252865290324) (lf 7583965263) (lf 7583965263)) (node (lf 1080995317913600174) (lf 8781650059574266019860) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 14026940557) (lf 7822194189957278826520) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026328720) (lf 102266661453876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564368537) (lf 7674476113383164837896) (lf 14564368537) (lf 14564368537)) (node (lf 16712130777) (lf 7969849208440028119066) (lf 16712130777) (lf 16712130777))) (node (node (lf 720660063086346376) (lf 6641602571436743295004) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 102816283967642) (lf 9150503894947532996662) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101272225) (lf 7969885227341442498568) (lf 15101272225) (lf 15101272225)) (node (lf 3162407) (lf 7969849217236121141290) (lf 3162407) (lf 3162407))) (node (node (lf 10625756950164884652056) (lf 8486529180390187106332) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7047159817) (lf 119860995244116) (lf 7047159817) (lf 7047159817)) (node (lf 8121032805) (lf 7674701295563557027852) (lf 8121032805) (lf 8121032805)) (node (lf 3391835) (lf 7969930297422576746566) (lf 3391835) (lf 3391835)))) (node (node (node (lf 221195) (lf 12482723847) (lf 221195) (lf 221195)) (node (lf 11068532865974057410602) (lf 8633913990591875072044) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 1080978823360118928) (lf 8486529214475047567450) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16175194345) (lf 7305703369191469744150) (lf 16175194345) (lf 16175194345))) (node (node (lf 46732801187861) (lf 8486322012608304431128) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170901) (lf 8265060178308352278580) (lf 12148170901) (lf 12148170901)) (node (lf 12765561280206010400794) (lf 8781325793804024987656) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2040033) (lf 8781442900588476366880) (lf 2040033) (lf 2040033))) (node (node (lf 119859250954395) (lf 8855247889082935050268) (lf 119859250954395) (lf 119859250954395)) (node (lf 860289795624386718) (lf 8486529194683838267446) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 107598678076773038304280644) (lf 6493920523659648335884) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260721) (lf 7674728336952530599984) (lf 3260721) (lf 3260721))) (node (node (lf 3422904355) (lf 98967321215016) (lf 3422904355) (lf 3422904355)) (node (lf 129207314800843) (lf 131956428636256) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465828) (lf 8560226075896518934540) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375461))) (node (node (node (lf 112161730035853) (lf 1008918473160097803) (lf 112161730035853) (lf 112161730035853)) (node (lf 4228243495) (lf 8633995055385167888428) (lf 4228243495) (lf 4228243495)) (node (lf 14497259668) (lf 9150621011627589025888) (lf 14497259668) (lf 14497259668)) (node (lf 974931) (lf 8560172038198548529174) (lf 974931) (lf 974931))) (node (node (lf 10256632915856606773254) (lf 8265060162915189489688) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1107989974220062870) (lf 8855419039062914973748) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241755165) (lf 7453232278088559411208) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 8781541979780278698016) (lf 3244301) (lf 3244301))) (node (node (lf 88521223397517) (lf 112160655638556) (lf 88521223397517) (lf 88521223397517)) (node (lf 6778691653) (lf 128655343566906) (lf 6778691653) (lf 6778691653)) (node (lf 108203214755541699262988326) (lf 8781325796003048243212) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3506491) (lf 8560172060188781084734) (lf 3506491) (lf 3506491))) (node (node (lf 88859811120685952352403462) (lf 116559507521576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082829) (lf 8634031101774372962380) (lf 114912724082829) (lf 114912724082829)) (node (lf 129207851638955) (lf 8781343814799604269076) (lf 129207851638955) (lf 129207851638955)) (lf 3408241))) (node (node (node (lf 113261375897744) (lf 8412417942723020161048) (lf 113261375897744) (lf 113261375897744)) (node (lf 62125695688745) (lf 8486511174787770613804) (lf 62125695688745) (lf 62125695688745)) (node (lf 135254830153878) (lf 936836691275677728) (lf 135254830153878) (lf 135254830153878)) (node (lf 8121147495) (lf 7010483408616565243930) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677893641) (lf 8634103130781108699160) (lf 1677893641) (lf 1677893641)) (node (lf 1531963) (lf 9150422830154240180278) (lf 1531963) (lf 1531963)) (node (lf 53332690051153) (lf 8191147077034557440008) (lf 53332690051153) (lf 53332690051153)) (node (lf 3326231) (lf 7969849215037097885734) (lf 3326231) (lf 3326231))) (node (node (lf 6375596055) (lf 8043735265026314502172) (lf 6375596055) (lf 6375596055)) (node (lf 4765294601) (lf 8634103149472806371386) (lf 4765294601) (lf 4765294601)) (node (lf 9076870068535266164902) (lf 7674566187574735667212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162443) (lf 7674737355146901635140) (lf 3162443) (lf 3162443))) (node (node (lf 3288670217) (lf 8855392010868080934952) (lf 3288670217) (lf 3288670217)) (node (lf 6375989319) (lf 8855464088253328293964) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 7305703368091958116372) (lf 1957999) (lf 1957999)) (lf 3473785)))) (node (node (node (node (lf 188423) (lf 1008889885857349639) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 8855247897879028072492) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192781) (lf 8855464092651374805076) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946225) (lf 7305631311597431685142) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11879587985) (lf 9150359763266782461976) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 9150422829054728552500) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930389) (lf 7010429355525432049672) (lf 136904298930389) (lf 136904298930389)) (node (lf 958557) (lf 8560226083593100328986) (lf 958557) (lf 958557))) (node (node (lf 972865490711134344) (lf 8412490002516081475612) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4094074925) (lf 8486457137089800208438) (lf 4094074925) (lf 4094074925)) (node (lf 6913040483) (lf 7969930263337716285448) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 7969876238833885413418) (lf 3309863) (lf 3309863))) (node (node (lf 123705863954589) (lf 8634112140179386712092) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829174317131) (lf 128657088397396) (lf 58829174317131) (lf 58829174317131)) (node (lf 7584161833) (lf 7969876222341210996748) (lf 7584161833) (lf 7584161833)) (node (lf 3539291) (lf 8781695123058330501190) (lf 3539291) (lf 3539291)))) (node (node (node (lf 42334217805837) (lf 14227767307) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686315) (lf 116559775957036) (lf 11879686315) (lf 11879686315)) (node (lf 6107603027) (lf 8634112174264247173210) (lf 6107603027) (lf 6107603027)) (node (lf 16175194289) (lf 8560081966206000955414) (lf 16175194289) (lf 16175194289))) (node (node (lf 117110136316053) (lf 7822257240352062128152) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309015) (lf 8855355988668131672116) (lf 4228309015) (lf 4228309015)) (node (lf 122060489179290) (lf 6493974564656153624584) (lf 122060489179290) (lf 122060489179290)) (node (lf 3252619) (lf 7969849211738563002400) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 7822239228152575868956) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015575691422) (lf 8634112154473037873206) (lf 105015575691422) (lf 105015575691422)) (node (lf 13134604257418583777348) (lf 7453151215494289850380) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3424565) (lf 8560181059691454447664) (lf 3424565) (lf 3424565))) (node (node (lf 15369412777) (lf 8855247895680004816936) (lf 15369412777) (lf 15369412777)) (node (lf 44535388921925) (lf 131956697071716) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117024664621449384) (lf 5903633724897170210836) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3506533))) (node (node (node (lf 385035) (lf 1117015860944044039) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 8265096202707324796972) (lf 11879702695) (lf 11879702695)) (node (lf 14967054535) (lf 8634112179761805312100) (lf 14967054535) (lf 14967054535)) (node (lf 679987) (lf 8560181045397803286550) (lf 679987) (lf 679987))) (node (node (lf 12282224791) (lf 8265096191712208519192) (lf 12282224791) (lf 12282224791)) (node (lf 3691323417) (lf 8855446060660679245876) (lf 3691323417) (lf 3691323417)) (node (lf 6510338079) (lf 8781397851398063046664) (lf 6510338079) (lf 6510338079)) (node (lf 3244303) (lf 8560262115688654241824) (lf 3244303) (lf 3244303))) (node (node (lf 87971467575436) (lf 125354795368476) (lf 87971467575436) (lf 87971467575436)) (node (lf 15369674949) (lf 8855355991966666555450) (lf 15369674949) (lf 15369674949)) (node (lf 131407277777063) (lf 6493947545257412608012) (lf 131407277777063) (lf 131407277777063)) (node (lf 3309887) (lf 8560181067388035842110) (lf 3309887) (lf 3309887))) (node (node (lf 127005875364007) (lf 126455112319016) (lf 127005875364007) (lf 127005875364007)) (node (lf 936861435992506508) (lf 8412697194487219961932) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 129207784521898) (lf 7231844334202947633172) (lf 129207784521898) (lf 129207784521898)) (lf 3506545))) (node (node (node (lf 3288473613) (lf 6715371531134182948888) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 8486529189186280128556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510288981) (lf 855777395541000234) (lf 6510288981) (lf 6510288981)) (node (lf 7986798647) (lf 7969741122048971030554) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 8855473066865280729112) (lf 5972959257) (lf 5972959257)) (node (lf 34638576050203) (lf 123157516910646) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287299617) (lf 7305766411889671651336) (lf 53332287299617) (lf 53332287299617)) (node (lf 3375389) (lf 7674728331454972461094) (lf 3375389) (lf 3375389))) (node (node (lf 12819112095) (lf 8634031075386093895708) (lf 12819112095) (lf 12819112095)) (node (lf 7047159879) (lf 9150620990736868098106) (lf 7047159879) (lf 7047159879)) (node (lf 66527500755045) (lf 7453232280287582666764) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375437) (lf 7969903274725300846660) (lf 3375437) (lf 3375437))) (node (node (lf 11342766217) (lf 8634085125178692206632) (lf 11342766217) (lf 11342766217)) (node (lf 14027448519) (lf 9150621000632472748108) (lf 14027448519) (lf 14027448519)) (node (lf 7449960551) (lf 7305793440084505690132) (lf 7449960551) (lf 7449960551)) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 286725) (lf 286725)) (node (lf 11879653513) (lf 8634112146776456478760) (lf 11879653513) (lf 11879653513)) (node (lf 16040714443) (lf 8412697198885266473044) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058063) (lf 8781541973183208931348) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288604689) (lf 8633832914803465977880) (lf 3288604689) (lf 3288604689)) (node (lf 97318390276241) (lf 8855473077860397006892) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526426865689) (lf 5460866824533992112136) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577781943) (lf 8191120065332397817882) (lf 16577781943) (lf 16577781943))) (node (node (lf 88520954929289) (lf 6715371533333206204444) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911276715) (lf 136351656640566) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025179345) (lf 7305793433487435923464) (lf 123710025179345) (lf 123710025179345)) (node (lf 3178785) (lf 7969903258232626429990) (lf 3178785) (lf 3178785))) (node (node (lf 12819095703) (lf 8855419025868775440412) (lf 12819095703) (lf 12819095703)) (node (lf 5436383241) (lf 119860458373196) (lf 5436383241) (lf 5436383241)) (node (lf 62129454243881) (lf 7231916387398939181068) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375445) (lf 8781587035567761784900) (lf 3375445) (lf 3375445)))) (node (node (node (lf 79790579942186610048679940) (lf 1080956277062172683) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128654538801323) (lf 8043600165833586163756) (lf 128654538801323) (lf 128654538801323)) (node (lf 132505178595533) (lf 8855491114249139077204) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722695729) (lf 6494001593950499291158) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1812111379) (lf 8855247886883911794712) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 125356405981236) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 6493929528659879837704) (lf 1794139) (lf 1794139)) (node (lf 1711431637323710524) (lf 7010528447911373914144) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 85232590957989897410068490) (lf 98966515908636) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341815) (lf 8412697182392592056374) (lf 4228341815) (lf 4228341815)) (node (lf 15504023779) (lf 8781623031379431981064) (lf 15504023779) (lf 15504023779)) (node (lf 3440941) (lf 8781623050071129653290) (lf 3440941) (lf 3440941))) (node (node (lf 123705863905425) (lf 94569274638376) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893214411) (lf 126458467762266) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803303) (lf 8781541968785162420236) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342687) (lf 8781623070961850581072) (lf 3342687) (lf 3342687)))) (node (node (node (lf 95118293082253) (lf 15301640203) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 128654404042796) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 9150666044325327929434) (lf 48933972254741) (lf 48933972254741)) (node (lf 16174948529) (lf 7969849206241004863510) (lf 16174948529) (lf 16174948529))) (node (node (lf 116560313417877) (lf 123155503644696) (lf 116560313417877) (lf 116560313417877)) (node (lf 100617327796375) (lf 8486457135990288580660) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869901) (lf 7969714090555602108424) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 7674728328156437577760) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 102265050841116) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663175) (lf 9150666024534118629430) (lf 1663175) (lf 1663175)) (node (lf 1892455) (lf 8781316788803793485836) (lf 1892455) (lf 1892455)) (node (lf 3227961) (lf 8781587024572645507120) (lf 3227961) (lf 3227961))) (node (node (lf 15302295724) (lf 9150404808059149271080) (lf 15302295724) (lf 15302295724)) (node (lf 51132727140421) (lf 131957099724906) (lf 51132727140421) (lf 51132727140421)) (node (lf 13355938164705535475786) (lf 7969669061156398088212) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3359083))) (node (node (node (lf 81605370723245044590002182) (lf 6346382606463792283672) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 9150539918246993887276) (lf 16040452267) (lf 16040452267)) (node (lf 16577667223) (lf 9150666049822886068324) (lf 16577667223) (lf 16577667223)) (node (lf 16510632114) (lf 8781587010278994346006) (lf 16510632114) (lf 16510632114))) (node (node (lf 18143619768329) (lf 9150539907251877609496) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120606745) (lf 8634112153373526245428) (lf 8120606745) (lf 8120606745)) (node (lf 15101321423) (lf 8781415865796572561416) (lf 15101321423) (lf 15101321423)) (node (lf 3195157) (lf 7010555472807673069606) (lf 3195157) (lf 3195157))) (node (node (lf 2214846487) (lf 7822338307344378200092) (lf 2214846487) (lf 2214846487)) (node (lf 1468229558850871302) (lf 8855392020763685584954) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 135805726941383) (lf 7969687071156861091852) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260743) (lf 8191291221909447508030) (lf 3260743) (lf 3260743))) (node (node (lf 126456052433063) (lf 8486421100596199784488) (lf 126456052433063) (lf 126456052433063)) (node (lf 5436465227) (lf 8412724216084984234060) (lf 5436465227) (lf 5436465227)) (node (lf 7315742765) (lf 8560009907512451268628) (lf 7315742765) (lf 7315742765)) (lf 3473779)))) (node (node (node (node (lf 9518673074317735018500) (lf 3383707) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1044931881915957384) (lf 9150638995239772962856) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8781650092566125297862) (lf 8412724220483030745172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080995317913796814) (lf 8781587009179482718228) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9731940489) (lf 6862963498122637312024) (lf 9731940489) (lf 9731940489)) (node (lf 797232803100295312) (lf 9150666019036560490540) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8120901657) (lf 6493884492663606050824) (lf 8120901657) (lf 8120901657)) (node (lf 8121032793) (lf 8560081968405024210970) (lf 8121032793) (lf 8121032793))) (node (node (lf 119307817394325) (lf 8264898035527627112476) (lf 119307817394325) (lf 119307817394325)) (node (lf 104466155454634) (lf 8412634131997808754742) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321377) (lf 8191237149027105013768) (lf 15101321377) (lf 15101321377)) (node (lf 3293473) (lf 8560262118987189125158) (lf 3293473) (lf 3293473))) (node (node (lf 53328528777241) (lf 8634085118581622439964) (lf 53328528777241) (lf 53328528777241)) (node (lf 7047159889) (lf 128656551526476) (lf 7047159889) (lf 7047159889)) (node (lf 66528037642341) (lf 8560081960708442816524) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490133) (lf 8560289157077627813956) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11275468937) (lf 1080962874132037643) (lf 11275468937) (lf 11275468937)) (node (lf 1417261) (lf 9150404810258172526636) (lf 1417261) (lf 1417261)) (node (lf 132506252353681) (lf 8634085152666482901082) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510992432) (lf 7969759134248457289750) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 29139004497941) (lf 7822239225953552613400) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557187605) (lf 136351522422836) (lf 3557187605) (lf 3557187605)) (node (lf 12765570287955625001034) (lf 7674521149379438624776) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 210014640521278) (lf 7674638256163890004000) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 120409073901723) (lf 8264952078723155656732) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732412989545260630046) (lf 8634085132875273601078) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1892579) (lf 5903624713299868942348) (lf 1892579) (lf 1892579)) (node (lf 3178801) (lf 8191210149419573297200) (lf 3178801) (lf 3178801))) (node (node (lf 1008894837821472912) (lf 8855211866882985787432) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15772262603) (lf 125359358771296) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388457) (lf 8781559983183671934988) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490145) (lf 8781695132953935151192) (lf 3490145) (lf 3490145)))) (node (node (node (lf 94568470151309) (lf 16107044875) (lf 94568470151309) (lf 94568470151309)) (node (lf 3154468903) (lf 8043699245025388494892) (lf 3154468903) (lf 3154468903)) (node (lf 102762974726248130400518164) (lf 9150612004428334268512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958547) (lf 7453367393773962166294) (lf 958547) (lf 958547))) (node (node (lf 84022336846697872777953286) (lf 131951596797976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220161190) (lf 8265123228703135580212) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321693) (lf 7010510420318724866056) (lf 6510321693) (lf 6510321693)) (node (lf 3293449) (lf 7674737335355692335136) (lf 3293449) (lf 3293449))) (node (node (lf 85837127663780156267462668) (lf 8633913981795782049820) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 123157785346106) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7453160222693544607756) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391803) (lf 7453367415764194721854) (lf 3391803) (lf 3391803))) (node (node (lf 88858040197222780681601030) (lf 8633913988392851816488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939107644646129676) (lf 8265096220299510841420) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13355938164155175485482) (lf 7231817312605183361044) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3506539))) (node (node (node (lf 1433759) (lf 7822122132363240767512) (lf 1433759) (lf 1433759)) (node (lf 8781505959783715651750) (lf 8855419034664868462636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16577519767) (lf 9150666053121420951658) (lf 16577519767) (lf 16577519767)) (node (lf 958517) (lf 8560289131788860375062) (lf 958517) (lf 958517))) (node (node (lf 5972893719) (lf 8634085116382599184408) (lf 5972893719) (lf 5972893719)) (node (lf 1405189058061565976) (lf 9150639001836842729524) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 1008928926708908190) (lf 7453277314084833198088) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227927) (lf 8781442903887011250214) (lf 3227927) (lf 3227927))) (node (node (lf 4228112411) (lf 8633995046589074866204) (lf 4228112411) (lf 4228112411)) (node (lf 5436399685) (lf 8855446063959214129210) (lf 5436399685) (lf 5436399685)) (node (lf 9076870068535266394278) (lf 7010483400919983849484) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424585) (lf 8560262132181328658494) (lf 3424585) (lf 3424585))) (node (node (lf 57727649128487) (lf 8412670153098246389800) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214727) (lf 9150593979034708475980) (lf 5302214727) (lf 5302214727)) (node (lf 7315693645) (lf 7969759133148945661972) (lf 7315693645) (lf 7315693645)) (lf 3408249)))) (node (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 7822230229749414133804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192783) (lf 9150593983432754987092) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080995317645164718) (lf 8781695095570539806740) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10805715081) (lf 8043555118842196099096) (lf 10805715081) (lf 10805715081)) (node (lf 1080961229026295952) (lf 7822257255745224917044) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 16711950553) (lf 5534689829625983565832) (lf 16711950553) (lf 16711950553)) (node (lf 136905775456473) (lf 8560145018799807512602) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 7969714099905612644488) (lf 6715389547731715719196) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4094124085) (lf 8043735279319965663286) (lf 4094124085) (lf 4094124085)) (node (lf 15101206689) (lf 8560181037701221892104) (lf 15101206689) (lf 15101206689)) (node (lf 3211559) (lf 8191210146121038413866) (lf 3211559) (lf 3211559))) (node (node (lf 10625756950164884652048) (lf 8634103132980131954716) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12101532535098593296452) (lf 123159530176596) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 66527500738601) (lf 7969849200743446724620) (lf 66527500738601) (lf 66527500738601)) (node (lf 3440987) (lf 8560226107782356140102) (lf 3440987) (lf 3440987)))) (node (node (node (lf 352267) (lf 12482723851) (lf 352267) (lf 352267)) (node (lf 90673421238059478307651596) (lf 8855274919476792344620) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8855446076609906966672) (lf 8634103167064992415834) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192074449) (lf 7674638250666331865110) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 83417800140907063963435012) (lf 8855256894083166552088) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148162708) (lf 8412634130898297126964) (lf 12148162708) (lf 12148162708)) (node (lf 122610245001371) (lf 5903651732698609958920) (lf 122610245001371) (lf 122610245001371)) (node (lf 1974497) (lf 7231979448788838760480) (lf 1974497) (lf 1974497))) (node (node (lf 119859250970779) (lf 9150395794262824747036) (lf 119859250970779) (lf 119859250970779)) (node (lf 105015844192430) (lf 8634103147273783115830) (lf 105015844192430) (lf 105015844192430)) (node (lf 13134604257418583777378) (lf 7010429357724455305228) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3309873) (lf 7969876242132420296752) (lf 3309873) (lf 3309873))) (node (node (lf 10699552943005631823907) (lf 7822230227550390878248) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 15772377291) (lf 136354475212896) (lf 15772377291) (lf 15772377291)) (node (lf 1080992019110461608) (lf 8781587004781436207116) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391845))) (node (node (node (lf 139275) (lf 1008926169741606923) (lf 139275) (lf 139275)) (node (lf 7449468967) (lf 8855355984270085161004) (lf 7449468967) (lf 7449468967)) (node (lf 118761551593620) (lf 8855491120846208843872) (lf 118761551593620) (lf 118761551593620)) (node (lf 974899) (lf 8781532967083465801750) (lf 974899) (lf 974899))) (node (node (lf 100615985504407) (lf 8412634115505134338072) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421737) (lf 9150566944242804670516) (lf 3691421737) (lf 3691421737)) (node (lf 1826911) (lf 7674593206973476683784) (lf 1826911) (lf 1826911)) (node (lf 3260685) (lf 7969930276531855818784) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 116558702215196) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042086981) (lf 131953878499386) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108608643239) (lf 5903651734897633214476) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522875) (lf 8781532989073698357310) (lf 3522875) (lf 3522875))) (node (node (lf 100617059377319) (lf 119858042454056) (lf 100617059377319) (lf 100617059377319)) (node (lf 112713566560397) (lf 8855392030659290234956) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857656139978) (lf 6125039689778361270292) (lf 130857656139978) (lf 130857656139978)) (lf 3441009))) (node (node (node (lf 1187857) (lf 8633778871607937433624) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 8634085127377715462188) (lf 62125695672361) (lf 62125695672361)) (node (lf 135254427353238) (lf 1044923082332766240) (lf 135254427353238) (lf 135254427353238)) (node (lf 8121147447) (lf 7231844337501482516506) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945329673) (lf 8855464059666025971736) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638710399019) (lf 112162400469046) (lf 34638710399019) (lf 34638710399019)) (node (lf 53332690018385) (lf 8560081958509419560968) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195163) (lf 8560145025396877279270) (lf 3195163) (lf 3195163))) (node (node (lf 6375858207) (lf 8265096193911231774748) (lf 6375858207) (lf 6375858207)) (node (lf 5973352519) (lf 8855464078357723643962) (lf 5973352519) (lf 5973352519)) (node (lf 9076870067985174806694) (lf 7969714092754625363980) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195211) (lf 7969885260326791331908) (lf 3195211) (lf 3195211))) (node (node (lf 7046832169) (lf 9150539916047970631720) (lf 7046832169) (lf 7046832169)) (node (lf 7449731143) (lf 9150611993433217990732) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 7969786154746709934100) (lf 62129856929895) (lf 62129856929895)) (lf 3506553)))) (node (node (node (node (lf 319495) (lf 1008889885857349643) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 9150395803058917769260) (lf 129204361732267) (lf 129204361732267)) (node (lf 7584096337) (lf 9150611997831264501844) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913489) (lf 7674566193072293806102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14027071633) (lf 98966247473176) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 112162266251316) (lf 3959857203) (lf 3959857203)) (node (lf 123709622493337) (lf 7674512142180183867400) (lf 123709622493337) (lf 123709622493337)) (node (lf 958525) (lf 8191327230915257237530) (lf 958525) (lf 958525))) (node (node (lf 972865490711117960) (lf 8633850931400998748188) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4094074909) (lf 8634031089679745056822) (lf 4094074909) (lf 4094074909)) (node (lf 7181475939) (lf 8560226073697495678984) (lf 7181475939) (lf 7181475939)) (node (lf 3195179) (lf 8560172049193664806954) (lf 3195179) (lf 3195179))) (node (node (lf 123705863954585) (lf 8855473069064303984668) (lf 123705863954585) (lf 123705863954585)) (node (lf 58829979623499) (lf 131955623329876) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121032745) (lf 8781532961585907662860) (lf 8121032745) (lf 8121032745)) (node (lf 3211615) (lf 8191291228506517274698) (lf 3211615) (lf 3211615)))) (node (node (node (lf 80999653353768227677749252) (lf 14630469639) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234445) (lf 119858310889516) (lf 11611234445) (lf 11611234445)) (node (lf 5704933395) (lf 8855473103149164445786) (lf 5704933395) (lf 5704933395)) (node (lf 132507191877809) (lf 8781442895090918227990) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117110136348821) (lf 9150422813661565763608) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691307031) (lf 9150503893848021368884) (lf 3691307031) (lf 3691307031)) (node (lf 14698496154) (lf 7010483398720960593928) (lf 14698496154) (lf 14698496154)) (node (lf 3260675) (lf 8191210140623480274976) (lf 3260675) (lf 3260675))) (node (node (lf 33537319477275) (lf 8043600157037493141532) (lf 33537319477275) (lf 33537319477275)) (node (lf 860289795624386718) (lf 8855473083357955145782) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15638241507) (lf 7674512144379207122956) (lf 15638241507) (lf 15638241507)) (node (lf 3473717) (lf 7969903263730184568880) (lf 3473717) (lf 3473717))) (node (node (lf 15369412781) (lf 9150395800859894513704) (lf 15369412781) (lf 15369412781)) (node (lf 51132727140427) (lf 136354743648356) (lf 51132727140427) (lf 51132727140427)) (node (lf 1925227) (lf 7010438369321756573716) (lf 1925227) (lf 1925227)) (lf 3359079))) (node (node (node (lf 647179) (lf 1117015860944044043) (lf 647179) (lf 647179)) (node (lf 12819243183) (lf 8412670155297269645356) (lf 12819243183) (lf 12819243183)) (node (lf 16577716441) (lf 8855473108646722584676) (lf 16577716441) (lf 16577716441)) (node (lf 13651122103079349665842) (lf 8781541974282720559126) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 100066162573463) (lf 8412670144302153367576) (lf 100066162573463) (lf 100066162573463)) (node (lf 8120623145) (lf 9150593965840568942644) (lf 8120623145) (lf 8120623145)) (node (lf 6376087631) (lf 6494019600652427411464) (lf 6376087631) (lf 6376087631)) (node (lf 3260687) (lf 8781623044573571514400) (lf 3260687) (lf 3260687))) (node (node (lf 86321998758028) (lf 126454307012636) (lf 86321998758028) (lf 86321998758028)) (node (lf 125908377247941) (lf 8043735281518988918842) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805324288167) (lf 7010456379322219577356) (lf 135805324288167) (lf 135805324288167)) (node (lf 3350935) (lf 8781541996272953114686) (lf 3350935) (lf 3350935))) (node (node (lf 100067236446375) (lf 128654135607336) (lf 100067236446375) (lf 100067236446375)) (node (lf 114362968260748) (lf 8486484170782192386124) (lf 114362968260748) (lf 114362968260748)) (node (lf 1071985919098699946) (lf 7305631310497920057364) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3539313))) (node (node (node (lf 5435957261) (lf 92369177608216) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914795094032) (lf 8634103141776224976940) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526963769429) (lf 936845487368699952) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130791) (lf 8560036932408750424090) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972893705) (lf 9150620972045170425880) (lf 5972893705) (lf 5972893705)) (node (lf 11584834534455804051498) (lf 125356540198966) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12986944728738600517712) (lf 7674701293364533772296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440925) (lf 7969876236634862157862) (lf 3440925) (lf 3440925))) (node (node (lf 14966595743) (lf 8855392004271011168284) (lf 14966595743) (lf 14966595743)) (node (lf 5973270537) (lf 8855491099955487916090) (lf 5973270537) (lf 5973270537)) (node (lf 7047274597) (lf 7969741114352389636108) (lf 7047274597) (lf 7047274597)) (node (lf 3391821) (lf 8560199085085080240196) (lf 3391821) (lf 3391821))) (node (node (lf 15637749927) (lf 8855446054063609479208) (lf 15637749927) (lf 15637749927)) (node (lf 14966989007) (lf 8855491109851092566092) (lf 14966989007) (lf 14966989007)) (node (lf 7449960527) (lf 8191237155624174780436) (lf 7449960527) (lf 7449960527)) (lf 3375485))))) (node (node (node (node (node (lf 155659) (lf 3506557) (lf 155659) (lf 155659)) (node (lf 15637815465) (lf 8855473075661373751336) (lf 15637815465) (lf 15637815465)) (node (lf 14966972615) (lf 8486484175180238897236) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058031) (lf 7969930269934786052116) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5436088337) (lf 8855193843688383250456) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833321) (lf 9150620983040286703660) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120967257) (lf 5682227753418909384712) (lf 8120967257) (lf 8120967257)) (node (lf 2023607) (lf 8560054946807259938842) (lf 2023607) (lf 2023607))) (node (node (lf 119307817394327) (lf 92369446043676) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015911276699) (lf 7822338321638029361206) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321433) (lf 7453367386077380771848) (lf 15101321433) (lf 15101321433)) (node (lf 3211553) (lf 7969930279830390702118) (lf 3211553) (lf 3211553))) (node (node (lf 14966579351) (lf 9150566931048665137180) (lf 14966579351) (lf 14966579351)) (node (lf 7047159877) (lf 123158993305676) (lf 7047159877) (lf 7047159877)) (node (lf 8121032807) (lf 7305703363693911605260) (lf 8121032807) (lf 8121032807)) (node (lf 3391829) (lf 8191327254005001420868) (lf 3391829) (lf 3391829)))) (node (node (node (lf 92919001391241) (lf 11543085067) (lf 92919001391241) (lf 92919001391241)) (node (lf 1053944579064430763) (lf 8264961094718503436332) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 132506252353741) (lf 9150639019429028773972) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722499121) (lf 7969741119849947774998) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1812127763) (lf 9150395792063801491480) (lf 1812127763) (lf 1812127763)) (node (lf 102266796671155) (lf 126455917625396) (lf 102266796671155) (lf 102266796671155)) (node (lf 51133398212635) (lf 7010438362724686807048) (lf 51133398212635) (lf 51133398212635)) (node (lf 7449862207) (lf 7010555469509138186272) (lf 7449862207) (lf 7449862207))) (node (node (lf 102815008792731) (lf 7527082315773431414812) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 8855419040162426601526) (lf 4228341807) (lf 4228341807)) (node (lf 15772459235) (lf 8781695088973470040072) (lf 15772459235) (lf 15772459235)) (node (lf 3457325) (lf 7231979457584931782704) (lf 3457325) (lf 3457325))) (node (node (lf 725166411895472272) (lf 7527046293573482151976) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 120410416455883) (lf 128657491050586) (lf 120410416455883) (lf 120410416455883)) (node (lf 132506789404841) (lf 7674755338759085572108) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375457) (lf 8781695128555888640080) (lf 3375457) (lf 3375457)))) (node (node (node (lf 112710479126669) (lf 15435874315) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 131952938975276) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726248130400632900) (lf 8486529217773582450784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367650955440) (lf 8560145016600784257046) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 954862087519273109) (lf 125354526933016) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 105015642742935) (lf 8634031088580233429044) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869853) (lf 8560009900915381501960) (lf 6241869853) (lf 6241869853)) (node (lf 3178761) (lf 7969876233336327274528) (lf 3178761) (lf 3178761))) (node (node (lf 33537050976269) (lf 7822257242551085383708) (lf 33537050976269) (lf 33537050976269)) (node (lf 1859783) (lf 112162668904506) (lf 1859783) (lf 1859783)) (node (lf 61029942616135) (lf 6272568601973985820684) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277113) (lf 8560262124484747264048) (lf 3277113) (lf 3277113))) (node (node (lf 1368103) (lf 102265856147496) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 136355146301546) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164705535475754) (lf 8781325800401094754324) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3391851))) (node (node (node (lf 1302673) (lf 6715317487938654404632) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 8265123224305089069100) (lf 12819226791) (lf 12819226791)) (node (lf 16577716423) (lf 8855491124144743727206) (lf 16577716423) (lf 16577716423)) (node (lf 991349) (lf 8191327228716233981974) (lf 991349) (lf 991349))) (node (node (lf 2214797335) (lf 8855419023669752184856) (lf 2214797335) (lf 2214797335)) (node (lf 8120508441) (lf 8855473082258443518004) (lf 8120508441) (lf 8120508441)) (node (lf 15101321375) (lf 7010555456314998652936) (lf 15101321375) (lf 15101321375)) (node (lf 3227925) (lf 7453277330577507614758) (lf 3227925) (lf 3227925))) (node (node (lf 4228128799) (lf 8265060165114212745244) (lf 4228128799) (lf 4228128799)) (node (lf 1695943) (lf 9150539925943575281722) (lf 1695943) (lf 1695943)) (node (lf 135805726941351) (lf 8191048000041778364428) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293511) (lf 8560226103384309628990) (lf 3293511) (lf 3293511))) (node (node (lf 1384489) (lf 8855355982071061905448) (lf 1384489) (lf 1384489)) (node (lf 5436465223) (lf 8486511192379956658252) (lf 5436465223) (lf 5436465223)) (node (lf 7584194661) (lf 8781370836397368541204) (lf 7584194661) (lf 7584194661)) (lf 3506547)))) (node (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 6715425585324827770924) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 8486511196778003169364) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796782) (lf 8191327227616722354196) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10805715085) (lf 94568200896536) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328744) (lf 100067638165556) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 15101272277) (lf 7231754255613330292744) (lf 15101272277) (lf 15101272277)) (node (lf 13872496543863466164312) (lf 7231979445490303877146) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 119307280490633) (lf 8412471988117571960860) (lf 119307280490633) (lf 119307280490633)) (node (lf 104466155454618) (lf 8633995060882726027318) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101272273) (lf 8560172030501967134728) (lf 15101272273) (lf 15101272273)) (node (lf 3326241) (lf 8781623047872106397734) (lf 3326241) (lf 3326241))) (node (node (lf 10625473221738958618640) (lf 8855446047466539712540) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5973352457) (lf 131955086458956) (lf 5973352457) (lf 5973352457)) (node (lf 7584161893) (lf 7231979437793722482700) (lf 7584161893) (lf 7584161893)) (node (lf 3539285) (lf 8781695121958818873412) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11275534473) (lf 12214255623) (lf 11275534473) (lf 11275534473)) (node (lf 33538393350187) (lf 102266124582956) (lf 33538393350187) (lf 33538393350187)) (node (lf 1080987069898670284) (lf 8855446081551400173658) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13577312605488510795824) (lf 7010555464011580047382) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46731190542357) (lf 8264961083723387158552) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074901) (lf 7822338320538517733428) (lf 4094074901) (lf 4094074901)) (node (lf 12765570287955625000986) (lf 7969669054559328321544) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 210014103650366) (lf 7969786161343779700768) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 102265185861787) (lf 8412526031313100505116) (lf 102265185861787) (lf 102265185861787)) (node (lf 105015911309487) (lf 8855446061760190873654) (lf 105015911309487) (lf 105015911309487)) (node (lf 1925347) (lf 6124985642184786214924) (lf 1925347) (lf 1925347)) (node (lf 3211569) (lf 8560145030894435418160) (lf 3211569) (lf 3211569))) (node (node (lf 1008894837687255184) (lf 9150359772062875484200) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 129207314784459) (lf 126458870415456) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835899561) (lf 7969930265536739541004) (lf 136904835899561) (lf 136904835899561)) (lf 3514795))) (node (node (node (lf 112160656195725) (lf 16643981319) (lf 112160656195725) (lf 112160656195725)) (node (lf 4228243499) (lf 8265060173910305767468) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 8634112177562782056544) (lf 119311307415701) (lf 119311307415701)) (node (lf 958515) (lf 7674728322658879438870) (lf 958515) (lf 958515))) (node (node (lf 10256524826167014998022) (lf 136349643374616) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1107989974220161174) (lf 8412697181293080428596) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6241820749) (lf 7231871349203642138632) (lf 6241820749) (lf 6241820749)) (node (lf 3178765) (lf 7969885240535582031904) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736230924) (lf 8855274910680699322396) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5704884293) (lf 125356808634426) (lf 5704884293) (lf 5704884293)) (node (lf 108203214782563847118798918) (lf 7674521151578461880332) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440955) (lf 7674728344649111994430) (lf 3440955) (lf 3440955))) (node (node (lf 88859811084653856798556166) (lf 9150422822457658785832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114897932) (lf 8412670172889455689804) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407411962027) (lf 7305604288900155785236) (lf 131407411962027) (lf 131407411962027)) (lf 3285391))) (node (node (node (lf 1695903) (lf 8043483061248158040088) (lf 1695903) (lf 1695903)) (node (lf 1450033) (lf 9150566939844758159404) (lf 1450033) (lf 1450033)) (node (lf 135254830153926) (lf 666609718516678668) (lf 135254830153926) (lf 135254830153926)) (node (lf 2023543) (lf 8781695096670051434518) (lf 2023543) (lf 2023543))) (node (node (lf 18143619751945) (lf 8855446045267516456984) (lf 18143619751945) (lf 18143619751945)) (node (lf 11511308763640348606488) (lf 9150666023434607001652) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 1843297) (lf 7674638242969750470664) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 7231979452087373643814) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 8855355975473992138780) (lf 6375596059) (lf 6375596059)) (node (lf 5973270597) (lf 9150593969139103825978) (lf 5973270597) (lf 5973270597)) (node (lf 8781695141208057757862) (lf 7231844329804901122060) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457353) (lf 8781623061066245931070) (lf 3457353) (lf 3457353))) (node (node (lf 2751782921) (lf 8486457129393218813992) (lf 2751782921) (lf 2751782921)) (node (lf 6375989323) (lf 8486529206778466173004) (lf 6375989323) (lf 6375989323)) (node (lf 7315693613) (lf 7010555462912068419604) (lf 7315693613) (lf 7315693613)) (lf 3424633)))) (node (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 8412526040109193527340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223437) (lf 8486529211176512684116) (lf 6510223437) (lf 6510223437)) (node (lf 1076488969238724782) (lf 7010483406417541988374) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11879456905) (lf 8264916047727113371672) (lf 11879456905) (lf 11879456905)) (node (lf 1080961228892078224) (lf 8412553066105004310580) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 15101272217) (lf 5682263782215928414216) (lf 15101272217) (lf 15101272217)) (node (lf 16712016089) (lf 8560172040397571784730) (lf 16712016089) (lf 16712016089))) (node (node (lf 972865490711134356) (lf 94568469331996) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4094124077) (lf 8265096208204882935862) (lf 4094124077) (lf 4094124077)) (node (lf 1013431976446263456) (lf 7674755336560062316552) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227943) (lf 8560145027595900534826) (lf 3227943) (lf 3227943))) (node (node (lf 10625756950164884619280) (lf 8855464061865049227292) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12101532535098593280008) (lf 125358553464916) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 7047258153) (lf 8560145011103226118156) (lf 7047258153) (lf 7047258153)) (node (lf 3473755) (lf 8560262136579375169606) (lf 3473755) (lf 3473755)))) (node (node (node (lf 614411) (lf 1053944574500093963) (lf 614411) (lf 614411)) (node (lf 11068532865973856059404) (lf 9150422824656682041388) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1080987069898670224) (lf 8855464095949909688410) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192074417) (lf 7969786155846221561878) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99516339658901) (lf 9150404799263056248856) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 8486421107193269551156) (lf 1499191) (lf 1499191)) (node (lf 14899962058) (lf 7674539163777948139528) (lf 14899962058) (lf 14899962058)) (node (lf 16644964576) (lf 7305766425083811184672) (lf 16644964576) (lf 16644964576))) (node (node (lf 1286173) (lf 100066027552796) (lf 1286173) (lf 1286173)) (node (lf 105015844192414) (lf 8855464076158700388406) (lf 105015844192414) (lf 105015844192414)) (node (lf 13134604255219359170628) (lf 7231790286609372577804) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3375413) (lf 7674737344151785357360) (lf 3375413) (lf 3375413))) (node (node (lf 12148121769) (lf 8043591156435308150824) (lf 12148121769) (lf 12148121769)) (node (lf 1053962173398221003) (lf 126459138850916) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1117020816129425576) (lf 8560262104693537964044) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424613))) (node (node (node (lf 647185) (lf 1053965465221333003) (lf 647185) (lf 647185)) (node (lf 7449600047) (lf 9150503889449974857772) (lf 7449600047) (lf 7449600047)) (node (lf 14295793812) (lf 9150639026026098540640) (lf 14295793812) (lf 14295793812)) (node (lf 811091) (lf 7674737329858134196246) (lf 811091) (lf 811091))) (node (node (lf 10671562903) (lf 8855355973274968883224) (lf 10671562903) (lf 10671562903)) (node (lf 3691421721) (lf 8412724202890844700724) (lf 3691421721) (lf 3691421721)) (node (lf 6510338139) (lf 7969741112153366380552) (lf 6510338139) (lf 6510338139)) (node (lf 3293453) (lf 8560226086891635212320) (lf 3293453) (lf 3293453))) (node (node (lf 720662262378037388) (lf 119857237147676) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295867589) (lf 136351925076026) (lf 14295867589) (lf 14295867589)) (node (lf 135805726957799) (lf 6125012663782550487052) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244351) (lf 7674737351848366751806) (lf 3244351) (lf 3244351))) (node (node (lf 127005338443943) (lf 123156577386536) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724033677) (lf 9150539935839179931724) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857656139946) (lf 6493974571253223391252) (lf 130857656139946) (lf 130857656139946)) (lf 3457393))) (node (node (node (lf 1140957193) (lf 8855139800492854706200) (lf 1140957193) (lf 1140957193)) (node (lf 11215841098488869093392) (lf 8855446056262632734764) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135254830006422) (lf 1071944680097038368) (lf 135254830006422) (lf 135254830006422)) (node (lf 974951) (lf 7305631313796454940698) (lf 974951) (lf 974951))) (node (node (lf 5972893717) (lf 9150611964845915668504) (lf 5972893717) (lf 5972893717)) (node (lf 34638576115755) (lf 116560447045686) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690018337) (lf 8781442887394336833544) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244315) (lf 8781505954281794551846) (lf 3244315) (lf 3244315))) (node (node (lf 10805829787) (lf 8412670146501176623132) (lf 10805829787) (lf 10805829787)) (node (lf 7047094343) (lf 9150611983537613340730) (lf 7047094343) (lf 7047094343)) (node (lf 1908841) (lf 8781370831999322030092) (lf 1908841) (lf 1908841)) (node (lf 3244363) (lf 8560181070686570725444) (lf 3244363) (lf 3244363))) (node (node (lf 7046766601) (lf 8855419032465845207080) (lf 7046766601) (lf 7046766601)) (node (lf 7449862223) (lf 8634112166567665778764) (lf 7449862223) (lf 7449862223)) (node (lf 7584211051) (lf 8560081965106489327636) (lf 7584211051) (lf 7584211051)) (lf 3539321)))) (node (node (node (node (lf 581639) (lf 10469212171) (lf 581639) (lf 581639)) (node (lf 129205167038635) (lf 100067101294636) (lf 129205167038635) (lf 129205167038635)) (node (lf 6510223377) (lf 8634112170965712289876) (lf 6510223377) (lf 6510223377)) (node (lf 62129856913457) (lf 7969714098252183502870) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14027202705) (lf 7822230218754297856024) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 116560312827956) (lf 3959873587) (lf 3959873587)) (node (lf 136903762026649) (lf 7969660047360073564168) (lf 136903762026649) (lf 136903762026649)) (node (lf 893021) (lf 8781650062872800903194) (lf 893021) (lf 893021))) (node (node (lf 1269787) (lf 8855211860285916020764) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 8855392018564662329398) (lf 4094009373) (lf 4094009373)) (node (lf 6778806307) (lf 8781587002582412951560) (lf 6778806307) (lf 6778806307)) (node (lf 3260715) (lf 8560181056392919564330) (lf 3260715) (lf 3260715))) (node (node (lf 88521223381137) (lf 9150620974244193681436) (lf 88521223381137) (lf 88521223381137)) (node (lf 12175256455500821782538) (lf 136353669906516) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 132506789404901) (lf 7453376395475658784780) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277151) (lf 8560226109981379395658) (lf 3277151) (lf 3277151)))) (node (node (node (lf 81000833945388945089052676) (lf 14630469643) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686285) (lf 123156845821996) (lf 11879686285) (lf 11879686285)) (node (lf 1744981) (lf 9150621008329054142554) (lf 1744981) (lf 1744981)) (node (lf 16175145169) (lf 7231979443291280621590) (lf 16175145169) (lf 16175145169))) (node (node (lf 98966516727957) (lf 112160387203096) (lf 98966516727957) (lf 98966516727957)) (node (lf 7986405415) (lf 8043735278220454035508) (lf 7986405415) (lf 7986405415)) (node (lf 122060489179290) (lf 7231844327605877866504) (lf 122060489179290) (lf 122060489179290)) (node (lf 3318163) (lf 8560145022098342395936) (lf 3318163) (lf 3318163))) (node (node (lf 15944730714125) (lf 8264961085922410414108) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630405) (lf 9150620988537844842550) (lf 1630405) (lf 1630405)) (node (lf 15369789637) (lf 7969660049559096819724) (lf 15369789637) (lf 15369789637)) (node (lf 3506485) (lf 8560199074089963962416) (lf 3506485) (lf 3506485))) (node (node (lf 12081004712) (lf 100066832859176) (lf 12081004712) (lf 12081004712)) (node (lf 44535388921869) (lf 128658296356966) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030211084387) (lf 7231799298206673846292) (lf 61030211084387) (lf 61030211084387)) (lf 3408231))) (node (node (node (lf 385055) (lf 1053967664244621323) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 8486457131592242069548) (lf 16040468655) (lf 16040468655)) (node (lf 14967054487) (lf 9150621013826612281444) (lf 14967054487) (lf 14967054487)) (node (lf 2023651) (lf 7674755344256643710998) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 8486457120597125791768) (lf 1253401) (lf 1253401)) (node (lf 8120623129) (lf 8634103146174271488052) (lf 8120623129) (lf 8120623129)) (node (lf 12913153249393756454942) (lf 7674611221371986198536) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293455) (lf 8560289137286418513952) (lf 3293455) (lf 3293455))) (node (node (lf 87971467526284) (lf 128653330300956) (lf 87971467526284) (lf 87971467526284)) (node (lf 125358554316997) (lf 8265096210403906191418) (lf 125358554316997) (lf 125358554316997)) (node (lf 128108608413863) (lf 7231817308207136849932) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 7969903271426765963326) (lf 3547567) (lf 3547567))) (node (node (lf 126455515512999) (lf 131952670539816) (lf 126455515512999) (lf 126455515512999)) (node (lf 112713499443340) (lf 8634058123372137234508) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584194667) (lf 7674566191972782178324) (lf 7584194667) (lf 7584194667)) (lf 3359091))) (node (node (node (lf 2214731785) (lf 8264898033328603856920) (lf 2214731785) (lf 2214731785)) (node (lf 97318524526761) (lf 8855464070661142249516) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287332377) (lf 1044949470611832912) (lf 53332287332377) (lf 53332287332377)) (node (lf 2040055) (lf 6494019610548032061466) (lf 2040055) (lf 2040055))) (node (node (lf 88520954929301) (lf 8855491081263790243864) (lf 88520954929301) (lf 88520954929301)) (node (lf 11584834534455804051482) (lf 126456051843126) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12986944728738600517664) (lf 7969849198544423469064) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3473693) (lf 7674737338654227218470) (lf 3473693) (lf 3473693))) (node (node (lf 10671579287) (lf 9150539909450900865052) (lf 10671579287) (lf 10671579287)) (node (lf 7047012361) (lf 9150639005135377612858) (lf 7047012361) (lf 7047012361)) (node (lf 57731273498665) (lf 7010528436916257636364) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440973) (lf 7969930296323065118788) (lf 3440973) (lf 3440973))) (node (node (lf 97318121824393) (lf 9150593959243499175976) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040730831) (lf 9150639015030982262860) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090855) (lf 8560172037099036901396) (lf 132507192090855) (lf 132507192090855)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p43053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f643e547bd8fb21f0a3c0c7d90f011dbe3ec876e8f731f643dc46bd901a1af23d2c80d0f891e8e40687bc8ebb1d743d247498f461d223cfc7cf0f3d1d1e3e787468e171f3c38546a590121a923fec8070d491f9e3ff86a48fcb1ff435247df900a1a92388c8030d4919763f3865c8dc71f9432e46bd8fbe19720dac7110369022e371808a801b1af4006509980fe006484c416d85f605b4127832ca1c700748715069814e006c834510981323f5a7f5c09d1fd5441e04c8fdea20b0234015510384d6428a84cd099004944060bc80ff01b943fe0d086b6a1fb0ae445447278fb21c9a85ec5270bb541ee124808504ed415615c9054843300d40b682fb0432048a38ed07b0e391be685e818e84331be410c50bb897a13b237cd0bb0df1434604e84328eb71e8c3ad505584a600740b690d10e2e415287bc1e921ed43ee0b590f9857a1c6a38bc7170fd21d5a87bc1ef19d91de63ae8778a1eb0af40f489be81c3028c07080cc8957025c01644a78956129c7e450f3812a00aa36ec5832025019636e8064a1e30b745ab50ef813e43b61fd8072a1d7027c841c3fd00e501068418040a1d3040401450e7a17a065a872c01901f207bc0128005039941c68388064a1c7093482a50e1813e437a3fdc7610eeb1fec3ba50df84b201ca839c28900e5282e0329073019d281e50385fb1415437612d8072a1b305b401990d8a1b70b0438d50d9814e0b0484a50d780d60a52370c6e100c9435600c80e5019d434e2e183a2a17f039485f46d98db20192849c0650db21fe48495057a0ae073a3f0c8010fc21972868c2fb0659417e072807f03d6091c38dc01920fa1e8c38d81cd0016001482f507d80321b34378907ca0e341c40e847598f9e1d62148c643052141860329061032d433e116828c8def41d437b50cd80e210da3b4c75d0ed1420e8418064a19708f40df5099a132063a864c6c90da5431e12e8338a18b30cc1ce8bee842b00d410a50c3862a2d4a860c80f0e9b20043a650bf803201fc0b2818f019a42f683a8708a1771f3c38f50b9812208fc02650b7a16e02b4058897aa16f23840598874a16b1a943f688010ffd42ce083846ea163019c01450af84b60772856c80f0f2720043c947ef8fe21fba36fc6df00c91e1e4008786a157061416850a983020cf2853c29f064a0bfa405c80d1016410a852c105005d428e1ff8072a143102c276509f811a013284ec0670099426e3f48716a1331c24364c7e90d91425e072818ea12b006c032907301a5424e396827c8e9720343a55091813a14440d6505186820f82368c7fb0da109e682882789f9319743528fc90fbd423e84486aca11b199c845d04321131a947e4880aa10f3edc3d950858ff61c72838d0710e2d1bb600e86eca1071b643fc86ce8db71b6c03247638fd21d8a840c4ed08dd41fe38d87a30ecd1bb60d881ce8d77084c5bc46b9803602040f980e900ca1b6436d86b90d761b1c376907d804a000c066506da0da019283dc7fb0e5d41e61fc8072a0ef41cc032506fa0de019283ac7e90dd941ce37690718fd21b6a837c6dd1ffe0332836c6df0e6b09ec35fc6bf0e691ba63fc86e8a09f0094032904f0d8d41ae3e786f8a0d305ac06647138ff21c4a37ac7fb0de9419e01a8245010a418a832c01d03d207340c787130ff21c12831c18f00ca418682787048ddf1bbc3e78718a0bf0334012905d8dd21fe436346e58ff61b9282dc6bf0e35416640787c790021f1a82bc71b00ca1afc36f505583620732829c27720a30194396904f8ff21b62826c26703b9412e13381de8faf204c31686c38d861f5a362c6710d561b067dc868e866f202c40886c50d821f443e0862d03d2154219ac33700da0cd2808c487083a1664808504981b20b42823c04707c1411633985870d1d410e33886aca083067c0af473990021ce281fc0b7205940f604e81aaa05b0a8415a45018d4a140481687fea077124481a50398cf21ab281bc0b7206540d605e8452a0670a8c15a503189fa40be3c3902d90021ea2815c4931fef02e4229473b8d4a3fdc39d5029854602ec15a47e38fc619723c4c7f10f11409e3cc87af0ea540963c28791901a1e42811c791101a1faa810c09b0519407e1128310a03b1fc439d501b84ca089280cc2630445405e1308224a02b0ebc1ec50138d5218ac405880d0fa14046347843989fa1fbc3f887aa885f10bc0358438a01f0c3c18982630449403604b82050051402e104802ea013402468d83771a2540268018d1d06f63442803c7130ff21cb2802c06700d613b2801c38d06ea3452800c7651fff1f3c3774ffd8bce3fee334853b1ff31a943db8ff78fe2200a7fac40b00e53fce32f84729fe319f434c4fef868603147f6c2b30cc906be04a8111005506a60d7806703513fae2858fe987fa10da7f3c2951fcb01b40d54fe38b7616d433e86649fc3025c102802c9fbf08240164fdd84be18527edc3fd086e019c2764fd9867e11c27ebc3fb086d3f5604c802c9fa705f42858fd187fa13b27e7c09900553f36262839d0bc612b47e5c6a50f223f2640687fc9f8f09941134fc58bc60e742e44fc38fda1ed640087b49f831a9439387d910093efe262839d09653ef62b48fb29f7713042574fb98fd63ede406880a9f6b0c7c5234fb384c207927d8c5e909960f22347c6670d1d3ebe20c841d17d9) (q (ReplayFast.packedGroup 6 0x111a85ac6672169372e6e581451ab9490e09c813b1a6935d609f8d74a48309840ef505da0ba033291fc25b03f2077a91ec0d908a248ee19f8474a47317942fd877d101e48a291bc5e504261f943a582fc8ff707f40ef43a387da1f3c3fd83a2a46b0fc42a687cea467029c50552319d6a04ec747522f806e0fbc36c522d84a605d436d4ec980f602146444ec79d8e13d427d8ec89d8f3e1c27c8ec6a4570604184812ea45319dc3555227813605ec0395225813605f403952218c860fec2194eeb84b208ec1114cf5a44233d40f78eeaa4470254014522183ea07a40f98cd8a43f179c8f9480b90161faa90ec467227d486e2479034a433147429c52178c5a485636187f281d734fc0758d28a42702740478d3ca1930e3c1c28e50807b432401e52118f5a1ff2907c26300e548361838334a417028c0538d2a9417006c50552098a5a481e3428664a40b01ac03486128e3b091413b871d042941de0b2907701a1480e2e392018642083c18651ff8f3220543cb87c30bee171432886a8a3fb0ce4183912a852f0244028428f852e01a414745fd842617dc78c44dd89ba17f435451fb8096057a8fccfb70d5147de3598aa2a3eb0aec71351f38a3614d28f8c55123df1e8c3d951ed8a3647ae3da8534a3d313fc8f3c7ad102947963c48810a3c702dc15a51e18bee1aaa8efc7c3234d4776131833aa3b719a43ef51d98a66475e3d787c8a3ab472c22651d3a33e0f328e8c3d3085d473e3ef86c30c6147360498050a3971e343fe51c989ae130427f51c7875e451a8b7c5e122dd47163c387b50a66195c22351a78bbe469a8c0c04b2301470e095815ca36f19c429383af096e46dc2ea51c18be61aa22e4c7e50f4a17228dfc0d9237b1a1c23b51bb854246aa8dcc687059d46de2f984d50d5146d63ef91b38f86172a8d8c35d08b146be09591ad875e12f28d5c68701b20b3a8d4c21f0625469e2fb85c8a34b149c2ea51a3875e12da8d0c7010ff9467e3d2877aa33b1ea427e519b8d0e03642498472a33304ac25c519789ae12c28cad167232710ec8c8c795231f1e24224518d84c60ce28c5c41b231317a41e551878f4a1f928c2c40f09f9460e23e8449088e02a41a6918182be0f840c5840f0a0545fe01b80350bbe1722839c28120e5459e26191668347068c0cd8072a2fb02cc0a6517b843e175a8bcc7e5053a1d2c18050b5a16a1a3a8bbc21f061945d610f917385460c328b8c29d060145ae01b803122d545be01b803522d145b63f787c8a2d7106c1e5442d87fa10b403951698a3a172a181c29f064a0c0a8b3c43b096542a6131830921511d9e00e87670ec6416c36d91658012073a8b1c03707e21b628b0c08f00e51b8e2a887bd0dc5414682883b6a25b02748964f2d82ea05cc7174e399e5a05c471c4d838496095c6c1515f9e8a09247b4500182fa0274841436580360d9480080d2a2bb005400d807922b203848adc6e90d9d45660a2803ca2af092419651558a5617528a9c2490dbe1d6c1964d9f9b5a15346cf515189d212da8a7c17f025d0a4610382908da30aec0664191807a1b440c8514d854604ba105c0970415452e33291498a5207128a3c4e1096d451606e845f0239450e0bb8151025d15960bd81ac8ac315842b28664a2830974149513f868e199289ec3ff0c2944ee0bd83388417082c016473b8e760ac289cc18500e544de0c380dca26b149c2a1513384be0a32898c28d225f01c4218512d8a1606aa895c33922530cec15283128dab1b5401e46e783121b9a893c6150c2614ac2ed51038c0201ca383c18522051b463688706a24b1e041e45123899e1a927fac40b222d1b9e1358ff48da700f405a86e70da5448615e9068a23f14f4332511d853a0bf2199c2b70665446e0678fff001944661fd8430a22f09ac30a51158d7e09f2889c62104f944460c280dca21f09ac19c510d9ff214e2885c08d00591b5636a870b031d439604983d700a143660798024a1ab0d0c33250d3804a4174834507184d60cea832c095021600a282fc0f92131415e3fe87ad09f9402617885811001400e04e84309fcf10641e48fb58f061ff27d8d09b21c52036072906885a71a1c1664219814a0862165c2cb0cc20b4a38fc71f0eb20cb2404c08520c901060188040900f007482b4805803a41c2401c07f21c9086612782189003092413e47ff806e434a3fcc25321b10d961f783648fe315dc80447e981363f9a070c16501c11f9e0b290d48fc7059482f47d9871e400a012c019004914de33485368a7319a429c41238066048a0e6c01d0399085e01a8216824b00cc092403d806200f21d0c03707411f3e00f836483a700740e941cf803a073a0e8c01d03a1034e00d80d2819f006c06740d180360342066c01b01990e7e01b839e807f00c401f40438062010a3e5c41b1f610ac633682b0889b19ac226444b8cd6112a224c66b08910e8e01b83a2888f19ac22347c59f6a258229dc6690a7514ce33485328a6b19a429a47c18fe21f8a3dbc7f10f811db63f8876c8f5f1fc43db477d90021f9a3b9c8010ef91c8e40087228e8b1fa43a246e78fd21b9a36cc7f90db11d7e3fc877281171d7c04547558ebe1d523a0c75f0e811cae3af872a8e071d7c38147ad8f5e1eb23ccc7af0f311e363d7878c8f071ebc3c147718f5e1dc2380c7af0e0106d63ec81b48f87) (ReplayFast.packedGroup 6 0x17ec573536b862a45e29b4c51d23694d9e18a831d1289499e335831d0166499a9b2c2d916014d8e63685e718c53e0613286129d8f24945498aab0632461a704c4791c1213d427d8ec7088a378a704ce091f0213dc76253618b96196428e8301152d4d7e55485e115494cfe2c68aaaa66b2bbc5769187a30e469a704c4451c1213dc6ef4adfa66a2b7c2ef8ae0a66b179c2f08aeaa61705dc0d552a589a64a920c8c079032145160c39144a1f707bc87d51f18af247c2982c677261543e60f790f8a5570d4495551138112444a916c01d2459345e2498d1686cb05cc1b253038bc24cfa86cc40f2669004600890d8a5fb0dfc97e52c1a6064c12930c4c324c14ace2fb92b2a44f178496051ff8bbe47fa910c09f2441465e12e92268523027c1485159802a4562368c1710da13cb626091969c733cb471c516b8bd245aa400c08510011ffe1f687fea6bb07ec0df532983064ca298ec183263900fe00a803ea433178490c52998bbe4a62764c0811d91487e2bc921ea6ab0624838512d82fa44b2070c01b01c1406e18a93549b8b15546e245cf8b9e406a9adc26104454d4e9a98050a6b30d0422b53578cae12ca9aac033006a45c29a9c06904494d46205826500e54d3e18d8826a69b1984186534b854a0b329a4c6630ae14d1e151830ea15f07e48575345881606242765343862a22729a0c78708914cfe1aa9218a67b4cf499f85e90bce2fc299fd33d18c217b45fe533d8bbe178c2f08bf2a62b29842f58c249cf30c7418f8a1c9aeb4c546ba8e78992b2364263886c81ef03dc64a533b8b1e160c2cc8c5ea6731a1c89f5337812208fc149533586f24c4a97fc6850a4a15aa3f8d2ff0fe14c0604b82948fb34bfc68e87d91a454bfe98092fe807b308c1aa8bfa801f003c01e46ef8dde034237cc0e7014e04ec03c86f8a667081c11d854103814cc60c1812e8d8319c436086a8a65f1324996c47d216900f603b803d00494cae07c807f00491be60b286f90da14ca620184b509d94c9e29783ad0ba94b6e1a092d105424b6a307c1850675183630680710c1d47c628d921f0bf247c26e2c20104b6077a37bc6f70249327e64f80e91b894c962f68532a647130c21d8446a62f130c21d9316a643179c315531fa422140a98ec4b502614c6e15b90a8a633051436ac0790da94c5e3c38446a62b051409c8d64a6274c4c1c2838b1f294c4e7b983911eed00fe0a28079007d330665f8cc306da3302988c36d19594bf61bb92fca61f0b043f1530d8a4a150a985c5f90a9d4be697c8394a613198423b4a0b810207ac12386d914161b1c0018024a60f0dec1c38d04a60b4c147ba83931eed4c161c4838b1f2d4c0e1b9837f06fa3e22980c37d06f20dfc7d1523d8362201a376c24d0dd9345e343923c992734541b78d0e8783345c1e08c92a4bf130c92f4ec39d860de476252ffa5fe0e3c1c88f96a5ff3e4c1c98f948d7b1af43f547658eca1d8c7ff86db000e033a97ec3711a114bee28e85e10a694be63b887f4a5ef146c299457384a6436a2b7c5730cbe15ba73bcd2d02ca34a26b0cd611cee04fc6b84d61828a04e46b052f58dd20332979c6710d5148ce1d785d4996b012c1f04c9982d648ca64bcc891932321409d8c9699134bcc644813f19694bce0a28139190d4bc62f7853aa5df130484752ed81621132650c0ed19414bae0738c94a5d332840718c989b7703e407980e91b75034e0e986ef01a547e68fc87a6a5cf08ec14652e58a4a15c2971d2b12339455e0b39156a5c3091c40350f981d243e296fc22b25bb0a9418752db88a2030a96cc55f0ff54b5e304852b0ad54b5603580690c2d418e0b39062a5a7006c0b986dea5a30d2433252cf82e2034a1d3c3a722a14b3609a815aa5971f7c3e185c4a5931f0c3cb48a391464b2443980b112ed4b2605680b311b9228e451892f015e2b0a963c88b0076219a962c6730d1d4b0e3438664a56f17b495b52c186a64afe28e8532a57b036434392bb896e4ae61a28476a56f0d442c98532a56b05ec90752b38bbe135c95986570ca6171482c86a8a567135c2ef91ff25354ac62f384c908f6163c957c3532389110e32b84430a714a9618f92a4a55b0ebc1ef52ab8afa146c2f6853307924aa63c187baa54f0d042a152a58be200ec951c7df0f020f3a950c68708dd4a7e1d483dca53b0f842878450a3b3179c2fb851d23b2171294dc4c109ae12b294cc5f50a42171294bc0f901fa140a94ac04b04814a4e24e8452a5231ebc3ea528f890e4112946c5c31dd9392672482b91c554a2e33d85211f914a26264866b24e94a1e20c862aa50b146c3348fc8a5074a0c6a783bb1a914a0e1df83c11c9d4a0620d9056a4ff484427f51cba396498293ecfb70d5549ee19285fca4f3197493bc78d088d49d614f83251ce549ce2f986aaa4e31df4937c7ed24db19c4347473d8f721cf2935c0a902b949a62478452a4cf1a94381814ca4cb147429a52638b2214d2930c47f24bf10ec2245259864a496292ec39d0b951e3e3a0878ea4b7003c012525989aa40e292bc7df0d8618aa92ac7c30ea1494e3ef87b90a6549463e185c6a49f14943325243a30e171a91bd0890d5539ce18b92369b97372c6b6d2431bb204fc6b64dcb9b9639ca926c78d0891492e26b84aea4933a4c75d813b1b29491e36187dea31f463c3885245a396))) (q (ReplayFast.packedGroup 6 0x50ac1a28399178a26144fb852509022ea421d8b2f0fda1e1c2248447016602c41a688770a861a0c24b943d08e151062ba80d903b92cbe936857705b24bfc58149f78cda2ea4a0c8bc0930b27dc059898f130a11f426b93ef08761e543c987ef0f121ea49368447164f0e0c27e49f78cda27dc593843b090211243c2878d0f221fd49f7926d0aee0b6497f8b2e964f30bc23e8b2723231fb439c8787187b112432d82b0964f49b42bb82d925fe2c9a4fbc9f708765064628847d23224fba4fbcc2f187a11f42e687c90fde49b42c481b913ed50fe336820f07322f248c38bc6a87b15d406c85a303b950ee32f846ea83319dc2fd85cd28324eee3e183212775506621d85210cee17343e487cd0f821e6414c941922cd50e61cc820f027a384c9da8aa9286f461c55554358b321a3aa18c68f088e15dc1a68542a83f17e42c086c4a66b05fc0984aef95de2bb42ef9334a7b30b6458153c78cb20ac29dcc09d086d4e8e21d87c90f9a1e243cc941e8557384c09e83ab068a083c1cc9431286a4f6433693c7274619b49dc918712ae0aac4ad53c78cda4f1ca07c31d12c54f662ef93b527ba469c2fb87c90f86204c55686710d560c845528aa127b2147421d811f281d50d6555896127730c749dc5431978a2aa45cd939328622ee49c9866d0bce1634938943388f2121423888cb05b2036458054318cda4d8c6318c43134210ec059942f8e221e24a16c353089550ae20286128557469c338851d08761f2415587c0a8531e241578448a84f4a8458e4b2d890a23b416c847101b22cb2a12d4111885508e9f7843b08fa4642a10d2b3159d507e8b38141089146ce8d993eea83b19b4707895a9c270e94709541b8642506608f830ea82f16842929374a34346840a754158a3615e42f39252a32711ec8c993eea61b16849865413883a4c7aa08cfcb27dd503e3e08299061d50363e487890f6e112c224836f0a9d502e3e394098fa618aaa03c5212369500e20e862a95cb2b645758ac715a22b9426b93ef215a4fee33b85f90d514f1656492b3158146569f7843b08f646528efd3fb1849384e1d5813d068a083c1cc8f8106920d0406286b32806501c0e193c50cda477c9ba8e12a3bf19b42d491dea8070d041a483452806501e2a186970d2211baa01c34128062aa2a02c09f0529500e35980c51bf9500619882cea78b2a8c55592b315414dd633e856a9c274dd4709831d12ae4acc4b05397978a17e45df51dfa72e384c8ef5397a72e4e12709c66d1c1e4f148c38c3718ba265c26b85fb0166384a9ffc31d12ad4ff618e8960a7f717e460f53f993be0b5458153f78bee17ec62853f58bee17ec61053f38cfe11dc96882a501b94db62fb936c827b0e9409e53f197622f1c5cd87f1174d4fbe21d929aa0472a8454f8aa3155a1fc621d929b08fa408c93647d98fe21f629f4c43b27d2459a9f6cad115b22bb421d847d27d74a6c9f4d025088d4f9e2fd86c0a7b7258c4ae85fb0d894f0e1a991c50fd93e369f38c56827b0d041a4813d0a86378e11e93e2827b0eac7c68341068a08f409e8427a7b6086c03992b502f24c24187413d847a109c35880c50682086c1cc93db00e604f46fe820f27860cc46f153c38436083c96f8de39bc64f0a9f3c4d7188504f6358813d15514f86330830e827b0e6410793b5084e031409e53db88560f829b8d38526e1378e336831d1c1e4dea09ecaa1124a2a9455193db09ae383c09e81411bc54f7e16e89dc9f1b0eac08f8341069208f49ef93e127ca3e328cac0b323213e36358866d084e0d04107839907c218fc9d68f8d172e4e147074f8d88f646544ab896312b6135c2c983531f194656336831d0166383c8ca8ba2a7c34f7c1a0834927c24f962a193e38c7e0f829f0c427018a0d046fe47a78f221e9a6fec95f17622ee45cd8ba70166135c1a98dfca7bf047c1a08349041e0e6455483e127b618fc2a153dda70a4e0a9edd35f27b22a7a213c42720a14f665508aa522ce46ce28e91b30f2d4f5e4e382dd15e14f5623e844ca7a701b40d653b7a76e17329e8d18717394efe35a8c108b9b14842fd85cc8b7f16fc35445c995be383c9df85c8a79f103c1f053cd8f1a1fd493653cb9f6e4eca9e4c5f70d894f1e707918718c94f16707918718354f0e4b193c185b224da9dfc5f715c14ef63e193bb90261aaa9dcc66d272945e63368c1922f22d8a9dbc7c10f914ed6333866b15954ece2fc9228a76319b48c35375a75e477e9ba8e0f0fbe477c62553ada75a4ebe18e8958a75b2eb43368e0ea0ef006c83b53ab8b0217e436053a988f21a62763caab0bbe3b1a9d3c5e70d494d8635287df0eaa1f0c9b053a5a2da4b124f6c9ed05c630729d1d36f270a383c3ef91df18354e868eb8534a73f177c632539d85c6241a9cdcbc727330b8c4ee5397863a25844ad858f06a647629cace0f230e2eea9c9c31d12bd4e461a99218a71f19fc35b538d84ca08aa9c5c7ed0d1d250e16e8942a30f177c8c35389831a231a9c3ca93063224929c2ca9f063a25529c1cac3158e4e063348e0ea6ff163c913537d8b1e3ff29bdcbbd26f30b6457e537784c208aa8bcc5e722f14dd62ef85e118954dce19290a721821aaa9b8cb9b1c1e2e5a9b7c5df0bc2306a9b4cac312522a5456386690bc2147418c91b49c1f17849b44e079bc2381c27c8e0ea6db) (q (ReplayFast.packedGroup 6 0x252c9ab875122d23b1c8d382e5119945a617288c292970e644a58ec7234e0e643369168929719b44a58ba90d4245c45d1538385b22be2709d1b317452dce96f839916e62e745cf8b930d664acc5ca4b73a5be086c10783991c262dcc5d58ec7234e2f22709d2df055619b410d820f0732384c76391a722d34e545dd86a122d1384e336894b0d422ea45d191a70f8e1f4c2c78e12a6d310742cd862aa5bf4b7c5cd536785ca232a96fc2ab25be086c0258399174e2a545d882e511961d4602581a10ea2143c9b0c34119691d460ad87510a2d4d5e35b8b738436012c1ac8cb507f20d245b9854306161a4433252df974e2e6c1cc8ad31762461e3598bc6a30711342218446a2f30eac09e82ab04360d14107839916c645e48c1918726ae2e5c025820f0bc214742e587cd0f861e6440992df0d6a2e5296fc4d71e5a4bcc821811f0bf60c840ae815b17324b7c341910108ed4d5e02583991d8e2a548d986b51759461e3588b9f07323b1c8c391b38bc245a28c3c6b107322b4c35a8c4c95a710ec26b93ef0f2a1e4c3c487a908f62b4a8c1d181068a0b641728af9237e230a8c0c6b1175545e61d5813d174e2e6c35a804b07322b8485bca9517612b863588bc695a713fc224818b015247ea155c21b041e0aac5b18aa915422a7c1cc8ec7234e2aaa3a8c3f908521d4234ec1b90b710aae15586a10436083c1cc869d155242dc5698ae10f8e3b1c3e98ac315922b2c2c68e1295c3172c28e91a715c12b4e5678ad515a645c62c691a71c261e943e850b787321acc9e28aa11d8e172c28e8ad728422b82763c43b00960e643e487cd0f121e648b3811f02ba02a4225834d196a0fe45b94e138bee4764315834d081e32d26f1c30b0cc92dce0ae815b01860274577c19900e51a7615586a1041e1a7454f86b50d62012c1cc8aa112862b9654a8aa292872b8c8d98adc921f07642b7469d95a2250c56342ab84360d14107839905562d8ca15890f0d3a1acc9da94368d3b4f14335869d15ca505c35b4aeb8ca21a3a572c66b230e5064573490fa856012c1a2839915a22b1c575843b0cd6243c3598aef15ca32d421184290a2a01cc093815a95cb0d342408599279a111a487c90f282e2b925b1c35915db012c9f18adf8692150a487cad1121e2b1a56cc7ed0fea1e1c3d69182929f10dc2e4c09d02b50aae025820f07324e0c33582ab129e383c2e486b115c62a5454bc6b515ad2a5621d93ef0f2a1e4c3c487a92305260e3cc88150d51253e1cc820f0cd60aac21d821b0096250c56f87110fca1e243c8916727de047c56c815d02b602a40d1844b07f20d3465a494387321ac435a890f95da2b649f6847d27de508c1a6879301521ea48c04751824e01ca155cad11c1e2b3a09ec13d05561d3e9b39386892b2a4c090892485570eac09e938d26ee0d141078399055619b4487849513062a54498874f230e1d42488c4810d1d1d46336897d129e10ec14e8e13133a1494a0b85a30aea268c488868512851d3e33691870aee2a5c5aa812122e21d3c3a887530fde1f0c3cc9167185249b42e6847918422a66341846e952f15dca0b8a97024245c43a887530f861e648b385cd18412a5e5b28b79087602cc54c4a958cda383c8c38c1b132e2a545ba4983841e0e649d88ba89297383c8c38c36892b0eac09e82ab1296257c487866d068a083c1cc8983126215dc5a9812122e21d3c3a987ef0f32459c25984b1184a194c26b8c11092a42dc34782d908f2509a24ac49513db19fc2374983930604848b887530f32459c8bc8c24930719b45be8b6316e610ec05985e7285d252e1d58ba6921f19b49c69377068a083c1cc8983152e383c5d1890f16c225dc09091710ea21f0c2e68c170ade169c2d289ec921f260c54b8399041e19b47078ba3271a4ddc1a2843b1bc6252c14e8e13132615bc2d385a5121e0b8c4cc4e138a4219dc9db4de38732083c3368e0f152a2d3a54cc5210cee17eca0685cc952f083c1cc8ba7152e2d8c4bd812122e21d4c3cc8f2d277d2a5e5d3820f12be0e645a98a958242459c8139170855704f41d5820f07320aac4c18a97152a2afc4948ac7159204842ef8a990c9619342e592c909652a663f291b50f224d5a54bc3ab027a0aac4c1820f073219ac7638aa8930724c41a08de292630d24953469da30e2b4a155c20f07324da49af866b0fca1e441558e0f26c22a5c5678121125d0aae54c8ad1126204848b3413d8756083c1cc813d1c260aac4c1869d27094f1655f93c5158d1a7659693ab0d3a0c749c98957234e10ec3e4848128514f4621d847d27de50a43ca469da7561a7455491a70ce21f243f78789154210eca0c8aa70a4a1204a1853aba81e2ab2596d3fd1555260e09e820f073250e43368983165a461c5cd50b7a30e309a596c66d041e0e649e88c24930b125c2374983a87219b410d813d0756384c155942b041e0e64a1f8985230e0d141cc8983165a14949d58ba708762cbc3f68787089242dc341849708e206e4a2053ab868a50ca596d433174e10ec59687ed0f0e11248c8c0b312bd2cb64fb8bbe93072cb44c14b2f8b3249b2596c5250d0615ac2ba85a30cca0a940ee4983930610ec5968b2f089202cc4c6899b09ae4eaa597c7850f1a1e443fa93ef13ee313a596c47908fa2cb24c1c983185a30ec059847d232227de2c092c4930b) (ReplayFast.packedGroup 6 0x245aa39c1a10185053e352803b0e06053aa38cfc1046d51be01d87fd0f060f32a36c349068251ae2a185ad037d51a65ca84cd12a9051e1d5814692cb51a4a358965099625d2a35c4cd09a62f32a34c4cf099213444b34147a332051ca33d28f28bd518e4bf84d317ad517e5c184d312a94a3e26784d112a5051e35881469d8f2e7c6fecec7153d051e9478b9b1bfa46649478147270a2a7c5cf919928be0d145c185e30d6a518aa32c51d256d518e3368e0924e20b6457b82e313a606e45cb857b289a2e62704c47925423822947c6b5251d51862f1945b8bc22e22947d45b251e2a8c5da81b9269b0b8c4eb4ab58bc6178455a4e099c1211bc19d934ca8b713bc947945b03724e6e9cd8aa8a8b74664277928f0372516c4b1939d1249517e034828128bb013c120545b828e4a3c0dc866b1bfa0d14a2d8b91155a27842f180b3063a1ff43c6945d08f24a8416a8b04a8bb0d3c226545b8372516c17182e505b226fc8df887ca8b706e44d9945b05ba2a3aa2dc47d28b620443f7944d24da1624553545b8ce20a941868321289a1aaca2cc5fb154d4a3e6fe9199251e2ec44ac945b0cd62a8c5d69459170d516e2f185e117c94a3e6fe9199251e2f1c9c9895f0cd62aa45dc8b8d016617b41aa87fd0f1a4f52947cdfd23324a3c4b192a90cd62ef45c88aad28b30c74a2bc7df26bf1ee498152a98bc617845fa528f88fa051c6fe919907324d7c947937112b6254c28e835528aa16549548906a8ab4c94a29cfc324d94dc62f185e112d14a3e335834501660c749b8944d251e178c3fe93790f1a0d549ea54518f1a11329b8c31d08fa19ac1cc8349280e4dc42f1927126f20b642bd8afea6e32e249b88b8aa80f0a94961535fa80e0d141cc8aa526be2a741aa944d151e0b744d992a9850e090401c930325520f32a27c2870c8d5136342944988de512423b540788fa2a949af8a9d154e0d542bd93dda38a49ba9b8c5fb25954a3e16c8af4958b0b744d941479bfa051c35893710d6a083c8cc92ab17364e141cc8ac50cda4a3c5eb93dd18454a3e3368399251e4f745cc528f87322f345e885cd0f921fbc9474ac5a76a2abc9ee8ac4a6e34dc4a038bc6a89746f4950944981b2128aa03c14726e22aa417181b913b94dc60a38dfd26e2501a6e9cdd31bce04ec6a253718d6a083c8cc8399255651242f193b712c625742f1866b27ba14849d785cb08fa4dc29dbc31d01664edaa24cb910372510e17189d0a80f051c10786b5155a2a8c23e940725562a9aa03c3990b9a4dc63e487ef20894aae292859f254d464620b92aa828f083c8cc8399028e19b49b88147041e37f48cc8399280e051c336821b041e37f41a291990732510c9c0919108f211bc23892a10cc219fc307830f023e1ad4a2483550bda1a943fe87030f060f24a2589a108fa2632a25c0b3029213ec5d8544997fe11f45f45191a7022e341aa85ed232219b48ea5443828e083c6fe834523320e64a0e847908de19fc34186b528865124631847d1891512633693dd176d510e5fa847d17c950765c48bb90cda178c8da87fd0cae1e3422480b3283950be2d29374a80f4e4c18e895b12a646cc3e487af26054f762f19406828f1ac435a83991bfa46641078aad27ba19ac54e8aa515462494554935f06aa46cc23e8e0f0f921f343c48783089a051c1e653db8d0615aa984c2a5241146567b18f5906da3d426fed1990e7f04f41a28e09285e4c246fe86b5027a511435883ab0e7e44a45cf832f1d8d1cfe1cc919506420d148948131050209ac1898647053219842bb859f08de4fc423c93db01660ac439f87410f1a1fdc224865308761a3c5d5542fa6121ad409e94450d620eac1cc944b06260a94838833b0502191c811c57720454c2609e83ab068a0c447048130a25304c48944dfd8d6a04f41a28dfd1c13382418683110cc205fc23b5195a8924eba845c2a506620c32704c181030a4c241894dfd8d6204f41d583450732512c18883130642198433182a5288a41c419d80690502099c0d586470aea0d0406285771bfa4e14704866d21163044a208c0ca11719b48458b9a9c134ed45619441158d37f633590231bfa4ebca218bb09bfb38246fe942f1c1219aca2093db232a2e8aa25c3ab0261422e5c98b97173e135c2f0908aa8930c744b193d112ad511e14381c2a88b0f4c3228240a8872eb4a20c51d0bc250fe7fc8534a59714742f092ca9abb35746b486a71acd50f61e88450a8730fe421b4a018b3a161c50054378d0615d2a19c2e511894a76a06804b28420d0494e84910d6e109e025821b068a0d0465a83f9085601cc093842702b54d661ae935908a150c62c9926ca85f0c749ed5389a712256a9acc493017e4d62a13c06f067550861a08450a7274e4c554540da6b202fc1a093fd892611429f6c7c90f5e4afa9f1c6670cd22b8a9e3c06f01b90aae06b8470827b0eac1a2813d00960aac9c3813502ba056c061810d01fe11c29dfc31516914ede3358711236a4ec680e93c6a72b0c545aa538780da08aa9abc26325bf060419c5179862a2d5a8b8c6890d6d42de17189d496e717ec6194ae595ca2a824a5c6b115591d4657090b7174d0aae09e83ab041e0e6410d82ab22f24b7c5b9894b22e24d5c3a8936f85ca23028b8d36f173a45c45cb4ec785b22bda4a5cb7325be0aac10d820f0732)))) (q (q (ReplayFast.packedGroup 6 0x120493687ed294e2eba572c147068a0e64264847d0b7e1cfc1db83f9080a0d24a4292a70aee49b43f687c7170a178ca448ba495af04f40a383990692408c9534ad58876491239fcb630e7d2af616c8a2692870b64512465d86aa47122dfc43b098619c433593ef09ae508c55a8799055a20542df865c90530764a3d44dd8636510209ec13d028619ac0a3839909ba20a4261894314922ed418d92aa928710ec261866b0ce2250c2f0851d156a28fc18d8e13055a3f2255ac4c30cd64fbc9e88fca9287130c3358bad14824fbc9e885e51f9520a63358a3d17562e845d1831b0bca19c4264851d1c261c443d782ad08863f2226ecabd154228445528aad105620a4551867127de135c23e94230f2e1e643c987c3102a1ea48d984dd208613fc27e821101e2021c831413d828e250c55a813d176a051c1cc8bbd17564fbc54ad48b0f2904f60a38a95027a2b4e2618ba0827b2a5439f813d252a0a1c9a64a95828e0e64264873f027a012c94a8a95050e42da55ac399076e0fe42028ab5176a2ef45d593ef0f2a1ebc9818b90956b2f6455a8ba108762eb49af8b86956b19ac23e8ab527a24fbc3cc94610ff92ad65d1851d170a0d54a2a85770b2a191c14389d49287051c1cc8943157a1cfc55a8ad515a62b7255ec4c309922b3255ac14707321cfc0258ae492870d141cc83b7156a01c41fc840517b22b5c5718abd15aa10ec4a18e0f041e38225ecc4c3099e13245ec4ad7a3262b5c5598acd08764d7e2408e0ea32711f4552851d232610ec7078a9ca3272ac41aa94550aee16543238287136d383e1aa844726be1e2a0a1c14702861ac426883990d6a2aa40598e0f1886464c62b4e0f976202cc2689423174d2ade34392d08f9b083c3e649e5823e0c420a1c4d1026e279439f946d156e134409b89e50e7e050c0a386b507320c7405984d10cd61ac49d185e11c1e1c443f2820f203a1e4415882990626047c8b38baaa74719ac6268a8118724aae2f29410a253023c0264ab7828e13440a180b3063a279409b873f1c2651b455b4e138cd6515a55bc399156d374e2f28a40956f0c7405984d10cd61ad49bc82a5156e17943f287911ba6083c189811f22ce2e8a6e9c4d10cd60c743f287a5016604dc9d694231c252ade534942314e127960a383b700de01c40a18137156e083c4f280b309a20e6435a86b1276e178c5f1919317d9279609b83b7080a01bc0388ab7018a01ac027813106820d2435a89e4959f0b8c4ec49e5841e02cc2688137073206ac6e98acf276e4aac2a185ad0bc617ec17189e4959f0c74268820f270204dca0e847d27592a5e33f86648287050c4a547cd823e0a64189414389a204dc3358147152e17840a1873f29061c443d783ca828704dc1cc83b700e201ac0378341009e03140a1820f156d050e26891b327021f34550879922ce2a740a0814306aa34da55bc13122512a5e26881370cd6051c1cc8ab70e7e520c56787e50f2251b454b4acf8bca284255bc399068a04dc1db807100de0fe42028ab709a22b3c5508aa5290a2a9ca44848127452b3e1a083490cd60e6438887ef159e150c2bb848124d92b3e33587e50f222a5e56793ef152d2ade098866b0bc62ad45589485156e50641079129a2520c42a5cc5f30c8d52de3e494b58f5e47caa59c20f23655146a2887baa963133c3ef4a19899e2862a57c2d9143d52b6264893e942f17842f28a16a9570b6458b54a98b262e5aa53c7c729115296331900ea9470a94a50c68505a1527e1a2846e828f0eac0a3549d868a4a82927c687249d526e03681a6a48b19ac92254998636245aa4bc4c912b152560488646a9271a1c06c8472a9230b84447548f8e22522e3d79390a8bf1ac45de54578bc21c4480e878929154d2e3358481251f164c9385267a4021aaa55cc48124e1111680b934a8797164c9134147828e4a3c8cc945e828f46642228955088a2e6c0a3946d088a051c1cc8ab928ae19b418e839915be523c3fe87830d4a1caca4892cb288217cc2bb949300760f2c11c840f24cd524e3588bd6a9231ac460e548f8d622992a2bc6b115952ae656f8ab928ae28eaa3fc2d9160d515e333831d0ffa1e0c352872b170600ec1e5840f172e4b2ca2082390be6515aa3ac2d91445515e2bb926784de191a55cc66715be28545578ac3063e1474a3f8710888b4664222895f028e51b40a39199088a24948cc94750636254c4ad8a198bc6515a222c147088a286452284b9171a047c2f8803b24cd28663358399157228642f8831f00761ff43c1834f079911160a3946d088952363ef87c3291152162cf856f0c8e4bfc857544d85b22882222c445028e0d14a26948515be1ac425c811f24ce00ec5c854858d622922a26cadf289a5212a45c66b28820ac432d868d08915136335831d05b21a243ef87c307321ad425c811f24ce00eca448b8b289a2bd2a42c66b063a2b7c38887af14724c0c520547788fa28fa56fc5e128ed11160a394851296521c3358a11063e1a943fe87030f060c7c33583990972047c54e803b079a05341a6844524e215dc56f54898a4217ec2e254878bca178c5095485828e2ad45528a9d28ae520e18f8a10a8af19aca2b528fa3324a3aa40c31b147551fe3d792b6a8fb0a6c158547b8d0a4d2aa3cd4790bde17b4529547994fa17c45f854778bca178c5285475a332) (q (ReplayFast.packedGroup 6 0x4eee63085ef15112b8633990b4884f2b842138aa895c3109c5708349084e4eea9f0c0dd08ed4eeea039364a74b0c6c5224149831a05229b0c30905994a7634190d4884f1ac42134aed8636290a50bc31b147d27b6016811a921f12444f644278d6a53042138aed06920edc2028071068a0e6494e92a91756285c487529da53a178c5c85359a6b213142608beca6b330c42658be2a53b10141fc8399290a2eac487cbb5121e2f0a8f5c31b12412bb62138aad281a2bb409e929d288a4d82576c13d084e53045764445888a0c32576d1b50cda0e64a368bbd0bc214748f587110fca1e445d58aed176947ae5d584c1176946d618d8a48959f30e42608c4c959b0cec80f4ab7925630c42638990925713042668986884f2b3ca60842706920edc2028071068a04f41cc892b284211e49d28aa7142f4c243418ab492572b3ca60842706820d241db840507f20d1409e942108f22a94a688671073252142a185770d1e1fb43e38a16884f24ac55b804b06820f842139444956f04f45678ab70bc214741a0845108f2164c93691eb0fd92ade9ac8aa4942f5224553492b827a2b3c495946d156e2b34552942108f20e649d286710a3a51b450b91b4959b0d141cc943d0c7e18e423c8349159a2a928dacaa706820d141cc83e108ae05541a491b50be6181c2e293bb203d46d680786610aea2ad480b826706212b369d293db154d24ae56794c10d6a199c1cc946d1f96285c4958aa5259617cc09e86b528da3f2c552892b159a3f2c1a09494959b537c495c92b125a131c566492b898213344954c2d85b20b944544acf8d6a5304567834106920edc20283f900de01c4a6e8345027a0e648da85e127c2508422b847901725394a64831b29d252dc1718c2d0fda49b41728577289e21f2616c51d0f8e46cc1078c2d0f6a4adc5c554e985ca223a9f0c5e1026252dc4ae930906764f8455a51b5a9822b3c1a0834929ba04f48da845701720b8c17288c710fa16b42a154e7882e13f2a72d39d170e13145d0539d8982132c5c251b5876e10141fc8345073225644ad895712a6521426b85e327462572567cacf027a5304a6e939d2369535628e94c4a73b1ad428e85e1273a19c4a62c593090e14d49e8cfc30d1d4e76172902b118946d628e85e1027a1ad41cc91b5253a51144ac8957296e135c171895d27a2241c2f985a7289d46d628e85e1027a1ad433383991f0a538c38887e50f2225644ab8aeda536196ca624acf8d6a04f4a6e94c129aa4e748da929d15da4a541438acea36b199c1cc946d17462eb45208dd309ae0c6c3f2908d0f220c84796929b023e195c8da8310a73b256ca3681b92739535609e94d529c62bb45d184c11759538e4ab84c112b12bb61ae8aeca9ab538c26094d4a9c751b45d651b5841e46d2a70c321062152561f0866708a211e4938804d0aee5252a6fd4c92879537609b940da81a04f2a6dc38d070e0dec7b954d98cc60c32a6bc4c7099a2e82a6ad46d1745531680e87af0562531429c54b78af652dca4454c3a9862ed2a69c5250b3e150aa68c5e31539533e17288c6a99b1a0c33254cb869a4862947c667251d374e2f08dd2a993199c23c928ea98f0b7c54754c5869a02a422b54c3899a258aa60c13d23325032a5fc2a5065e0c32a5ed4bd12e2132c4c854bd89a613345f654bba912314aa3dd47b099613344b454a7a9322e1c2698958a933132c2668952956f0a9455b548ba6122edaa3dcbe509a62622a2bc68521a9506e3e487b70aa1249e4938ab309a624b2493c4cb099a249a0a3c4d70f2a2044796941b208504f609e81471735509660384c517a1508e2fd948920b248a20a3c6b1028d507615286810cc950663308570a8232c542608b16a7e729642608a5a92e7086c94a490f89ae4e8a39fc73f0982131c4ba473f980613344b94147827a051c1cc890f0d6a2e4c5ca84c109ae4fcc39f93f114762e642f293a2a7e70d141cc83b717060fe420285e3290a4e8c5cc53f18a4a167c9dbc3590a854eb62f193a2921f1ad409e93ad028e0e649db85e10a3a2e4c5cf8b9509ae4e8c5cc93d10be6243a21cc43924d94f462e2905925e5243e09e834505b20b8c57b89d30b4e243a9dbc13d172d4e962f094890af64e929d6c13d153d4e8ea4490591c114d7e2f7877ca5570d4c93bd023257d464e1a99227204749dc3dd4fcba90624927c2c31d2931384e2f28a80930313444c04e0f85b22bfa5edc4c3099e2f6a616d30906760c343308ab58ad615d42d381dc827b1ac409e4143a7e61264237413d8d6a04f40a3814328da0e643a88bb9174e2aa45d88ab516c717bc5224ae586aa3fea55ac66b156a2a2c18d94248287051c09e839902860d241a085430aee4fc20a1c147027a1d440a18ae48ea3130c2648c2c8287051c1cc813d0286257c025875095cb0e641db83f9080a4fc42bb94470c8d2b5e23d8353088d04f6358813c9303130c2648980827b1ad409e8ad728d91f3626184c917411736290843b0cd61e4c3e387e122ce1f342e642ad8ffa3f243c682ad08912b5e09e8ad715ca2ed40a383450732132439f83b707f210141a0948516c64fbc26b8799102a2f0c704c5fb0cee1aa25b1cc3f17c617ec1a784171f092b960a1814715ca38242618bd916c62602704cae5028e0d141cc873f076e0fe42028349290a4a9c2bb8b870bc6) (ReplayFast.packedGroup 6 0x3f1432b94891826171460785f30a4a0da4a174ab9825621743588abd15722ec4a7c8bb30bee2afc569c529276d2afe50b866d0ffa1e6438887890efa1f4c08f8ba10876459c1cc8abe95a30d349d48ad4957f15dc2d786970c56103c1ec83dd069a05540a9910b0896047405888c4957b04ac5698ab9aa022e52558c7d30fa21f1c7db86a90d5e19449014aaf899613245574a6f8bee19e43544a298efa203c354485d801a217435b49438992415a42ec12b28da12f242dc4d52331170695384bc8b7f53d490a89f68a471fcc3de8550894f544c54e43cd8162498209ecbd915710036006813d2a022a8caa383cd15422ac4a438a9d015710ec1a7841701564c8c1ce878715a246721e6c00d2a022a7a006c5bf027a0032091c43b073a11ec055c34f082e111c1e487810f150036a808abf17b20034055831b024629bc5458a5708760e7423d834f27d5048e18d8943024610ec23e84d728521eaca73412386365132055c66d015654443fe878d02462f8c23d834f082e113498f92a30152062c0b7c03902bd048e33687e51f6e1ff43cc924b024611ec1a78ad4824719b45ff8b1329c219e426b829b094e170435440ab81560b6409185f10bc628a2091cb0f0bca2882055c2d915f219b43fe87ad08fa2b5493884d7164d0036a808abf026e29d4006831b157a29e2006cbd90cda0bcc3fe87830f1a1e64a3f8b3117da217442d954b1862315ca35829b069e19e47e68fc9073a0f34aa4816f0a460054055812320d60032a3fd55117b219b43fe878d05b22c2c5919475869e4c8a55fcabf28ea2c5416c8c0aa8eb4c5ca3f831b28ea2992a3fc66d28fe309ca948bd6a8ff19b4a3f82d92a522c7298bd3170be2178c530531797a617945254abfa95630522dfd5010b7e551c152813d157e2a8c55093170f2a2aa454e839d27dd4c5e3c49323069e2a7255fd501155e2afc5638ac1073a135c20b95350f4d16fe09e85bf262d557621d8fbaa8d72fb4aa58c311f7e315a98bd501262e4d64a88866d054a46d4a35955d201d55860ac815d011e0142aaec7fd0f32047c9258baaa8d74d64a88866d0ffa1e64a808bed2a9630c462b95351f7d4c5ea88866d181630546138a6517ae0c6ca94524f88763efa5e5c34f17092ae655c84cb09822f2a55ccbcd098a300a2dfc66d054a04f4a35834d2aba2f642df8ab90d1a403c927811f262e558452693232ac7409492555618efa2b543f6904517494c5e5ec8a7515aa2e8255ccbd9157211f493692710fda4c5c5264ab994ea2ae2aafc65324895576336813d2a0252045ca8b9b172628ec5c1839d0bca53822dfc31b142e4e9451c8a3d073a16fa5efc4d51c1129365ef85e30bca2932925c43b249529d653a85e30bca293a53acbe90be229d2a35d46b0d6d556ea5293b6aab346d455655578906452298ad3150bbe17945314ac5958a2a3aaaac5eb216908ce13a8232aaa711ec5984c0998123092aa8c2d908fa551209ec6b706b204f2aa7c4c9098630c2aa6c4871729552e618843b182955266188c150986112aaa3d54715ba11ec5655547890e1204560554589022c5aaa1d53f2a832c1416a89e0aa7f0b8c16c89beaa7b0b8c43e514991e211ec472413d827a53f431f946d07b104f6a80812b024e04f4276932907fa0f6209ec13d07b218fc8a485429017202c936553b85c6274a9eac4c927a94fa626193e8aa733e8c76d84f91f5154de2608c0aa08f0274823550186b65402568c4d715a154d608f900eaa67199c3be55318a4217d42e347a7898213f43d384b0aa5f15c42b581d70c2554b6151952b817a0ad2a80d4f70d6e115c05e946b8a5251aaa43d4872a0154a61ce94e0aa4f062c0af49bb8b3216744dd4f658bee1b02558c4cb09822ac275ed5271eca13ec75e552789ee13d475c552589f23d02a91cebb1ec613e47b55521aa420b5c17089beaa4322a416a887ca78f0d141db93c708ed546e616951b1609547e0ac815d011e06b2a8ec4cb09822c22a8dc2d7119d545ea8b8afaaa330964112551785ae23122e7c30d0b9e1992940c4cb250154562fb92f2a9df0b64a775513873a4aca529ca530bc617942ef8a549f3b0e747ce4c418a4217ec901922894d729ac62085e514d929ae2ef85eb14d55116a2285e50bbe2a32a88d5110bc6179452b5511951617c45ff550f8b5e06faa86c6530642171c7dd89e5841e2792a85c5a10d31542623c8450aa0f17942ef8a2a9f3b105c7ce5505aa02540e2f185e514712f7e53585f117bd540652285f1171953fe7048b8aa9db14a42a14fc58bee0e747e294ed0b8a083c19086570622047c7df54fda94a150aa7dc3ff086d53e62ef85e514ed53de2488450a9eb17e42c0862aa9e72ed416c8afaa03f01b40c4901ea9c313043f287910fbe1f0c26b8f2d2536047c32b86530b96423c10794e0a9e32c8c2628b0aa9df0b9445744b3823e12ca222c2a5088953b62fb85c529d71944355526b8cda1c443ef901d0e4e0ac411b803924d553a624c94df8b523fc2a6ec67f29a315dc34c54c98b1e3feaa60c47b15a952de2d78698a88b31b42f58a8a98133024a228c1ea90b13242608c089513121ca424a5394a62ff42f88a88a92b1334265896ca90b1664938544f831a49fa529c5e90bd6294aa22c4d727f54eee2cc859318c129f69dd85eb0bce29f2a06c24b20a5))) (q (ReplayFast.packedGroup 6 0x4e94a60412389923f2409184c9147211ec1a9831b15a94f9e3b58396a78b1eec3b88396a7530e741aa932327d21e2c08f87c329660c4a955c47b25554db65cb8a9f147619a426e4adf95be51e298bc66928814c561aa9276a40711cc23a840709d93dee1a78f7f1ef60efc6cd51dd88320f2280fc0c302b13f3613481dc9f93048c54e485d978a106c5c6400d801a04ac7e4885d1f9a543caad4fcd9f92003442e812b2a02466480f8abd16621984ab080c30932543c34c4fc9801a300e0958c3097fb0e6494c4ac780de10c253ad1e3118129ae17388be94b30b744544a4d8642083c8b947618dca1e522e6c27513a9051e3c38ac724c102d620183b6815709d4316400daa02051c5ca81471762051c05580b5001a2e8435b843b09860a8c5da8ad30b3e28fc5d785e509021b943e488111881051ea8081471736051c05580b50d6e003415195010b9a302c52c8ad3090e17942bb859f24da2ff460345cd8d6e540426b8b9f15a615dc2cf954d27ce2e620a3c0ab001a051c5d387a7178d0e6e3b0924a828f02ac00680b50d6e051c1cd85e514790e6e0a382a308f62eac56985770b3e49b43f687eb0f8e3edc6208ba4828f135c3d3839b0bca11ec0a3859f0c7e2a1c33b8e09101e1e1c2e685c126451e9e26b843b09920a8c23e86e50f2a204492590430ec3047c19093468dcb1e247e4439b89ae11ec0a3859f0c7e0e6c5e145c187320f3e1a683d8873738249d1880f07321e1c53583d8828f11ec26482a3201e047c92587950f124c8c1a694ec816b540405a8b95016a2e845d880ab001a0a8c05a8a75201e047c5c3839d069e493c9f4879709021f0c83594ba816b5404055800d05461e9c05a931717262e6c60184d70aee4acc9d1839b090e49b43f781468737308c2cf8c28816b1e9c2bb9501027a02ac00682a3016a2e9c23d84d71f9a1fb49368ad117fd02d63d385772a0204f4055800d0b82477452682a3170a11ec09b834f082e2eac93687ed0fe61fac3fa87730f0e1f1c3b78fb70f5a0f241e78447089a31041cb83950a060e6c21e801501de1f3c05a86e50ec147763d39501027a02ac00685770546135c23d8ad11f9a1fb49368b909f9b1e4c597d53524951e9ea8080ab001a0a8c807811f165e4c5c5c98b9b05462e0c26b839d082e4e8c3d3848720d6308a597d50101560034151900f023e04f4597847b174e10ecab182a31f932b1c2244b2f815600345978a4d08f60a8c835800d05462eac5d2904517fb1fb43f587c71f6e3102597d50101560034151900f165e047c21d813d09ae492c3ca87990f261fbc3c488150f52382423d8bd9088e13f41a6838329a649b45fd4b2f8546403c08f813d1f922e9c23d84d724961e543c987ef0f5213f420b8bff165e2ff27e4c13d0546403c08f8fc9170a04f4151900f023e3f247e6906b8a4a53327e6c417085e18345d485f71f4e16642c18c3e9f9310ec26b924b0f2a1e4c3f787890f5211ec5ec844709fa10741c1926d18012cee3e8862a815702ac2d585a10b82540459d869715462a7c55084d7155218349b6847b1f563f6c7d2841d15553f16054902c98630a8c80740ab95a602aa604c791095d02ae05585c116762a72055c5c12a0202ac59dc2a316752f6626b8ad0967719fc593c5290cc92b1e05482b481572a8c55083b9027a02ac563839d0d624f12055c3b9290e11ec05545c185521702568c34f082e11ec3edd03126451f5e3ca8789264518be3d687da8b832c9c317812b0b8118be59387d710ba18bc18d93a5147a2b4c51c839d25662ae63588a4694d70d34991462f964e1f5c42e950114d62f64618867d16762ae409e866d14a62b445c98ba90bee1f943d2877d0fa628f45c28bcb08f6107495192450c5e195c11885c695a319b452987fd0f321df44078c0929c2135c08f839d15a22f545378b0698632f645358b270fae30c43368a532a0204f43be880f1f8a2e94217860d0bf62ea45c2841b0b063e9a7e2d4e109ae0e74a7f4c31964e2b4a604d4e12496300e1ce8b8294d72c9c3eb885d2a021ac4535867d157252145298b9b1806047c5d38ad195a253f259dc85d0a4a507255cc525276d29ae3589501290a19b46048a6b14a61df44078ba709ae2ae2535d5012ab6047c59d9485262a29ac26b924b215a2ae2604c6b10cda0a94807811f0d025404a428b3b262a29ac92587950a521e242a1834d27524c8a59dd4850efa1ff4407879916763022601c66d290a1ff43cc8b9b1677492c5d34b31862647741874abd82562af255ccab90cf24e5c3544ab996824fec59d47d7966229d450b8ab90cda21745d886b10fae300c3be87fd0fca203c3cc87a50b8229d46188b871f8a2e82618c6b11765300ea80813d0b8352942e04a4f899e2faa3ebca7510ba15dc2d785a10fae1df43fe87e50fa6203c3cc87a5149e466426a8e09175d293e9fb8c030c5a2c3c5278fc514cd300e6178beb18a20e74a4447d7aa0221742d785a10c1a4fdc601857714ea04f48cc84d5099e293c5f58be7161e1f5c7044c03885e0a3c52d8bcd18262c3c20c8f4497b31ac442e4b319572556c593d50f10b92c3e13a89d6957b0a948074ab98256047c336885d2a02285c55c8a75027a1df43fe87e5101e1e643d28bb1157a285c5d0866d0ffa1e6421d8fbf170d2afe12c830c957b300c5e68fbf073a) (q (ReplayFast.packedGroup 6 0x4b8c8cc43cda6da130407f8a8b14c219a49d48687201e2ab48da87fd0f320f3480b9360a753048c81580ff14c24e86a8d8aaca73b03fc556536d81fe4db48075383a3322eaa9b6c12b17554b8e2758b3094c354ac09192e314c14c0e2f08ab0a5c751343d38ba708fa49f633885e10b262ac2530ca61173529d6343844494c3048c53a848714c219c4558857b24122e62935c3210889498619d826b04ce15ba091c00d01fe2ef4091904981fe2ed23e0c29b0cf21f02091c0ff178e03fc9308a8b0246556433484c9291d30c63439048824703fc0918bb4980714b4a664a9586aa51449814123a4c22a5460180ff175640fc26b8c31023e0d4c0914a8b8bde17845454a9581fe49845828bc7180649ac9a3811f09922eac54a924aa4d7300c1518321201e047c5d584c909ae492c8569038a0b317dc53790590b8d498607f8b9ea3d352bc50851cb8b1a21723afd38315411b3e3af86ce90bb17bc3349441274221743e9501fa7da540253acaf705be29d22cac59515611af635e868e94c317bc2f08a6095631a3c3f6885d8f6a4992091cbab28d6233a07fc123001a03fc5d647d1a4fa1f4207fc0ff02462ec207fcab110ba03fc09189e5203e5394a7b834d0bc219a43ef87b92431407e33489e50bc204f43ef87b927222f341a89218965f01943cf84de90bb048c51f8ab101fe048ca01885c95cb103c1ee485d97421ac45ca84c310b92ae6248869895631ac407f8123206e40ec55886b117662e8481d8ab90cd2163ca204ab1972a23143518ba1176610ec5584ab989862e52558c5e10b1e0d4c2419276942f0b6c4eb49e5942e2a8a42ec66917662a8c2c784dc8fb706b480f476188f64b8a280c49108a5129e8f486ac828f540482c86ae8247003409181470d622eea0a3c123028e03fc0068bb91712544c5d1421989321a62091c00d028e08643b084a7098219a456f84d70fb61df43d485012a52048c20b8b9b09fa40ac24488ca8fb708643b087db06362ae23edc6b115551d8610c814701fe4e74253903b09ae1d845c68ad117351d8615185010ec21ac45ce476188f64ea2280c6b1171d129e07f821907371ac45d44219801a051c07f821907350f3626b84c1061a0c4c190811f211e194c7dd439b95be4e7425383cd09ae19fc30c866907362e34554885d06361df428087a909fa11e407d88cb205653445728b9a894f2e9c550858f28f10e6e1cd831b094d0866006814701fe086228fc41b263d086681b8adf273a40ec10c9562879b28e4a898a448433135c30c956704322e34465885d06aa11fc3ed421989ae0a8cab24147801a1ac410c8bbb043200343588a7d01fe051c5dc8ba3154a135c260866d29fe1df44078a6f27f6522c57e41478432003407f9037207653041518ba3118e2e5c26b847f083a13f40a387a8843300343588a7d01fe08645d4851f079a40ac26086690d622aac5e28a47173a0c6c28e89e50d4a1f7ca7085c30e561ee41cc8237243200e41a683de879b147c07f86b1001a29f410c8ba9098219a44668aab178a291c18d87df0e221ee43c49219069a53dc1e68b9c8a3f1ac481d903701fe08645d484d7119a2e7423f82a306a654d49f4439b898219a43be87e5101e1e443d284d70a3a17dc357950d0d51086600686b114fa19fc07f839b206e126481587612956135c2608499206e19a433f86b114fa04dc9b68ab115520c6c35287e50fbe1d043c887b92496047ca6885350ca2196428f908f056208649354ab189ae19a428e85f713ca0c6ca6893a10fa22ac47db82a514de2a3a3b0c669147a2e9c5508b9306361324a689440873719a407f839b0ec2223c51e8a451422130428e9403147602c4a529261143e1e141528791165d1d861cd8669001a1ac453e80ff0ec213049b694c91552232c18d80b12395532600680ff0d6229f41cd8761098255749b649e589ae13043be87e5101e1e443d286af2496171c19089e4a94b10ec26b84c10cf229bc40787930fc2492c14c9534a6db1ac453e936d15522e6c18d94f7069a53229b6d36d28070d5ca7b536d8b1e4db23b0cba70bee1d84a528b928ec353dc1a6858f28064a4495f439b801a1ac453e80ff207652ac00686b114fa40ec07f95630982135cab3839b119611fc971439b801a1ac453e903b01fe558c26b9567098219a42fb87610efa1f94407879107361aba3b0c0ff001a1ac453e903b2ac6135c15185f715621d84a6e93a18a3a18b411793a12a011d8607f800d0d6229f481d956309ae559c21d84c1054611e4807811f0ec1559e1518b9b2acb17dc55894038b1e500aab1cba7172655762fb94a494fb29f42ef85e50bc229fa8fcd1f909fd556e26493f2aaa319e484755498172551e24f8452a77b4ef4a80550f8bf6290aa80c51d0b8d53fe18d8a4081ff04aca7e867f233213ac25e900f068a0a8c1528341159a5584a7b80690186014424c815b01fe11d2a7ec12b075612f2a7ccff9257d530626484c1180952ee23d8353264552ae52294ab147552ce9488630a5c7107497154ab899228f4520843b0b1e4aaaa52c41d0b1e51fe9589408a4a31f7c28e9250a8f319b451e84dd174551ae23f93e8a89b04ac807542f8a4219ec2fa81cb0aa150a616d889ca7d7459c96485c48ec31d847dd5211863648429f4c7d72ab93f262be91f2824713240918aa906a6) (ReplayFast.packedGroup 6 0x531635b86972541529620b94a497b32a8c5508a9d17b22a7aa35c1bd03720a9c33286912255499629385db254e149c2ed84050d6a422c932946b0c2a1a142ac83b5295531f663e91cea95752aca57c1a300e60114966518988324622a55c4e701b611daa35c6b503721acc30585b8a75306f455552658d6626f60dc81bd225526ee4dd859b137944ae56293a8a117149c10f85d7211604ac25c831104d60624895508b8a4e087c2eb85db080a49941a08543037206f4845946b0b564ea2a52c34f291f11ec7bf546ba8d6149c10f85d70bb610141a0854321160d148c386b70cc24c3434b861500da4202a35c527043e175c2ed84050682150c84581bd0372499435993a9aa822ab29bcc3ad0bb54996293821f0bae176c20283410a8606e40de908b1589461e189830d024e41c2845c21f054a422c904830d065e445c0398637008a0902562d53f1589414618d8ffa90bb003435a82ad08f24d84156885d20a212045cd5051801a461c42ec85d14fa0ab482884810d0e2e742c6867124ca1ecc2228fb706424782828d37910ba29f48288abd0cd2003435995591756130c3ef87b926fe2f229bcc00d0d662e7a828c00d054a1a1c15a8445201e0cc4197815526f130b661683dc90bb003435a885c985b0e94828485d90ba51aca968c2d275151aea35885d055a12046fe548b89021234449546b8546217415691e324d5514e240848d11c149ae240848d1181217653e82ad10ba49ac23c9361178e1474aac8669001a50245cf8aad175610ec26187110f822c1299fc35329f1302621d84c3181121769358a4924d62f1c15182ad2a5a49ac5cf800d28122eac26191e310ba120c481485d8bee163c42e52c98d0615b28a5c22522e5392e7278ca906f2392a35ec475226e11ba156c00d0d6a4cfc8a582ad259229f435e8459069a49b43f68be38f6a14ea35ed33f229629f45f182ad01721af49b3914aa67f164c8a54c2da05630b235ed2c914fa452c35e82ad1552147499f8451069a514c29953d9985a4db29b2c12b0979452e35e9365054a1a1c8a5537982464de29d2c7b31f6e1e946208bc28337066c0a88b30a6cb0ab435e926b20564e829b0c35708a14b26156848f001949de0348067067547a628e85c4959b00ac10646bdaa5a0ab226ec57d18d50ab656682ad05460a94372800d0d6a1372271c4c3099e2c2226ed277055a0a941518299159a1374a7e84e289bb47a4334875f098610ec35e84dd0b1a4f6235ec51d0cd22aac547858d0cea1af293bcacd055a0a8c1528dfc9563097419d46e5a6ca2aa2156c2ad0b2b1ad400642ad959a29f42ca944d156219a45558b9d0dca2f14523831b098610ec338851d05592ac6a268acd0b2a163453e86690dca4b24261927715614b2653e92c895632aa49d292708b2b29f4566944d2592165426186e5974e2ea42fb858d0d8a49b419087ed26c20c322cad46b178a2ea4338843b0b2a1b944ef87c91022478c62088cd17820b7c581868503b22ac4296913f0aee15c2a3cd2d1069551ae2c693c324d94b269648b9aa42f17dc90b926ca5932e7493bc58d17c719c45584acd801a1ad4566416f815205ba566d2c924d62f8a271c00d054a04ac8cc84e30a1a056c566806900a12f8e006940915160a8c5cf8bab098610ec5f19276a81313848cc52c9a4d64b229f6c7b528114b265e3800d0d6a51349648b9ea6f34b441ee52c995162f8e5d58bc9098610ec5f1527786a62aa49d29244981330243f2526b8d6600327dfc57d17812f8e1a9858f24ed29d653a84c3098a2f5a53acc0b099e2f8a3d3c3530b2e4bc2214c5790bea2172091c429084601ca07fd2c91f7d00360068123175a03fc091800d177103fe07f8123001a29d4091800d0f4e13049bc47a781fe048c00687a7205649ac9e3d4cf154949aea9587a781fe048c006944d0f4e0f346e986870cce29045528ba3063619c426b926b211d4de6a268ba28f4f2e5c3d38ba294eb0a9415183cda6f22a9207fc12301fe00345de412394ea048c1e682a501fe53ca591c4c3164529d609183cd05462a8a091c3cd14ea4f1c09182a526c9048e9e3812314ea0f3415280ff16860b5c815890082474f1c1e682a5024629d49b253c7879a29d41518aa8a73b02d49e34a75a7da29d29a5c5c5259212c253ac12320560f3415280ff2a3629d2824c05102b529d61e682a327390f369a5902b209229d41e69432a0930f3482454418a5a19929a5c3cd176217840918a75079a513415489e5172a2e84261934a94eb0f34551952b14e950c62f9943694eb0f3453a8bb0a4fb04ac1874a7594ea0f34551508d85ba0b9c4574a75a11a178453a83cd23c650c493287b31f6e1e94620848124f950c62bd927d090a300c475527d9806303a4e0c87f05be2702846d27d14e9405e1ab845694eb0f3407f8add2a56048a530c65b095d0f365309017079a03fca1884d7098229149d285ef05b229d48468b01064246aaa18c3cd27db178433894d494eb4234a8d832114e9472e2fb91caa6c3083c3e395008b2b17842ca4a61879a121c5308aa926c2405c1e68a6109ae4ea434393ed24d6410a9f6c8110fde50c29d4d02b26db531c44e5361879a29849b087ed28614d8654f87b507954b8e124808920a5405e1e69017201e04ac51e86710bde4b0c28c94c4a02f0f34530875f0256))))) (q (q (q (ReplayFast.packedGroup 6 0x3dac6908e9d0d823c2c733825721f703a487d5399896a0a342948543273201440348223275b18cc2eb53998a520eb4ab8526595f2135c57d4f3799de3ccc1b98f36a1cb0dc468944b5896a14a40de92c322552b462758129097112d6294828d047a49942a18577037a011402594d30cc20a9c35a8ad107320d144d784b521ca1354a2550e5a1ca2f1c5e193ad1721439693686c10fd651647db939905c638244ed44b588f24a8423a84b509d603643ed4ad18d6a15dc025910b069626bc25e84b702a6055426a845b08d2045403e8ced298a121cab649af80fa04f45ec8cf52a760b8c4ea89d12ad22b42146c35b051a1ad41a090e5135e08f400691878bfe46924d7c5250b3e0d0435a90bd001a012c022823f135e0cfc9848607230e0774a0c50e586820a3435a954d001a4694abc82a30c66478c25190e52ad555ce4fa847b13fd55a64eb84d713a90a3635a828c8a7f19841509568851b0a34ab990e50a7e167cab555738a7e167c11f8045009626bc30284312ad7442c19f87d8851b0d6c14649af8b3e191c218807107f615bc97f81dc851b14fc292859f0d0626bc11f8091051a181c12d856c935f14fc34185250b3e128c4d781bd207e439432386072ad3077419f8570935f06fc29f86830a4a167c2518479069a012c022833f0ad615c42f986070c0a077403994490306066426a84eb02b204f40548cf52a764bcc8f2844c8a7f55a4116956b2ad208b48728541068214fcab990bd135d55d6aba8b9eaaf355a411681be935f191c96a89aeaaef54f44df5575960a2ed45ab9289178d55ce1149571aace4692a9dd53b153d55be0348067067155b6a2c86c0aad35534ab4956b812226be1ac8050935726bc2ce8587135555a62a0954d21ca191c8859535137626924d7ca870b1626baab3c5db0c06088aab2ca7908f62992ab1c4650cc9543ea878a44aabb522c8a45265a4ca175aaa6c23f0a8206f4022804b0d6a44acaa6835b28931a1c19f9448aa9b554c323835b2aa644ac885833f2a9a555e25187d8aaa70ff4218554daa6a1b9ca5755418c2e191aa9fc155217554f619289c6aa6b09a40ef552b82a6055408e55298d5219dc5e14a0b803a282aa7ec4cb29f93cee79d951eaa1b2d5c1928b04a9fb105c2815149aaae45242448c14a9cb2ec42fd8baea9bb035409a54cf960217ec57f5459a8b22aa29a6c45d08d6045261fcb7f0bf62dea03ed34d1545010e03e86b100fa149c0218633021b0d6c2a1404380fa1ad430085ff24ca174410e908b0a4e16f41168c3f0a8606e40de823d03be04349d4833f1dd6186409b94cf008533d609e8cf4a99f04f4a678cf599ea2ed2a67c13d17b20b8c646c58713b509e60af815d033204d2021cf0d1b6e3d1c7cb8fa1003a091c018807b07da010c1df8fa31faa10c46918067013a07ac8c68edb04f2059c7b6410d867e043409a8183191a44aa61fc63300f91abe3579229187e135c629407d837201f2a64c04b07b952be06c82caa95746fc251536b8cda4daaa39d55316414ea69668b9f08f62ed2966c4812a993cfe0d085169c7319dc59f4cf595de533a679c0c305424352676caad13c20b844674ccb960a278416d88ce99772d241928af6991b036c8de4aef9756135c5da49cf830205fc16549bb99ea07dc0fa81f119951ceea9089b28d9f01ac03781ac86cb067c577407d8a4e422c932820f043a1744775823d259a52bc2a18545037a16f4116833f06b20d6ca6e856703ba435415b82c3058a01f436786990d66043408f83652a5253f21b2c13703ea07dc4dd84b71c721cec09a82e100ce05dc0168cbb19da32346758ca519e61b5400183649377060c09a84a5093200bc67683a319d51cee25b946a821b057408680c28d9f01f4293908b24ca083c10e85d1037a08f49668609295e150c1ac94dd0ace435414c835b0d9e1adc33681a302be056c054811f13763cfc5e489cf13ea27a418a85e9099e1cea79fc599299126ee17194e529911b3e0de89bb275101f62de852721164994107821d0ba206f4775823d259a1824a57854306b21b3ca6e856703ba4354162835b067e151409b822d29561a64359807d1e7e129425e811f093200bca3981f32a1a54a633689d7138e27444ef84cb0bd24daaa86c1f329fb06f44d954739a320e8c68a4f3f837a46f424c84ed0186060c79dc17d02b104360ad810d02b901f679d8f431b1a3cfc1f6807d28e552ae93285d12116149c10e92cd0c1252bc2a1833f06b217cc0de94dd0ace077486a82c506b652ac8a386b6a9cb19b45c88b57173e17a4267936aa95746f423a84d508f252ac09e86c129ca533c9a654e5837a2ab2a70c17d0306056aa6ec33f0ae219f4342912aa8e70efc02146cfa8e610bc28484b680870e843678042a95f15042ac834aa8e710bc2198067295d42ae16690ab06714b36932823d211606f42e8821d0a4e1854037840b081253742a1835b096e04d49669473237e06f41538665037a19fc89554dd8a820d2aa6acaf515ee2b4457c547380de01ac06181ad02ad51ae09e8bd8a59b04d4966947302b9499629385db254e49942a0946b261a534c35b546b8a4e176c202946b0c661852a67cb9117562b445cf54c585ca54f2a35d2650a4e176c202806d0c060ed429385db21160d1427694c528d553265e494c785c6277a9a6d34d1769) (q (ReplayFast.packedGroup 6 0x67c01380a102be103c054800d275a1cdcac595112112292239bc94324221a8c15887370e823edc3fb92f3208a53942648b989287521c5518a9f14222a4c18b8942a423512497994e52a1e13f4ac89210a893203c40a87390f5a0ac427e89e4a5ff4f4c00682a721aa1174ac08bd899eb010c2d694ed00860a0c9e9800d06820cfc0fc92ff054e435422e84b717b333d409e8bd929e60b6493294d4a7a7128c02185ad0a4e348495391a50bb61804301956d27a6501c7d953d386ca0834a24802700a255a40394ad589862b52855c54303f242aa7f9c6630cbe0b3a791d3d31fe601a479154dd80a24734ac446d5802a059c36a54738876112aa24c10f04194f96a2495530c8e1b9c20594af03aa185a9e9cff327a63c8a690c527254e34829dac5ad0a4a076419f89aea5ff128ca5594af2483062419c49cf896e12f48a8818300e526be3428570851b0d940ad812700e6009c0504289804e0832113d3b528e5010e11381bd008509e6a928240808709e4021859f2256089ca69828d067e4c2497f95250c760902021c04315a60a3429e854127c9010ea62912b044e0a3414482412482273c021822b0767098ca574043851a089ca6289cf05120904920912b043a0ecc02184bd25be52ba1d9c289044e0a341209241139e0874a6286b522560ecc1b2815b25be0b2c1da94dc87670ecc4d749cf844e0a3414482412482531429f912a8513089c14682890502550491f89cea157198c32f90aa939f44aca62957506ca01cc4e7815aaaeb5314895806f067252baaa0c6b50c8224c49b289aeaa4b17fc303822aa8af19141ee541980d24f4a898c17702693fce061815e9e471b3c80195409d3b308c2fd8c2699db150465a4a599dd608ac034807104ca10c4323453f854a30c2021c0432349089e1139597044e09e613c902b19d909e68159418844f089c0df853f29a614942cf833f04f2478ca2b8cca8a7f089c0df86b529a614942cf92a7067e461c29f82a128ad14fe006827923c6296213cc6610a7e181c2b54227844e06fc35a8a4904f20034859957484f306fc35a9524844f1ad49d481bf0d6a089c4e982e705ba230481f8af6844f0a34113852904f126ae4d589bf17970b7c43e4a59935655fc4d249ab85ce296213cc35927c9089e0df828d2b1e003413c84a3044e1b3c80189ab21662f2a679c52925852f2e5e584d502fa3a740d68577013656225e5c4b9096e5534ad149ab851a06fcac78279044e04f44d5902d0d0e02a46798bcb0f1a1fd49368e678aee53b25e5c449089a10ec5e549ab801a399c2bb89ab2afe08a40f092231e45089e251800d02b600bc11381351fe642ce2948f6a9fe7128c006954d2b4612dc26a8e9d0aee26acabf822903c23c8e89889ba844f01b40378ac7030605fc11386171fe63dac7914279801a02dc81f904123c6057c0f0802d0cc208a413c91312b4e12dc95d83452165569e26a95531e4617cc31986c1137655fc4d5558f837e549614685272ada54946908345254e18cc2eb822300da01c49cc84ed2b1e3dac238827901b9549629381bf054640ccac391e3005e3daca9281512b4b4d1c0bd8b30aa4b0a340ad81272a9a568c8d286030c0218e4a9255a3868a4ca42385443a8862a723ebc7d727dd568626a92bca16f42dc550559f85424822acec4e10971566e26184c517054a4e05c9292ab332a7c2678a9cab2f02f4acac35b08ad564e2ff85d6ab2317c42f28b8ca33b1df426a919cab1f09e42515089978e2e7c5e18b571c1219ac18b9088ab1b4d6c964558bab1630542658bd6ab1713242678bec9f0f3e1c7a85589a5aa191aac3d1e30945410605b904084f302dc13c558589da4ca4ac1c189061d5606a3684b6aaff27744eb89d3138e4a244df557d9476132451f557b8992132c5c15579816e06b27c3cf870d4e3e2aab8c25904be175aab6c5270c8218ec95391a4aad709641114ac780ce2b1aab4c12702ad54960508072a26754947575131a26244cc7915131813e44c2899d2d52265327e64f80f301c632baaa6c17f01b944760c18134a1970c5488e44b584c608aa10bc5c3042d0a3614684b52196551605e8456a19712d4a6280b9096a0a3422b44b5851a12d435a90cb054653b40de82b50a7a00340aa93470c6606f499380511ed649da9dac4872a89432e25a86b5051a432c89582a5009608f4189812b135d38e635690391c71432e35a90cb001912d635a84b4a75b19b49da50cb8a4e150c86593aca99f0364618904b237153166769419a98a227417389b2a7af54443be4d218a4e55c225ac4b5051a534c2948543037e348431f8633273208a4a2c805100d255bc0ef954d28323c8e9eb86671e460b74192829f134a274c4ee89d7099239ca791cb0115ea2bec50f94cf0426105c791554d85420b4aa4ec317214d51661d583d8a7330ed48d24d21896a0a34294854329a64e649d481bf1a420cd47b5c2a1258534862bb8d21037e3dac7339419aaea2922733d26d0fd63edc73386c12086533c16e953c9ed715dca0c8f6b207e128c31f949d07b13dae7b584eca83310941d283d89ed713540368187030605f40ef8159059602dc6658e9da4da1b043f594cf1f6e0b74a9e90389a4306fc885805100d2019c03580752ade077c09a84ed2ac202dc15984a305a603746658d211ccf55a416e92649a43) (ReplayFast.packedGroup 6 0x13244c84949899a13244bb49479292131c2618946929325242688b5ca9c70f841ee834d07324762a6bd4d729c513c62c784f0ac5f0c7c266877cac5b0d5495f562b857a439ab14cfc30a6d589e26a91a2ac4b0ea42ea56238aea16cab10c3d301260fe4219561f8d8e00921ebc3d7009d587628d9252a9f31784a7c561b82622cc2b0cc99101663052b0bcc1d08f63132b0acc0f0916237a475c47d090a23aab09c97f016224d2b08c28303aa0832985d30b061d4d2e2f1839d098a4d2ab07c679064a0c6491b560da3c2582e84392faac1314ac2eb5607843e0702b02c575209a580e1618664a66312f499884b6ac0347149c555ff870a3cd2afec35d08a148962059224a967179c0f994b30a754f761a784cf0bda164c9ee55838306560aafdc081010a022466155f98d0e036423a55f789ae4bcaafac49d08b157ce1e5848127a157c6192829f05f957be06c8118abdb17dc2e3489f8cd619b444f55938a56564aaf5c5792bd317e433b9012abcf17fc8aa55e5857257829d0c2652741578e0a281391aad578612981d09d0f00d40198e86abbf1a0c3d055dd96a20c9457f55db83f60b1c82655d986a24c9273ac66b09a21df26afcd5f027e04e46b74d5f9abe051473a4dcf9b9e34e26e4cdc91a5d374669f8dd1027637826eacdcd0276376a6e7cddd0276373a6e4cdc902763752aebc26b0c2557560ca870b0e65574e07380f901f632baae8c0a7019d573e1be837f1c2157362ad81deab97129409855c98e16065aae3c09f08655716033806f0865570e1cc84b6ab830de46e055bf853e0bfa975c0f1031636ec97555bd806a00cc6ac55bb854e4352873c16521ce0332778c2bd1de156e62a181c2aa470b545514fd1830e3f4275ecebd2a4556de13081dcab6b42c406e55b384b60a52a8fd51f02f20562ad8c067005553d61fb83eb09f9154e2bd8552a5f309a40f152e395ea0b6454e517f81b2046a3d0c52d06d215c23cfc2a1299d1e7633490b50ca250fa3aec0bd20591c7e33985fb0d511c3e1a484bc8dc7198423945238bee4fb497d44f188320d4431592912649137e2c68353090214ec7e19434895347c415c81b2878714ac2b643bd841e432a19bc3e902ea4b8a17bc321038e0b3217ac7bd102509ce97c868e842b0ed425b41c982ea0ca4ad741b3a9ba4eca0c9c4c706321df2045c6190b7a1514306852103ce17dc33886890cce0b9c16e83370a464784a8a817504e618b43e987d50fba1f1c3db917f2532171c2a7855107de093c00f81ef0392022c109832d0eb2019421085b91f4e3f54693408b849e05d40d987e10952022c3be82f50429022e00f83ef09e2137c3ce879f0eba1dd4032870f073e108426983c30326022a139c6710bee148419b91e12a2a05d429182dd0cce09d413981e90aa21efc3db87c70faa4a642e394f507de13d40d986e30952137c3ce87a10eb61dd4196839f05ea0ef43be41b385ee06cc10ac71f0429148e29085f70ce2485c34781e90a4556be04483e920a556b628e87b90a69502e3a582fea04f502c2e244afa04e12ba928c66924a156ae0c68319263d56a66318bff8bda2ffaad3d02f088d568e80083fb08dd566e110821b001940660df9033203156460fd81dcab1f02640c49082a2b70984039403f807e456c070558181321414aa9557f8ba23e02abac5270bad51fe20e85e728fd55b6295917aaad30a94168554187321752778c2bb1de1549e1b98f82aa4b3fe4992551b89aa202aa87c4d1089954062f986c4a9e7198c32f82d0a9db47cc7e192c4a9cb17848f654dd901e53563da921ea90745ec10f94d8a8db15a4a9a544ba05a070a8f8c67723e1444e1259112a893012c1ef51e98bc247a27e5c5e12a01260618e94828e7f260439f4f859f0a3f2a9f1c5d127194afe2f092bea2b301e48ac516b899645aa91ac66d27c541be00d906ea2a7059c8a94809848e20223b2c01b0ec941fe2a6923520fe07429f2c7190d96073e0128005039d4f5e0198c98a7ab040caa6535f8cd24d7a9e9c4fd23ce1ab29dac4c50e214e8604e90a2a44b097c912536da6da31b42f48bfea6db177c2f18c00a5ff135c81c428980da01bc3094043808606ec14450e5a582342c8728d22a53b00ac3ec521185ca2a9a144c0430b5a0a24a76511d83aa4b7a144c359051142ae1b5860527b542261ae85429e4716b46904289808606e402185ad19ea0a226fec08d00a133d6294810c8fb706bc0af473780ce0142144c0430b5a0a24a698525276a4a9c8c386b5001a0a9c94e42898d6a0a22146d59b170a133c5c94289808616b439b828d0fb65374791828917b31a1c06c84750a52205619f854285130a3402185ad0fb651b400693a917b2560426a94dd1e4614a4153854321aa0d34337828900d2554c32385f3275a1aa440788152ab2562c9eb4815902a1eb440787871bfa1fdc26493d509fe02a4a9347f7a9e62a8a144c1e50512273a3edc0430b5a1fdc141828d001a1cdc14590ab06820cfc4e78687289611d488e80d901b61f6a3fbc0430b5a0a0c1458bd929da0d044e7428d8e6e010c2d685271a42150c95391a50bb60cfc30086030fee501c7d9820d051a250e9d0951b26d90a36013805108620a323fbc2050c7a1f6239bc0430b5a53b49e980430b5a33d4a6e84a308f214a419f92ff237e4b0c9f284d50532))) (q (ReplayFast.packedGroup 6 0x19c0f596c7032e13bc21b80a71a5e094c00e81610c3218d44008d452c9a1cb2b63c5731a5205e4696807f02fe34ac01981871a82029c6978253003a0584382905dad521b6282dd6c70ae75b240538d2f0582094c0b0857320ba34b403f90f88ae7029c69786f120b607bc0538d2f058242c46a1816100da15cc87180812d8b34c4699829184760a4231ec63d086d5b060bd81851a5a039469456a987e60fbcb5456bf87de436ab5ec06f00ce10dab58c085010259ae69680d3190956460c381831a52482c368546d83fa5a6a804c24b2d89029e0539009190a07f46a190b187160dfc834d6b31a6d41760bc81771a5241a4695500983f6029e03681dd01b6564405347498abe077a053cd2900da32143a480a71a7e0e4c1be8d4325b234e23a4cd2d02f634d40be8d4128da5ac2053c0a728da3512053cc8501ca01fc0b096c12cd61d24000800320de092c12880a71a665afc698474981ca1d24b35807f02c24024012800720b94026b6480190e92058403f966b21a6413c6958257030234d23a4c1e7201234a4b5e90b10e915af60f3806701be5af40148c84ad7b5b1c804c1e7201232140748748a013079cac8474980da5af46a187fb2d7a350c2ad8d450e9234a40c2818720111d26b5e8d430ab635142af8d3907ea1d2469c854502c21da615b80d10de71bcc3b487cead7b07dc642546d80da077c2ad946d1a72350cb5e959180ce00b2858c06d21620354ac856c981f234b40bc80e91a515b1e694817901f234b2b60c3f507ee34e488ac45b1a8107fe1fb820303fe350c699824b0c3e021488a92d2acd70adc3a4c06d03b9029e0538d43190a01b4b6192d91a720dcc69b85412895029e0538d45190a1d2483ec37f1a71029e642807f014e34ac0c19009acd634d23a4d6c3056e321403f818b019234d40b0856928da48fc0f38d33022641f446486bf0e924022053cd352d825b1c69c83f5014d5b1e69a96c1014e0fc486d56c58c3e09f2b61c18b019234d408982bb1151029e053803302c20aec83756c184a2095c1258d311a6a34ccb5fd0af06623baab5ec37f190959ee04b967aad770ddc6a156b986da34dab5bc1e72d6b025401656b18d4e3512069c0d31a865ac40d78d3f06f65ace19f8d38ad63034c6a18d37035e0e1c69f4205840a34cab57cfe11a655ab62ad923ea12b0e2c0e9c33f1a6d034e04a8fde801305c400d82c100121b6c84a909b0016074a004c0070012034ab55cd4507ea0fc4b54d0db1a715a9e62b847b184d5a961b48474ad4700ac64242c79a520b1c69a56a181be0394b4fc0dd1a515a76374969d056e0b1c69480e901a15a767de8fb31a72156cb4dc37f1a855a6622d8d3ead2f1c647ff82bd01a15a561bc837d1a7a141469f56938db200240e6569185e65a3e09b812ead1b059c12486d8849f00d412786daad170e1469b50e1848e093469990e11a6159d6b3a826b1a895a1e012801321aa34dab38c01f07ca00dc043836d06ea5a1c69b8d3f1a82082c69995cd27ca1b64382872d20165a1420e827d04f607a41168d2f0a8259c29f2c16527c95a262058612ad0f00dc1bb8d43041634ccae6967f1a5a021c1f3801f02d21b64b4355cd8486091c1258d2f1a8a080cae65687acfe34b427c816906ee350c043870520165a1606f8196ad0707ec0ef567587e659d46a0568180160732b3fc37906ea32140d78d3eacfb099420285d10c2d59ee0ff802ca47b00d491e53e588be34a20c7c0f927ca1c2c0c7813703a20ae469a967b006a00cc698922b1a5559ee36c88070d8e0014995561f806a00dc6988d3b07f2483a0e8c1d1100a1c4c000961eacf3401c12a854d07ea17cc0e38361220e02646a1856f108e0dec0158d3f035e04246968d29010a059415e8804a00f07b40f58d43190a401cb3bd1071a79401e0f483771a860de4642820904aa15341ba802f1a7e042469482bd2226401c0e8567587ce563c69e43d187a234da86dc3451a7503ae69480eb21b559ce0c581631a56057c98e567183f60702b37c37d2cdb117c69f566b8d4e3502aead07b02ce5752b34c04502bd599eb338d0b06f23dfab33c36d06e6346a8a4d1492ccb1204246848711b5598e060902cacc322fc54e82e517211abe35586710d5d22462f68890891712142458c0cacbf2eb423e8b96acbb595418b8a92acb72bf41928b4eacb311843325657943e0c945174ca1994233140748e1e994303f46505097997611f450acafb064a2d322a9c51b0aa5246603f909692272e7c4b180b31559224e06b81189113222444989190162244a449c0ad015e2852444c89310ca02cc444565586360c545175343a68622e2b29c0f901d23862b28c0e501a100f601e8c5eac9f028c837564d87ee1b621e1c5ff0785592e1898181061906760ce8516a5d34ba443e56498992133448552e993ae063448351e5a3ca4c8a6ddcdbb25d64ba274dc37906da343a37cce9b1ece398c76b86f91b65591e1c18f92ac8b4a9c1af564389a2134c5e8451f8996147ab20c41b0a0558fe21d80af089137461ce93809aeb35d46e852cb8cd24b2ab1ec6b1052558ee33086630ad54d260ec820ca62715dc1bf93129b9f1a0434c4d6b827e35aa6b0cd611b9d336e3309348999333242e18cdaac7307642b88663059958de2f184d30ef958d69e892beac67164caf9563192fe) (q (ReplayFast.packedGroup 6 0x34fc084900a8a0b034c69684f909f659b46a0442d81a634b4b388d3b06825ae2178c1691a590b1e0b98175058d0ba60fb96ad1a85093e179915683a3036408940eb9a5205c4075418f868e17520b6c16d1a66350c31a83ff081e093c0349213013234b464285051a5e10b42c08d29031e07440b4845f1a81074615b824703e603e4b5885f318de074469b80132656426436586cd0e161d1c35f819705d209dc13e84cd063a17ac92b41d1848e03e4b5882b703e60d0469d833f1a720fb417881d0831f34cc6968c851a5e1604694824703e60064b58806501ba45146a0846309325aa40b48d39031e15141b98d370a8216ca2c0c2bd0fc514160348504849f093c21645058ab61852216cd3f220e0f8e642833d87120df4834424f8c6a0ffc21b8d332d62019428285111a8234b4b548169067a34bc00e81e900e609ac1328d351a620ae47d8824e867b09a42ad87fa82db350c31a83ff013e05b48838559190a34e421b837d0a1e34fa0b6c3ff1a8618d47ee4125824a0dcc69c412584b601943a48d432cf6321487783911a79018604f858080af019402b825f21d5015e6968c851a664c3c1f18065268a34bc02b8d350dee0184282842d2b9e1852030c2b71a5a321498780c900c20f8c03284ed067a12949058d2b2ca21bac37886f50eb61afc092816d05e634c4111822d03e641ea37bcc8501ca5b0a19ec3e3265234ec1f68d390ad2116c19e861480af34b464293451a5e0f8c98780c92bca015c9948d3b07da34e42b4845b222e0cf669f811508a61ac48a4405780ca4c3c0728057241634ac37b82f30fce0cf47ff82c305921b2c0f99686abcb32140328505085a3fd4ae7c5690ab6573c69c534580ae018403190f88def01849a284a50dee1f9a987c26904d634bc9878d34abc3438464250078a9a401c3b3c7670f9d57260fd8d2eab2307bc69755819a6a483c698546d857a34ba377cd4108b61bba9ebc4691a8148b6696967f242544860f78c84a1c30de469e507da8da077282ed07d1a85416e12a8d4500ca0ffc8704fdf82e2006c04186c7000e1b6412982491a5e34ccb3d8c85247e15a46e2c3791a7132661bc8391071e34e46a18d3f1b8a59623fcc1710036020c0008003019a41d491f83791a7215a46a283eb04ae1b6a399c01d006a020c0f782b921c6426c916824f1a8205c4694845f0ddf0e3c69f458184be428a10bc251042d0dee0698d2d2ce234ec201806506f634cc04b90dd0c6e34bc2a68d4486f715141bd8fdf00d21fec0f48d2e86f7573430c80d31a5a4f942a283e70106007c7ef900b00d204243fd8d291a5e09f415e87310e5a426cb4940a7a20e0ff404c837b1a7e141421b81871a7201946a18073014e35142a385811a6643741418d2f0ade07c44ed45819a86061c053826f0b01029e1fe809900ca01cc1bd8d3f01a634b49f281871a7209a41328d2f1a62029c2a586ed08be5a5c694437b830e34e4883837b1a85160604c802d03f634e46a28d33052359e4697418781a60cfc1a281ed1f9e061c234811683db0cfc69b8d3d08b60e0469f418787be56020b0c2c10dde5782053c1ed2d5d01960b080a71a5e019469e80830b0232140698d2d052235040c38189030634a469a8d2b2416094c16080330e6641bc20890e68e67160464280670e650a462c08c8500ce0a44399c0df00550a460328d3d0b0232140698d2d09f20fa404180a71a5e00740b082911a5206140bf8d351a56094c01990608523019469e83e90b0232140698d2d01060a4469c80a71a5e1ccc0c08d3504a60b041a28d3b006e41da399c0a71a5e16046428733048e5aba399cd2b0066482c0328d3d07d2020c0538d2f02c20af4837458180ca34f41488d3903a70e140e940838106021cb35429180ca34f4148857386f23212178c5450c290a461488d2905e20424ad842f180ca34f41ba8d3e8523019469e82f11a5a021c1f385731a6a0604695829101ce4f5a148c0a71a5e091c69980651a7a0de4148457380ca34f41788d2d07ce021c1bc8c85014e34bc03382530012152c7ef8d4285e3019469e83e7014e34bc069817702f632146958d3501061fe2148cfe1190901960328c852d5e019464280d31a5a02141488d43014e34bc0f6816100de019c399843709de326406f857320b6417469a81970e121d1415c95e50b020bc282ec0df09de034c6968085014e34bc0c281811a52482cb15505b81be034c696808502c2572438c4c9980ce0194b5147338c3215ce0538d2f00ca32141488d4303da034c6968085014e34bc123816100ce00ac06f827d0e621ccc83a909b0e16065c2b98d4109ee34fc0848d29057a5a0406645738312564469a429180ca441c6424065814e34bc2b98d35030a0604b608d291a5601947ff912080cb42c46a185731a6a06246a0818102f634b403f82911a725afc6958033014e34bc00e816100ca029c697806d049a091cb6242918ae634d40c08d2b006605ec696807f031235040c28d292d8242c46a180a71a5e058403683f314163264699824d052234c22b9d0b11a86029c697816100de019c12985731a5205fc0c381791a563504696803300fe416cb268d330c864174382819709de10da82ec0a71a5e00740b0905cad8f0d1469c564da0b615cc69481791a5a01fc0bf8d2b0066061c6a090b11a86029c697816100de) (ReplayFast.packedGroup 6 0x34ec135907884c3034c69c82612d7e3502130c0d308b634e2105c083070a32120e9c0d31a72020c642846308d234fc6a083e907ee34f46a2839302d9034e0418c8500ca0df469f81d301a60adc1058d2901ba117c08382f11a81082e06980a728d9032e15b806501be032cb4f40d381a634f40418c8500fe029c697824703d60dfc0b68d4506e634dc83f83411a7507b62a681ec83a7082c1f683f31a76074c6a0420b81a634f403f80a71a5e091c0418c8503d65ac43b3900703db152c0b68d4483a7034c69e83fd010632141b9969507a210c2053c1d3014e350a0e9c1d304c234c401a82671a6a09a46a2824300fe020c64281ed1a72157c1a283471a760fc40fe81e1056e4b0c1628d2902e21ae20f6c1fd03da082c2a0944b03c107b604181ed1909082e0e9826904c2099c69a824300fe020c642855d0aaa075c0ed820b1a760d040f6420b9a8a0fd46988035010632141cc85c30bba082c4e183731a6e5ac40418c850032150486a81c303820a8c11689cd0646414a105c08303e632120e9c06503a634f483c8d3b0522082c69c429183a634f403290ec8417074c69e80650416420c6a0420b83a634f403f8083190a01941bf837d1a8605b469f8d4504160b1c0b481731a5a34a408380dc8417092c1f680372d62020c64280190db61d8c10587ce842f092c288827d0c3217d421783b90741082e2a287fa83a7020c64281d304030e446a141d3a5b234e4069c0830ae501fe69980a71a8601fc06982011a5d034e0418c8503de082c69e8d3301a6020c6428065052234c43768715210a074c039825f04ba351469a83eb0e65074e0d881d31a6601fc0388401081234ec6a290cf042d0a461058d3d1a66029c6a18083190a4cccb4541d39a66029c0e9420b9a66029c6a182070415093e28a8d2c841701940538d4300fe0fec1008d2f21be34c40d8864302da3514069828f045a082c38a9085042e436a105c08304163212100c20104b61d2203fc0a71a86093c321807f1a5e0804ad941ed86e634da03fcd39014e093c6a1864303da020c642829100fe34b40418c8506fa10dc2888d3e8523029c127816d1a8a095469c83f51a86190c0f680d3010632140ff837d086e34fcb4a85111a8234b40b48766849f34e404195e0841707bc376420584b24b9a0ffc083224107b605381d300e207b46a141d3840e350a069c0a71a86081c0698d2f014e350c0ca8d450a9a34e41a281d31a7a488419f83de83db190414a41e3ad4234b20e9c0a71a8606546a280d31a5e153469c808303a632120cac63704be0a52069c545247d033e06f80dc814f020c8588c848107029c06980831a86033c04c8d3d067e0e0c69b4187ad0601a401640a79a7a029c7ea40d39a72020cb5d40cf805a029e10281e70106350c03296b1019e34f404c80a707f601cc12180d31a8a07ec697801d0a9214140c390091a821cc435f83f72136459436f40d381a634b40678d3d0132019405383fb00e609ac69a816704d234bc1328d310362090c0f3802b01be0ae482a81cd101234ac38c81370eb20586127812e814f033c69e80992d62079c0698d2d00ca34e40b080a703c635141ff807304d209941358d2f1a6234d401a81b10dda059c970871907da0fcc3858d3b1a82065409b931d20aa34aa0f1cd39019e34f40fd8290814f033c69e8d3902c213bc05380df1f9d058604c80831a8601942a585471a5e351413490a2814f34e40b08d29019e34f404c81e70106019405381e3006a00dc4238d311a760fe4039915b04ca15ba053c3f3014e35020f1c0d31a5a07b469a8249003e0264b5880831a865a3439681e320121864a7d8d4483db007c04c96b10106350c0698d2d00ca587c3838d450c3e092c1fa81e30e5e1cb43ba86d902d2058c6a08d2b1fa20ff499484a5241e34ec3ff8d3082c307b40fd8d3501a634b40b281e70106350c697854b02c107b60698d2d02ca033c69e80992d62079c0418d4300ca587c0f68d2f20b6152c15e96792cea20120f6c0650132587c0f380d31a5a099cac780731a820ffc0ff8d44819f57240418d43019e34a41bb8d3908c60e3469f41e3ad6209f2067c0831a86033c1bb8d38819f034c6968165048e00740418d430c525ac40f380cf03c634fc84983e92229078e041838d1a85033e01b90da810708248838d3d0106034c696820b1a52059400d8fe11a6657340678d39068a07b469d802f1a8248bc27c87052d09033e0698d2d041634a407380d31a5a082c69491071a7a020c7f08d332b9a0f9c0b28765019e41dc15b87cf005a151403481e328d9033e7f08d332b9a082c69491071a7a0f9c0698d2d02ca020c3b283751a7e10b46a296711a76101401a80071a62033c3e782650ba241d42a286110e120dec0178d4109f25a12216c5811a72441c2168d3c8b03441c69e83eb1fc234ccae6808301a634b41058d2902ca006c07381871a8213e42c0870d0e0a1afc36c9113006a001c0f48d3121ce34bc15b95b68417082cb3b4581ad62065a282c0d31a5a05a46a093e5014e03ec69f420b81a634b410581691a8211a469c96712ce634ea105c505041634ca282c5052b9a034c041840f0b0234e43758109030e350428b83e901a634b406f81970e0a573442188410db11bae6968083081e118c2348d3f1a82145c07d83e9103a206c830458186ea)))) (q (q (ReplayFast.packedGroup 6 0xa84618433389a20cca19ec41924ad0cce057918e86470c8c05780b112650c8e4be80ad15910bc6475961485d30ba46e180f319590ba607180e919390b261528134858f5224290941a8583599c1c28d12852331c48d04261873a47fc25842518bce15e428d862b252214ca127c3430ba90936ae98ca0848b0d34b1a42178732508a105c3a71fb90806249845283ff0c7c2f8946e83f30c7c2f8803b09a651c20f6c5df2a61078e2fa85830c55074e3a583bc839b0d341cc944882e7084c14f8325062e0bf20b6c34d0a7505862c9853a824b087c2ed40f786ae4ab2075c3af0bb50396b1884d1099a3052069d047013a033e1a083dc819b553ca9b8c1481970f64053c3df0107024c026407f8cd63022032c6630cbe0b3202bcc9f01da03f407b402591520c9445c400b87a64732003c60d0c2a10142ed400587aa0142001c025056e029c69790af000e020c642800b0006015c0024025800e020c642800b0006001401280579a66028412580571a8a34e41bf816c804b029c69780030106321491f80251a6a01fc69882511a8a42bc0fc85670586019203fc0251a6a029c69781f904764062012c005013e34f40538d2f000e01fc6948083190a002c69680e50006018c02f807504ae1fe46a280250d8e3f7c97a40a78016000c129824d1a6a34c40538d2b02be48aa053c07f1a520af4001824d1a62001482d8d3d048e34cc0038083190a002c69680e500ea434c0098d3726660802003c083190a56440018083190a001c69a824904ae34cc1748d448017000c002809b1a66091c1248d2f1a6a029c003c00b000d029e00292130106321404d8d331b8a015e00182491a6a0914698824b1a8a091c697805f00fe34a40028075010632147de82c3059203a4b43969d0d8d000e002800300ae032c90940578006020c06680050142015c69d80a72d8d015e03f8d2901060fc41f78056819b000c002809f1a7a032e0538d39010632141f486ee814f01fc694800501060f9c1fa83f31a7a484c02bcd4500ae3502005c00500d2079c0ef86850106321416180ca8007020c642800b014e34bc00181e7000e0b0c16480cb83e634cc032d0d5024a34da003c1e72099000e03f8d290106321407480cf0016029c697800700fe34a400280750106321400c904f0006004c8378d37056e0732003c07f1a52001403a80690106321403280350066016400080071a6234ac01283090d8e1ba419980cc814f020c642807f1a5203a40ff800b0196029c067c00500fe34a40b28d2d242605cc6a08083190a59fc1c796991a71029e0538d3300fe34a40418a0b1909032e03f8d29000a01d40418c85006a00cc02c8d311a564c6c38d40a780fe34a400280750106321404d8d2d02ca43e2005c005010632140058d33013e032c69e400b814e034c00280750106321400c807f1a5234d40b881610db6426c83a80cf1a5e0b04075800b259d033e053807f1a5234d40b88083190a0064002807502c21b6436380cf1a6e07360028069010632140ee833f03fa4172067c083190a004c0674161814e34d403f8d290106321401b8001000e34ec1a08d3701a6033c36386e901d21b42075c2c10399034e0028069010632140f381eb03ba34ba067c00500ea020c6428065070a009490981e2814f34d40538d2f019e00dc69d80d3068234da069c005010632140698d33013e0e1469e40d3819e00cc6958007056e01fc6948171000a020c64280650416484c69680e5019a42fc37881370eb60582067c2b700fe34a40b8800500ea020c64280190db21b6c3829075019e01fc6948171000a01d40418c850032019469e9213013e34b4699880d22a634acb488918819f01fc69481710106321415b80cf0d7234ca067c00500ea020c642801900fe34a40b886db20ea0adc032809b1a5a03944068c991a560a94b47906281970e1469b83792d65029e03f81c7059501fe002807f013e34f40418c85071e34fc2318dc480ff01fc69c84631a7e020c1f1407f81063214699807f1a5e029cb378d40814f091c0418c8503d600141f980a702d248b2053c00500ea020c64280a70ecd01fe0658d390106321403f969b00ca03741628687019e155433240cf800a01a43fd40cb80ca01fc06e82c5267101fe0028083190a032c69c84631a7e0e3c03f40cb81b20014034808320fa3212053c1ed21c101fe909811c800b001469e8083190a5a2c06996b2800b034c69c8083190a001484a816c800b034c69c83fb0106321403f80a71a5e07acb588065000a09849078d31067e34dc00980cf0eee1b2484d80250196438a067c0d31a720fec0e98d3b1a8a01940028261241e34c42e180eb07420ee488c80cf1a8205a412740cf88d2142c73b400583a634ec01b80d31a720fec075807f014e34bc1238083190a07acb588065019e48f40029580819f01fc0538d2f048e5ac40e98d3b006e020c642801901d61b843bc8d4522c61cb40698d3903d60cfc19e8d371a7e004c231904f1a52039410b8d2c800b03ac03f80a71a5e091c0418c8503d65ac400c8065100e201400282b70582413c0678d2884c334d40b8817527ae34a20e9c0d32d8d03aeb5582911a8201fc0538d2f048e5ac40418c8503d6074c13080eb0dce34d2148c07f014e34bc12396b1010632140f581d304c203ac69a806507d20fdc1f78d3d1a8a) (q (ReplayFast.packedGroup 6 0x1b7e94186df1a9a0f1c72f4df3a2ba37ca987c6850a5a15aa97cc2dd16054bd60a29062a5e7501403892709fb3149c7ec881ca5cf0494202917aa5c32a7418e8952a5b7203c9fd52d9919a0b9455547678a9a1d9a967c0e901c6326a6decdbd01e6329a95bc21f04812fae694943a931f4fdc62a496f931e25bc2668bea830f080c2af8186a2db2f441a98bee9efb27dc8b681ec9e3b3e3c78e85c31ef94aae016806903b94a4615e8e469beb038c7344ded800637b41188df49e8740cc816833492e3518c26884cf12e13c8629783b50bb92296191887701662292369cf211b6608c47a140a5814a04fc3695279a0fe04ca8a6c2b5036e442c017802d00ce41048a6527385421992938c09f086d496e267835528a20f8a928c6610cc615b2925c04d07b948fe91f8bf50be22a0291fc5ef0bda295a91eca8b15021794631522f8bde17b451c522d8afa146caec52218cee135c356521785aa2bda24ac49515413eee33494f885ff1d343c982ff0cb63eea909c5f32417163ca3f48e591ca1fb28ffc9390bda25028fccafd0bda2bd28eac47d24bd4686333859329f12bae2c985ed15d51c1626b8704a2d345a45505191841e58228c5c21d0bb145f63438474a2cb03640628116a2c7164c4ec515b92c6131c5d54fd98c164552257c4d1024210ec25795be8e0b048426387049fa72514192893680ef01dc92d4acb9fa63f6422848e58f0e497a453c8a72c2602bc0568aca914f239443c80b3114d454e54990a7151d44860c6889c931f132c269898e9d6739d43d4866b069e105c23d86ed0a060514951492d899224b2756cfb72451187e7598ead0c3e3b62759c6290c3a3aca88ac66b0cda2a7a4dac66b0cda26d2889d46909a2525a881d6170bc25a9a476c8e90bc223b2877c92510d60b944b150eda1d6179c85f50eb93be2aac17088cca1cf2e642fd8b9aa1c3314c7048c56a1bf177c5dc50db977617845e250d3a1a623d42f088fea1a7179c2ef88f29a7b4b8c5c8427f84fe0a1403947ff9a7a2ec23c7c44d0f1e1ffa867c78f056142fe55288c705c22762858c45f229e12e2851d3c717792a462438a90a12b0c9481c42738b3209ca849c6712c6919762f6865ca10b130cb1f497d8cee25f2841c2d528512b5e2648ad69d370ddc74d507f87564cc283ec5df2bd9154e3398552a0f7179caf55069893257ba42ec53110b90ab629882ac9f830c6c7e04fbd89a23ef231ec09f0c790ef634183bca0bb08b4b2e505b820256d282cc4932bf14156202957ea0a700c4ade504f82fe04d21ebc09307ad411e34392daa0874bcca94501f8cd649e280cc4032b0938e68218e38a01717849de41478bc2051a804c5e12629401e26492aa9fff177c82c4143868a050a7efc66724e13f46042915284ab095483f4a95899e2a523e0c66d0f813f062f782369f7b0c748be4fb18996462a7b9c4ef2ab539de2f0901e9c9b130c9254dc589964642500c5931401351619f84569a871d7c5d5416b82d657426a0d5b101b934fe0c0920e85830b04b33837d06ea0dbc68442c1858234fc1c483811a2134fe7b9838f1a090b061608f749a7b232c0c6895e9a77132c1aa847d2c0134e605d820095d7199c38890b50f5e194495b47ab890e1c643d487ab0f6a1fbc57592b69a6f1324aaf932c9a6b4ac49374d3389965902698c361254134be3f2874b2b7d34b6339857b0bde42d2695c5f90fa134a61a284b6896317a42584d138cfe1a62683c34d27891d862648760994353749fd4c9f8cd6463a64cc0b9023932161b68c308cbb133c32e43338cd60cca638c48128e931be18f85eb0e2131ae334857d0a3617b47fc95d8986b1a14b1c4c318a3615f42a74c0989024f72160c2c11f2508ce2f5823297c3177c90b47e78fce3ecc1864b738166543a39ec5350e7a1ffa5b1caab16060b645e44a6194c231ac2fd8c6c94c317dc2fc8c6894170eac1ac83de8c7b0ffc31e49cd8d0611d24e1c5e116c525f629085fb0aa108e618f803b09a63f0411c49338a5608aa48cc5f12c5d23ae2f385f727da4afa40ec5db0baa206e13286148fa31f44315480d8bf20942404c44f0185201e1a0914684c313141304805813606b210cc67f043116162c2942e8fff0a7418a82b08ff71334a2747f9859e412c16847e784ce07923f1c18106751f3e9e587b281ff0e7407f85c48f6f0d34a7b477589aa524a3b2c325146d1d8e14f87e08eb711ec51d47598f6e4c123a4c4c908f60d4c8c147338a32194493985d680cb01942b6472f8a5e176a38dc35306a22f5238cc4cb29cd1c5629592c28e1b0ebc99847098bc24cfa383c55b25f11c16821880f0e9a1e4c53082fe8def245c18b89448deb0c7c51f46ef863e0c6451b46ed8cd64752375c12f0266060c25b46e99a120efc68346dfa506393236dc06929351b4653786b9a10e4afa321c5f71f95190610981ec8c6f139428b83fb08e1184605d84528b03171c92a82fc8ae7023c02745678d060364b52455d89ae47e22a4c41d082e2f822a3d33b0a2a164c2c38c5c8a2b4cec63284dd8a624cec26e451182c2164c9e844df8bce137a285c223045209949934505821e3f3a258c41b0c5510b62f0925087ef2dcc61a40d581aa0a94a0043ef8bfe55b21f6c60322050f8e1aa932487ab194c268918e87a3036424b96a4877b14b41b4856a86f7) (ReplayFast.packedGroup 6 0x32fa501c2bb1c91248615d82b91c51218e9488ef4905b177c2fa862a904b146c2bc85328ed3087c8d483110cc60a940c4907122f51cd633494148de7199418582228de3133485a46d7862e0c6449046d58daa162c2cb8c5e8dab280c2be8a0884af095c68e95271f2915265308f7089f7135c2a443f58cc619842b88fcd2c750b0e0fe962284f717542ed8265044509e61a8851084af436474d8d14849710942158072807f0c7401f419d893219fca5b41918bd24a1a0c3cf711ec2170c78b4145a57e475c8f440e1892e0672064cecb1d2e04e46ff40a3a776318c2c78c6c80371a9c7b1401583f600b495580692d0600540c3833f0d0a397c150913e802b07ec955802d00d25a0c00a85631ed6006a03ac3712c8d018e89a960680bf3e247cb836d1f45006e0fd802d002a01a4b41855b005e006c020c4991fe100fe5b980b3219d006e0fd92ab005a01a4b4180150ab6397c342801b054a435200dc1fb22163f8401680692d0600540df8279255600bc06c89cd092e1ada00ac1fb2556005423c93bd22f9005600a81fb005a01a4b41802f25564c3c2aa809900ea3f84b5a910b028a006c03180c9007e043c6d18f391d9e3e640188165267e0fac161906c807f0324031814503f6442c9558fe1005a01a4b41930f0aaa005415b80752d6a00fc6b88da51b0e000c31080e10de21afc02f822d04f500fe0648063028a00540fd802d00d25a0c01792ab261e155406f82b700ea5ad4018803f1bba3b4c05183eb20de05c40c88eb6807f03240318145003607ec88592ab005e00b403496830d0a4c3c2aa824b002a037c15b807502ca00fc7028dfb07d60f1c00b82c3008100fe0b28031014600fc83783eb1ef10326031814503f600b40349683005e4aac9878555056e0264b5a910b1b423e4c766810f1c020b0c8ae406383f600b40349683005e4aac987910b2d6a01d404c82b70d0a155400a824b028a032412b854500c635cc6da800307ea1bcc070406383f600b40349683005e4aac987910b2d6a01d404c82b70d0a155400a824b028a032412b80df0062018c6ef8ed901460fd483781912689018e01881fb005e5ad406f92ab056e00b404c8075221641dc1fa8063058708b402f425781be043c7d28ed51b5e0fd401890768497150493981c281930db416181fb22164aac01796b51fc200b403a80692d0600540a2824b261e037c15b8d9b1b3a35bc064810f0c421684a69825710c62094171902d10590b0e0fd92ab005e5ad4016807500d25a0c00a814507ce4c3c2aa868501be0adc018836d1b06043c12b8ddb014641bc0b896051d69095e1f390768193051406481fb005a01a4b4192ab261e155434284fb0385092e125810f06da3cd2125c0df056e092c1b68d8484970f9c018836d1d5237c40b2964e828b07ec01680692d0600bc955930f01323f8412593bd028a38d471b810f289615041b68e30828b07ec01680692d0600bc955930f002a092c9de809904ae043ca258541028a39941b68e54828b07ec01680692d0600bc955930f002a092c12b810f277a007c2aa80df013201d4b5a910b07ea0b0c70e8d4f1b8600c40a290630322390a161c24b07ea07ec01680692d0600bc955930f002a095c087944b0a824ef400f80df00ea5ad488582c306da35240188e191a9238fc97a8dbe858707ec01680692d064aac98785550321095e9de801f03f600b4034968325561a1404c80752d6a442c6a88e6b1cc2387c01883f50c42095c16190d506da394212bd31b1c8a06fc0b3822d20d9092e7f081fb005e092c71981091e71092e0fd802d00d25a0c955930f0aaa1a14125822d0ed1092e00a81fb005a026403a96b5005e442c1258e591cba386c6a58e57021e18846e091590e6a1b5a125c1fb005e037cb5a910b2bb604040848e031b463d6476781450da900560fd802d00d25a0c01792ab261e155415b8fe12d6a442c00a805f045a095c1258d532bb604247ac82491e71092e6e3824b1b4a3e64769915d021e38126e3cf391d56361c0878df284af07ec955847904ae360e064917c9aa739741258e3284af00540fd802d00d25a0c955930f0aaa354c96182c51cba095c7204d5383f64aac01680692d061a14b01401583f600b4034968325564c3c2aa801500bd1da6939935c89f7581498d405f83f600b4955935d054201a49039682802b07ec01680692d0600bc955854500be0052031cfa51db236d4087915d1c19017e031805f01be1da200ac1fb005e3f846a982570496005427d95db02123caa27dc1fb005a01a4b4192ab261e15547f08e2f03230b0c96140159aa6092c0fd802d045a02647f0801506ea38d200ac24b04ae017c0fd802f01be00b404c8fe12d6a442caed81011b063ca47538def09f600540a281909aa707ec016802f01323f846a98e3d1e8a04241ba8f489aa707ec016802f045a017c04c8fe12d6a442c1248d53278a371caed837522bd371e9e281fb005a02641ba8e649aa7037c084810f1c46354c6e3801526314f1673595db1edd4ef60fd92ab01b200ba9a2c16502e23ae26b1c031006e358a7bccf79078e369299fcf930c423ce299dc6690cd63072999c32516a94cb66268c6518c64acc61c531b8d0a0a8416750f186322bc487889c6a62b2bf45de82dd13b14a0e483893705ba258a052c0150149397e0e185252b71))) (q (q (ReplayFast.packedGroup 6 0x30415a53bb85ba271a4c6c939099624fa4c4d495131925264a48989181927ae9dd964913d5248e18d831f1245383e3d28c409327264c2698bee8d1b383ca2781bb0b0e167434689daa8ab0b7c464544f8b261a3496b4e0f8b0e1a34553868d0b0e158c707544b817e49a2989ca4706362aaa97ecb0305be2332912c5252111344611f92249a0b4c4c97e8d050706344286cc49326c12c2626984c716111a3686c868d0aee33d2a1ac3690d7950565208bb902e62d3a9e2ca411772084c5a750d9a78a50542c990d8a82b34e434653d1863e2902346d4150d1a4f442ce85990376277aa17ca47062e2d52a14c4d5081e3cfaa0ac68d0ac61a242cc8b628d1b4f442b1868d037206f4562468da7a21a34a0a541b962a131458354158ac61a2476381bb0b3a274a9ddc4d1099224329dbc31f1349283eabb86aa8d1b4f4434681bb27751a3634686b50d124f4402194d30d12158c3fb84c9069a14942bb868321aa4edc14c92e3082e1a247c286670fee4b8c50782d9282a3acc4924a0f926e00fc9528a0ea82b0b64a43540189a252b29ddd3d10d0614942b193bb0cc94fce16f88c6a7db53fc55253d1a7a24f142c985630d124f960db9314a7bb12045cb53d785b22a9286cc56315fa0b7c86c53d1a78a3f342cc85931776164c9e88a412952164c5dc85930d6a2d3c9448baca7a3158c2c98afc91bb123424088dca797130c5d14b2589862c929e2c5930ac60f329dec52d0ad94eee2bb938b86d20fd29b7cdfd02bd3dce035829294cf3dcc9f984c314cd4d7612f820ca64b0c544e3492d86ca057a494c92d125213345604a8395064c923fcc6630ff14a1e18e9636a19f382499f948897cf0a946204a838bbe17ac5414bd5a50e2f9c2678c0e949f293c60984cb17a9293e2648a4e9843314461094a517f127e634385770a4e44d40dc834121aa0a9413d456393f2158c86785990b0e2f029a2c1d92bbd4cfe26a95c293f316742b1859913bd27be4fc84c913dd27ce4fe84c913e54c9663385e515094c6e90294faa6334dbc54f45638d6a158a644cd6106fe0ddc6448c9ca61f28f418f8956a1bb41cc1204c8da2760b2a0edc6850c0e076c2b64a59809a42e4ac44563a1ba15dc67a90dd191a158c52c8689008643740dd90dd0b0e25944ae8b99154e2ebc5c5831d1d6617c40dc8a42a5eb0604887503d958e40f2912c3d70c8d32362b18c8ca4230b9c4834c8d8b3a32328c3c1192d6a045a733c4932bf9296686e83591cce43724e6c06b00de06aa2b1c68921ba15dc4e68cf50ac527362bb90dd19ea0364867868921ba4fc42bb86850a4a0daca6980432c8a461caef83bd06d24c2452c81db002a2734a559241237603140df811302fa458491282408ac7128caef85630779235690888c88b8f2b7c5f78a5117e217ec2908c410b8e084c5ac489990e6235401d889892d7133c4b552ef8bc60e74a4652d78b0e2eda948ca41062e2d3a943c4c909962f4293eca43062e2d42862d0c518b549ce00692538a5e4b0a86ec58721b94856474847d11b943762c990dd176d28be01c82408def1bdc18c831f145d481e2698bcea3af133c606456b9faa046a1b5c60506d615aa8b1c3612c75457e08382d0a2bb0b1423b5159808e01ca89cd0d507b144c6afb8c0496d3130c2648b68a1bb433c86e45638ad2158c4e682c5258543762ce9162a1b3164c46350cf83b21a142bb87a0a0df44e408d492d89a224b264cc1a1193108e62f8823880cb1a1412e825f00c941b626584c9179d147e2f4851ea0c70c745525023a3c22ee27f2c599177526264a484d113113f361518c02949b1fac7db87ed0f8e190c52691e09f8703048194f79875a032a399c3210e653dae1a688ea9ec30ed40924d4b86d22a62598c12b0546352c8cc818916610bfe18c832525fe135c09082ff101d110e3dc84429e6b12743084ef1891e1142382c3190e093b4e18f935e9d9f13842394ecd862e4d7a75bc3b50ba93aae025815a9d53084c8054e9b8e9a429a74bc4d725dd397e09084c71cbd3996adb92c89cbf1f943a590a69cbb06840ac904f022d3966304860b00e539560d0815f02b2442c82781149ca3182496b840122a90a4601d82909c9319a49294e41899639ca71ec7b30f4a3f2a71ac5190cc938ce05d902c8dd301a47f246df80d601bc0d343c18dbe03a437483c107760f1c6484da59b4a0572718d421096d38be0c284769c5311dc711d54d2a3d3886297917a9c3f147470ec2130b01386e32890b49c3302dc8fd4e05899e0d5469d86510ca6408c9924e038cba4e2a259c04b289205741cc84b2866712141994e018bce56b26ffc321295d37ee1ce81449be7179c9b54df186b246b409683af202a10ac12583ed04421762397d1ad075e0c243974def843e53640924091aae202441494dc7854602fa6e1c52f0cc9370602292b69b7f12e4aa692ba9b5f18bc2584da5a262057a0bbc17702a2069a6d1d2b7043e04942ec86632c9601826d0d4350b3248540c84c8f813e4372374c6e9191d36761b98efa9b3718c490a868e996332c407c8e209b0f03a40738cc69b0b146ca2a4d1583e634526c1c3731d9935ce1098e769ae33f0c97b473d81521cf26b7c5fb2015354e1a684509a7717b469d4d4f8bda146ca924d4b854649f26a4cef11c8134560f48cd4997f594c6548a0981ce) (ReplayFast.packedGroup 6 0x17ec16341ff89a607fa1eac64907a91576260855ca44b07dca5950278bbe409a544c667151103fe2f180fe83c7177c0f14085810a5a32004c2530011402604295d489e317b42784589a96e2f0a291c5e70a45022e2c4808a929b2534ab25007899e402274dc5e1200d050e33f814294b7168c9124a338636287a4a6d477090e296a48ec91d063e0c5c4a6491d94660c6448e417382e63a6c9268479036e3f3437b8ff70902514a926ce9b02e61a340db924d0dee38a40dd903f252251fc97ec675260549360db8e9b02e61a3415191e3037624b49e891938ce24c0a7e2c6a32be6194c8c94e9b82e61a240db8fc51d3611e47e686f7206a5574a29831708fa2d3274dcfc5036e05cc351868d25fa0034714948b28a63a6c0dd902d252202a497d93030f76194c9264e9b82e606dc7e292fd001a51fc33a8173036e3f1497e800d0d1a38a4a4594532be63a6aa45c75d017a51fc22b8675069a58d474d52fd836e05ccacf92fc9f8b3f14a45921b24d5522e0db81731f9a1bda7e2c1b702e61a8c3468fcd0dee38a490d945303764a4497d93030f76194c33a878d08923f14a3f545394760c5c5a452fda31e0b7c97cc86b063e223a8c7c937063e287a8acc6f512b1402e5788319126d3aa6435831911713a6e0dd92909c53291418b8b529c3728ec18f89549ba70d44b1a4b4192a60c7c51c492d948a0c7c4af48bb96a60c644af43e391960b7c5804173836e05ca1b5c6830cc622ea0fdc1a302b1075e1a9835111a105ce0dd959f1f9a05cc35a8dd302e60f8c2d389c30d062d0470d911323c602dc331836b2bbe075c0fd8365125a056425f915896831a244e18e1b29364ea45a04e1b8d1a4b347ef4dd39a720f8a6a2d65b0bde595a5bec353160d2d0634686750d1e1fb43a69463099e2d021f1c3e30d6a05ca5a0cdd314710f8e1f18689166b128c1b486830d790f8e7e6868d02e6169c59a868307c602f46a283bd1c5217cc26a86c087c70f8ca53907f29ad2cd63418479149b1144476c33f0d790f8e1f189c3231d0f8e4768fcd07c523b6246848711d90f8e1f1848d090e22ba0b9d59f02e505b60b6954482e7293459a81730d1a3f3469c8e1b0ce22e74261848117522eec347959d2be61fb408f8b411d362df270dcd39163929360b98a7d0d1a199c7e68a4d0ce21f9485a874b09022c7a526c173166a29f434684930176115479a834d1ff629342438c4a966b567c59a4b1fa5f22c7a59ac17325f9239e47384c111dd2c765d984c91739293653e868d1c3629f43468667287e2eea0b9d59f02e522ee1b4857487972c045268afc82e71a348b881731f9a3cd41e5867111763aa458e84df16693aa633893c92606596a45dc68d24da1fb43388f3528a6402c26f8b9a87973cd47e68481173619c42fb93dd169228ec65d8ea882e745c453e94111f9a05cc45d868d24da1fb43da948b15fa2c041e58af6a9171a3493687ed0e9a514c8058b9b09862e9cace811f214e2d4aa29c68d24da1fac7db86712045402e3a687b50796518a45dc481091a522c46e9453115a22ec1098675064a17dc80541738d1a199c3f2874b1fbe1204246948b28a622b40b988baa8231a0c2479434a31f1a347ef493b92761344261893c92772c54263893a96d30d5caa24b5f92b6131c5d147518ea2463a5aec2df1195299e5338b5d0ea2084c5b44b5da31e084c5ae84c116bd2c8ea0884c91645553ea608c0ca90b0b7c460518fa90a3042811d65b20450f8e33387e50e960b7ca3643338cce1c443d7877d0fda1a3c32886530cea0ccc57b83e3231e22ac0578938866719d43298b1911620ccc4a05495874a54ba4c4d4951312134c5f44b51862a2d42576caed154d5206a408a9eaa6f003482e44b3869a12caa98ca5d063e25da9cad395155554a65a7831515494f86144968927c1549e006942eaa4b0034948551f978a2e3c1468ba925de2f0297ccc2514c605cc5b251538a5a0d2a4c5c4e1292d0a5e11f829692f74be44ef497992f21324268898a92f3303c266897892d7454cb21896a92db547c4bd84cf12d9547e26884d317a5248e4918914aa1f0c6472f4beba28e13841a08beb0a8553fe553831d12b9418e831895aa9f70ffc30954f9830241c2a6ed34722e6049cacd8072897f05fc0aa8112825b04b425f5207825a12f2738c23b22e512ee21384ba9b9307941064d6b9b92578c6b58e7097b72f6c5e784c518092c965928b18a3af2eb42648b9692d325a4903457ba3ae53742bd93f2a3af158c57e857b29b941b683691d717c9539e5cc84851191481e9038976a2a7590c4bc4495892a454a493c98d05b2249a9e8d3d112b553762b1945515fd53669db8906a96f2bfc16c8aa69487257418f8a42a42b0a8c620448b89164852560c31716992abe5578ac1099e2acaa36d46d115152b616f94ab95ee133c57a54a9899e2e22a4dd49b1616133c58b549b89961324583549795a24f82a46c4d5096d521e0c4818508e151fe5788317143d4176b2a905d142126364c684cd09a62c2aa3ad47105be21ac26888c0a8e324dc2688af6a803500458b84cd1275242626684cb121125a626884cf12d151be16f8936a8c7518c51d52c7a58e22aaa36c8cb111e05cc45c546985461f8e8a587e3201d518e5a481731735374e5a3817317192afe12e8abe9387270c6e98bb8a89f)) (q (ReplayFast.packedGroup 6 0x1a740a081150732566c2c28a531e6a1a343338b47037648543ef87c305ba52244ed52158f8a290c04594d8968f294c8ec86a50fbe1f9498b87550f863edc5a351d99c362d043e293d106aa476208ac497034202dc0af81591bfa0454873904f00a201a493b914aa1cf125c8a384e100163cfa6e9d62d17464bbc5db48a5972e229487392ca97fb120490a469d82822ff4acd8a530d1a374ca33869c9ba705045fe8f852b363d9434686891de2201cac04bfdab363d94122902b02821a346e9828d17fa52126e9d02b0d1a502482e948505b2566234ecf850cea1a24ac290b48b0b091479a9466828316140de814087930b744e841418b0a05041e48f65048a1a34344866728c21a74a33871105ba1ebc0db8beba62a274cb1689d08d3b06dc35a95888b0b05041e486750d1a1a242c294671d8e4b8c24092688b0b374c0a083c9048a3d9424b868d0d12010ca42828d228e13841a28a990d3a2faa0a0d591037a050216fcc030b710506ac8958f07923d9433a82450d1a566c0a0868f05ba4f720a0c6750d1a1fb43da814105be1614b198b88a7bb1204a8141418f6a0b7cb1987b505be199c4ad93dd02822e8a94cc1b712f516163f687b518e21fcc3de87c7092e451c2708399068a2a6494c81b70b0a58b45db559b8d6a3d92ac8d58f07923d9433a868d270a4b84240868f0fe61b0c35a946d1659563e5fe81bd048a3d945fe86b5036e1a34ac4c0b70cea1a2416e897b262a40cca9e960c98e32e745dd962d171d2ff67b283c90cea091434686891ba6010c5fe95850d1d2ff624b86a10d1a1fb43c387c717fa50a45ce8b8f18e22ea2a14c7eb1f6e1fcc36185f714de50a43154bfda28e13845fe834515312ff6a049147272a2ff4a3a4dd38d1234f41e486750d1a4f5c3448dd32b0b120476343c987923d94778824520563cd43468689100e1ad4ac0d4851a7a55fe26984c512ad5216a42866705b21df454e8aab0fa651b21e4cf651de20d34122902b1e6a1a3435086a325c2201c35a8b2d28da10643e9877307920e743af4f659eca1a249d482451eca121c3448d390fed456637b8f8522b211f48148e1aaa9f514c23e8336aa0706dc4e953718d121fdc23e8ec69ecb19d43468f652a064dc4a53954f216a4856a8186750d1a1a3c3f687eb0f8e3edc37b82a318064852aadcd390489553e9b894a71eca540c33a868d22ba42d25e5c2dd17953d967b281bd1eca54560dc8ac4a7934ebc55153719eca1a2497ec0430d6d3d9633a868d1eca270c97e8bad1712132c85a952527a14bf633a93c89ecb3d94346868925fa4f920a0c7870282497a934c5e321693d963468f650cea1a243fb93d71d8e34ec9714f658cea0914346902b294e3d94333868f216a1fb493493709ecb091481586750d1a1a3c3f687b51ec938660d08e189857553ca6084c31855522e26189568b0b2e745cc858513a551b62fb8190a8b716b467a41418f2613445c492690282493aa2ad6331d8d4f263469302a4d31df4b1b945a9ecb556c8314dc78626592c09842df85be2e5a560cf6517750f8e0dc912a866f2b0451f42dfa8ca2e0a122c3e305be22a4246824485bf0b7c935824485bf0b7c9ec81bb066d0b7e16f9455048a11e434688c713864f247789269069a4afc3d982dd05b23edc3a587a510fa2274a368173206a371c62088c8a8ab4f640db8336a7930b7c12284871189424e1ac9458848b424c12288a8a71310744574245a126091417389bea127091419b4be189461af25e5c9d713a626944e38317265d2d7620b8aba82f305e406e4ae1a09a56dc8b949f7996a0f2e1a094c8866f0b745e54245848a2c04a2a824529160cdc9ec81731606424c57f8673079627da19bc6b5066e0914346948b27b205cc50f8afb126e463c57f85e5099a2b8219bd3d9037609145ae833727b205cc5f09093943e2c0c57f938915e12f861568afc866f2d7412281e70d1a08b493687f30fd61b0c7db882f10620cdc5814b5d8d6a4f640dd824529160034a3f8b5d27b205cc50f8afb15ee2bfc57e84c91a592c5658b8b1b24422c525aec68d048a4f64aa2834d0376424c57e43378bbe17dc5f093c92a2a0cdc3154245848a2d725e9cbd309963042ab2cc1f245a2f4aaafc5e50bbe291a452cb83073a2e4a191c8a50646238aaaec5e5265d28ee51d8b9d173219045a4482d883a20b2a42c5df0bc62e3aa3acb51154d0916122945583764f62172c88f05ca2842a0acb49042628ea9c4c2131ef9091612293f291734f444e18e7512b5091645c948b048a1a342f0843f05be51d497c8fdea42b1bdc90a8a42917322e49f94b4793862edc90a94149173522c9ec81730cea0ab416f9455111e22e401282131add1bc651c8317168d0916a4293d9036e19d434689c305be4fccaae938925f21bc41228ef08de31bc4462555d848a5512aadd46525c12f9620e8be4aa6f178c58854b38bca178c51053b5961224e49da893ca91706dc9ec5389a8de21aa642d3891759078e2fa8c8503c54a1e03895a2a2bb54dc7c2425b8cda4a1a032c25b00c9326624e8c989c0b19848ae4a0188fa381236aca010da91eae2c987aa8117177c04548258bce2092070c4e701c1358e0198d62a677199c99d5477860a12d256cc4c915b134de23e8d3687a31a0c1e847a18d0e1e82069c04701a5493626695aa858f) (ReplayFast.packedGroup 6 0x24dc26388070ebd022e0a08afd0d1a4c5c1138245137a12cc0a0868b1476463c80586b5036e0a8c94c89bf1806022c57f468b82821a3457b8a4515ea194c3459006948b58cc57b4a3b9c322174a3f49bd89661a2476383cd0ce258ca259c227048a3cd41e68141048a089c815892d0d1a3eec1a68ef084b7096c3be42278282091434484b3044e26f473394011646010c1ac8a0b075651640238fe9096d26f61138141137a2d1c4e1c4c915f526f6aad89bc844f12cc0a082450d1228ec4a28227147629140de814113861a3450f8bcb8bca3f7a5a3c14115ed29160a08a450d1a2d1c98b8afc968f2bdc57d847d1f8a2bf2522d55b14770504346868914762d1c3fb93711d8e2914a8a8bcb0bca287a5e5c689225642d469b8673069a52dc5c6c5250b46150a5a3ca3b0d1a1a2433383cd1d8e1c243448a3b1d8e4dc41e6868d1f8928ee25982451cce26f634487f7090e0504346926f0f6a4bec57e44b38282091425989bd2936263405c9594937b050457d8a3b137a05043468af515ee0d3c57a8af70bc634da4e1c9c3037a463a4e1c1bd13852916a8a915c84b74b84547825b126d28ee122868d137a28ec05d8a4508f2114a522c9bd028212cc3468a3b037a52cc7ef4a3b8d121fdc97185e3090e3f7a4dec4b302821a2451d89bd138528ee8c781bd125b2a3c18e89368967050412284b3293640ac4c6469daa3a53c2259c1410d1a091434e84b31476199c49687df0f722bd4a328afc947728ec814900a94772bec57a8afd14022bda259c141048a1a3425949c3801a51fa259caf509662bf2496c5e10bc62c3234ec141048a1a3457a8afd151e12cc49b831d06a23eea259cafb140240ac57b414182821a7425981bb27bd22e65e984cf09922fa234ec14117721a744e184b3148a091449688b912be34e45cd84d10d1a199c35a8bc518de0b743d789dd02e625868f98bbe91730504122869d096622e469c8b9b10ba068405b815f02b2047c4b084c321ce2e9a4b0c14116a61a747148a450cce1a943aa949c925b05045dc869d1386291433a868d176225845cd84c908fa1a3c3f68ecd16a60034496932e92c305041228bb909661a744e188b9128b02ec80b48b982822e34259869d0cea091434688b9128a2e6c2408e02928b3cd412248b98cea1a345d884cb1a762e6c8148e29090e42d23b3c7b50f0e14cc32b844a8dcb04ac387469d828212cc0db93de8967050437243e3a4be4c8c05484b282830914344866707c634e434e88b902822d1c16e8a3b0ece269494193bb09a249d23b3c3e3048a34e434e88b902822d1caaf82dd14761bdc0b9876709a2258448b894512ba084c2408f7c8ecf19d43468bea828322e40a087670d3a09141f18d390d1a1a2433381bb168e557c16e928312f651a44e984d1276e17dc034925706b201349e74b47848a0f8c3b381bb11721a7469c86750d1a1a2435a82dd2506275c4e989a5276e557245cc7670d3a0f8c12280b7037640dc45c84970342057c8738e5491731a74344824507c61d9c0dd80432abe40dc69c86750d1a2f2a3b3c69d048a0f8c69c8675168e1d9c5fe86b505ba28ecb198bbb1172203c8114a3b93a605cca31925514752ff60a08767168e1a741f182a328d2403c036813115830eac8a34767968e1a744e1824507c634e434687670cea1bdc8898689275242d23b3cb47048a05041f18d3922261a7433a868d05461d9c807946900da04c41d584b709aa2ff4b2f8ac097fb4c5c8ac93028ecf0f8c1518b470d3a09140a0868d0d120b74a34806900da090c374900f0262300c02682a31a720eac3f380cb249612dc86a833f0c7218fc9d4845d08d63b6c7d68f971cd23e847868db702ca01e41f88766968f1a741f18245016e2d1c24b81a102be439c81b8e5c968f0f8c122868d0cea34e434e89c30d124ea4347930323ae1fb4a9295328d3b0f8c0de83e30d124f9412283e31a721a72452c4d129151a7634e86752c651a7616e95028b0b38043ef43e3828219d4122868d0d120f8c452955f0b0a3e1434e8b471cce0b64763892509a22fae24090b4968f1a2416c8b6327ae284449291cb09a2131c54f875f1223201c778469d9f0a557c33a869d1cce444c9b890b48b0b0f8c33a82450d1a1a248158585048a40ac1f188a52abe19d4346868922ba1fdc9978ec68b0b125c5b18ec70b0a2442452d515028219d4122868927ae4364a2a45858bbe50a21f1c141048a1a341f185851cce229435a8f850cea1a2416c87f71d8e557450848a58b0a1a24021469d9f0a1a7433a8689092611441a688a487c71a241f1858494734ffc55045858d6a28e434682450b0a1a7433a90632c664e1234ec6750d121a7251cc68d048a16142498451069a2d1c35a867529ae28e48d093d6968f11441a686750d12201c452c7f7114a4f5a51cd3c920c6229624396348b0b40ac35a85848d3b1fdc76393d70bc24cba2c2c67526e24c0c9eb41418d3a229416e8141037627420a0c68d1eca1a74acd8245028204542c28a531472199c3ef86c3168e3cd45f5817328da25ea5f5d46d2a3d28e67b2869d048a050408a8f3517fa386a452c6892b362d1c7b2869d048a050408a858514a63cd4346866723b21f7c3dc82dd18e22fac0b988a51ba62e248e58a38a3b32d04987839d23b12d1e7b284e1048a125c8a383451532)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x295658a8c0f25fe301a528ca550bd617a42f38a5094ab295453f85f117e529562f685ef14a9225e3f987df24da1b5a44ac5eb0bde3192326cab716fe4b2c99644ad9c72423c40786690c9a1e4c2568c38911b2a346368b8118b22d149448c2890cb222c432888d112e0bfc44a4bf197e2234c60880e71da20db47654c119ca60db472d4bf19cc63c2476b8db3057a039c9634be1a27e11d212acfa71cc63c247cf82551f292c5e60185b28cf7304c1a98b171822303c33d960c96d72f845acc3690b652c365ac8b0d17e24a245284b3796e2334c50482bd115e22d4458920b11592ca653f8b37189529c65948b6b189249ec5384b379a1e2cda468c71b179a0d441a9841d05d22342693cc19069e2fc2609cc4b06a6304a5e6c35106a62f32533cc2b14ce1d442fb8e769a1f306c630928916e93326625898f16da29dc6b98c5497d343547784a0997d22822638c33f1de12546215808f07b51bbe62f923915011b5e36b86ef12a12d0e4cc8c3916ee543c59c44af895e2d0a48eccc918e112be48e8f8d095d2c967cd8b251a4d2dfe5bf8b429a1b0acc6014cef868e5962657ccaf08ed335612b8d0f0fb132de1af8256995f040c2374b7d96fa374a654d1192aa611c25fecce903d22df20b5cb7d048e09f439886bf0d9241d40b58389071e33540748e4e82d705ac1c08ca91a1a0fa4969416b97fa32b40b58cb6878332bc6e982bd0d8a0f02674cddd19d20e241c78f3299d333bc1c08ce89bbb38646784dcd88b634a2687c44f01813426244848d13212c4e7b183851ea127f6b2c825687271f6419f838793fa2c4c1c98387071a34225a3d0e525824c1c5a348d79a1e235c1b983851ead343e7a78cf906f23d2a64bcd61192e0dcc6af80031a1e04ec6e64ddb868220726ccc38506f23cc2687cddb06e63772685c679161127f658989fd07120e0468e49fd9a1e0e3c7c149e393c6105c20e89e693c727f420c89e2995f39848648cae99d740d41af4c4399e23d041bc8f38929f5af421783ab2c420e9409a894e9627342c5898383070a348a589cd1b07163e8a477c5ff1cca564a46bccfb06da33f2469c8d711de106446943c187b62c4c1e088b696ff318c4d08b7f1b32310a5b8ce4b16e233aa6dbc9030b1e23da504ccc11412039c675d3111955338e66981e919c633ac79b836d19d13666334950e91af105c20e88d684ab0af412a4cdd86be0d04993852f0bb6099466e4ccf99a20dbc6674cdd9f86088a31ec42f0c7a4c9a66ac077071236625becb7d19aa0e2477d4b7d871e0e0466748799f5254e46db8f471f463c3476d816907d200c4123801d19b9001e00385d690ef2df4586487390ee21cc43c886710da19d426f4e57a54e42f272ac52f0bad342e7c48f7f0722342a70cd5ff1e81380611e83129ba7335c77e83851e0d337603c9060999307a40f78cdc98e331c40f98cc89b3b36740f481ef19e1367666b81f31dd134de69b8cd69b0f361c15e82b91c89361e8fa8ef299ef0af45864cb19b0e32c2669ccd319ed12be4d08c2716fe12bc6214d3b9a0a336269bcefd06e63c025e9c2bd1cd109de19095010ae9073e040824704ee1cc4364909b039d2c8e5e98f1d06e62c8a68cc23b2a3134160fb81ef1e060de47844cf799aa333c1b68cd099bb43dc67b85c319b9338e0f78cd399a60e141bc8ef899a7367477f4cc99dc64a347734c9399d20db46754c719992334a5fecd1b01da32b212bcd0504ad2fa60748b711c9528265048e4a96e30e141b98e56966703cc07495c094f7160c2c78c17188e2ccc53d928916e12f4e68c8ce30b86349a5a3d2c119252c961bc8fa696473e6c7c885c31e3d2c262fb87d096030a8ca204a458cc60d2a35dc6bb150928ee5b0821314b928ce1a99451244d26f61098a64936713442618986932f105c60047098cd21c2221ac09d0869259e0d98c1e92ab19ac3ef87b906a614cc32b924492a710749264941a8a2209249ec687092e03647674939aafe2e142638952900f25542638b928b831ed43e392bf0b8247a2259d3cb172d0f564cb8121186d0eee26384c512cd0b7e4f184d31219096e152907e848b1a7c867422787aa42d20a0c3bb078e36a208ad3251365022e0a08b010282096c08a9471044e091424b808b03420b7c05b81bb02be0564885952a85bf045411382df04b61a2476384c315821d7a16fc1150282096ca5541158282201c045868d096604540de918f2a0e3f7c12d814109022bda08ac4b3100e089c122849701161a240d081bd016e06ec08a815f21ce395456982a305bd12ce0a0880704b61a3434484b309c6541c76384811fbd201e35a822689c728cc547425b844e091479a82450282022c113902b0d1a1a243338e671de2201c271893904b61f4c8958d3d28da516c5b149398d6a177ca9b44e3961224e4262893c89675454045c2270282091404584b31e6a125c2718b19164a133c26884e1228e2c344a08f3f034202dc1e9815e89c7089c259808b048a050479a9471092e068405b815f09c6045442e868ba1ce3972271c1a1016e057c24b8e19036e1ad4b3484e3281213848a38ad1066a145c1a2907915320784306823d047e09b2259c3cd0116089c0a082450d1a1a2428e849709663b1c26184d10ebe24dc27091470d6a3cfc1cc8b63081e17dc81344e389c6506a259d02b1de2) (q (ReplayFast.packedGroup 6 0x29322b0c24d119d0e3632688990d6202840d4838d1f9e06ec9b08b13158e0374126438d8c9a226435883350142022c0d481bb05664d8458988fd2a1a093437a802b1fc208243238e1125aa0e341bb85611eb12c4e04594bd117a22dc14f8c1091fb0cd40d491370d62543475e8bb491331bdc32680a1011606a40dd8899056a405c14c805315be1ac4a5e8c1111fa2b1c06e8fcf1b7523f60dd8b13035223f46dd4c118116009444d88bd11ee24043348e7291fb553422f84631911226615981bb0c9a02840d488991f9e18fc3228c6d066a022c3588c031896224444d88bd11ee240447e8213182131b606e8c0300da372244cc64d0142022c44c8b1380563f8410480150c8e577c96a4899889e0acc0d48b1319de2262625c025115e32c2589c44f066a118c3588b12982319dc6b746f59c86039c75c464d8c9a0a8c6ee8451271e4352326c0a103761bd401591050412005404c8067240a0374097864d26c230449288c0298231bdc19a81a91a263042326c6f50056019c09780dd0142481404c8015041244140dd86f7066a06a432682b5202e49442488c118116151ca5e86f91f5e31b2326c06700d629f437b808b0566113c60886830cbe124422e84610696298425c83990c99304689f92d1266238ba37ac0a11bba1bd4526c2b508aa198447646f5837606a415986f5049a293433f8b6a8deb03740368e5b180637242d9867f227e1bd25bec35b08a12dae04588ce966b42c4231939d06952c562d486b69627543446b40a1836e0282474cb1319fd224644880f901ce329a448ce1701d232f20b5c6b1094502860b58255056a028406046f58cfe1af212ac2a30a16374a0b5c16b0d62028412a81bb085e05ac02980a119ba1bd444848d18b1e3efa457d5dd0afa596a455c669287d226619a88d714120092448c0c11e8640cc297842f00a606ec66e8891112e00ac0348d2a912f10bc0d48dbb004a234c7a78d9311a22262448c5a906d2577c00a82568deb06a4aa6944f08c60a8c15980dd00ce00ac5c046af8b4e564c29585ff2b1905ae05084a302d614bc06082b52066198473283450d790956a2786610cc60a8c6f686bc82d706ec0508cdd085e05ac12a44ada06636ec0158fe1002a01a46c382231a1e287a12ad1490946030459a90330a8e16cc6258e5282d7128ca27866116d635041c340a1837614bc12a83c10d6202840158fe10412005404c806900ce01ac93b864701ba17cc2ff816b0546586c18686652cfa085426a846708ba0d2c1a6866f095a1abc44886a9101e3edc97c87b50dea1a7c0b094bc912323dc24388e88deb19a49af88910fc91abe24684891a1252f46298c4d17da1bd463544ad9b0e47e457e8511160905ae32385ff0be60374029852f0dee3254732824f04460e641a2845108f238bc337816b095a219436994d726be203c35746d391ee4fcc45844ad835238442bd8ab70af648fc57784ac82d71bdcaee965b2cae19a42f7857d0da647cc60887b90f5e0aec9da88968143095405082a30d620f0430c852f1f9a05ac3f383b50baa18cc232c63b04190f061ab8f7882d740cc151961b213a560c2978fcd0fce37d40dd8ac708ca0d14b2c833f0baa17cc0d4824d03ce0e1c2bb820719d23b2446288ab064206041e08d6302d522ae5be81a9049a43f475e463d9186135c4624465ac362b1cac180671bea06a4238844f0a5e0d2c1cc863d19a62dc415e88ab116622bc6e288b08143095429781a9192a04cc2328e6506820ec41d6834500a6028415a8b810cc22b1c71740a18a5e39941a283ad0566300c58a80690516088c0508dc90c6a395258ac3350c7a009458a4e65aace175258ac52f0696235c1d88430849f0d04ab3824e8c7b14bc1269659089e0d2c50483b1075a10c2232c52f03520374036806700de088c02693790bb60d14218834105822e04159956284ab14bc0dd81e708ca0a8c7e686650fce19bc33f85470b6637d431e802b220a0264034806700d6586c30a80f7076a2c542288a51069a0cfc12a88d31cd239943e28419168139a6a5e947b091a1442732ca511ff62eec20c8b888c7b06ec23282a320663f3429786650cfe16cc3f3820d0c7a396cb0d8b1508a20cfc66a4e5b80da019c1494df5aa9a444418744658352119415a901700a6396c64a8e651b7600ac034806700d6088c2768df49ccb009419a81a90266398e6e5886a9cb7405c5288053085e1bdc06e954d226e019c0158c89067e118c22a4c8989720cd40d4890f17e2372c435946f12c52fc65c0834d2cb63f4c64494d71ff52e0619a8c971fa6235a232c52f03520acc60186650cfe151c2d984651ca632c40159105002a0264034806b044618549bc8b81068a0d045f84e53866a06a40128ebf119a32140d988c888cb0374232846d00ce5af494e4e4f99fe392e1b98f589c5f037427684769c5b3a9c76086211d71386675386291d71384672380e71d7d37d6331866108ee0d141b486150bb937b61a2827a9bbb124435b4dd38cc64de2636cc6d262e31926b9c5f9189d35463478fdf0fda1ed43c3853b089a54c2695c223000d32561da933090df325426884c310dd343e6f680e31aa238dc1188e2c989737d47084c498cc206247174c139e423fd410a4bf38cee34aa5c0c52f0bb92d16334866b18352c566e1845d042929fe60d925f186d) (ReplayFast.packedGroup 6 0x29fa375cff910e11b7e07e849900ad1abe0458bc2895f2ddc59c8c63053e1baa07ec1bb0a261bdc36f950d01fa1abc83f80e5267612bc377871116861ebc9c88c151642302c5b382ff12fd1bbe5458e128d5f1bdc28981bb0dbe0394a8680fd267648fc38887af0dde14b437b851303761b7c072950d01fa4cec91f87110f5e1abc377d23f2676225c3778c62912f1be443acfc9243231a2357c6df0dee144c0dd933b01ca48fc38887af00a60d7c07e950d0d6e0cd42d386832bbe0da400a834b11ae4b44686903d158e0a640978515192e1f644cc9219134103f635b88970dbe543428986b7066a015c07e852f0dbe1bdc28981bb2676039491f87110f5e014c1af86b70d5e543419a80571cca0d141da83b102662d0c43a86f91f92235c6c7899f022248c236fc6b701161b7c44bc3ad10e714bc73246df8d6e022c35781bb0a261bdc19a805712ca21cc36f80fd8a5e014c0dd835f0d5e39941a283b110ea235c7f082090c8e174444b894d29b603f244bcf511ec60e0c02f46df866a1bdc28981bb0d6e022c357896510e6015c23c86df0ce242d494792d68dbf14bc02981bb06be1abc7328345076a0ec4099887511ae043c36f48758862191431f8069004e372236fc8d70222042410480151b961b7c6a491fe90e719c46a288af212e42d23ecc34f06a62fd237cc35106a62f5a37ad28918c51bae5bb8e731501145644b8a648a2734e402b413f827e268a256c01519b5123618f8962866706345da40fd9e2e3cbc1188d968143146c45540578142015c015910521e6019c93b8099095a3f0c0db81bb0412005435a80fd06be337483f8c2c81fb3f0c359812f01fa009419940fd9f86037407e844f091a5432256c0a100ae00ac289806b24ee019c03481bb041200549b0845308a20acc1a0833f068606dc35a86b3095a451cb0d44ad94a2088c25685db224e022c5bf94372a1a14540c34513836e015c01580670dd6005410481bb013249dc88290f301421acc28946df8aae1be436dc36d1ea5155e1bb83711e9d144e7e1812f0a26009435a833390e60ccc75f8d9702763a52289cfc308f21ad407ec0dd025e567407e83e119ba022caef950d0a8e384207ec6f706be294407e844f8dea38441c18e3f01ce3ad2199c3331b6d015e05086b300ad03b645a88b3036622c202bc0572066030405086b500ae0a8c05080ed08a2435419f834126c206ec0db8513089e0d342ab95c52c36142471845578a2e1f6426a85770b66155c8aa808b1202240c47b86d1116d144e02b80ed26c206ec15181b708a2435419f83411bea0934227c6df0db651a486887d90b66155c8aa40ed80ae40cc37580c0819301b472d88f480af06dc05086b3089e0ad4330851311da113c15a851301da028435a81bb066a238447e8057004a21cc330838d1d9e1b8c2a385b302663fac0648d01071221d247ec0dd00da396c1c688f58b663722470c38716b20b0244ccf5f1e26170c7b74897984e39cc5b348759ea233fc1c58f6c8a2706dc289486f8bce17b4588832516b5144e050851301421acc22782b50cc619840dd80ed014221bc23180dd10ea01b40378cdd0d6a0a2472d82c32a5e3722437c2b50cc20a6419a8dbb004a225c099886f11320954608489980a6398a44bc4e12572451a43ad54d08c60374033804d0a1e2e02438c51b0a6648b41a98b8290db1ee48ed4869868a0f62227c0ed089d21962708214866716642c988f481fb596ca868593066624ec192894681db1bac22986eb014211440dd833f01fa2192074c0ed1c8a03a467f40fda20212b435994111596335435a85b281db03b407e8ca690cf3d8c67f83791eb121960dd86eb01420cd43598ef106ae31c4a088865049a009435a85470b6634047ad837d1ed9219606e91370a2e1ad4ae246eb891e02822b0d2cf05d22ccc65340a1836e0282256d42126610e36330943481430e347e1838d0142022c0d483350ac2030415a81bb05321984375802b220a0824033869901ba452407284ad18211bae14c81bb01161bac358914901ca219c60846eb8cc206ec43894df10d21af419f834526621bac065805310c921a653e86f7066a06a4126954d228a037423784b900ce5af41a2873f009a492c43688691d7a372c241897490d321a4b2d486d835235d4436895a90e3022c8a48b6b10cf0cd40d4950d19fe03e475d4561871a02840b581bb0ac20ad4433802b220a025c1048067240a026444c83bd025e21b4067c0cf07c121b653e86f703522594434c6690fbe1ee419a864d1f921474aee8dcb1335219e331816b094606ec53e84790dee0cd40d4889724f241fc39f8867009a42e40348067240a024c06e88fd1b76372401285771412255498b88e090cf05ac0d488651b760374b5e8a4c90cb0cd40d4802510ca372c436887110ea21a49448866949b05ac251846301ba01b41448e5b11fa37242bb873f14fa1bdc19a81a917022fc41a68ffb141332147168b2891fb16a41de4897894606ec0b5833506be014c44b867f1669226619a81a9190a2ca4b2d8e191d7d193633488ab0b1e1f7c38d87b90a7115861c680c0889f0acca27438d8142022c0d4864d071a0a8ca348df500d200ac22786b10ac1113e81982a328d201b4b0d806900560a0c6fa808b03523f3422787e7041a16c431f8dcd1412233a1c6c899071a))) (q (ReplayFast.packedGroup 6 0x406a298e29152a1bc2064c669116d01d61a4805700ea4b441a0954501921a0c25181010c72028a080c4050c2a183403683b501ba428423840c9868225c2051c2c10412017a03ac07500ae4ca41598f3a80eb198402b84772a9a05e406e80672091015e0db807508c2015c19f80ca80af1184051805705460404064412d804e069408d4101892e451c096961a8193028c02b90330546300c2308075015240a40db828b0cbe19fc1a5834d0192427c0878027020204b4238961b09aa0e9c03982ab2752022c0728b9f089a1e143c38fb70f52438457284fc855708849bc40c980ae028c0db80750516118415180c9025a586c25b846b023644a489683dc825b560c15540c988c2028c0db80750516197c1a5834d0cfe19bc1518c0308f2117406484b72c350326051805705461f9c2308075206602a40dd9029036e01b4064812d28d24c9c2f9851308ce15dc23245138e7e2e7c22687851f6e2bbc35444678e7e354434787ed0fd61ed43c38fb7089a119c8988c0c88cf17bc29b851b14bd118603a80a3036e0a8c1d683ab28d201b4b0d428b85464b44141d0d5019501d603a86b500ae028c03a828305460d1414543b18726571c106428ba28e586cae280e0850701d435a8057014606ec814835f00ea40cc14182a305162d1c013805f2b8a10ccb0d83f907fa12da02fc05f29b625fc7c183751eed0a2e087850f04ad0a0e03a86b30146042e0dd8fcd0b6501d643b86b100ae028c0dd902910ee06dc029903301520a8c06f8fcd0fce259c1418345227e19bc230846d08ce0d9c1458fe1021601d432385f306be0ec428993a906be25947bd8b4126761df437687ed0fb241148b64513a47e12047bd8879245e161c5f743b192ca386c28993a9267648dc3ef83210f72361c5838b19245a2c6a145c20d02360a2c8cb930a8507259c0518057037640a41af90330506043c03a93a900bd01d6051903300ae0404013810f1951017e03a805e8507259c0518057054621dc7e687e7037640a40db820d05060a2ca34852f06be0d2c1d8843104ad259e0518057054621dc7e681bb205240cc0db820912ce0d1c1a2913f08c211b408d86e928d218cc2ea45138a2617b42f78a4a92cf0d7c4b3863f0581259e2bb87e706be25940548479020618fc4cc8cd316e2259c15e844d0f161e343dc87f524da48fc29d8b3893330d7c70d8cd316e20af45838b1915d62c824bac5ff0c0e51a243bc057014640cc0dd9029054621dc4ba8977085e32dc0878d1280eb01d47bf83771ee925fe1c0836f1f2925d60dd82a3041225d44bbc67f227d25d6217902906be1a5c16049718cfe51e24b3ccd316e20d4c1a78cf690ef10bc43b4947813e0a4a47ac3b5069521de0518057054623d43f39029036e014c81981bb128e0d7c4b3839302024ea40a0c54706be017c7d18f891e1a0d140a08bd310ed259e0878cef04ad251e47a893b837616ca47ac057014606ec814903305461adc2d4867d29be0d7c217913f021e095a051c1b7014523866818f55070a3da2458c5e70bda3002452c5b30a8e29843068f8e8a9316cc2a38548900f596ca868cbb0dbe164c1a993cd089903f637c87d91839028e07e86b50145144e52e85f1179d04ce045950d095d028e0dd805701fa028c3088f350a261acc09946af92ce3092099ca7d01161bdc99d8a612a1a1abc0994611875a14bc13d451381fa1acc02b80a30a26022c07e8f35267654343578611095d1abe83f89b31816131c4bf464d914a201a308cf35267629f437b86a50eaa1c443d7808b0c2241fc5bf4611a62e4e442c78b1e8a270eb41fbc52b04f5028e0dd80fd0d660fdc02b80a32cb603f479a896914a21bdc99d87e51f6e2eec9d98bb687ef03f435980a32cb6015c07e8f3512d24cec1fb808b095d0fde02b80a301fa3cd44b48a51192a4cec37b965b07ee19343088fe50a2519362408b391806198445846118dee3f7c289cb771672266472f8c3887ef2d844bb8c051cbe2c62051c05701fa3cd4a3380a2827f19a438893171ff61ebc1a9956482671f947db92290d5d028e07e86b300ae03f479a835f0146294437b83350b66151c1fb86df1ea619341a9851b1731028e289805701fa3cd437b813329be022c4b88a510cd2022c38887af0df23fec90c80a28267015c289861128ce015c289861129be29441af8c9500ae014c07e86f7066a0fdc36f8d0d056a04cc09f866111c104fe24083531ff6363c6fc8e8f0b1e04fa470c6df0cd22bdc458c679211e135444bc36913091b7ea8684811975144e07e8057093a519c02b80fd0942127423c8a510dee0fde947864d0df2195c7fd92450b1e30a207ec0fd0d62144c07e81bb112e23d4594965b1162238436f94df0c1a29f437b8335045241fc45b8a71083a2e5c23d8f6f20ae135c1fb4903869a23f61cc80ca91eb144c07e88b111c206ec44b8a7d0dee19a43f28fb70e221ebc36f94df1f9241fcaee8a5506a619fca688ffa91c341fc39f48b78cd631ec51d8c18916b14b41a29494916303f40dd889715be144c37b833506be08a436f86b129be10bc30688b1165229c45cb94a5161922c64b286690e221ebc3268fc90a3a266c62795651d662fda375d65b2bba19a4375486dacb6577443688af10e1225e07e86df29be1ac433f852f1a56325413d806d00e20d1484046efa766) (q (ReplayFast.packedGroup 6 0x4c9c0db84af0a16063c49d81bb14fa15dc2308a4523c608240fe867f0d7a15842ab8b2914e2235c20e96bd2122037444880ed1a1623ca2b0cf551e963c447a68eef0b8615345df455794fa0d2c28c85350a2b1ed43e987b30e960d4c33d8b1f0d5e20b45cc446180ae12bc4a7833508c112be2bb8057007a007c99381b7031e06ec257834d06ae12b2257c057003e00f499381bb2cb615dc0db818f2a8a32ec1a984ad9976596c33495dd2cae29f497b87b30f723edc3d283bf095a13245338245176112b633487df085238a21dfca7d2a4e33241b1c4c90fbd063e00f8b150779044633091e2807b0d8c01e833f031e06ec02b9545068a007c1df8111036e0cd411484ad095e144e594858314f6316a257c42f0b1e15f45fc871b18a2105c7a744ad9ea63dc40c38d2706a6477a088c8af036e04421dfc03d068e0d1400f85d486c70da401e4337a18a316c62e92b3188d0bd660b85f91835063e0db8057003e00f41a2833f2a8a0da40c781bb0aee0d84114836302220cdc5278bd51172148498282f527650cde19a8057003e06ecaa2857702224cf42178209066e04fc5948a71172e11ec4744337852e2382099c47b172d044699e965b2bba21c43d98fb70f4a044465d965b267a04cc37584b7285e0cdc26a876086c700f41b483be852f50bc71485f524f904ce99e96570dd60c5ca1783371c521bc4a898b4a822322e4122813c807b06ec02b803d06be40ec35b40759bfa014414b80691b9100f603a81330222007c02b9545148a06dc15a8229037602a4256803d06c61a641e3c65f06950d8e217833508f20f1cb2d8cbb115e0d8c1a98f1d117112b629693da807b022c530950d2676562c19a8f55036e00f444681b3095d01d600f805700ea24ec0dd84ad0d2e33aa256c42f0a2a007c03a83bf8d2e24ea03ac5a90a5a01d2099c01f069212b409981bb00ae0d04aa281110a2606dc217933d066a0f1c12b805f1bfa0e6423c83bf035e057c0ad869326524f5495d4513885e0d04289851584120b02289c697095b0d041a48111003e022ca868335085e01d45308f5d1ed20db47aa4111803e14bc08885d486ef04d46d2957902b504461bb8111095a11e468944ad86ee007c29781110266015c1a09545076a0e640db842f03760cd452883bf078f0f1c2ab8f4b07063d5a1e3cf5b0db63d9a1dfc13d2cb632ecb2b886d06a60c5c19b87d716950dde1a08377041210bc16043778d2e04421b1d65b19765774437835328a221c2099c5a926e904461a081bb003e015c09981108463365c7b383c71ea5051e528857b0ce249b485a87ed2522514c32e86f08223551421785b3196e017c251810f23c606dc3308110826714bc03ad3db0b461a0c161401f80ae007c1a28075067e12b4099863907b104ce19f931b07b101d602b801f068a0cfc1a3954500ea04cc35881b7011654349c6833f08120cd402180fd1e9a3c441b492d50c2e4464028825f1e9e363c79383bf0462295a099c1b71cc901d600f807506d2183203ac1b7003e0d141a3827a803f0cd402b8075028e1584358863b0c6618e41ee94c907b2011c1a683570686144c569850b0116543430a80df23c602dc14c86610c0a007c9d48f591ec60ddc7b6401f8be6022ca86933b0e6e05940998047026e11e431a84b7097a273c22f815304d2007a0b2cb7716722a0460e86f5189904ce35181330992314c5b78a7918ae146c70e4133984e2d9c70f8a64803f4cec39b950d066a04cc28a844328fe49f46a4857d06c6007c75f8f171e5e391c0b2906688871f7c376844324891cde34f8a8b026518d6a86933b019a04cc28a8a8b0c6a4c8c5d546058c0a181c2b8836500e6005425f81588c2b4414aab456180ae01d40a386b70ac218342d4867d0c2a0d0ca97807129d24f8231ac6690f161e343dc93911c521d443fe46158c1a0f641ff852d2a5d15862568513868606dc13d44ada8921842127c50b26f1051e03a81470d62015c03a8147036e0eb404583412a8a0eac19a950d019a093c8f181bb016e0a6499d8da50a2a04cc005863306a63d4c2ab8f4a849f015c03a83ad01160d04aa2950d028e0cd425191491ea23d641b683710c6618e47b34147875a183435b85a90cfa22d203ac1470d62051c0dd807500ae12b48a9824e895b40ec1af446580d201ac30a424f948a25c4297860c828f015c0a3807523c6198c0dd834b20560d7a0a3c057028e093c232903500860d7c5a38fcf00bd119681a86350b5a0d7c051424f88ca015c0a39035085e093c02f446580ae051c81a842f04120b04127c1bb06bd051e0db81470d6e015c25180bd2a8a0ad42328343049e5584330847725aa060c02881ad02bd051e35b80750be614b4af38605028d11960bc80dd0e6e057a0a3c057011654342d3833509461a0c02180bd0ae2388c00a847709aa11942b08901113622f447b8213028d119e233826926b9119e30a8f731b9101d602b840500ea06dc05b84670d62144ca6f84ac8a2701d424c8466895b18543068069076a01446d2446780ae01d405b8341080a119c05184312006009c08e446788f2015c03a91e30cc202dc0db81bb0682551420283350556044446b8465a39a400c0af41119bfa04440848157265211da230c20911ad0aaeb2d950d1a8a32ec1a986710a210a2e2568cb680eb06dc03a41a5aa4a) (ReplayFast.packedGroup 6 0x54b400f86b30b66151c023932706be01d40a0802b1f9e49dc2278231117d05060dd835f05461f9c1068abf02c9017e0a382a306420c341108057206614bc00f87e723c637d4008819b037606dca9686b30b66151c33280470cde4c9c528835f028205947e7828b00be11e436981d70a22233a0b2c1b71b920a4c035809f13fa0ec20a0c66519623f3c0b2814105174874b2c851682830d7c02f845d0d4e05020b2c1651dc1051e00886b3028d080e2c7857d11f5068e9678dbc828f007c0a3860d01160cd4a8681bb0a91051e00886b30022015c0d182b510ca02f40dd91e3036e0cd400f8b170a8e011c101932706be3d4c07e828b24d6051a145cbdb295a075a101c6df0555068e02b86610022068c15981b71b4a0954ab081fb80a2019c09a4047803e011a064c31716ad007e7e68c030d06004402b81a30192015c0088683003e0ef41b4838d2bbe09a49f08203037607ea101c255075a143ca6441fb871a0da490d850f0515068e8a384e1068a2614a4b401f803e004435985a30cc61a0c1b482c2803f168c341801100ae156400f898b031f13844c2401f803e032605b84971cb9007e341921b0d7a007c064850708ed0326aa6817901ba056c03682890096088c6e9401f86be1acc19a8683148a10141db860b0346143c28384772a9a056c0fd91050152235ca868807295a0092008c0110546015ca9691e31bea06dc006852f003e03242ea818720320d140b58470830f04ac1da84bc82cb039c73741419cda039c76f40c98192007c00882a300ae478c0db83bd0fce050493b9141159905060b280110546015c0db800d0a5e2a5ca9681bb003e4c9c06483bd0fce40cc8f18df5061e05548a483bd085e05020b2c0110546015c0db800d0a5e54b454b95868193004402b82a3036e00342978a970191042e03894268193042c008403d972e497c5d1401f80ae004415181b723c6007c358803d1806011e232802b08cd00f602b8011003e1ac415181b7001a40cc2d48465008e0c3ca6e803d02aa0ffc94f4047a22e09aca13403d80ae0044a96801f0d6210bc0dd835f0b5211940fe82090be60a8c81991e31bea0c3ca6e815108122cda00fc0110546015c8f181b7001a007c35b89750fce00f41d686390c760f740238acc807b004402b82a3036e0034a9681bb23c6128c00f86b70c0225d41af803d24ee00ac2188386807b004415187e700ae478ca969149094637d40dd8d8715ee2c1457a8c0915f9007e31986b6802306dc02b80110d62010c00f803d0192022ca8683350452063c1a68341067e0ef41bb933b02ca1cdc1bc8c3f1d3a080c28d857d074214cc0c387b906c6315a1bccf711e3215f41dc820316f50dde1a680bd08a60d5c15a95610532047c14b8377077e30fc33483790afa2a1c6348c531c822fea1bbcf711eba0dfc68142979bfa1f6a0c7c22901160cd4aa281bb0d6254340b284ad077a30fc74e8353040615f47a940c9836e032201ec011003e0cd402b85770b62169c2d6803d036e03240458297031e0d341ab8341067e4cec0b287370c7e08241bb8c3f1d3a080c97b83a10f661ee47db87df019a132425b84d521c1080e5438c6918a64a2459f418f80220a5c02b81b7003e0324114808b007a16b42d885a70aee0cd4aa28165095a3a741a9863f07b251641a280cd1e96235c0c7854d04063bba256cf551e320d4c1dc429780ae00440db801f0192022c01e85ad0b62169c2bb8335052e0d3419f835f017a18fc15a956104120a6408f837706f20efe62f85fb18c50de661f951102da0de43d9940b074317ec714437997f6314c265818e86ef3d747b483791a050a5e0459511066a551499d958b02ca1be47aa818f25ee17ec3dc8e290fbd063e93e8fbb18d1032699388731caa0ed4111806900da01441bb403d8b5a16c42d385772a1a5774b2d808b264e14bc2ea8341076a551409e86df197641143f692af036e3512008c01f00ae00f4993818f036e142c0088ad314fa03241a68357052e0efc1d084610a2a163c2be898f18ce2a145bc928916790efe19a8f711e320efc2894297abba596c2be84ac8193007c01e80570022063c064829687430e845944297866a2b4c99381b72a8a142c14b8b2907424f1478c4297aa8a4c9c0db850b066a0a5c23083531ea63c441dfc57d0b1e1aec6334297866a23447b840c980ae551400f803d264e06dc0088ad3031e0322076c51b0a9e47bc29a40c9acb619a465d95dd14fa0d4c4578f8f25ee0a5c1f88ff8802300f400f9327036e142c19a8577095e00441ab835914fa0324076801f007a4c9c02b81b700220d6453e818f06ae0d342578577077e145614b8ffb07e31184264898f27ee35ca1dfc34d0aee4c9c0db835914fa0cd4285853b0f6a1f4c3dc82091a060cfc7ae80c907e20de431583be87e30cd499381b70a163c64a0a86ae8773309c4de8b668023015caa284af0aee00f400f9327036e142c19a81bb14fa032400880eda5222ca453880ed09921f7c361841d0c560e862fb8bb881db2d8460c85fd14b900460768345003e00f40db818f127612bc28583b9066a14547aa8f111e9a170c1f883a10eee1b240f3867f227e081c10482b31e4e33e46fc808100211456257801f007a015c0c79327037655142bb81b706a6145497d86ae88c34fd48ef40ed866a015caa2803d003e)))) (q (q (ReplayFast.packedGroup 6 0x494c00843c186be03f4452422580ea0a8c0db82f504490a461e08c1c80eb00443438291054201d2148c01106f60044b31801105420a44961834329ed0a4617a80111c6606dc01e9511205a02a402981bb07860a421bbcbbd0cd20dda289c6692219111669580711bb50f0e35a810085a7083472d90c705a50f063fe87df0f1a1ee429c86570a36112c61140039abe375400143779ff221d2080c1a9297a0e1c0804291927205ce5e48bbd06ee2f0a080ca4912c62e441998290807b06dc0dd803d0202169c0b980110d0a07641e1410180221a1c08082a105ea4b4401e8595044a111419090d50ac60f0425b95092a350f0617a801102021a1c222832120660a8489f8563018257e465784792a35040617a8011007a04041e0875d0d0e0a84245c48b01060d5c259d2d107bd122e3ae868705420d5c1f0804d14b207f4242d56f05990f0601e86b500221a1c01e810105420f0481f816b17c20bc431f80db1f9e584412543c180220a36146966285e34b4489c428d86f60042080c2f500220a8401e8adf02021d7437b86870d6a12cc3ae85631fbe51ec8c9898882030bd400885630542144c81f902d01520404146929128a6553c93e8e290de212142ab85fb06aa37ec461428d80220a8417a8513207e40b4054810115be0bc42ab88dd207e158c14683c085e3040423c8adf0ac60bc424591f307824b0c3d988b9068e50ec7db84d50e3d040656f85630a9215ec08092908a93158c3438adf0a92155c2b08bda8aaf4b0c1a491468a932b7c83686710a91144e00882f515be1bdc1bd856324d615ec4b689690a2625aa1bdc37b03aa155a2bdd0b50ca219cc4558bb68aaf1a1c15091bb01b24904961834708ed153e19086c48a2b0fb42eb43638a5e3ada01ec01106c600f434382a109674354a8443d5a1aa11421b1c03d06c649aa17bc1b305ee47c21e0c8ab0a36539a1b1c011007a11e41508687049f036489f917c807b0044150803d0e2a05ca01ec011007a1d742b182a1049e0d8c11283c10ce21a3c3f687b507aa24e452890b486c7093c01e80110eba158c15082f514fa0d8c28a83210ce229f434787ed0fd61f1c7db85c10966202c299c3ab29191456150914b03aa0b4a259c9930b8e3104269899485eb0044156c2a124a5093e008803d0eba158c12782ad14fa14cc2e18b5e855b1d7415683c112710ab62b183b10a65093e008803d0eba158c150824f14fa01d4337868f0fda1f1c2e082f4849f00f4008875d192901d63328349266100f6008959f00220a8403a902d0152093c1d8856309660ab4a26926d0fda1e1c01e44b38d12158c29781870ce21a3c3f68787007a1ed429a853b23e6195c1a684b30a9e0eb435b83d908462072259c7870a29093e1278a7d0c222942127c0110ac614cc12785570c221584259424f8022158c299857b049e49b43f687c705eb2eec5a78a41176e19045dc424f8022158c2fa865f042a093c26a82f51f7249b217ac689208652a417a45f58542370a2e1c6710b831a3c98187ed0f6a25822bdc6710ac60a8434787ed0f6a14d428c92c28ac319c434793030fda1ed48f98c3b0986307a2abc5330a9e53b45ed45338a664a4485a8673176d14ce29986510ce649f445545338d1e42d43f687b50a65153ea1284c3099e2f722a4c68f0fda1ed471a85348a6750bc948921f24f901d603a8507acc600421b1c3630ce6290c7ef43638d1e0d8c85a42778a36154203ac0110ac60a8403a85070d0a0764414852d227e09da283c01100ea158c1508507044a14bc338868f0fda1ed41ea864d216a29441d69327103a11941ff924a8a0f141c53e8a510a5e0de2205c40b1039141e00885630a0d144e33993028a0f19c434787ed0f6a0f5485a85330ce2144c34787ed0f6a487c29d896b069a12361d580ca87ab4f443e2921f148501d600885630a0e0f5424686710d1e01d43f643d58a0e193437b83d50021141e28380108a672eec5ce84d1133a0d4c97b43d58ac63f7a03aca510f0e1e4c03a85490bd6306c61b83d50a65152652e8a6912364c8c090834d11fa459a03ac7930f0e179c2f7807514c629b4299d16712064c8a28ac4491731144e4ad84d1172d141e8dd837b03aa12be92092df097112b620785c080eb01d42f385ef024229b2246c48d0bce17bc51a448d946217ac5ba4467817a4cc2227cba517322324842895c877f2db42648b6487732d342648b4887630ec42f585ef17750ec652385e714810e8608f91ac87233824a72880e871b4aa45ff4387891a29221c2c6692c390896807822502610cce467833312c50dfe6608ec3070a360a112c06d044a592a1bcc3a7075e20721bbcbc7085229221b1c7ed0f8a4f44a6a8a42855714747ff4293861a592c19d428b9a023d4c1c28f668463225454685e7150103260648a488443224c0d541fb868a21ca0cdc19b193603e46ec419b81e603c465e41478dda0ee20a2c147028a393a0b2d2bf25ee23e20a3cf4b19f20df47a8414587120dbc67d41418732051203ac5e70bde247a02fd43907bd007e8ca801f1e9e0dd47a5401f86de0e047ab401180221ad400f405787160e447a7404783f6369200fc01f028e0a8c819805723c637d4008819b037606dc023808b28d201a401586b30b66151c65888ce808f017c02b8147206614bc15191e31bea00440cd81bb036e) (q (ReplayFast.packedGroup 6 0x2bc449b80b3053a0ac244dc6710d12287c2f7932f1d8e226c2668936913717bc3348d2d2c3a11e46a94895ac4e202a0c9c66915f22c0c57889370bce064a449ca9315460bfc550488d843e1c6a43cc3af074e12f48d1818310f20f74024807307da462a43cc6392316092a24ac74f092921d610f829290db0d5c80a4865abee1aec94d472f875e1cbc6f74459922a289c5118a2508fa4754726813923910a4643280110792164c22c868910ca00440459283052221b443a90f110ef0a8c439d177043e0a4c1358e548e670a8c8bb821f0e65116622c886500220f261e48af48af70d4c2bd44598b26022c2f6868910ca004435a845913564a0c79a84d30ac20d547fd90f10546087c8ba88731806304a22cc68910ca17b400889ab2506134c43a879d1ff611e41a683550ac202ec22c48758d124a0c8c782dd276d21ce15182d290e310941518dc690df47cc75687b290cb4b8c2c988650d1221bc28887f690df4f6404584d30d1221b44c0874f18123b1c24e852f08a20d04092486d8bda0d447fd4865a7822492288c6710bda0d442438510905b0e6410785da900f0a843438be885cf276417388c6900729ac4e847e79ae24b123edc8e524d91f66a198aa28f8b4844435479f9f7658745df47738a5623ba3a8c06d04c614523a1c09908650e36298838c8e6f0044017473180222b821ddc4c107751c6e297937885870b0c2dd47158bd24a02389c4cf1d651be624581c4897f054c25f46f580e23f62378d44317210b1e33b82c6847309d411c46eb8bda1baa377c21f22f6592c72c8006832317e40c846eb86aa2f8a238c36108e11b7e24387188db7062c0e846d3a6ce2aa2364c341096d1aee2f995408d5f124c5be46939a2e512a342c5270682176a33dd4c7155519be34787ed0fd61f1c7db90b50d424e4c3a78be729fd197624084608c9b036424b81188c93031408e463586d211da30bc0bf08a5185606c81168c172a44815848729dd0b3630582cc8c03180450d85f11575182e2f585e91441181618e831b122918062f485eb1425063e330818e8b931dcc3e545c7890215822e1c25d0529170687f815e8af71204991456193a60b7457b4557808a17222a4d2d12891011e023956085e30bc44f0450780221e7a257ca3f0bca2ec2245c011038111562498454890b26ac66542f185e22f22212c0112c0d0f0e71e92fa87832e445e3839d17550dfe0de85ba86f74aa4ad4433988f6255219bcbf90bda3172178c27514910b7e2f485e717110b3651585f116210a464c682dd03750a0e04589e0849f00440f041bb92120b7a0dbc3551a9d06b684689c0807b00f44d685f113cd06966d78d32807b17ac2f489a68023004415092090079051e2c7895480eb258c18c8b56807b051c359824f007a0a8c54b81b7034900f60a380750d6619fc3588011054200f46e781fd05e24b0c89f82cd287655bc7f4403d828e19fc358824f0d6601d400881b70c2218340dd8a7d205a02a4285903f054240ec23c829121aa00f496192d1227e14641ef8155097a0a0c53e88d103590a0e5d18b9708760cda121c2f7175d06b65918e290ea222ac5dc403d828e19fc12780750d66004415090d5207e0a4435881b70c22183428582b7007a079c15481fd040e0b4416680db08c655bc19c81ad00e2090c21b837f19a60a0cafd82eb0e861d143a387130e621b2c40190e304fa337c3108ce4849f051c33f837b054600441e08499049d0dee008837b0783141c0a3940300e90dde5198bc4866f4a446158c9e85eb07f46e742839e6e3664649414780ea00f40a382a3002206dc0dd92c3050614bc17a4283828e004415192c30d0e06dc03a834905050bd642e8bbc85a7087c6e3428da6c617849cf41739346133462c414780ea051c1468011054240fc816868702e61ad425192c321aa4b4489f82f117c250ec1ef842501b654fa0b9c2d300220a340dd933b0d0e0a840db8075007a2e7c17a8173075612dc26a83370992316462682f718a50cde530923d01921f947db904282e705cc5cf42f5807a0a341698011036e06ec5cf82a10aae05ce5d584c302e50a3603a8b69028f00440a3828c85a706dc3088074828f051c17a80110d0e01d415081b70915051e03a907f037600f417a81b722b605ca09fc48912a501d603a813f054606dc0a380110d6649ca0d2c52f0019051e03a813f03760a8c0db952d007a0044961852f0b2a0f0209fc07500220a840dd81470d621acc09f8ceb085e4b0c1a380a2827f01d400881b7054240fc0a386b10d020a4409f92c325a212dc387869708be0b4c88e91b8827f00441508075207e40b40a38681036e06ec3ae82910d661ac4217835f05ea02a423c81a515be04fc961834704ad0a4600a8485005504fe09e857703fa04fc166832105220cdc3358649168a30345e7841708c21f4219bc13d0efa1ff4407878d0ddd0a4619b8c32828f0bd400881b700ea08a481680a903761d7481f82a1007a051a112c26b095d051e0648adf01fa0d7c11285572b16128c8a481471e3508960648adf14ea0dda080c41917c901d601e8075054640cc0db81bb01520894008868707862b7c2ab913f020203044b295f908f2126407e838726761bb4148410180ea004434382a303760f0c0db90d5044a155c56f90330152014c01e902929ee04021e1c0750546) (ReplayFast.packedGroup 6 0x2e49b78c98807f00fc16184df07aa0a84343966321aa15221eac4df058600fc15080110ac6200c2f692c30a3214d43dc87f324d649b2161c03f100e00fc26f902d05421444161875d07aa1a1c34484a3208e4354a2443d5807e137c33880110ac6154c40142c38a2200fc26f8671205a0b0c1ea80c103520a842b1936106ae11e498187ff1d961cdc6638687227e0dcc76843d58a2200fc26f86710022158c40183d50aa7599446843d589be00fc00887c50a220a842a984790d0e0f522a9c4d30bda19c42b1926d26061e743f688bb0f6a4c244b0454f8c724c9a288c2ad007d137e01f83db8542300c28343b3a50e4ee21d2c3a504820f7425a83ff264d0e8e4999377135d09e6016917e825b442c016809907c104863439202807f0b0c344803f298a4d14090803f0ac6235435a92d90bce04b498c848106a61f9a096c5e70ce63bc41a685f929da4bdc40687b306ea1e8c61841218d1200fca6282c3268a00fc3ec84870ac6235428d90450fda1ed40908689007e23543ec8487208a1fb43da922d2cc2158c33983a282430ecc98c403f807e0364090849706d245f2090c12d0d12158c090412d807e076416195de807f14c40e1803f0d6a00fc06c8497025a158c1ed902b034218dca4984e700e607548be94af29e60d841a2833f222e483c2ee9449114a137c33980ed0cba09e226fcb8b18122e621edc03f02c31a4c24b80d9018a045c2869492807f158c344803f2056058403e84df2a76012c23e926d0fda2b643da865707670d4c29b4161807e45c4143816104b74a5406a81d507650356343825b01aa092c4fb425b850e4a5411581c7a64e18e44fb4161807e40ac288403f8ac61a2401f812180fa345ca9d847d117900fe06c86870586158c0b087f122e20a1c01f82a50a7e035416781d504960c84a808646807f1d3c2b18d1702c21fc48b89113262e00fc0908603264d00fe5548b5312be2e6c14e8353007d048606c8d1702c245c42b187f1018a4c9c2f98121022600542a794ae8243036499385f3227646aca578ff304b6071c1d6871b047a0f6c0d5812110da25421edc56302fa46fc436836107b6103c93687f30fd61dbc3de8fb7072a154c1a987aa90db0cfc8df47f19a2e4b320b0cd170ac64b34338868f0fda1ed43c3886d0bda0582161c2c30fe214c435a86890b751fc644d959f0fe123469818e031735226e1618689298a0b0c2b186890a62226c344807d2a764b3445ec35324da1fb43da878715ae22de32b8536913741641b485b68fe314c434482c30b6d18d64f582e31251137e34486f100fa2804a9d42c385861ad429886890b660b0c00883d125b218d400882c307a219c426f9319091e4d8231ac3d10ac60044344966106a210642f3853b0f721ed43f987d3264217cc9368c0928da11e498c86d328424552161c0110ac618d496682c30fb24c641a987f10b4e235428d962925891fc600885631a6a4b62161c1fd05851eae60795f7180d0b0e16191710c6a14fc3d5863f13ed1eae00881fd0412226ca5746358586004468b87d9090e45c42d388d50ce600442b183a3a606224c36942c38022158c34483a30fe20e8c16185a70a2319c4966856304f31a3c3f687870f6a09e40b0c8af02c214dc34f86570a36111c5e842798bda09e2161c5310d1216cc0ec80d9295e528cab785310d1216cc0ec94f30d0e18d41b486e705850e8e28880110ac61a2481587d92cc2121c1a888b700221a242b185310b664b642a283a28b934a5c1cb43a386a21eac20b84870ce249b426b88eb04e61fb41d185c88a2300440fe82090a2214fca578d171137031444d81d08a231a243ec85112cc122de2d38d8511a922be1a983511705229629885e721b5226e374913a91271c6c1ab83ad047a0f7a438c4cf172921b68f994ff12f21e723f8d3192cc228043ec43378a6214dc29d851b0bce0cda3afc3ad07b11cfe06191fa8e0b087494a4187830e1842205c40b0ba9171e5c984c1172912b638893b1115512562fb91e1161212b4407429187520ffc1ec428987f24ee20c9c28900c250aca64412189da4284b1240838b261a2433485310106022c0908011250621c40c990f105ba4eeca9e89d51cbe1c142f389d70d6a25ea0c9c083011614c40908871002226ac3449283032634e42b0829108fa2bea148d26d0fda1e4c57c8af101ee2bea0c9c121002226ac79a80830326171c93641938fda022c29886b510e2064a090c08b01061a243af84950fee135c260812105b22494449848724da1b0440587ed0be60c84769948314210486148812121b24f62090c0830ebe1a2424a87f709ae022c763847d0fe249b4405839902420c846f788a4892b4f641488689092a436476344958902020c3af808b052249b43f6874d0e7e0b644928495098e3b4c4468a108e7f020c39f886d125a3f7a436c75f098e24da39fc6890bce1ad45b144598bde22aa090c7f50f5a1fb43c987870e7e11649af8ed3124503de0908e4c81070a4429888af011622dc44d872f10da020c07b48b781161cbc0e0489b811622bc33882910d120044763889b16c6179c45b87f70e5e3e1499748b78116471c148489b8d120044763829101160ebc45795e70e5e16247c286b50fee226c23e84c905b234b450848b583d247c2457c2910e1a022a452c47d24da1fb439c874f151e))) (q (q (ReplayFast.packedGroup 6 0xcf45e385f7007e2f1c5e485e70cd214cc5d584c3070a1c42299c51d0bce451c1cc85c50f920e163d7937e867b00fc00880cd067a2f220dbc669099e06da19ec5e70cd20d4c2c7833d1756130c7fd433da28e471c1cc9661099e3f9a0c3c07f0d6a00fc03f8187178e123c01f8011019a2f242fb851d09e24d84b30418780fe1ad403f8ef1069a123c01f8bc9030e2f0c26e851b104a1ecc7db87a327f64c1426a8d30830f00fc00880cd1792179c03f848f0cd20764295891126c20da4a1b858f175659842f984c5067905a62fb86ab0b1e1ae2050c7cf104901fe01f80cd0bba028403f82a501fa2f0c3348169178e178440387e482d300445cf80fd17862ed40b485ef0bda2924b3091a922ee1cbc08f8321175648848568e4c82d30e145cf407f807e2d5c0508b9f01fa17745e18bb50cd219dc0b48bc70bc217ec03f92cb14524cfc5d54169807e03342ee80a102d22f0a03fc43b09ae19dc3348e9700fe0be49424169802219dc5ab8b9f01fa146c8a4816918d60e141a996610bde292443c8bab0876407c14e8aac814300fc2ee8bc30d6e061c2998bc70bc20282299c6b7019a004401f85dd1786061c6359661014217bc4498a48830f0044066803f176a132cb30857d099a43bc2608bab0d3e061c5e391ed101e14cc704462f875612da0c3c879030d05a65e480fd229205a22eec5b30d6d05a62218b9e81fb1c145cf40cd819a1ad406680fd0d66004401f93ab034217745e18d17173e1a8c3508bc90af2036424b811702d2524c054876709aa4b6a2a3c3531ff503f606686b50bba03f401f80cd0d6614c42a38353092e24f43178ffb0cba0a32317c4c3175503f606686b31a2e03f22eec3d1019900661a980188acf159c50e83171535159e18d8315146d14ee2be89548887179c0a340d58bce107427e862f0c55033601f8011019a1ac406a8d17173e4eacaac85b304b62f0c556851b055e4ea45c8857d24b5035601f8d17019a110c2ee86b10a7600441a985670a3615f438480d515ba315c6358bed04b621e44c8954b01661e2c22540d5819a1ac401f8011155a159c01f80cd0a761ac42218d170bba0d4c28d857d0e1211ec1c285ed0e7a096c3c58b7313424c8c5b980d484b70a1c12d40d58d62035443c89868e7b00fc5c843858afa0d4c1c24567807e033435885b31785110e06686b10b6614ec01f870506a600fc00886b1088615f42b38a790bde1eaa2b3c57d0d62004401f87f10acd110e3348c53150e0d4c23d85ef08851c162648bb481ab0a1c38280d48bbb0a1c358958b04b603922d9c1d90b4e1e822b3c4c90f9914ee68b80cd0d6203f601f8b9e819b345c01f80fd019a05a41a98802877f0d4ca40416986a62e7a076c3ad2891033607e8d170a7603340b48353093214c445b85e70ace303c33b85f9077e0db40764567973210741dfc77520f505a607e835302d10d9e20e83398bf2495a0b4cd171739033629d80fd1a2e00fc0b483530a62151c01f8c15184610742f386690bf241ec92b84d5257a03320b4c353185103f668b80110d6e03f424c94e91b9e1e7411688030b6605a441287b31f6e07f46ff93b282d31a840b440fd9a2e1adc07e85310ace53a41b38499116e22c41df85e70bba3eec39a8339189d177626485dd104a1ecc7db88bc8bbb25e4627804b11d6103ca7143bf8932373c29888b7077e3eec62a8c670a3611ec29b87bb0f1a1134054820920d10efe24c8dcf0a6222dc008869f09920bd41048c5115b60efc834851b0e790d9e0088531093222dc2ee937d09920d9c3d98fb7175e22f69fd95a10a91177645e85dd0a620e14468c65d14f9177657385dd150922f626484c314ee314461792f1257a19dc3d984d50cba3edc1f886a88f171e2c3dc85368acf345c29d85669177421c41248b18932197629794932bf20d142054567973a2e5432e8b988a7753a435b43678bce14ea0e7c56f221e30d207ecd17115e03f468b889b06ce073c2d9853106be159c217822d002212644018169116222ec5598419101922ee18a82f5169922c620e948e9007004417a8631a77e2a7a0b4c1e7108e2ebc00cc58f0d4610743b092b1241611ec3b587a90fa653d41cb85030c6200640408169281916ce008939505eb126417a853e8acf1a0421794df0b52159c0ec8011165a4e5415294a322be040c084815f047e4d221b3c42f1a2e14c499e835f29d21264051852f06ce0d1440e41cf81fa14c468b94e9039e126445b8ffd0a620d7c334961d085e30820e7ca4f17aa073c40645678b1e3e0c0e7c41d08322e1a07ec42f0a62345c1af889b045a037c00881e7007e03f4ac588b1100616cc2a281d91df6159c29f9395173e4ea42c791c50ed61f4c1cb81cf0c61159e2988d17007e03f41af842f1006562c45886690e221e243ef87b90b66159c23c8ffb0b1e22ea2d9c5b30a8e3e0a45dd183185122de2bb8dcf0a8d226e29886f890db107429148079f6e383a401cfaf132e31623f8c5ef14911f9e24f94de814315f405047cd8cd21eacb0e8a868f8b17b45c847ab8cd21774b0e8ae88f3b27949898aed0cbb107440644ad8cd212b2301c68921de134434993188bbb17bc82845c78d6a4b6201fc531007e1be22a9c35324de111e3da8787116e111a2a4c7cd0b8d14465cd84c91761137e264895487ab442c0af42c38342) (ReplayFast.packedGroup 6 0x157cb0241b38d02090c24c86990662226c0d98b9d08f62aac29880190b6a15dc2389395055e13c41bb447186a614c400c85b50aee03643848bc509e22d5428a878e8367090c24c86810d3215dc06c84710365145605491868367090c19884990d021a6429880190b6a090c24c841d0bce1a0434c8577113619a40d98b9b09e218c47fe9257115e13ce2f9932689e314ac29f855b22f511c623d835325621d8420e876b09aa11c41ca43319a2e090e35883310486567c298801911361cdc15086812cc616d486a913f25a25124217825689bb16442fc94b50faa22d431643318d62090c00c822521d60cc42cb824509e2137454f44f185c2137446043318662089226dc3532562136a26fd2450cae392226ec3532562107426dc76b244a0e5a121c6b104860a8400c85312412111e340844684871ac400c90eb0a6243b411284db0486165c26e847929ee0d3426f930909124d0a26ec4db0032089429890ed21d6090c2cb849108a20d3401784df26124d0c20e802326c210bc68d42438032090c26e44df8cd21f947248fb70a321944a668369121e45f426a82c528621aa226ed3090032045424880190cd20da49b0890f09aa1c544e844db8d02006429884478b6a2ae21dfc8c905c22a9a1bcc6b10b690d9e2a38b94866321f44e989df05ef0d4c958858f0ed61ea41bc42eb919a223c43592f90b36107413a84cd239d0b2e97489d713be090c48384cd28250a1ea488a10848b122423d88c08487122443e422593ae2a8c17088c4819b21ac170892480bf017c217407f910e21fc0d988848033006435a803f0022033403f80190d624eacaac80d516ae08945e382a5050e2ed42d98bc3048614742fd8e09101e1f1c7e5820f06264a5408f812b2cc24d2c5d5424389aa135c9c14225854a0a1c95b9177043e0114198852f0a29006603f80cd002200fc00c93ab1792556406a8b57054a08945e3824504860764a518829030a0cbc2fb851d0b1e13c4b30804b0246538a121c0d504862d5a122c0190d6d090e5e184dd048508961529177065e14bc37782851b81035618a8aac80331acc03f8225003203545e28245070a2f02122c2a50afa090e2fd86a110de48041e1422580fe006406a8385054a1a04121868105ee06cc5df40d580224e541128aa915460334008934303ce00fc15b80d4844b0c548618b4d0367163c43640d581aa1ddc3a282ea8033089400c82a522ee0cbc0d981d929be16a42959659135d06ce10f852f000d00661228321002201fc9ca8225045a0064551836703b2537c2d4852b09224b2490986308033004403f86a103ce0c540d98b4d106a2d44a6f8491003218c2122c01100fe08941169395048a2a8c165801100fe4e54112822d048a0d9e1b38011154d0d9e008807f272a03342fc920b0a6618c2122c07f062a20cc41a8b4d03ce09145a882cb83b2537c2d482cb08c630d2122c6a10af247cc2fc81b323e21ecc3da82531f6e1f4c9fd862b0c5a136cad7422580fe0334008905d22ba4c4c15282450642089400889e50d4215e420e8bf2848b004482e915d10521e7429983be844b2bb40ec94df294614acab140d58a3a17dc351858f0912107427880d5204e136426b839e84070d4440641b78022030a06dc0db02fa46f20c3c0bf202d059662c84c1188904f662c84cb180101fe03f81b7027a059435986b1030e229410182250b1e19a41b38b990e6a0ce4388851b06da1d62112c8a517662e745e0847f0a75080e03f86b1036e229409e81650cd214c424888b708a20d343cf418780fe1acc35881b7027a0594066818709be080c2ee833d11b5080e47188ff04061c220c3c5310d62434c3598669092222dca7b834d26c23eec46988ff067223e20b2c6b30d62537c23c8491114a0594221858f0cd216145cd4165914a19a438887af0ffa1e345ce8749176504f603f81b7027a1acc3588165030e0fc458e858f0a920d9c5cc8b9b0e0a073e28d907b267e409a0c3c69f0d661ac4298849129ee22dc1a69361030e4bdc19f87b325423edc26a93fb1766132c5c74165827a1acc0b280cd088d059634f86b30d620334298849129ee22dc1a681650f663edc3d281cf0d3e05943d98fb7044a4fec40684f3118908965d788f9083a23aa0e7c8e711fe091447d413d8d661a0435881d929be16a4248813d0a92444c1128ad108c6073a09ec1d9054a20a4a51832f08c615bc98d95d72856454489c813c888f1714460422583b2528ca5082cb044a49420ebc41d0b9106de03f86b10d661a0406681d70d7214cc39e81b706cf179c1a9858f09062b541b3851b104a1ecc3dd8fb70f461dc43d683790cee17e440693b327f615442098421108621040ba8253165d0de6241841d099217221b3cbaf0992110a0dbcbb31782146c2be8353090606dc264844706ce2e3c3d48ba9075e0de48d1866309aa461489c473d97322e742fc851b09e22e545c1841d067a41ecb1385488e6b2034382c41d17291ae61c2807e83af01fc35886b3019a0e1429984df03ae23342eec3530e6a171626488c483af236c471841d067a203483d84c103ae13548d188d889bf2ebc47d82030bce237c23d84de8a67124422885010a5e411c19f840b25410e160ec85a92bbd0d9e3c59322867b15f433485e706cd061e5d784cb171501fe01f807f030e2e7c35a803f1792)) (q (ReplayFast.packedGroup 6 0x4c62058c0b1037d0ec605c835d2be90d9e4e8836715390b861df89da81630b8419183b10161104e29484128163019417080b1092e24f406c852904e2104c0d0917f1bfa524c8be84e708434ce4164815a8827345c06c8497018a19348be833f0412150a138cd17092e09c4af7917f03420312138c20915a502c603282e10d6655645e48a49178617ac2c180b12cc210640f693ad173e133c19c41ed86b63bc2058cbc917862924aac84ef088e4eb45cf80b109862b045d540b18bf219dc2c185eb0fbe1ff419c8a29246e1b0c3c6842108262ab44278851119e05d431680b1090609c40f64447891e57f21d8c6b500c90b8600c806504231acc5de41eda4be2cba0c8c583032104f64be81ed027a1c5c871413d8c8207b4108832c80cb0ec409e806500f904f600c83b1027a2eb41708bb313ca1f642b1806500860c8c68b9113259a15bc2238a731796313a223c9e50ce612bc85a43b1837e1be422f8447027a19c422783b0888f16b49a243b18df2117c7918065008604f424385630aaa529ca82866e85c7256c55280b30fb62e8a0b9c9d905c62a9209ec13d0761059612583dc827b04f40f381be81ef02cc07b902524bd04f6223801900ca0b840b284c9099a04f40328019177a010ca5e80e521b243ba09ecc6502e604f4614835d08ae0eac5058155097905960b2892b00862b3a223c065155a01944f0844700ca14fc2e285850086128c2d9804309e2113c2b780430cda41fca8887e50e223edc80e85328947452425185508a67010c2d68687164e14a414c8543067e0ac48df853317be14ea2b7c5ad0add171629f945b0b0b0b840328bc8888f01942238aac8aa306a445380c706663782223c06513c20b840329559088e14fc2a8847908f616142d68bd88b0b1abc61445518d6e15442d685552a2215be6908527280d15562d68ad28aa32eac336877d0f5216b426b871915a62e4229fc0650a6300645de444780ca0b845e484470912233a223c01900ca2ef42d6804321de2eac26b8a49088e17c45699660888f19b422388ce88e317ac524445f80ca1ada1d8c06517690c8e2d1934485d731fc92b42e180ca0b3e30c86b68597107422242978a4e48ca020c5a100810a1e2cd85f9026717ac92380aa80cb06fc032819d0265090e27e91e727f504ce00c8bad00ca1264a748d170d6222dc00c81330d3e530426492bd1836305c26a841d2bd104ce00c8065093253a468b803f0d624fb468b80191776234400c8133083a1dd482b41d98bf21b72032c065037d06de1ad94f6821b0b844e940658d620a1c34080650b5e076434c8479021a0b2c8ae800d0c1a14a42a180c306b20cfc14b842f14a6011c36484d508be0bac0db8baf176617e416741b7885e090c0db42eb885e18341f88bd5149e0b3e2c18b24848719ac336889f04862b220dbd27f20ae4bac469410d8a520432032c6b1050e00649f683b1175a0b3c2d494df08f2124401f91d7036e119c0c5815f220a4d240329336859f00643588bbb175a0ec49f682eb007e475c1918aa5059e13e45db84458b060ce2191d1d708e22eb2175c0190d622eec5d683b127da1244a7b9361154a0cfc48784d5059e132c5c442cf8cda1df440793fb176d0a1e1678287037e076634085a1261a076419f92e4850f0b3c0d48287044a2ebc2d78dcf176617e424880c70b060b2c3068ee11c2a03c446242cb8a4e501c22242879f0a0c8c06690eb099a0a1c2f583db09f60914a0982cb031a0baa27dc66b05c226d2143c28713490c8e1678323089f0a946794323859e16bc6e781a90922031c227832309f61114aaf87fe89f737944fc860d1506379c2fd9396889f0b3c2d78dcf0922444c7c2868109f644543be880f089e42c495d84d50a621ffc704895d031a2322298c5af0a4e44d41a0827a889f16bc6e7849108f211143ff87fd0efa1e34407844f1c12135c31e818d12ad13ee16785af1b9e124488984791f0a06a434084fb21624aec26a84ff0f5a1ff463a89f90a6113ee16785af1b9e124488984791f0a06a42228531263e49fc294854306b213ea298c60d0cd6118463b44458b5e149c2229134864722242f58322821b16bc08642cf80322eb400c82cf076232147c283db08e300fc0998467a8262eea1edc4910c2d0b3e266895a83671a04ab182ce807f19ac3368ac280330064acf847080330f6c0d9803f00321ad45e4853f13c10f6e23883db08e20a846018471205a1a1c05482a10366006401f853108ce370c36a8bc701fa233c5cf8bb508fe28ca233c471205a1a1c0d982a1003200fc298875d1b861b549688467178e17849d292fa88cf01d423385508a8f14bc2a34551956e4c5c5e345479ec20b4a29fc331178514ee4d080b3184d14ce61180b3133d13c673c91ea89bb32d4a64834d07321f5a223c31d0ff506ce35981b285c32a7c17088c083671ac4223847111360a840d986810a921994889852d25a2435425b944909aa293c6508bd4888f11c400c85310d62567c223437786ee2752238c0190a62070a0e6c8eb039a409a1bbcaa105c2230a1b3c2e1117d090e20e82e8819b033448341b38d02006412181b305421ac424c86990a6248242da43318bce13720d9c6b10662090c0d98bb30032126434086990a6216d42f38aa30d02126434c857700320d9c18a8b4d054a14fc8d5855b0aaa) (ReplayFast.packedGroup 6 0x1fac3c98fb710c905ce06182b3152d04861838134822b0484447406d80da04520b0c1772b49048613a88cc822b019c14a40578516015c67e838319f1043667d837519f9041e00895b70526099c8b9410180e2435a072c29304ba45ca06cc80500da036206dc25d0619036604d8294819b1b3c9dc407d80d244ba032c6532b4d006603282a12412019485980650a0e0334032801100321ac403e40cfa31a431c12040cd80ca141c34380650542004400c807d0d6640b40668699005e124486a80cf05a20304ab184630916095c1a49449085d033e343801105421a6486a86b32096077c0d9806900e20d1c21b8256819b019400885b48163187c76b8ee10c423ac2053c0a7085d01f61738bbc80cb0064032807d0d6602c406680cf0342125c49e852922fe09e4885806702b60b2496140cf80ca058403e40cd82e62ef203ec0b1298a1acc032c07d00ca4bf4343807d01621ac40db80cd0d3211e424c802f044a43ac27d841d019e149498692c301860d641528367085e0da4aef8e05058a135417493430e29033e05880cd0d0e1a6424c822500ca01f40db810d09921ac4875841d005e11e417080db0b06090c2fc8367085e135426b85e9069e3e9c68e837705d63e0ca9a833f1a0a466408a40cd80fa019405885a1019e126406c81d5299e0a948be834501ca12f40a8917f019a09e2072c0d9299e1b8c0909005033209e2067c07d0b4206dc35880b1019e089408680db06ce10bc34b94a481b702c4112807d036e043426482450d62040487540d3880613b2067c54100fb02c40e1406581620194067807d0d62531406c80d329a6167c29281db2156345c3d0801501ca0314b2281132bce0da4984857301b60e8c86e40e581a6033c9f8807c81a702c403e86b1298a03643438d17299e0a940629187020e074401680cd802a55bca57407d819a02c406c807d1a2e03148c3407d8162033424c80e50de201f40be8493275a11e40698369261246fc3a784d50e29039606780d30a4a02c4066849902fa01f41ac836926120d2c83f8399075a0394959939a81cb42dc5d540d3819a033c05880e50d0e0364a6787f9054a03143a781d500fa16e49d680d302fa150c8c3841d06b211e4378833f0bd246748df41d581b212648c3417d8cf62f22001c0031aea0dbc6b041078dd2041c0be81df2ad105f6374810703be3232072c6b7093e2df2066c0b121d6039405894c5019e4c341ad810d044a033460182a506b21d3c1b385e90e25039605882e1044a033487580e509f609140be83670bd2160c26685f90596069418e912082fb02c487580cd099a0406058841d05c2090c26a84d70c5e0dda072c0b107b65312069c63501c9033e0588019019e05cca2f40cf81620064343906302e62eb485f8bbb177a036424c8d17007e2e5c20e847b1292033c23995f92672135427484eb054a04bc82b90bb05ca0ebc16f40cf80322e8c0b98bbd217e2eec5d6841d0932036428a84d72062497a058c0b10d6a02c435880d30086034c067856301621ac4032801921462eb481585b304b6121c5cb8bb720da2e249628417069e1fb43f987f50f0e1dbc3d6844d072e53f405480210db5034e03281b9019e006405886b1214616cc5db895b175a158c24392c50fda1fd43c387ad01a62e2436f8aa509aa466c5cb834f16e5034e00c80b10d62033c2b18065214616cc5db8bad090e4b143f58fb701b21a1c68b8b9705c621e495d84d50e3e2ee2067c065037209c405840c786464722058c065037202c42b180c700324f1c5dd849707a22edc68b8b970bf212043ba86c0816301940dc80b1018f45c403281b9018e14c403280cf093253a46e780d3020206640cf865d2bf2524c1a2840700e609fc99c90bb03aa054ca57947704810406104917e81a7345c24c9165292605f40d58027018a41a2067c42f00322eec5d68b890202033c069803f172e11ec1c28bb70bd2132c12184d509ae2e8c8cc95290595034e00c8bbb171217a424894f729be0cfc45b8bb7254217e433b84d52025033e00c8bad035232148318c730a3e11ec1ed8b96818f1adc0329403018e12646e780cf00960bd410481fd22fe081c06994af13ee0e9421b40cfa2ca1ba44e693b9292605f48b080ce818f1a1c00c80c700961cfc36793b904170f2c1f040c7975a2e5c23d91d7007e031c64288a320c6119c10582e4864740bc92f42e5a1be2eea105cc8503522eb45dd906308ce0b946eb820b0b5239446f292710c46377a105cbbb176e17e433b8de70aba082c5d142e58c36189c3128de71bbe37941ff85a908ca10da138c6b10a61035606a9179153508462ef877c816300641084065837e019435a80650162036424b893d04e20b940d0917f0c6e37f43a180e1084257e2172c0650162104c0e2427180ca02c413881c482eb12745be413d893a57f2058c0b10d1200649e3844f008602c496c80b10d12531400c93c70646235409e96610bf219c40328da1090207b498c413d81621a242b183bf24da1fac7db87f30f7a1fb43e3806500324f1c223931905ca17aca6281e7056e507c9fd8175027a1b4c29391c722d2130c7ef940720b9113e03280b105ca1a2422796610be23e142b190ef09a63f7c349926a889f02c403285c7077e02c40328f8505ca19c42b185eb0c0642d21dfc0b100324f1c23c95fd0902))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c03f91e307e20a4c93b802d02361ad437443f180fe49dc08592b513d905861f88a0680ff49dc19a81bf05ce40cc151810b03ee00a41458161222209346ce887b08821ac422383771102581c359807e888f221c88b88830bf210d2220c1bf066a40cc93b802922220a8c0b0824d03ee0b9c6ce887b05160a4c135843508821ac444344418bf217dc441888506ee55b424544359e1e0af473542e7840a03920dfc1bf04bb49dc01641bf888e0b9c16881bf0386097403084a284bb0b9c12e81bf04c60b4422381c3048209acaba837703ee367439d92770216013c0d086b1086a11049fc83f113c63e92251c6b30dd1111e0fb82e704ba367439d82d1066a49dc085811d0cfe086435986b1037e070c29e8541086e19942288307018a3aac4eb89d3294a2742220c18b03ee0b9c12e8d9d136219e439d8335064206844dc902b01fa129c26a84d7233226da173c33b0c1e05ec08d82e683ef413422081f703ba078400a806900e21ac47f883770abe1acc21b88672aee1cc40e1444183ee56dc895904d22e655dc0ee81e1002a09a467f96090116283444c8341068a392c7a841f7a15e07840fb95b7088244ac826917303ba0054134844719fd1256041931483ef56dc220912b209a45cc0f981f71e8e3cac3838447aa1a58240454441a15e110401081f303ee3d1c0ee81e100d201c4358855f0d6610dc6214441802a33c40fa8d2303ba41340f0844700d201c467f85a506ee349435984371a3618840e18b030e624cca173c24d2a42227214fc5210bf61794109829f05cd0fc62fc85f714090ee618484b4810b2004042872c854317447e341cd856603120c9c6690bce1f920a0d6090baa56dc1a294368203147402594e3081e073207ec10102820a8415b808b0d6203f2080d113020208b40a0800d07722c74150829f222604041168141001a14440c983f082830504080822d222611040e78548888315241508141078a0ee2150c0190541102634085f487e3084c17ec5f70d3e1a8c17e85810eaa194440b91e08797012c95692330cc6197c86a40db852e17cc06d410182020502155c12b0945071e00c8ec700221582080c1012afa444c00c80fd0116071c35b4101820255f20e7d1af001904063588549039e444c0a080610202070a0e7d113028201848eb82ab222605040e78b3102021a6c1f889f32aee0f2c26489cb0cf20f144fd851d23c2203c3da8763088248621e5d1130282073c598810107e255dc4f982ab0d3e1a8c4e48679078a0a7c07689f10bee12541e585770af2083c4f792950cfa42bc9de43f1963a0aac8898141039e2cc42c8869f0772064c33c84950a220f1606d83758be60d8a155d1130282073c150c9c315ed073e34082a121aa0eaca244141aaf621c45c34101828204045274193864a0ee2080c1010283444c030819300322b441d3827f252a0aac1158069086e27da080c37503260fc400c801111722f542c181b920da04040e784d5083a12dc5e6814086eb16a40dc867d032600641ba82ab26ee14b42b6857108123e02155d1132332083c88984d5078a22e48368a4f0556526a1e2c21b02560e86755900113ed0dd62d4867d03260064889837502560c44387810b2a5e0d1425e437580320dd433e944086eb00441534193803200440dc81930cfa14ac10a83a10bae176c9aa932906220dd21d0c011043e0dd615386648327004410a84d502020ebc297840a82031a7c34d906d149e526c5578bd50cf20a6c28d857920f64fec40787b50fc24bdc22083c5170503b6076825f032503b69c6929481b719e435183250d56203c3a683a1214d018612d80ed252a06e44fb92f304b603b494a81b9020201b44fb8c8f01b614a41ac944900c20d142ba8ad30d6616e2076c0db09623aac076804b06b2282ca2492d10616139a06dc25b01b612c475580ed0096282c1ba84e7a70e04d21bac4b11d562b4c348825b01b6049c1ba86b681b719842588eab00964a540dc806d13ee282ca0280db026903b61ac80ec896312c41ac8cb48963139c0d08ad306b251241fc863f0961139e0de84e70d66095a273c25b0d9e2b4c258d3b919d912be2d5804289471da48cc449d8c763882249c43b1d35121600c810a88cf086c12044638cf20c9474b42398cd208e20a7c5f1029d09ee29383af1be209ea22fc4d727de1aec5144457a3ca4bfa1cbc0192629069620e84b1034a1f5407c876d072d0e3e00896b4821b219c1c7810c889f004414540e585460392223c55b2a69108600c8ec6879b00641e6403f8cd200fa209c18d099a140a1edc92110c50e3e1c7837d1ead0f4620584b687970bf43aa881729d616021dfc4f11cf224d21d2d38b18050e8e2d192a684ef17e433c8fb70f464ecc15c8276870b02ecaa343839dca07bc67343778cfa542a1bac21b024627da1b3c4990c290c8e694846e85eb006419a42eb8bf6178443742e7864a1602055c5ef0b2202aa172d2770b850b8e35882d085c3006456242df837a0b4600c912a859307c40fb8ccc807724fc01d8a26858b1d94516428b8032121213cc0df005d09c62c885f71ee1099e7db922084b71ac402142578032250a122c0190115089600c858883bf003411441db8d62010c37c41d591764fea0e8d1a90cc604920d9c66d063a1f7a099c31f0265066633594b082fb191493841778fda) (q (ReplayFast.packedGroup 6 0x2f0c33b93d3176906b635886330c7e07f410483d904da0d5c90680c521aa4d3403d41978d6205fc1d5816b0092481c1d38073297e44ac0c6c6b50e5e05fc1d5816b0092481c31783a700e652fc045907309aa1ac400882a3037a45cc601921d06421b9c5e18677031a03f42db804b0c8e344420786d522162d1c591847927a6315a0c6d0d900f505fe1d5823d02d505de60e8c270a361784289416ba40e0f74a2b8467049504062fb810082cf0064582416381be01ea074c01911e206b4a7780111141038e04280192a2e02145518085118a004406c8085142d0366042801915f6038c06c807b01d2022400c8d13013211e457b83530d622c0c958858f0ed61ea40eb414f80322a3a07dc01915ed03ce72c956c81c72b4c071801915e9038e03d80e90112021400c80e301e203ec0798a8f2a42344c04c816b15ee2c0c1a785e90dda06e427140f38112038c07880f90a5201ec042867f0e6e199420b86b1056610bc64e40e3829e01ec0748089010a0064689809908f22bdc358834f29fa105c21787a90f0e4bb42268a8f015203cc07187371c4632b20a7c07b01322b4c074808900322bd457b89370cd602bc0c6814f037a2a3c0dc9520829f24dc8c7814f143d04ee294908881d301ec042809901f9039e3588b0281b3006457e40998922344a044c0191151021e10982fd1ce50216359807b889e095a03cc07900f63ac2040c5271ec101fe0308abd0115018e21d8176803b1a2400bc01916c5004e21d83e2801f005c03f81f7010a55dc779801319fe0074880809901d23cac06c800e803b005c042957700fe004c67f8ebb01f2003c05b887c8027021403f81f720b6361c13c887b016e003e03f8017010a55dc007808919fd003e03f81f7002e0214abb8ef3003a003c79582470102026475d89bf1046241c43e8d87057e02ec8a789d31d264924268816300261b1c36586cd0db21c2c35f819704fa136420a93d28027008499580131ea20f5c19f8866801f021403f81f7001e4404043400f804201fc00b80852aee42e400780630d1226ac941811b229e4922007cd9500da0a3c097822d2492003a03bc6890929018e04280172aee01fc15481f72172365403b86cb0e8e018c6c382ee80c7453c35880628133020412391012286391487d8e92811301fc0fb905b010f361c4df4085802e01fc0fb80871b3a021404480992202361c06c80e7051e1fa40de965b01061acc58240e78d622c1404580830a5e4c54ab881bd2041036605b828b0d62034635980d8811307dc03f8087010a367400b818b011202dc1458025049a0374358806c8113062c6ce8fd30112335c07c80252172046c6be914f027639ea044c2b903de2bc47758ce105f632e48a7824d023622a2043c4ab00fe07dc82d8d871062005c57890651faa034419380871dd23c1c7508e270112039c1f283e71e0a0d147804087906207a47578e371e82021c07383e507ce3cf41a28f3881cf039c83b40d19de607a479540999d4207bc66240859de607bc67f406380fe4a0ca869248802f01fc8b99347002e081468c823b00ce581c14781db026218ec9cc401780fe07dc00b8f2b1dd20ae44df807f002e3cac0fb8ee904a60ae481982f31b3a419482d8eaf1c6e059c073832d0eae41d40684017a0660bcc154807f03ee005c03180851b3a06c40f4809520b602647508d871c4e3c1c8ab80e7106220bc3ab8fd10e8a0fac1f486c105d90216819807f054607dc41089bf10460ae46c38df520b6440481491e319ae3a84601808508d211ac7808fef06e63bf2042cf0b02e21a9c2368f0f1e0211941f986190109018e0fb807f20660a8c77981e921ea39146fa905b2052478c67f8c0313b6018c0b8867f08da06d47ac854b0a9a1b120b8d13f08dd018e234846b1eb23fbc1b98f50802f005c0f4807f268e45cc15181f7137e0ae46c38df502fe478c0988c0313b6018c4f0867f043244fc6e18b2708de15dc4ee89d909aa0e42031c08b283e581c4bd83ed2731005e819807f22e6083c15182f3055207dc7798c79049205c414581b5002e478c0458f0d00c64a0c8ba960703ea0d644d281f9079105c634481bf00fe07dc7798d871c4e26fc0b88d9d065a00a43ab80df0e8a0bb20dfc1f721d2367433f86b118060fc46e1860d1e1d005e819807f03ee005c0dac9e1160a367482d8d86802f40cc03f9173268e02a42bb828b20520a8c8f1928301be083c0fb808b0ac249b48ba852f2c0e370c26887ed0fe601342a087871afa3bf42248031002e195c32d843d036a06fc99a846d11e906fe7798d871c4e20bc0b8911a80ff07dc93b8335037e0b9c03f802d1b3906c60fa81f11dd1058658185f915fd01fe93b82930c1e01fc35882830a5e1d4203fc335037e0a8c93b82931806183c135826305ce01fc0b08f4880ff0a4c307826b04c601fc19a81bf206649dc87482a323c640a4179832103ee10cc6418f0f1e4a34940d88081137e277c48389d30e3a19e4268822f0bd648da219c335037e0a8c1498c030c1e09ac13181619caa05821f8c9df0bf2276a149c441066a06fc15183f1052609ac03f91e31b8e49dc173810b005a046c37484352aea06f40459129141610cc1c9854119d21acc178443580fe0cd40df844105460fc4149826b23c607dc0e08547137e10d40b0852d1fc64b22220c335037e) (ReplayFast.packedGroup 6 0x16c06741d1806200dc01a8d811f0213b46d681298d4e36aa067c2471ac61ac401b8031006a360410f830b006200dc01a8d81152e14b41a388470c1a074202dc08d048e016c03784030285016e02a805900b600c401a83b7256e087c297941d215e40348298c8b2a9a35e487c8d46811b091c067808d025600cc01a80311ab2086c0ad91c302561c3c33f84b90cca13a415180c386ca030a067c08d04c2091c13282f70252033c1458011006e00c401a83af08120f746c08d912b6e3bac7ea95771af636240f58c9085ef0eac6b1428b8d6203b41d5803700620bdc6d6426581fa1ac41308247060604a414580610d6200dc0188035075e0f2c1ee8d8104ca44f49d0873f29d2070a145c261048e1ac40308037006203b419e83f1051636b21f8c3ab04c10cf6019803510be218441b8df315510c0e0198031006a358c6ac83af20aa35a417bc849051717dc42642618d6221340d2884283a3367c0e88d7a848f1ac4025828b04c1080e01b803104061dec123428b90862134025828b034b00cc01a8839106a132c8b585e9034a4dac3bd882b0e961024181883085170aac0d2883884c300dc018884304061dec128c84d048f3ec441c4203907e1e4401980371e590806019885310ae2164130885483f3413c1a2867f08ed074600c8fb2834b212401b8031006a3ec48cf91a6832f0d040b1c21f1bde0744a7c85d882c32a4c00889c6829f164c00c819701161a24338816301fa10840e7847d02c2005c0a78a0124da0a2c3f687870af6094c44a8879020e595a0b0c58d0bce05820cbc16300220b24240816300220b2407e85930aa5058e344801900f640ac041414f8032053c8b84161a7861a3a0a7c083045a076a04cc1630d6202640b0814f05ae2aac0cb8163034a2a9417b8a9f0b1e10741008aa70922537a0d2c5af15a502660b0814f05ae2aac0cb84ef02c6006454e841b0912080c04c9115153e51ac1a782f7154a07e40d28583154e4c3483581b906820a9c5089365254a24920fcc5f30bf207e455342038b5e16a45528203154d08062f385f904ee2cea0b0c14f05ae47dc0b1414f81be05840b1814f01b2006413685a915fd05860b186b3029e058418e816301be036400c826d050616c42d784cd16060cf457e4161829e058c0b08201032e037c06c85b10b5e0064141893716062bf420e85e70cee076442d926484031acc0b1416182c61acc00c8afb01be03640b181970b6216bc2a2814f00322bc45818afd02c20c5420e833d04a21edc07e41978032037c0cb41919de20d6c2479361030f080403d80bb0032104c1f88177030e073c2658281010631ac11292350bda1c4480e80a918060a641588aac830f080403d80bb02ee48d400c841307e23bc41a683410686451c35a8253002e13142f4877d0ffa1f4c3c18191048e08940c38683024a56ea100c20100f50a061e6828115c5104e815808d00f506be33c814880bf012c02f8cb4811b53dc81580190cfe1244476402b835e00ac046815e87e706e416843f1a756020c83143eba4ee51721f4c28d26da0184a2243a786360e9a1f3c06921990f96244841d08250e267c98fa50a9a3c1a1becd37199e0e241be8ef887c7451408943d7919a0b6c58141ef87ae07a40f78ca487af328c0f98e24879338ac0f78cb282a33bac2128d188183054406043bd961e26a211fc23f03810e9e28d8458872319dc20e81d90d3e090a0b5c31b02d50dce008887c8697006490b432d8912120c5ca43278b56149c84442fd803243c217dc6b3142901fe8d7807e85df006439d4077803201da176c01907910b2600c8560857f0064a5b429f803225ea149c01925050a2e00c92e285070064a8b428180324dea13ec4c328e509e600c89aa84db0064a9041818032550a090c1810241094e00c8d42849b0064305424988f22ff2123c5e923b908bea8491488293177c58440ad815a0c74266814884270c5c14f4209859234040f78ef4840f081c95b40138f0e1e4c00942058bc649720ffccd30a8234ea0fcc5a1077907d62c58023005e33620ebc1f9105a07fa0e7c0190fed07264eb80192a462bea0dfc28108cd06d6336831b0bd61ff20d8c5eb18f906b641287b50fa61ecc7db85e70bf24ecc40693fb039218b20cbd5210e760b6c547418d834201ea0c3c08b078105de00c8d3c82d717c4388410782ee05ac35a8186809b05dc0b586b5039e006406583af020e18fc02683e0820f041c026c2a3009a01a43f141078d62022c151810700220f842158645005a00444dd89e0830f073c246417f9a7201ea0bbc17702d6155437c417782fe1ad40b583ab0c7e073c92580690c661ac4849833f068616dc0bb9309156905fe0b58ad3038105de341867f0b6d05ae0b58ad30c7e424a0b5c18d02fe0eac35a816b0092481c31783a700e652fc839804b097a06ac0bb8607038606b41de4177831a05fc1d586b502d60124903862f074e01cca5f9073009612f40d5872f0d62065c0d68187018a012c839818700921ad403994bf01162f0c0d584d503620c84186866302ee3444136834b002a116c08e807a82ef1ad407e808b0cee48d49d585f30c720f641a681770d5206d451441b181fa022c5e18677275606c420783d9069a05dc07e923501164eac71c908f036b203c8818787122611320c3d0d9030d06c69d480fd0116))) (q (ReplayFast.packedGroup 6 0x6c418800b104e214401880350dfe1c9c16a8fc1104606744224005803620c402f800b104e0c7c0198037006200d40088823000a1bfc37d87270f221d2ca4e8835205220ec8b38233046e20fc42685f1020e20e2002c05910a2006c418805f0016209c18f8033006200d427784cd029605340c580a920660cd441a80052be21d5440b903909aa13dc27c867f093211bc7b186b12212047200dc05f0016209c18f8851006600c43598843099a006c0a5814d031602a41b3401b8dfe1f0c381805f10a21acc42184cd0016209c18f801b10920154156882a80ab1c04005882700aa2142040c0110131000600080330062207c4158fbd1075002e02c8001103e002c0008033006e020418c831d106a20fc41582a31e5a1e5c3e1809305a62122049d16f037a2112040c081099a002c4288033006e00c4415883f0cda3cb43cb879b0f321e0438187550ffa3ef4056901b1076206441a849f0126212410f9361107245ac2f6884d108a1a142d591348127214401b92b301690206266800b006600dc018883f1e5a1e6c381814d015240b4819883105fe20d2005c00100160204397870c8103024442680590002207c266800b107245ac2f4877f0ef61e043d78fb70e9606cc41580111046024c41a80810e66498c4224093899a00cc01a83190602193c3ef40918d622142046c669274d017e000881e80b30164428405d806e00c4269918880b31acc421400b90a2000401b80350d621acc421881f1092213426685df234e17dc3e187c70fa606cc415801126d2208a004d29300f5000642886b300120004006882710860064005883f235e20e42f884cb166220ac336934f0d6221347da916a8017210c004882700020034019803700621304005903710323cb426b87970f261e043d4903b107611fc27e93e9081e0d343af81db04a1002e005882a80ab1ac40da884c8017130401980370d6221340da87991e59000600c8001001200cc01b8827106a210c4188317064a429c3a987550f32205c7969039291a20fa000c0090066000426a8019104e20d44188317214e430484a4001906a002c0008019006a0cd441883251e29006e01b80350bca172c32586a48017006c005805502aa00040a9803500320cd47528deb066a00d407888190932024c7894055800200c401a801b05ea35fa00dc005003220c2002c32510690006000800903bd0006004809f10860004358884d044601a4002875f03490006000809f0d62210c0188db1083a2132000c009011a1ac400d80010012002cab5884326ae00c402a8059109a188430e86971b190166018805509ea017c6c5405580621a9c6c9401b8002174c00482a1001605540a980550d62210c048801b00b212640a981552a56045c6fe9233209d01660a9815526b602c402c805c816313d46ef881901ea330c2858dfc80bb3b5402f91328037174c15086b101224d6c27b84f900ba12641b383350035017627b84f900b2381c40c80ef220a346a02cc697220a4b244dd820d108e17e44ef40018ba60024150935b001604dc0008059108602c40aa815300aa1ac4048805d09f213dc7068f451f4a12648828d1f1a2a03c484c405d80ba2132058c00b0cfe002442185d3054200c404f8db509ea13e46dc8d7709325064379409f801202361fc86b1086e01a4111405d9db202c427a86971db9002e004800b0542002400582290016002401980310ba601746b38e9f00aa3a6435880911d16017e310884c80bb002c004935b00ba017c12c809f2c79017e09b80330062017c02a8d571ab635540ab808d1aca024e27b8842811b000402c80330062141464381e920bd01561fc805480bf1ac4144405d80ba00cc00c8335106220d41928e9080bb002c2e986b11086213420d883909ae016e919883e801700cc01a8e8500b6395401a80331d12002c42b85f70d622162005c033006a414c004800b1d0213d474186b10d2e3a1c30e884c80b700cc01a8e8520a6002420283490d624744740805d1086184c27a825f00b501763589053006600d4421809109ea016e73f8e830d2e3a1c314884c80ab0f4c04984308013034c12380cf1ac600c401b80351b02016c0048d912ade34fa004c037019e00c41238009025236b2004c0d3011a016c12380cf1ac6413c02f803700624bd46c8867f08ee00dc0188d63209e353401a8d8100121ac440d400980aa017401b80310a8a15a40048d7a8253017c09440d3811a016c12380cf1ac601bc09a40cf80be016c0468247019e07e482940cf80b602349f180cf231a04d402f8247006600c46ae40cf80b64f8c9c39327011a210c10180b58d62213202fc24729c2023402d824701a604d46b1405b811a091c02d86b1016a017c06980ce80bf1ac405a80670682017a0a1c0191561033e123808d00b61ac40a180b5806e00c401a83dd1b02358c6d1821b077253ec6c88dad1fb604a202dc247006200dc05a80351b02087c6b18127011a016c26a86b109da08041fe88391b4e106c426405b816a00dc01882471b5600d46c0821f1ac60ee46c8812700b640dc04686b103a212646d486a71b5a0ffc3068da729d213d40e440b5811a033c10f80b5076e01bc0a140cf811a091c8298127003207ac06780b5028507ae090810b076e4b4495b86811561033e95b908b043e520c8ba9053080a049c13f81c280b7) (q (ReplayFast.packedGroup 6 0x97c33086631ee2175c928869914c1008603a8021137600540f3801900da2ac403a80211376079c00a828f047600c416e82db00b6006410480ad0126086444e40ad955a0394a86407580620b6c02d81e700ea023644e821905a101d603a8cd90062079c00c808d015a01d466c803105ba079c00c905b2a9a40cc10c83352a1a3bd2056c07519b200c416e82db03ce006473e80ad214a416c75190331bd20cd409c8ef5004a54347e9810902221a62056c07519b200c40f38019011b09741ed407580ea023401882dd002a166c5e4408d8432079c0174075937601d4104808d002a00c416d805b03ce0a3c049859b1555024e11d801901ca0864012408d80ea08240f389bb002a00c416e805b00320a3c5568e712a1901d64dd801503ce0064172401580620b7435882db119e024c69c86b5015a024c358808d00620b745de8b9f06a6165c16d88cf03ce00649d48bb501fa02bc19a950d08ae016403a82b50cc2198c0588bc70bc20bac9578bc3101e0da41d290390c7e18cc26a85750d92005446b40b190f20d8c1af85ff0b6e3d4a03ac0a9016e28cc03a8bc712aa21e43e240af854640cc81b80a90a8e28cc5e340ad81261ac4046803105ba2ef45cf83530b2e29242f787a70f761e3435a93a901fa11344aa80a920660322055c33524ee0b9a04fc37d05720512049c03100b60b744a5408d80620b7402d894b037a00c416e86b10d6a2ed404681e7003229240498577095e167c5e181cb0a7a078404f82a3206640a49d4800f021e596431f81fe813f00c416e896316ae0bfc1098059192a2f1a049c0310d620b7452486b5176a14a467a8ad30a862e7c5c88043069a19ac20b92a512c5023601882dd05b61ac44674089837a0064045829304aa478a02ec15122e500c601886b300ba01de0f382d080bb00c40f3801900ba01ec0b3859d0ce2022c0448077016e06840af8159221612fc09a83e3042901de00c807720161ad40de829f143e05d42f582c928e22faa044c16700f600648199037205202a403b829328e20b2435a81bd09020a7c50f918f0bd6089a02ec6b300630174018801901cd01760f381670b3a00640a7866700f600c4581839705a2022c57d8043037a149c2438293143e49b43f6891905da2514164806304f60162018c05d0062166c0f3801905a2059c0de867115f6287c20e84870bd609d46cd405d8032016c02e809f00ba00c400c80d901561684044848915fe0e4426a92651a52243a02ec05d003202ac046841d006203642d080fd15fe090c26a92650cfe36fa046c32d015d017600c80ad00322bdc02d805d00322bd430c805b00ba10bc0188419069e126410c85411efd00c60f38031072e053c0b3403180322bec04680310126166c30c81e70032036405585b5083a022404c802315fa19a42f3805f01f602c4578813f126e05b46839544816319f458040938c32079c00c8479012603642da867d286902be23d88ac812702bc018c031012502be00c80ad815611ec57b40ab80322bea049c019013d017602e80190126027e1c28a8e8127006457d808d80322bf400c805f15ed017630c81e7003212640fb8a8f037a0a3c6ce83590259016e02d803180ba0b540f3801904da00c402c84c1011a2bf42cb86b11606179c02f834b093e114c81580a9126e0c74256408d85aa0174277801900624994073801905aa079c136808d00822bfa046c1e704da0b5400c8391011a11ec1a5403180ba0b5400c81e704da024c57e85970d622c0c02f834b093e3fdc2288937069a0c74018409383ce09b410c801905aa079c13685ab0b422c0c57f84990cfe02341a5847b0722024626a8322811b19b4733902b15ea526449b85e9063a0b2a02ec2a903ce1acc0e4405b83ce060202cc01915f2016c46182dd17561acc16a8aa1070a2e4c5d0805d1752017c5d1804100ba2ea40f382d51542016c46182dd17561acc5d083851726017c5d181bd00b20a3c23d801903c22e940e584991dd1017e20e859b08f6136a02ec2dd2301016e00c82db15f101662e68a3c80ab0de410c404d83960adc0f081f4806f098c95a906e806b0d4c21040338cf24dca018c4cd1ff9006e24e9294802719ac891400b802613743d49184800b0ea414885d48003000400c8005106220ac16e801110450016000801905b220c2000c00101222132000c0310152006c41d80011032017c428804d0e521e0c3d68005108a0f9402e88431072126c8d8400580be00dc01a804d0e421e948d388490e561f7439287af0016209c2f5800510460c7c2c8808d0a6a02ac11c84c70a3217cc02d88388063006c41d805f0016209c18f8851006600c402a884309360244426804d0e521c040a684d326c220e202ac05f0016209c18f8033006200d4266814d0dfe1c9c026884d046e006c41d800b104e21442f285ef0be22124422832710710136002882300be002c413831f006200d42f582750469006e02f800b104e0c7c01980310002206405784d1029a1bec3a580350dfa1e2442880370f22459c41f86b3108611fc224865b060220d422687030f620d3c1f288390132013442640058002020440c4001800a006c000805f0016209c18f8851006600c402a883f098e0534054850080ab001400d800110a2127c02f800b104e0c7c019803108a602a40a684cd1222210a00dc0051056) (ReplayFast.packedGroup 6 0x3bb2017c0210d2e1acc03c800300320cd481981e7001e00bc93b82e70216008400a80370a8210dc124403780f2000c00c810b002a445c017833524ee079c17382a3013e00dc189867f1b8605c498e80a4805f000c0f3801904b9000e010801500620b7416d805b03ce00bc02e889d155a0164049906500ea000c55385a10d66023405c87e88007008401781e700b2024c832807501360654018805b00ba005455580030121016602d805d00620b7455682db113a008434a849f094202342d08058812700c402d805d05b6227400181192d6e00ba02ec02f03ce005402e809301a2488c03a40938006029c0498119071e00ba053c05d005e079c00a906500ea029c05b86b30fd1029e01781e720ca01d404d801500da01740d380bd015d024e010869700bb079c01080150b76079c01796b5002a079c055402f804200540f380a7005e0b442dd805d012602ae0558074812700c416e896303ce0b4400a8bc901262e7c268866b0b760b6c46780192216043c819950d16ae0bf46b695bf0eaa06f423886a480bb029c01882dd005e258c01081e705a200545e48093173e134433586790b760b6c46780030032046c6c3856b005a4ea40338517037a13542708a49070e04c42f5908f268e5432017c0150006079c010803100b600bc02e849f070a046c555802d015a16845538465039617e45018ef6815b127c2da867d247653da02ec01500ba00bc0f380210b6a19f400184992d49023600a805b15562a7c552805f1545017601085a100ba19fc02c405d8042005400180310d6601745d98b9d08f61a5c6c3405d83ce00540178021015601d40018031011a0172055c1bd051d02362d081e7021e1acc0168d87012e11940de808d04ea02ac0e585f91dd902ae5cc847b175d01760178003015500be05380210aee005401882db0032420c1eb886b005e168446485f900ba230433584d1026606f4447405d836e00be01882db014e21ac01784cd015900be0108577014e00540f3803105b6231c00c83d70bce19a484186b3005e231403a841d04de017475491ce815b1acc462409f802a00c416d8019013e0f5a053c1e7000600c405380ad21061cdc03a80af2b2e02f411f815e815f00c416d88c10d66079c00a828f00320f5c018908305b6231402f81bd118d02b60108003014e02b434b811a815b000c01880a700b602ac05c80b7021e2a7c6c386b308f62a8a055c499022d029e00a803105ba0b6c0f388cf05a202dc089910b0b8102460e585f907920aec77b4075800600c40f782bd0576029a001c07500f2079c00a803105b6006400183d72a9a03749a3806d0d66009404888c4813f231c19888c88123019c00a81e700525af420e8d151e51000e00180750cfe02aa001c0790006079c00a80ad0a5e45d403a8021003206f435985b50282182404f90a502123f84883914d005a442c033824102ae415485d8090813f02b4010801503ce01e400181bd0b6a14bc00c81410c12156403a86b322ea00c406b84991532396404f811d09da0d040cf9330815b01d4010801503ce01e400181bd0b6a19f405680ab206502b60f380790006005403a8021037a16d433e86b3070a02ac15a80ad06be10bc1b581e70ab248140ca802d19c502b60018079002a01d401081e7037a16d433e80ab056a02b4076836a815b000c03c801500ea00840f381bd0b6a19f405586b3229e41fc05690a50212441c016910b200a0242056c499023a035c1b48a99139a13b2055c07900ea0e1401881e70032416c08180b71fde0acc89f809e814f33340f98ee4814b247400a8bbf17720cc45e2408d8eb628fa001c1e70382079c00a828f011a008403a85410d66126400180a5214a0f52052c015006204746ce809f033e3f5c124400380ea079c00a828f0042150424c8079011a40cc8a78003068a11a405380cb00a6024408282491b39024601880911b963af44ac409180320ae46b58fd2800701e4819914f03ce00840188019013e429484f91070005023603a802100f20e1405b81cd0a7a2a5a03ac02100ea00540464075802a1adc03c809100ea14b47f6407580620b7416d88cf00f240cc15a8075034205648278369031d01d603c802103ce00541bf803105ba258c03c9033229e079c00c950d00ea429484f8dca812700c416e82db119e3cd401882dd05b6233c8148577002a079c5da85bb083a06f44a295970dae0a3c52482f1293210bc0d840918d06079c01080150b7101e603c867f00ed01e602d803100420b7455680590b42079c0e140598062079c02d867905b6227403c8aa3002a2aac20e82dd155a2a9c2da84990122016426084d70486076423d85e9153e57f454e4091954e024433c841d03b20e442f4847b153a4d8454f408d83ce16e203cc6b305a101d60f38015051e00c416e80192a1a0bc41c1400380063f4c00f4021806200840f881e9057201d41048fe11e5d01d603a802103e207a401882bd1c7606140e582dd0032037410c95df178501d600a807503ce0a3a03ac22d0062008415e82b903d207c416d805b03ce006403a823b047a26ec7978e3b1b1a429482d80791bee02948548e8c80eb00c416d805b03ce02340188021057a07a40f881e7003201d40558f431376416c71d40758062008415c81e903e2005416e81e700320f6c1048f2f20b6403498082b50212)))) (q (q (ReplayFast.packedGroup 6 0xe8c2fc82be807701c401e804700820024333808108f2121c966824d2bfa2a8c5858927127e10bc0dc803b083217a418e80531b660ce42d18b2a810301c401e80410012011c04080fd015a06e41668fdf0112107493684390fe6135c36180230c5617cc9cc40ad810200242938047007a1a240e781c724da018c3f580231f6e46da044caa30636289a040c0710012010401e80990d1206e40408a5b1cce03a4459888b083a17ac2df4081808200240dc803d008e0b340dc84e31fbe1a7410a84d506ea1b02038c03d0039011e01e86890b32005c004868d007a15dc2c382bf1262579a020c2e1007b00243448011037a091402080030ce202040e384810d1e1fac7db803d0d6a01c42a08047066a55dc50781fb0be655d41118069005a235c993807c808f0024122803d00e215043448081038e120400880410a4e0a8c81980a9001e1f6c011965911e900f60208011000619c43448081038e120434787eb1f6e1fb413c8009048a06f4023903720660a4ca6c80a91cea1f6c01e8083a36e008a023c011053e010400186710d1202040e384810d1e1fbc0048245037a199cabb880b09aa011c14984d118de2692023c01104f206f43448137042a02dc04480468103004413c8003001206f4acb9029128a05d4a6c83352aee06ec040828f053e00f40568a8907790206008827901760914038854108a901061228011001215dc2ce859900e2277a004c041029e020c34480090082053c040808b005e30248e380b58d1205dc00882ec810301042c98023010200bc24093cd0af50206020814f01061a2400440418d120f3400883968057008c040802b0a4e44d41a0821506c60d6c85e84bd07a218e40c1804307da4cc491581250616173c22e846b0726025405a801100e2010205ac0c5022e01ea040c023010200ac03c40818a4e4a9caf386f5217a12f434186f2809b000cabb402b809a1ac40158527254e19f42938ff10cca12dc22d849907ea42cc02f402b8a4e00aa026c5270372013433e8081097a0fdc6f190bc8103149c1d1804d8a4e1ac4015d2a707a1008e06580cf1186008c34b808100562e9406788c300322be402689d48047032c011867f0d3216bc05e402b8196008c1bb80cf118603245d080cb00461ac45d4841d003202d424885250d6205cc0158e2305d203346dd40cf8046032c0ce80bc8047032c01186b3174210741cd4023804603445d440239746033c01780e71186008c04c40e79746039c5d280cb29d202f2011c4830196163c1a980110d6627545d0802325624f9a067c0cb016a40ec81580ce81cf032c069880d069a53dc01740d386a62032068c6b1019502be15180ae806f17cc2fc8036816b02d4064c0c90d66094a05ac0cb0d6202d2067c099118502d65d080bd01922a84067829b0cda03444ab84cd019602d406985af17522e9c29381b9226a28f41a68c6f03ae40745c282b106ba02cc01740d39746255c06780cb01a60b5c46140d3899a2ea405a8193043215dc2d48277174903460f38957099a033c06580c9016a0264068866d107a2ea446182110f7e1f4c33c819d29d208645d18ba50aee10a40f1800081a3032455040cf80322be2065c2530193004405ec00313a902d60018a3900222752058c6b50342125c28b8423264e1c6c6a5881a815f478c03d40ad93c610bc79440ab80222782052c5fb0149029e62d85f718b902962fc8c60813f0874ab882408017135c005409b8f92024e21d87c0812310bc3368c81011b0084551407f8bee01fa00dc21f003501c60de801900221dcc038407f8f922044933864280f306f41f94077926e02cc5474075a1aa12ca038c019011644d41a685270cce1ad435880430006241c4d289d713b6075c24389d1208a42243f6802f0f0e4c8c13d89d480bf000c177405d837a016e0dc82e280b316ac2d682de80af041c80c84268083000c4f040318a4e087c72b402f8032000c4e9801101322304210802f033a2e5a017c00313a6004404c88c1084200bca748b98805f00a45ce84a915ed00a601480110006274a014c6b1084100967c2807f20b9000600081ac802b0004370400380620b7401480250cf2079c00c80032b6e00bc826801504d2093cb0491732a1a2f240208bc7037a2ef42c8960c8053000c0f3801903b9009600c8003005e093c0f395b7209a45cc00a803105b601a4134805707ae009433c8c0300b20fd4a0b88c70052016c1a6834102d24554465405b8d2e051202cc55f067e582498688cb04e2231a02bc003003200bc1278c03000609a400c802f049e198c02b94170b42205202bc0150032000c017824f0d6601c4034843703ce4134955805900b6157c19f805680b70fd434b810c80b3005400c8003005e0e140f395b7209a45cc0188cbb26660bec02f965a80832f24a868b57149217f45e3402f83ce00bc1684037ac122f0a017c0030032079c0f0802f00620b6c02d889d093e000c00c81e7002a2aac01b8aa32b6e14b41bb8ff1154a15dc383841d0bae2aa47b594f6806f1acc03b402f80620b6c02d889d05ba2ab401786b300820232017c1e7003207840014021883a2d72001c02100f2000c00c8fcd0669008603c800300320cd4010801503ce00dc81b802f0b7100de03c80030032042c00a911724ee0cd40f382e700620b6c1eb809f119206f40e585f9022a) (q (ReplayFast.packedGroup 6 0x64004802710ee0b42013c1b9030d0026022800900721ad41908057004e016401840278076009cac981250076146c07e867701a200bc1aa85130a7203ac3d982ab1f6e040c3564057808a002419080cb00b6045c03e8057024a032c04781152845023e10b936480af002402280cb00b601f401c805702564d948cc8313068a062415281c30b4e498202bc0570242300a02bc03900ae0c4a03ec03b02ee03ac50c842080af011402d82a50386169c1b48c4924c1011619082a3015606f401d801910e6032c0228c03024901162bf82ea806b03941f540098012006e00180aa8013041c01c86b500ae002475592950242191400d400980120fcc01d4009820e008c01c86b5008a032cac981250afa146c01a84210a6e1eec3c694bb001209f2022c6b50b7a023a004c009154500e610f80cb0612083c35a80c1013a016c01d80390046011407680eb27020e6425e40458072008c04e80c10612015c022815a80731ad4107821f0196030404e805b007601f41848057007101f625280f102ee03ac6e84039894a03c402d803b0196056c01c807d02ed027606086b5043e0c24131801100320cec0858189158e12e4011809d0196129426b83b71f3a000c05240c18d6a087c184805706423aac04780110032027403d808b00f200ec10f80cb020e008c26b859709260304b0586ac818319e486c80c0813b000c05e408f820e008c07780cb00b604c4075803b246a17843888789039e00eca5d8420808b087c02d83050612098c3728045082612ec332835f031201cc2018407078d01f628e85e1073a08141a891d280af05ec0a182f500fa1ad40bd80570356023c12092b7041e0c24182809d0032569204ec0cb00b600ec28e85e1246a03ac08888ab248615dca5c405780fa1ad4190805704d6098ca0c864700f240dc2bb81c30076169c0928e5505d6032a02bc09d00f5006e00d805729910276242836480fb1ad40bd809d035604f4131929500f904f600c833a82630fcc20980cb0076178491a810701d603bc3ef87fd0f721eb4083802329964ff4098822f2392073a004c0092c31005e0048016815700240554037801200da09cc0092ae504de00488ce826b00241f4413180120cca096c00902cd04a600482c4824b00245e140d58012035208dc009173d046600483be822f00241bd411580120f02089c0090719044600494c2821f002491e410d80125432084c0091225040e0048aee81f70024aac40f58012503a078c00926b103be0048ab681db0024a5e40eb80124eaa074c0090519039e0048b5681c300245da40db80122f22068c0091721033e0048aac819700245e340c980122c12060c009164102f600489fe8177002453240b9801229e205bc009149102d60048a368163002457940ad801228b2053c00912c5029600489e8811700244f0408980122712041c00913e90206110864880ef0c249ab4071814a029a031d1a30045002600c800880a7508c15c82c6808f0f7c1f083f9287a143c0be4043896e008a014c4b90045009e2f68176802f0aa412b80172526108200bc2a904ae125c013804303020aa412b81a1002e3aac446804b024e04ac6168423024609fc4b940178552006412b802703021ad421f8017177a08b40d0800309de04dc0bb8355008e3cfc26a80e109ca0d7c13f858f08321bac014880f20722c12023c2a9177a05dc1aa86b5002e103c406822506d2142454c4043977a0aa402382572526010c21040478bce014a021c019160a0064a86917916ae0aa433c8bbd0cd20d4c35a801702d22f1c01e92370fca074c01b403d8986133c01183c502ed009e021803d0552095c5de8497055206048da8047004d014e35a8016804f06840af8159023a049c0138dfd10ba1c6c99393510161011e02394090045011e05c8421015219a402940438552095c0d08bbd0cd2159c35a8231092e4a4c21080430152011c011805389861c443c4835304f9011e21086b504622ef427091470a2e0e642078ac102ee066426783552249010e34585c080834304adf403d8d6a08c201dc39700220a02015c2a320660304ad240299e66402476240258006275a00eca7d22ba1df2004c03d0d12007435a8009090e073a004c009003a0104a2d801d0052002401e8047003a010401d8025155216b435a926d0a4e2a8c031802a8077002400e8689008601040dc82d90c0a1ad407e8047007a49b43f687390f0e00a403b8c3c804b16f4045401d8116010401e80090d12149c01d801d03da005c05a81c70ce20d3c20c85e9090209cc2df8da106c20afc2f985a327b5007601d80090d12007409e807a803b00240238041007a1a2400e8481038d00760dc801d00a6103c0388a8f0ce21a3c3f6878700061a240e38a11010200945509323069a1d7a040c5eb0ce21a3c3f695551cea130c4928023235e036c0b04071803a014c20786710d1e1fb40dc872305b2287c18d85eb2aaa01c418d8527075e03ac1ee820f007208da029c6710d1e06e43f986c300a60b6450f831b0bd6555431585f3052e01c601184c3005d014e0dc8a110ce21a3c3f986c30bd613cc315403b8012011c01e809900e200ec33a82d9113a2a8c243868f0fd63edc0298e6701fa404426b808280a7011c01e803b0cea0b6455184870d1e1fcc3618071083a002429380410372180431585f3234a) (ReplayFast.packedGroup 6 0x24403c807f0552016a048c0310c22032c2f280b680ff01e40678011020501e601a80da80db00d4089405789aa135c03140358bd602dc2f3803b00fe179c08b803a801311ec991400780f2013c01a806d001245cc10782a30076032c0038039180604942fd8057085901b603c8035009e1ad402a81cf000e029c003803b01961784067806d0cd200e407587110f1200bc1a98b7280db11ec210405980aa00ba02bc0eb0022022c2bf83c2806b013c0048079000e00d410f805700ce1c6ca23945c80af520c02c83ec809f00640038079009e015a02cc21f0622027c6f7404f843e016433185db00da0c44048804f013f019cae580ec8123087c33185d725ce0a8c95b90af1fba024414281c28123198c04f92b7043e176c048829480db087c02c86630bae4b9c2ed9277222e03cc02792b7215e01b4048c207068a336a027c3ad009d016610f887522ee592c0348ab104d651741d685d880af015406d80790032016401d800701d6004404585910546032c02b87af25f5016600c80db00f200ec065851d01d219a400380390fbe1f9438887c31f6e407402c80cf014e00bc04880b30561022633492370ca650b202cc0110546016433c808880ff06f4067405781b601fc0644031800a0064064807b05520154084807b05360aa408c8039016e00c40bb8057014900c603d82a905a201ec05780190061015e80e82b080630aa408c80390aaa00ec0188056815f036c00c80b700f6026e06485eb0cda0aa408c80390e22407402a829b02120ac202bc66d0e22407402b40918cb20a6432a805880f7006c067405580aa01ec02a809b012243640c3409b8122026c0e2407f8cf201fa04dc05502fd024602a86af00f5015628080550136104c05f40558d661ac40db809b00aa1f9c0e1405589224d840db8055003206dcaa484910cfe1a642bb94f7069a02c404d95bb0682058c19f8caf09aa02bc23a80d721aa0a6405480c30182008c13f811f061628bc04840af815e25ba048d33d0c1a03ec038906301221a943818741029a0ac449740fb866e1ecc7db8ffb165a4feca7f40c3a67a0eec0618ffb165a0754a7f40c387764cf4306807120c60244352874105622a92058c09b036e0712057d47b13121b444c6409b8922006433f83850d7a0cfca7b407d81aa001c07d4045808a05da028c4c30cd611ec26b9056800b02bc04d80c30a4e043c00c805100fa046c261866b0162036c06485eb0cf21f9438887910f12117c07081210116004406782d7026e068400280d1069e106413e816f25450486028807d023619ac26180b1021e036c00c80c905aa0a1c0678fcd024900162938ad30b460eb41ac80048187014403e811b098619ac06180af0fca1e947db80cb003210ec0648121024a300c028807d0236130c08780190196030c003800d015e19ac3f28fb708761e940648121024a1a0c06d8a6f09aa0a8c06782d7112e04da090cc4105324a2a057c007015e03ea03ec09b000e096c35b807d0136096c35b83b100f5026e04d86b7021f001c0ed40898006022204dc0af013503fe2fc81248187001c061810e800b001440e40b1800e02da028c0ab00ee008c07f8007005214340ad8121016201a40728050824303949a940ff800e003403bc0ed004501be0258eab061601d2003c06f0d6a04ac09380ff00ee0c1c09080cb02460cbc2979209000d048e8388e20824304ac03780ff00ee02ac093811f00f200ec00c8ab1252a04840c8851d0bc203442fb839d27d600ba090c06f02271ad406d40ff80de064409580ab00de1ad403c811322ee0c3406580e9043604c403c803b0a3a04ac0558127023e01bc35a811b024203fc9f580d10732048ca644131887600ba089c06f00f2044a095c06f031a056c03780791c02044e151809b802e033a037c12b00f200ec04d80cb00de02ac08986b700120c4496e830f041e086c3308663004600a41cc834509aa4e8c8d981250f86032455a88130cf2470204dc06f0156087c18880090d6d01be03782cf0136087c188800901b5026e095806f00f200ec06581310012104c04d839d01a1026e9a380cf0622083c96e851d2366032404d802e82630b3c06d406f80de1ada049c4c108f6002a037c11f00de034400480790076038409a80cb0a3a04c43ca87970f8608141079173061a033c20982a50236024c064413589ae00241f78def290604941cc85f30cee260c7964131873a3cb49278413172901ce0398028825701bc35b41218bee036a058c313062206248fe407381620304039411783720602061c13500ba1652037c04b0d6200240df806f268e27dc093824a80df223408b804b037e01bc2139329074101be02581bf02ca01bc093815d01863aaa08bc6b1111a2da40984033823e00ca01bc20f006e583a08ac4d5008504465e0857d1775041e93b810b086d040e00186b1011503c625284ec804712f401140ef875e008a076c3b5004503961d58022818313a401140b189d6008a055c12b00450296336816a801f0044007409d803207da047c099119901f6161807a80b341f490091e080af51f406440458022029201cc0390222244401184c7014d00e601784d1014d00d60049174806317bc05b4027853a0a6c0584009804e002401c86b50062041c09882a316d2371a018c019001200e40c38413006a016a013c0390e36))) (q (q (ReplayFast.packedGroup 6 0xb02012d3b9004a012603581050091009619f8345068e0f6440e808d0c1a3e2c0178071004a17ec5e2406b804611d2034c01900cf018c022802d005301540098029006b2ecc57d8035175d019600c802d00264ee400394190352011402a806703ca01948808e2280cf0cb4462841d08f6238a032c065001e361c04c9389011d019693b856480c700e40024061882e001a02ec60d06da0e040138f9880b3000c02c405b8132023c44e841d050501664ef841d13ad0126160805500460d7c1a086bd001e1be400994c907ba0314024808080af32ec1a9965a80a300bc1a9834f171100166898004809f0ddc002404d8fce0012022d4df0009010624c8004807b19f4002403b8b52001201cc5af000900de24f800480630d4c0504007800a00c424c8005005a000c00c8037000e537c7f88377137e277c04e857713b219e478385e705720af43e88f63029239842f99277021627740c2920f2c11001e02a8005007200dc0168031003200bc3598219033a03f42bb804100763d8c0859117007a2f0457f8baf176e06bc33c93d30bce001c5df8057171500f67d283890bf217ec1a28bc5068e207201dc005006e00c410c80411e0e00e40ce802d0032003c01e82b916062bf401d8a8e808307f401c403d800a00c401782190aee1acc07e802d0072067401b8019001e2f045db95dd0bce0d4c26f8f7f11d62bb40cb8bbe8077001402a802f0d6600961a985e70b0603f401282af09bd00e601b802d000600644ed89bf13be02742fc8f071f4a0af415c8e611ec606148384037800a003c01b94df0d66072423d8058806f001401680310032003c02a86b3043200bc23d81c917662bec5d785af006b12a45d64031800a1ac4002800f00be00d42d4808f002200c446388c900aa034c017403580b20014007805f0022227401888c701b2023c01a84a91192537c157858f06a6382c4048f82806b021407180338066179c02a8017005d00ce02a80fc80630014007808f00222274336805f0b5e0214071802b119200cc0188445099603f409d88be806317ac0184033801e017c008889d063600c60dc888e805706e444785eb000a003c44e81b9111e0c6c2d794df0cda14942a1847900aa03f4017834120ae014408a402780e20d4c230402586a6250200dc0ab061d004604c800f8032004c008800313ae0014013818b0022000c012887d0932015400d811d0052003a013c055004e00a623d802e804f00140018011004a21f424c86b113be009c19a801300563aec002867f083a0ecc7b140258022004c0128055005e11fc013833501fa00ac00d8031015200cc448818b2286031c01484d509fe129c3d48653268100ce00280df22020374358800313be5af420e8eb901f233f2018c01b01be009c19a802b033605e40d1402d8d62001200dc0111faa1cdc008910b00364104016401b802200b400283850022442c00c802700ce025433f8499025e00cc00d803120b611ca018c0050d6600c2019c005004e019c09786b10d6603f433f8097012a0044885806b00d2006426a90bb01e20d1423a905b00ee039411582410dee294c018803319763f4c23d8d748067006401383350022372c0018905121619acaa840318032009c19a8011142a372c001890c8037006401383350022006a015c027003200440264027804e00c402a802b1f8500c610c80048057000c81b83730e6e0a8c00c8df52a5a00c40138731005632c40198cbf06e20e2c6688cab057a0362019c005054619fc86a4031800a0a8c4bb4027800a0a8c008867f0d623f3488f85b4804719fc002401b809a3af2009c6b3000b0154002400786aa001c26a801309ae0e64021401386aa1f2c3bf87af0f12460a003c4fd00ca4f4a002c03301b60064002807b000e026c05b400780f600640648005014e03d433680130072008c3528755000e039c01b95f0802f11ec0a340138196001401c8023023619ac05385f7002e033c0758211101e004c01a8033009e00c200bc0cb0bee0014053811b0cd600cc01c80230022022c00b804f016e166c09940178bee029c01c80e72c1e04b2009c0b3055219ac3fe878d246e4ecc329812508960d341688b8d011200ea002c019000a01ec1548421004600cc03d82a900fa009c073810d002619b415480db019202dc04380cb007a19e402080ff246d004e086803301ce01ec154807d0cda008c06d80c90cf2005c06884cf002648dc3aa85f30bee17e486580cb2322049200bc061002e006a020c6790fca48dc3a585f30bee57c48c880ca80671ad400dc12d0046006c9d6804101aa039c07e80e10efa203c19284631a5e00cc84a4041800e00c201ac019021900ce08f84d50051008e01a8023000600cc06d805d007617b40224033800602dc2f88044804700cc0678079004601fc00c806d00b600ec2f080cb039e10849d4809106a6029c5b980f70f0a03247db925900c500ce03f82f300320434036805b0076178406586a10022000c0968083017a04e41a9932708ae17cc0198076804701b403f807900b600ec2f080cb0bde02ec4a680b906a6024caf381250a36027c031802309aa047c00c82f30d4204a405680411c71027e33b869f0876135c991901f27d21e1417c826681270e643eb80ee80ff016c01d85ef00fe00c405a40918126012c077854f07b901fe00380e680b7) (ReplayFast.packedGroup 5 0x4007804b00120a9c03a4009885e012c1f3803b007a11e444694fb00120036017803706ae011c066806f2529002635186a106a64714005876b0036458c1ca4005805a004c0078aa3000a4ebc18a8bad13ca2ecc5a6858f001210bc5c38419000d00265d98101111a2ec2002c013000600b40008479000a013407e8b951766110c5d64005800600ec07140038002003c020805e8003000c000800f0385000e009802d000a015407e8001001e013c00181c913be00bc00a89da800b004c016805900030064000800700c60114016800f001201540098005005e03f42178577001a015407e802f002a034c5d64015804611ec12184d509ae527c021400d975e2edc2f38353002e23ac5769475111a2efa004c02d160619e40318bbb0002001c0048013020e2ecc02a802301fa00bc23d835327a63d4426a833f08dd0026009802d16060ae4999802d17660004003842f008a2f040318bbb0a362c0c33c800f15560a6c088805501fa00bc1d3847b06a6291c80f843b003a436c5e291c50f7e25f2000c063008a00b40f3800f00320154009800501fa15dc004800d0002104420b841f083a2e3c014867716062eec555884b005e4ccc14d83290656146c1a983a7203e0054523843b0ef20e7c00e90db00a62f1200ec0ef02c5000607e8aa3172a2ecc4208bad15f60d4c1d380008013004c022802d001a002401680130032018c0228035083a2eea004c02d002619dc0128009081e015400e8417171e009c75e84d50d5a203c3da8045000a15dc036801f069a0d041a192f708162292013c0130032103c03680270682028a013d48702160cd40119139060e42ec237402580aa004c00e802d1765007620e8031172900365e0841d175d002600c8025008a00b4004834d001a1834148801c801b00241a6802500262734085805500c60114016803f07f20fec217944900a2009c006804900ae0dbc7ae4051a64e10ba024c027001a015c7b7403f8012009402a8063008a00b4003801d079e0d141d4805c803b0154004806300a100260128013139a00b40318045001e00242078035082e10745c7801d080200fa00ec02500262734007802d001201140318055006a105c20e8b8f081e019c085818b003a101401fd4c90389007607e803f0092135420184ff0f525324993801c809310341a08f868013019c012801300aa00b40c58063008a001c7f583ff07f20fec07e80350a061ea43c380432876135c00485d508c23eaa012c05500d200640328063008a00b400780132772001c9dc802500d60124036c33f10d101ae01a8417083a2fe2012d3b9004a0d34035834507b20142035c06b020a)) (q (ReplayFast.packedGroup 3 0x231a006c0130065002e0168001001e01040474009800a00b4009800f0012002c006841d002a3e143a79063111a163c2919392802b003c0e28013000a003420e8009000200b40058007008200b400780cd00aa1cfa006c02d0012003c555400b801e10bc01080068013001401e802d002600040078009165a4e54989800b085e01845c7400b8096082c025847907ce0034351800b0156155c0394009800a00b40098001001e1074003842f0012418c9f680550082033439f40098b1e00b40098005083a001c217831b063a003c00489170e9e2234291895e8013001400781c50b1e00b4009803d00061074003842f020e) (ReplayFast.packedGroup 2 0x190006001401c8001008200b400981b90016002400383e71f9e251c6e440098002010401680130011002e00080410006004c002802d0072003c04c80e300b600ac04740058002010402a802f002200b400280131192231446388cd083a034a004c00f00b5001600480050002002c00680410022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43053 : (runProg 6 (evenMask 217) (s43053,get4 s43053 0) p43053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 43] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h66 h82 h94 h96 h97 h100 h107 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u33 := (R u97 Z1659 97)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u105 := (R u121 (R u107 (R u97 Z2123 97) 107) 121)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s43053 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1003,Z5178,Z1003,Z1003⟩,⟨(R u71 Z2016 71),Z5750,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2854,Z7153,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z340 7),Z4762,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1212,Z5301,Z1212,Z1212⟩,⟨(R u36 Z2256 36),Z6685,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u121 Z3048 121),Z7338,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z574,Z4899,Z574,Z574⟩,⟨(R Z1472 u61 61),(R (R Z5439 u32 32) u96 96),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2478 u64 64),Z6854,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3456,Z7614,Z3456,Z3456⟩⟩,⟨⟨(R u71 Z745 71),Z5029,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1829 36),Z5584,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2671,Z6976,Z2671,Z2671⟩,⟨Z3675,Z7809,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4137 u32 32) u96 96),Z141,Z141⟩,⟨Z1064,Z5211,Z1064,Z1064⟩,⟨(R u36 Z2049 36),Z5780,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2888,Z7200,Z2888,Z2888⟩⟩,⟨⟨Z386,Z4792,Z386,Z386⟩,⟨(R u121 Z1265 121),(R (R Z5344 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2287,Z6749,Z2287,Z2287⟩,⟨(R u62 Z3192 62),Z7419,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z609,Z4935,Z609,Z609⟩,⟨Z1553,Z5471,Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6878,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3527,Z7680,Z3527,Z3527⟩⟩,⟨⟨Z797,Z5052,Z797,Z797⟩,⟨(R Z1894 u33 33),(R (R Z5625 u32 32) u96 96),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2694,Z7017,Z2694,Z2694⟩,⟨Z3755,Z7838,Z3755,Z3755⟩⟩⟩,⟨⟨⟨Z270,(R (R Z4441 u32 32) u96 96),Z270,Z270⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5241 u32 32) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2141,Z5832,Z2141,Z2141⟩,⟨(R u128 Z2922 128),Z7258,(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R (R Z4828 u32 32) u96 96),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,⟨Z1358,Z5375,Z1358,Z1358⟩,⟨(R u62 Z2351 62),Z6786,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3333,Z7460,Z3333,Z3333⟩⟩,⟨⟨Z658,Z4960,Z658,Z658⟩,⟨(R u97 (R u65 Z1692 65) 97),Z5503,(R u97 (R u65 Z1692 65) 97),(R u97 (R u65 Z1692 65) 97)⟩,⟨(R u82 Z2602 82),Z6898,(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3570,Z7723,Z3570,Z3570⟩⟩,⟨⟨(R u82 (R (R Z913 u66 66) u81 81) 82),Z5095,(R u82 (R (R Z913 u66 66) u81 81) 82),(R u82 (R (R Z913 u66 66) u81 81) 82)⟩,⟨Z1931,(R (R Z5644 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2731,Z7046,Z2731,Z2731⟩,Z3787⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4711,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),Z5273,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2223 107),Z5857,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z2957 121),Z7283,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z547,Z4864,Z547,Z547⟩,⟨(R u28 Z1408 28),Z5405,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u107 Z2428 107),Z6825,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3390,Z7488,Z3390,Z3390⟩⟩,⟨⟨Z705,(R (R Z4988 u32 32) u96 96),Z705,Z705⟩,⟨Z1765,Z5545,Z1765,Z1765⟩,⟨Z2651,Z6925,Z2651,Z2651⟩,⟨Z3644,Z7785,Z3644,Z3644⟩⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R (R Z5125 u32 32) u96 96),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5729,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2777 62),Z7078,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z1012 82),Z5185,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u71 Z2022 71),Z5764,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2863,Z7164,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z344 7),Z4768,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1224,Z5307,Z1224,Z1224⟩,⟨(R u36 Z2260 36),Z6716,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3071,Z7342,Z3071,Z3071⟩⟩,⟨⟨Z581,Z4910,Z581,Z581⟩,⟨Z1487,Z5456,Z1487,Z1487⟩,⟨(R u128 Z2488 128),Z6858,(R u128 Z2488 128),(R u128 Z2488 128)⟩,⟨Z3471,Z7625,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),Z5036,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1833 36),(R (R Z5602 u32 32) u96 96),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2675,Z6986,Z2675,Z2675⟩,⟨Z3710,Z7813,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R Z4261 u32 32) u96 96),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1074 u69 69) u81 81),Z5218,(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z2071,Z5786,Z2071,Z2071⟩,⟨Z2897,Z7225,Z2897,Z2897⟩⟩,⟨⟨Z440,(R (R Z4800 u32 32) u96 96),Z440,Z440⟩,⟨Z1288,(R (R Z5348 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2306,Z6756,Z2306,Z2306⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7436,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z629,Z4942,Z629,Z629⟩,⟨(R u63 Z1571 63),Z5488,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u121 (R u97 Z2541 97) 121),Z6884,(R u121 (R u97 Z2541 97) 121),(R u121 (R u97 Z2541 97) 121)⟩,⟨Z3533,Z7700,Z3533,Z3533⟩⟩,⟨⟨(R Z807 u96 96),Z5066,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1900,(R (R Z5629 u32 32) u96 96),Z1900,Z1900⟩,⟨Z2701,Z7023,Z2701,Z2701⟩,⟨Z3759,Z7849,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z289,(R (R Z4455 u32 32) u96 96),Z289,Z289⟩,⟨(R u7 Z1137 7),(R (R Z5245 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2159,Z5839,Z2159,Z2159⟩,⟨(R u57 Z2933 57),Z7264,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z493,(R (R Z4833 u32 32) u96 96),Z493,Z493⟩,⟨Z1385,Z5379,Z1385,Z1385⟩,⟨(R u62 Z2360 62),Z6806,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3353,Z7465,Z3353,Z3353⟩⟩,⟨⟨Z675,Z4971,Z675,Z675⟩,⟨(R u97 (R u65 Z1704 65) 97),(R (R Z5511 u32 32) u96 96),(R u97 (R u65 Z1704 65) 97),(R u97 (R u65 Z1704 65) 97)⟩,⟨Z2620,Z6909,Z2620,Z2620⟩,⟨Z3586,Z7729,Z3586,Z3586⟩⟩,⟨⟨Z921,Z5105,Z921,Z921⟩,⟨Z1945,(R (R Z5650 u32 32) u96 96),Z1945,Z1945⟩,⟨(R Z2743 u61 61),Z7055,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4737,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z5286,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2233 107),Z5864,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7288,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 Z554 28),Z4883,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R u28 Z1415 28) u32 32),Z5410,(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R u107 Z2438 107),Z6831,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3422,Z7584,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z714 7),Z5006,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u107 (R u97 Z1805 97) 107),Z5559,(R u107 (R u97 Z1805 97) 107),(R u107 (R u97 Z1805 97) 107)⟩,⟨Z2658,Z6931,Z2658,Z2658⟩,⟨Z3651,Z7790,Z3651,Z3651⟩⟩,⟨⟨(R u28 Z975 28),Z5146,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1986 7),Z5734,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2786 62),Z7105,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1027,(R (R Z5195 u32 32) u96 96),Z1027,Z1027⟩,⟨(R u36 Z2035 36),Z5770,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2874,Z7168,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z363 71),Z4773,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1231,Z5320,Z1231,Z1231⟩,⟨(R u107 Z2271 107),Z6725,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u128 Z3102 128),Z7365,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z590,Z4918,Z590,Z590⟩,⟨(R (R Z1497 u94 94) u125 125),Z5461,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2498,Z6864,Z2498,Z2498⟩,⟨Z3483,Z7652,Z3483,Z3483⟩⟩,⟨⟨Z780,Z5040,Z780,Z780⟩,⟨(R u36 Z1837 36),(R (R Z5606 u32 32) u96 96),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2679,Z7003,Z2679,Z2679⟩,⟨Z3733,Z7821,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4319 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5229,Z1079,Z1079⟩,⟨(R Z2078 u100 100),Z5821,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2904 u64 64),Z7240,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z456,Z4807,Z456,Z456⟩,⟨(R Z1313 u18 18),Z5365,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R Z2319 u61 61),Z6762,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7442,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4948,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,⟨Z1591,Z5492,Z1591,Z1591⟩,⟨Z2560,Z6889,Z2560,Z2560⟩,⟨Z3547,Z7705,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),Z5073,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u97 Z1909 97),(R (R Z5634 u32 32) u96 96),(R u97 Z1909 97),(R u97 Z1909 97)⟩,⟨Z2710,Z7028,Z2710,Z2710⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z4463 u32 32) u96 96),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u7 Z1145 7),Z5262,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2183 u105 105) u110 110) u122 122),Z5844,(R (R (R Z2183 u105 105) u110 110) u122 122),(R (R (R Z2183 u105 105) u110 110) u122 122)⟩,⟨(R u57 Z2939 57),Z7268,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4849,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1391 u92 92),Z5393,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 Z2367 62),Z6811,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3373,Z7472,Z3373,Z3373⟩⟩,⟨⟨Z679,Z4977,Z679,Z679⟩,⟨(R u36 Z1724 36),(R (R Z5516 u32 32) u96 96),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2635,Z6913,Z2635,Z2635⟩,⟨Z3594,Z7772,Z3594,Z3594⟩⟩,⟨⟨Z942,(R (R Z5116 u32 32) u96 96),Z942,Z942⟩,⟨Z1951,Z5712,Z1951,Z1951⟩,⟨Z2761,Z7064,Z2761,Z2761⟩,Z3826⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4744,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1186,Z5292,Z1186,Z1186⟩,⟨(R u107 (R Z2237 u105 105) 107),Z6041,(R u107 (R Z2237 u105 105) 107),(R u107 (R Z2237 u105 105) 107)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7294,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u28 Z558 28),Z4887,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5418 u32 32) u96 96),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2455,Z6835,Z2455,Z2455⟩,⟨Z3428,Z7598,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z722 7),Z5010,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1821 36),Z5572,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2663,Z6939,Z2663,Z2663⟩,⟨Z3658,Z7796,Z3658,Z3658⟩⟩,⟨⟨(R u28 Z979 28),Z5153,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1993 7),Z5739,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2792 62),Z7120,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3999 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z5204,Z1049,Z1049⟩,⟨(R u36 Z2042 36),Z5775,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2878,Z7194,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z367 71),Z4778,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1235,Z5336,Z1235,Z1235⟩,⟨(R u107 Z2278 107),Z6733,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7389,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R Z596 u92 92),Z4927,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u62 Z1510 62),Z5467,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2507,Z6872,Z2507,Z2507⟩,⟨Z3503,Z7659,Z3503,Z3503⟩⟩,⟨⟨Z785,Z5045,Z785,Z785⟩,⟨Z1871,(R (R Z5612 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u36 Z2683 36),Z7011,(R u36 Z2683 36),(R u36 Z2683 36)⟩,⟨Z3739,Z7829,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4427 u32 32) u96 96),Z247,Z247⟩,⟨(R Z1102 u18 18),(R (R Z5236 u32 32) u96 96),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R Z2082 u100 100),Z5826,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u128 Z2912 128),Z7245,(R u128 Z2912 128),(R u128 Z2912 128)⟩⟩,⟨⟨Z479,(R (R Z4813 u32 32) u96 96),Z479,Z479⟩,⟨(R u28 Z1346 28),Z5369,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z6775,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3318,Z7456,Z3318,Z3318⟩⟩,⟨⟨Z653,Z4955,Z653,Z653⟩,⟨(R (R Z1603 u96 96) u127 127),Z5497,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2585 u18 18),Z6894,(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3564,Z7714,Z3564,Z3564⟩⟩,⟨⟨(R u82 Z903 82),Z5081,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1924,(R (R Z5639 u32 32) u96 96),Z1924,Z1924⟩,⟨(R Z2717 u100 100),Z7033,(R Z2717 u100 100),(R Z2717 u100 100)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4663,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1158 71),Z5269,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5850,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u57 Z2946 57),Z7274,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4860,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u28 Z1398 28),Z5399,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u63 Z2409 63),Z6816,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3382,Z7482,Z3382,Z3382⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4984 u32 32) u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u97 Z1744 97),Z5536,(R u97 Z1744 97),(R u97 Z1744 97)⟩,⟨Z2645,Z6920,Z2645,Z2645⟩,⟨Z3610,Z7778,Z3610,Z3610⟩⟩,⟨⟨Z952,(R (R Z5121 u32 32) u96 96),Z952,Z952⟩,⟨(R (R Z1971 u110 110) u118 118),Z5725,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7073,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4749,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1205,Z5296,Z1205,Z1205⟩,⟨Z2242,Z6433,Z2242,Z2242⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7303,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u28 Z563 28),Z4894,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1459,(R (R Z5435 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2463,Z6848,Z2463,Z2463⟩,⟨Z3446,Z7605,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z736 71),Z5016,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1825 36),Z5578,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2667,Z6959,Z2667,Z2667⟩,⟨Z3670,Z7802,Z3670,Z3670⟩⟩,⟨⟨(R u82 Z997 82),Z5173,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u71 Z2007 71),Z5744,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2830 63),Z7137,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1006,Z5181,Z1006,Z1006⟩,⟨(R u71 Z2018 71),Z5761,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2855,Z7154,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z341 7),Z4763,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1215,Z5303,Z1215,Z1215⟩,⟨(R u36 Z2257 36),Z6697,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7339,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z576,Z4901,Z576,Z576⟩,⟨(R Z1473 u61 61),(R (R Z5440 u32 32) u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2480 u64 64),Z6855,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3458,Z7616,Z3458,Z3458⟩⟩,⟨⟨(R u71 Z746 71),Z5032,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1830 36),(R (R Z5598 u32 32) u96 96),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2672 36),Z6983,(R u36 Z2672 36),(R u36 Z2672 36)⟩,⟨Z3677,Z7810,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R (R Z4139 u32 32) u96 96),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R (R Z1070 u69 69) u81 81),Z5212,(R (R Z1070 u69 69) u81 81),(R (R Z1070 u69 69) u81 81)⟩,⟨Z2058,Z5781,Z2058,Z2058⟩,⟨Z2890,Z7201,Z2890,Z2890⟩⟩,⟨⟨(R u1 Z389 1),Z4793,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R Z5345 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2294 u100 100),Z6751,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u62 Z3193 62),Z7421,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z620,Z4937,Z620,Z620⟩,⟨Z1565,Z5481,Z1565,Z1565⟩,⟨(R u57 Z2525 57),Z6879,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3528,Z7681,Z3528,Z3528⟩⟩,⟨⟨Z799,Z5054,Z799,Z799⟩,⟨(R Z1897 u33 33),(R (R Z5626 u32 32) u96 96),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2696,Z7018,Z2696,Z2696⟩,⟨Z3756,Z7844,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z271,(R (R Z4443 u32 32) u96 96),Z271,Z271⟩,⟨Z1129,(R (R Z5242 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2145,Z5833,Z2145,Z2145⟩,⟨Z2923,Z7260,Z2923,Z2923⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R (R Z4830 u32 32) u96 96),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,⟨Z1378,Z5376,Z1378,Z1378⟩,⟨(R u62 Z2354 62),Z6788,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3335,Z7461,Z3335,Z3335⟩⟩,⟨⟨Z660,Z4963,Z660,Z660⟩,⟨(R u97 (R u65 Z1695 65) 97),Z5504,(R u97 (R u65 Z1695 65) 97),(R u97 (R u65 Z1695 65) 97)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6899,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3581,Z7725,Z3581,Z3581⟩⟩,⟨⟨(R u82 (R (R Z914 u66 66) u81 81) 82),Z5098,(R u82 (R (R Z914 u66 66) u81 81) 82),(R u82 (R (R Z914 u66 66) u81 81) 82)⟩,⟨Z1933,(R (R Z5645 u32 32) u96 96),Z1933,Z1933⟩,⟨Z2735,Z7048,Z2735,Z2735⟩,Z3789⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4723,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z5274,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2224 107),Z5858,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 Z2962 121),Z7285,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4865,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1409 28),Z5406,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2431,Z6827,Z2431,Z2431⟩,⟨Z3399,Z7567,Z3399,Z3399⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4989 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1771 36),Z5547,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2652,Z6926,Z2652,Z2652⟩,⟨Z3645,Z7787,Z3645,Z3645⟩⟩,⟨⟨(R Z968 u67 67),Z5141,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1977,Z5730,Z1977,Z1977⟩,⟨(R u62 Z2780 62),Z7079,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1015,Z5187,Z1015,Z1015⟩,⟨(R u71 Z2023 71),Z5766,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2864,Z7165,Z2864,Z2864⟩⟩,⟨⟨Z360,Z4769,Z360,Z360⟩,⟨Z1227,Z5308,Z1227,Z1227⟩,⟨Z2261,Z6719,Z2261,Z2261⟩,⟨(R u28 Z3081 28),Z7350,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z583,Z4911,Z583,Z583⟩,⟨Z1490,Z5457,Z1490,Z1490⟩,⟨Z2489,Z6859,Z2489,Z2489⟩,⟨Z3472,Z7627,Z3472,Z3472⟩⟩,⟨⟨Z758,Z5037,Z758,Z758⟩,⟨(R u36 Z1834 36),(R (R Z5603 u32 32) u96 96),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u36 Z2676 36),Z6988,(R u36 Z2676 36),(R u36 Z2676 36)⟩,⟨Z3712,Z7814,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R (R Z4263 u32 32) u96 96),(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,⟨(R (R Z1075 u69 69) u81 81),Z5219,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,⟨Z2072,Z5817,Z2072,Z2072⟩,⟨(R Z2899 u64 64),Z7226,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z450,Z4802,Z450,Z450⟩,⟨(R u28 Z1289 28),(R (R Z5349 u32 32) u96 96),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2313,Z6757,Z2313,Z2313⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7437,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z635,Z4944,Z635,Z635⟩,⟨(R u63 Z1572 63),Z5489,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u121 Z2544 121),Z6885,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,Z7701,Z3534,Z3534⟩⟩,⟨⟨(R Z808 u96 96),Z5068,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u97 Z1902 97),(R (R Z5630 u32 32) u96 96),(R u97 Z1902 97),(R u97 Z1902 97)⟩,⟨Z2703,Z7024,Z2703,Z2703⟩,⟨Z3760,Z7850,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4457 u32 32) u96 96),Z293,Z293⟩,⟨(R u7 Z1139 7),Z5258,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2161,Z5840,Z2161,Z2161⟩,⟨(R u57 Z2935 57),Z7265,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z499,(R (R Z4834 u32 32) u96 96),Z499,Z499⟩,⟨(R Z1388 u92 92),Z5380,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 Z2362 62),Z6807,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3355,Z7466,Z3355,Z3355⟩⟩,⟨⟨Z676,Z4973,Z676,Z676⟩,⟨(R (R u97 Z1706 97) u105 105),(R (R Z5513 u32 32) u96 96),(R (R u97 Z1706 97) u105 105),(R (R u97 Z1706 97) u105 105)⟩,⟨Z2623,Z6910,Z2623,Z2623⟩,⟨Z3589,Z7769,Z3589,Z3589⟩⟩,⟨⟨Z926,Z5108,Z926,Z926⟩,⟨Z1948,Z5709,Z1948,Z1948⟩,⟨(R Z2744 u61 61),Z7059,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z4738 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),Z5288,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2234 107),Z5866,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7289,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z555,Z4884,Z555,Z555⟩,⟨(R (R u28 Z1416 28) u32 32),Z5412,(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R u107 Z2440 107),Z6832,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3424,Z7586,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z716 7),Z5007,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1808 107),Z5566,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2660,Z6933,Z2660,Z2660⟩,⟨Z3653,Z7791,Z3653,Z3653⟩⟩,⟨⟨Z976,Z5150,Z976,Z976⟩,⟨(R u7 Z1987 7),Z5735,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2787 62),Z7109,(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,Z5197,Z1032,Z1032⟩,⟨(R u36 Z2036 36),Z5771,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2875 u127 127),Z7171,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z364 71),Z4774,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1232 u96 96),(R (R Z5327 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u107 Z2272 107),Z6726,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 Z3103 128),Z7366,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R Z593 u92 92),Z4921,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5462,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u128 Z2499 128),Z6865,(R u128 Z2499 128),(R u128 Z2499 128)⟩,⟨Z3498,Z7656,Z3498,Z3498⟩⟩,⟨⟨(R Z781 u32 32),Z5042,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u36 Z1838 36),(R (R Z5609 u32 32) u96 96),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u36 Z2680 36),Z7004,(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3735,Z7823,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4369 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u18 18),Z5231,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R Z2079 u100 100),Z5823,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u128 Z2909 128),Z7241,(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨Z459,Z4808,Z459,Z459⟩,⟨(R u82 Z1322 82),Z5366,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R Z2320 u61 61),Z6763,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u128 (R u126 Z3302 126) 128),Z7443,(R u128 (R u126 Z3302 126) 128),(R u128 (R u126 Z3302 126) 128)⟩⟩,⟨⟨(R (R Z650 u69 69) u73 73),Z4949,(R (R Z650 u69 69) u73 73),(R (R Z650 u69 69) u73 73)⟩,⟨(R Z1600 u96 96),Z5494,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2581,Z6890,Z2581,Z2581⟩,⟨Z3548,Z7707,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5075 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1911,(R (R Z5635 u32 32) u96 96),Z1911,Z1911⟩,⟨(R Z2713 u100 100),Z7029,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3775⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4527,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u7 Z1146 7),Z5264,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2185 u105 105) u110 110) u122 122),Z5845,(R (R (R Z2185 u105 105) u110 110) u122 122),(R (R (R Z2185 u105 105) u110 110) u122 122)⟩,⟨(R u57 Z2940 57),Z7270,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4852,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1392 u92 92),Z5394,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 Z2368 62),Z6812,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3375,Z7473,Z3375,Z3375⟩⟩,⟨⟨Z680,(R (R Z4980 u32 32) u96 96),Z680,Z680⟩,⟨(R u36 Z1726 36),(R (R Z5517 u32 32) u96 96),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2637,Z6916,Z2637,Z2637⟩,⟨Z3595,Z7774,Z3595,Z3595⟩⟩,⟨⟨Z943,(R (R Z5117 u32 32) u96 96),Z943,Z943⟩,⟨Z1954,Z5713,Z1954,Z1954⟩,⟨Z2764,Z7067,Z2764,Z2764⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4745,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1189,Z5293,Z1189,Z1189⟩,⟨(R u107 (R Z2238 u105 105) 107),Z6329,(R u107 (R Z2238 u105 105) 107),(R u107 (R Z2238 u105 105) 107)⟩,⟨(R u57 Z3020 57),Z7298,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u28 Z560 28),Z4890,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1447,Z5429,Z1447,Z1447⟩,⟨Z2456,Z6836,Z2456,Z2456⟩,⟨Z3430,Z7601,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z723 7),Z5013,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1822 36),Z5573,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2664,Z6941,Z2664,Z2664⟩,⟨Z3661,Z7798,Z3661,Z3661⟩⟩,⟨⟨(R u28 Z987 28),Z5154,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1995 7),Z5740,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,Z7121,Z2825,Z2825⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4021,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z5205,Z1051,Z1051⟩,⟨Z2044,Z5776,Z2044,Z2044⟩,⟨Z2882,Z7195,Z2882,Z2882⟩⟩,⟨⟨(R u71 Z368 71),Z4782,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),Z5338,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2280,Z6739,Z2280,Z2280⟩,⟨(R u62 Z3189 62),Z7390,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z597 u92 92),Z4931,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u62 Z1518 62),Z5468,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2509 57),Z6874,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,Z7663,Z3505,Z3505⟩⟩,⟨⟨Z788,Z5047,Z788,Z788⟩,⟨Z1874,(R (R Z5613 u32 32) u96 96),Z1874,Z1874⟩,⟨(R u36 Z2685 36),Z7012,(R u36 Z2685 36),(R u36 Z2685 36)⟩,⟨Z3741,Z7832,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4431 u32 32) u96 96),Z267,Z267⟩,⟨(R u82 Z1103 82),(R (R Z5237 u32 32) u96 96),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u57 Z2089 57),Z5828,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z2913 128),Z7246,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨Z482,Z4816,Z482,Z482⟩,⟨(R u28 Z1347 28),Z5370,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6782,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3322,Z7457,Z3322,Z3322⟩⟩,⟨⟨Z654,Z4956,Z654,Z654⟩,⟨(R (R Z1604 u96 96) u127 127),Z5499,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2586 u18 18),Z6895,(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3566,Z7716,Z3566,Z3566⟩⟩,⟨⟨(R u82 Z905 82),Z5085,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1925,(R (R Z5640 u32 32) u96 96),Z1925,Z1925⟩,⟨(R Z2718 u100 100),Z7038,(R Z2718 u100 100),(R Z2718 u100 100)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4665,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z5270,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2220 107),Z5853,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u57 Z2947 57),Z7276,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4861,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u28 Z1402 28),Z5400,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u63 Z2411 63),Z6817,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3385,Z7484,Z3385,Z3385⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4985 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u97 Z1746 97),Z5539,(R u97 Z1746 97),(R u97 Z1746 97)⟩,⟨Z2646,Z6921,Z2646,Z2646⟩,⟨Z3611,Z7780,Z3611,Z3611⟩⟩,⟨⟨Z961,(R (R Z5122 u32 32) u96 96),Z961,Z961⟩,⟨(R Z1973 u118 118),Z5726,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7074,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3831⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4753,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u32 32),Z5298,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u36 Z2253 36),Z6457,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u57 Z3033 57),Z7328,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u28 Z565 28),Z4895,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1461,(R (R Z5436 u32 32) u96 96),Z1461,Z1461⟩,⟨Z2472,Z6849,Z2472,Z2472⟩,⟨Z3451,Z7607,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z739 71),Z5017,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1826 36),Z5579,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2668,Z6965,Z2668,Z2668⟩,⟨Z3671,Z7804,Z3671,Z3671⟩⟩,⟨⟨(R u82 Z999 82),Z5174,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u71 Z2010 71),Z5745,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u63 Z2836 63),Z7145,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z1008 82),Z5183,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u71 Z2019 71),Z5762,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2857,Z7157,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z342 7),Z4764,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1220,Z5304,Z1220,Z1220⟩,⟨Z2258,Z6713,Z2258,Z2258⟩,⟨(R u121 Z3059 121),Z7340,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z577,Z4906,Z577,Z577⟩,⟨Z1484,(R (R Z5441 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2485,Z6856,Z2485,Z2485⟩,⟨Z3469,Z7619,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z748 71),Z5033,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1831 36),(R (R Z5600 u32 32) u96 96),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2673,Z6984,Z2673,Z2673⟩,⟨Z3707,Z7811,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z162,Z4179,Z162,Z162⟩,⟨(R (R Z1072 u69 69) u81 81),Z5214,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,⟨Z2059,Z5783,Z2059,Z2059⟩,⟨Z2891,Z7216,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z392 1),Z4796,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R (R Z5346 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,Z6753,Z2295,Z2295⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7425,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z625,(R (R Z4939 u32 32) u96 96),Z625,Z625⟩,⟨(R u63 Z1566 63),Z5482,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2535 121),Z6880,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3530,Z7684,Z3530,Z3530⟩⟩,⟨⟨Z802,(R (R Z5060 u32 32) u96 96),Z802,Z802⟩,⟨(R u97 Z1898 97),(R (R Z5627 u32 32) u96 96),(R u97 Z1898 97),(R u97 Z1898 97)⟩,⟨Z2697,Z7021,Z2697,Z2697⟩,⟨Z3757,Z7845,Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z287,(R (R Z4447 u32 32) u96 96),Z287,Z287⟩,⟨(R u7 Z1132 7),(R (R Z5243 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z5835,Z2151,Z2151⟩,⟨(R u128 Z2924 128),Z7261,(R u128 Z2924 128),(R u128 Z2924 128)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R (R Z4831 u32 32) u96 96),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨Z1381,Z5377,Z1381,Z1381⟩,⟨(R u62 Z2356 62),Z6789,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3341,Z7463,Z3341,Z3341⟩⟩,⟨⟨Z663,(R (R Z4966 u32 32) u96 96),Z663,Z663⟩,⟨(R u97 (R u65 Z1698 65) 97),Z5506,(R u97 (R u65 Z1698 65) 97),(R u97 (R u65 Z1698 65) 97)⟩,⟨Z2613,Z6900,Z2613,Z2613⟩,⟨Z3583,Z7726,Z3583,Z3583⟩⟩,⟨⟨(R u82 (R (R Z915 u66 66) u81 81) 82),Z5100,(R u82 (R (R Z915 u66 66) u81 81) 82),(R u82 (R (R Z915 u66 66) u81 81) 82)⟩,⟨Z1935,(R (R Z5647 u32 32) u96 96),Z1935,Z1935⟩,⟨(R Z2740 u61 61),Z7049,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 Z317 7),Z4734,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z5275,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2225 107),Z5860,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z7286,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨Z551,Z4866,Z551,Z551⟩,⟨(R u28 Z1410 28),Z5408,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u107 Z2432 107),Z6828,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3413,Z7579,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z710 7),Z5002,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1791 u33 33) u43 43),Z5548,(R (R Z1791 u33 33) u43 43),(R (R Z1791 u33 33) u43 43)⟩,⟨Z2656,Z6928,Z2656,Z2656⟩,⟨Z3647,Z7788,Z3647,Z3647⟩⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z5143,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,⟨(R u7 Z1981 7),Z5732,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2781 62),Z7080,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3881,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z1021 u92 92),Z5188,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2024,Z5768,Z2024,Z2024⟩,⟨(R Z2872 u127 127),Z7166,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4770,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1229 u96 96),Z5310,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u36 Z2262 36),Z6720,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u28 Z3091 28),Z7351,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z585,Z4914,Z585,Z585⟩,⟨(R (R Z1495 u94 94) u125 125),Z5458,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u128 Z2490 128),Z6860,(R u128 Z2490 128),(R u128 Z2490 128)⟩,⟨Z3473,Z7628,Z3473,Z3473⟩⟩,⟨⟨Z771,Z5038,Z771,Z771⟩,⟨(R u36 Z1835 36),(R (R Z5604 u32 32) u96 96),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2677,Z6990,Z2677,Z2677⟩,⟨Z3713,Z7815,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z4303,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z1076,Z5220,Z1076,Z1076⟩,⟨Z2076,Z5819,Z2076,Z2076⟩,⟨(R Z2900 u64 64),Z7234,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z452,Z4803,Z452,Z452⟩,⟨(R u28 Z1291 28),(R (R Z5350 u32 32) u96 96),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2316 u61 61),Z6759,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7439,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z641,Z4945,Z641,Z641⟩,⟨(R Z1574 u32 32),Z5490,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 (R u97 Z2547 97) 121),Z6886,(R u121 (R u97 Z2547 97) 121),(R u121 (R u97 Z2547 97) 121)⟩,⟨Z3545,Z7702,Z3545,Z3545⟩⟩,⟨⟨(R Z809 u96 96),Z5070,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u97 Z1903 97),(R (R Z5632 u32 32) u96 96),(R u97 Z1903 97),(R u97 Z1903 97)⟩,⟨Z2705,Z7026,Z2705,Z2705⟩,⟨Z3762,Z7851,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4459 u32 32) u96 96),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u7 Z1141 7),Z5260,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2162,Z5841,Z2162,Z2162⟩,⟨(R u57 Z2936 57),Z7266,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z514,(R (R Z4835 u32 32) u96 96),Z514,Z514⟩,⟨(R Z1389 u92 92),Z5390,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 Z2364 62),Z6809,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3357,Z7469,Z3357,Z3357⟩⟩,⟨⟨Z677,Z4975,Z677,Z677⟩,⟨Z1712,(R (R Z5514 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2632,Z6911,Z2632,Z2632⟩,⟨Z3591,Z7770,Z3591,Z3591⟩⟩,⟨⟨Z938,Z5111,Z938,Z938⟩,⟨Z1949,Z5710,Z1949,Z1949⟩,⟨(R Z2745 u61 61),Z7060,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3808⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4741,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1177,Z5289,Z1177,Z1177⟩,⟨(R u107 Z2235 107),Z5869,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7290,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u28 Z556 28),Z4885,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R u28 Z1417 28) u32 32),Z5413,(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R Z2451 u127 127),Z6833,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3425,Z7587,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z719 7),Z5008,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1819 36),Z5569,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2661,Z6937,Z2661,Z2661⟩,⟨Z3654,Z7792,Z3654,Z3654⟩⟩,⟨⟨Z977,Z5151,Z977,Z977⟩,⟨(R u7 Z1990 7),Z5736,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2789 62),Z7114,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,Z5198,Z1044,Z1044⟩,⟨Z2038,Z5772,Z2038,Z2038⟩,⟨(R Z2876 u127 127),Z7172,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4776,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1233 u96 96),Z5330,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u107 Z2274 107),Z6731,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3105,Z7368,Z3105,Z3105⟩⟩,⟨⟨Z594,Z4922,Z594,Z594⟩,⟨(R u62 Z1507 62),Z5465,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u128 Z2500 128),Z6867,(R u128 Z2500 128),(R u128 Z2500 128)⟩,⟨Z3500,Z7657,Z3500,Z3500⟩⟩,⟨⟨(R Z782 u32 32),Z5043,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u36 Z1839 36),(R (R Z5610 u32 32) u96 96),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2681,Z7005,Z2681,Z2681⟩,⟨Z3737,Z7825,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4371 u32 32) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1100,Z5232,Z1100,Z1100⟩,⟨Z2080,Z5824,Z2080,Z2080⟩,⟨Z2910,Z7243,Z2910,Z2910⟩⟩,⟨⟨Z461,Z4810,Z461,Z461⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5367,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2336,Z6764,Z2336,Z2336⟩,⟨(R u128 (R u126 Z3304 126) 128),Z7453,(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4950,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5495,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2582 u18 18),Z6892,(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3550,Z7708,Z3550,Z3550⟩⟩,⟨⟨(R Z833 u18 18),Z5078,(R Z833 u18 18),(R Z833 u18 18)⟩,⟨(R u97 Z1914 97),(R (R Z5636 u32 32) u96 96),(R u97 Z1914 97),(R u97 Z1914 97)⟩,⟨(R Z2715 u100 100),Z7030,(R Z2715 u100 100),(R Z2715 u100 100)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4623,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),Z5265,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2186 u105 105) u122 122),Z5847,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨(R u57 Z2941 57),Z7271,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z525,Z4853,Z525,Z525⟩,⟨(R u28 Z1396 28),Z5395,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2401,Z6813,Z2401,Z2401⟩,⟨Z3376,Z7479,Z3376,Z3376⟩⟩,⟨⟨Z683,(R (R Z4981 u32 32) u96 96),Z683,Z683⟩,⟨Z1729,(R (R Z5518 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2643,Z6917,Z2643,Z2643⟩,⟨Z3596,Z7775,Z3596,Z3596⟩⟩,⟨⟨Z948,(R (R Z5119 u32 32) u96 96),Z948,Z948⟩,⟨Z1957,Z5714,Z1957,Z1957⟩,⟨(R (R Z2766 u118 118) u125 125),Z7069,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3828⟩⟩,⟨⟨⟨Z334,Z4747,Z334,Z334⟩,⟨Z1195,Z5294,Z1195,Z1195⟩,⟨(R u107 (R Z2239 u105 105) 107),Z6341,(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,⟨(R u57 Z3022 57),Z7299,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z561,Z4891,Z561,Z561⟩,⟨Z1449,(R (R Z5432 u32 32) u96 96),Z1449,Z1449⟩,⟨Z2459,Z6837,Z2459,Z2459⟩,⟨Z3443,Z7603,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z725 7),Z5014,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1823 36),Z5574,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2665,Z6942,Z2665,Z2665⟩,⟨Z3663,Z7799,Z3663,Z3663⟩⟩,⟨⟨(R u28 Z988 28),Z5155,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1996 7),Z5741,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2826,Z7124,Z2826,Z2826⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4023,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,Z5206,Z1053,Z1053⟩,⟨(R u36 Z2047 36),Z5777,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2884,Z7197,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4786 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1242 57),(R (R Z5341 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2281,Z6743,Z2281,Z2281⟩,⟨(R u62 Z3190 62),Z7392,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R Z598 u92 92),Z4933,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 Z1519 62),Z5469,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u57 Z2512 57),Z6876,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3519,Z7665,Z3519,Z3519⟩⟩,⟨⟨Z791,Z5048,Z791,Z791⟩,⟨Z1879,(R (R Z5614 u32 32) u96 96),Z1879,Z1879⟩,⟨(R u36 Z2686 36),Z7015,(R u36 Z2686 36),(R u36 Z2686 36)⟩,⟨Z3752,Z7834,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4437 u32 32) u96 96),Z268,Z268⟩,⟨(R u82 Z1108 82),(R (R Z5239 u32 32) u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u57 Z2093 57),Z5829,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2914,Z7247,Z2914,Z2914⟩⟩,⟨⟨Z485,Z4824,Z485,Z485⟩,⟨(R u28 Z1349 28),Z5371,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),Z6784,(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3323,Z7458,Z3323,Z3323⟩⟩,⟨⟨Z655,Z4958,Z655,Z655⟩,⟨(R Z1605 u127 127),Z5500,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u82 Z2590 82),Z6896,(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3568,Z7719,Z3568,Z3568⟩⟩,⟨⟨(R u82 Z908 82),Z5086,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1926,(R (R Z5641 u32 32) u96 96),Z1926,Z1926⟩,⟨Z2719,Z7044,Z2719,Z2719⟩,Z3784⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4667,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1163 71),Z5271,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2221 107),Z5854,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7277,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z540 u67 67) u73 73),Z4862,(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,⟨(R u28 Z1403 28),Z5401,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u63 Z2415 63),Z6818,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3386,Z7485,Z3386,Z3386⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4986 u32 32) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1755,Z5543,Z1755,Z1755⟩,⟨Z2648,Z6923,Z2648,Z2648⟩,⟨Z3613,Z7781,Z3613,Z3613⟩⟩,⟨⟨(R (R Z964 u67 67) u81 81),(R (R Z5123 u32 32) u96 96),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5727,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),Z7075,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3832⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z4755 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1207 u32 32),Z5299,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2254,Z6513,Z2254,Z2254⟩,⟨(R u121 Z3046 121),Z7330,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u28 Z566 28),Z4896,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1469 u61 61),(R (R Z5437 u32 32) u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2475 u64 64),Z6851,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3454,Z7608,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z740 71),Z5018,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u36 Z1827 36),Z5581,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u36 Z2669 36),Z6967,(R u36 Z2669 36),(R u36 Z2669 36)⟩,⟨Z3672,Z7806,Z3672,Z3672⟩⟩,⟨⟨(R u82 Z1000 82),Z5175,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u71 Z2012 71),Z5747,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u63 Z2839 63),Z7149,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3878,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z1009 82),Z5184,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u71 Z2021 71),Z5763,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2858,Z7163,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z343 7),Z4765,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1221,Z5305,Z1221,Z1221⟩,⟨(R u36 Z2259 36),Z6715,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7341,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z579,(R (R Z4908 u32 32) u96 96),Z579,Z579⟩,⟨Z1485,Z5454,Z1485,Z1485⟩,⟨(R u128 Z2486 128),Z6857,(R u128 Z2486 128),(R u128 Z2486 128)⟩,⟨Z3470,Z7623,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z749 71),Z5034,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1832 36),(R (R Z5601 u32 32) u96 96),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2674 36),Z6985,(R u36 Z2674 36),(R u36 Z2674 36)⟩,⟨Z3708,Z7812,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z184,(R (R Z4203 u32 32) u96 96),Z184,Z184⟩,⟨(R Z1073 u69 69),Z5215,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z2070,Z5784,Z2070,Z2070⟩,⟨Z2894,Z7223,Z2894,Z2894⟩⟩,⟨⟨(R u1 Z398 1),Z4797,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z5347 u32 32) u96 96),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2304,Z6755,Z2304,Z2304⟩,⟨(R u63 Z3231 63),Z7435,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z628,Z4941,Z628,Z628⟩,⟨(R u63 Z1568 63),Z5485,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2538 121),Z6883,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3531,Z7697,Z3531,Z3531⟩⟩,⟨⟨(R Z805 u96 96),Z5062,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1899,(R (R Z5628 u32 32) u96 96),Z1899,Z1899⟩,⟨Z2699,Z7022,Z2699,Z2699⟩,⟨Z3758,Z7848,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z288,(R (R Z4451 u32 32) u96 96),Z288,Z288⟩,⟨(R u7 Z1135 7),(R (R Z5244 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2157,Z5838,Z2157,Z2157⟩,⟨(R Z2927 u118 118),Z7263,(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R Z492 u66 66),(R (R Z4832 u32 32) u96 96),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1384,Z5378,Z1384,Z1384⟩,⟨(R u62 Z2358 62),Z6791,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3351,Z7464,Z3351,Z3351⟩⟩,⟨⟨Z669,Z4969,Z669,Z669⟩,⟨(R u97 (R u65 Z1701 65) 97),(R (R Z5510 u32 32) u96 96),(R u97 (R u65 Z1701 65) 97),(R u97 (R u65 Z1701 65) 97)⟩,⟨Z2619,Z6905,Z2619,Z2619⟩,⟨Z3585,Z7728,Z3585,Z3585⟩⟩,⟨⟨Z917,(R (R Z5102 u32 32) u96 96),Z917,Z917⟩,⟨Z1937,(R (R Z5648 u32 32) u96 96),Z1937,Z1937⟩,⟨(R Z2741 u61 61),Z7052,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3803⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4736,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z5285,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2232 107),Z5863,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7287,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u28 Z552 28),Z4880,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1414 28),Z5409,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u107 Z2434 107),Z6830,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3415,Z7582,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z713 7),Z5005,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u107 (R u97 Z1802 97) 107),Z5549,(R u107 (R u97 Z1802 97) 107),(R u107 (R u97 Z1802 97) 107)⟩,⟨Z2657,Z6929,Z2657,Z2657⟩,⟨Z3649,Z7789,Z3649,Z3649⟩⟩,⟨⟨Z970,Z5145,Z970,Z970⟩,⟨(R u7 Z1984 7),Z5733,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2783 62),Z7081,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z5193,Z1023,Z1023⟩,⟨Z2030,Z5769,Z2030,Z2030⟩,⟨(R Z2873 u127 127),Z7167,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4771 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1230 u96 96),(R (R Z5314 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u107 Z2269 107),Z6723,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3092 u64 64),Z7362,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z587,Z4915,Z587,Z587⟩,⟨(R (R Z1496 u94 94) u125 125),Z5460,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u128 Z2497 128),Z6861,(R u128 Z2497 128),(R u128 Z2497 128)⟩,⟨Z3475,Z7629,Z3475,Z3475⟩⟩,⟨⟨(R Z779 u32 32),Z5039,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u36 Z1836 36),(R (R Z5605 u32 32) u96 96),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u36 Z2678 36),Z7001,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3715,Z7817,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R (R Z4317 u32 32) u96 96),(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨Z1078,(R (R Z5222 u32 32) u96 96),Z1078,Z1078⟩,⟨(R Z2077 u100 100),Z5820,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z2902 u64 64),Z7239,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z453,Z4806,Z453,Z453⟩,⟨(R u28 Z1300 28),Z5363,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2318 u61 61),Z6760,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7440,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z646 u69 69) u73 73),Z4946,(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,⟨Z1590,Z5491,Z1590,Z1590⟩,⟨(R u121 (R u97 Z2550 97) 121),Z6888,(R u121 (R u97 Z2550 97) 121),(R u121 (R u97 Z2550 97) 121)⟩,⟨Z3546,Z7703,Z3546,Z3546⟩⟩,⟨⟨(R Z810 u96 96),Z5071,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1905,(R (R Z5633 u32 32) u96 96),Z1905,Z1905⟩,⟨Z2707,Z7027,Z2707,Z2707⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4461 u32 32) u96 96),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u7 Z1143 7),Z5261,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z5843,Z2177,Z2177⟩,⟨(R u57 Z2937 57),Z7267,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4836 u32 32) u96 96),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1390 u92 92),Z5391,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 Z2365 62),Z6810,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3372,Z7470,Z3372,Z3372⟩⟩,⟨⟨Z678,Z4976,Z678,Z678⟩,⟨(R u36 Z1723 36),(R (R Z5515 u32 32) u96 96),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2634,Z6912,Z2634,Z2634⟩,⟨Z3593,Z7771,Z3593,Z3593⟩⟩,⟨⟨Z940,Z5113,Z940,Z940⟩,⟨Z1950,Z5711,Z1950,Z1950⟩,⟨Z2758,Z7061,Z2758,Z2758⟩,Z3823⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4743,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1182,Z5290,Z1182,Z1182⟩,⟨(R u107 (R Z2236 u105 105) 107),Z6029,(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,⟨Z3018,Z7292,Z3018,Z3018⟩⟩,⟨⟨Z557,Z4886,Z557,Z557⟩,⟨(R u28 Z1418 28),Z5415,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨Z2454,Z6834,Z2454,Z2454⟩,⟨Z3427,Z7597,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),Z5009,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1820 36),Z5570,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2662,Z6938,Z2662,Z2662⟩,⟨Z3656,Z7793,Z3656,Z3656⟩⟩,⟨⟨(R u28 Z978 28),Z5152,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1992 7),Z5738,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2790 62),Z7119,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,Z5202,Z1046,Z1046⟩,⟨(R u36 Z2041 36),Z5774,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2877 u127 127),Z7193,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4777,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1234 u96 96),Z5334,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u107 Z2275 107),Z6732,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 Z3114 128),Z7375,(R u128 Z3114 128),(R u128 Z3114 128)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4924 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u62 Z1509 62),Z5466,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2502 u110 110),Z6869,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3501,Z7658,Z3501,Z3501⟩⟩,⟨⟨(R Z783 u32 32),Z5044,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u36 Z1844 36),(R (R Z5611 u32 32) u96 96),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u36 Z2682 36),Z7007,(R u36 Z2682 36),(R u36 Z2682 36)⟩,⟨Z3738,Z7828,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4407,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u18 18),Z5233,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R Z2081 u100 100),Z5825,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2911,Z7244,Z2911,Z2911⟩⟩,⟨⟨Z478,Z4811,Z478,Z478⟩,⟨Z1341,Z5368,Z1341,Z1341⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z6774,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨(R u128 (R (R Z3315 u96 96) u127 127) 128),Z7454,(R u128 (R (R Z3315 u96 96) u127 127) 128),(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩⟩,⟨⟨Z652,(R (R Z4953 u32 32) u96 96),Z652,Z652⟩,⟨(R (R Z1602 u96 96) u127 127),Z5496,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2584 u18 18),Z6893,(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3563,Z7713,Z3563,Z3563⟩⟩,⟨⟨(R u82 Z901 82),Z5080,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R Z1921 u69 69),(R (R Z5638 u32 32) u96 96),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R Z2716 u100 100),Z7032,(R Z2716 u100 100),(R Z2716 u100 100)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4659,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),Z5266,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),Z5848,(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨(R u57 Z2945 57),Z7273,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u107 Z526 107),Z4856,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u28 Z1397 28),Z5397,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u63 Z2404 63),Z6814,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3378,Z7481,Z3378,Z3378⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4983 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u97 Z1743 97),(R (R Z5519 u32 32) u96 96),(R u97 Z1743 97),(R u97 Z1743 97)⟩,⟨Z2644,Z6919,Z2644,Z2644⟩,⟨Z3609,Z7777,Z3609,Z3609⟩⟩,⟨⟨Z950,(R (R Z5120 u32 32) u96 96),Z950,Z950⟩,⟨Z1963,Z5715,Z1963,Z1963⟩,⟨(R (R Z2767 u118 118) u125 125),Z7071,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4748,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u32 32),Z5295,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6345,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7300,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u28 Z562 28),Z4892,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1458,(R (R Z5433 u32 32) u96 96),Z1458,Z1458⟩,⟨Z2461,Z6838,Z2461,Z2461⟩,⟨Z3445,Z7604,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z733 71),Z5015,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1824 36),Z5575,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2666,Z6945,Z2666,Z2666⟩,⟨Z3665,Z7801,Z3665,Z3665⟩⟩,⟨⟨(R u28 Z990 28),Z5169,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1997 7),Z5743,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2827 63),Z7126,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4071 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1058,(R (R Z5209 u32 32) u96 96),Z1058,Z1058⟩,⟨(R u36 Z2048 36),Z5779,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2885,Z7198,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z370 71),Z4789,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R (R Z5342 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2284,Z6744,Z2284,Z2284⟩,⟨(R u62 Z3191 62),Z7396,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z599,Z4934,Z599,Z599⟩,⟨(R u62 Z1520 62),Z5470,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u57 Z2516 57),Z6877,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3522,Z7671,Z3522,Z3522⟩⟩,⟨⟨Z795,Z5049,Z795,Z795⟩,⟨(R Z1893 u33 33),(R (R Z5615 u32 32) u96 96),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2693,Z7016,Z2693,Z2693⟩,⟨Z3754,Z7835,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4439 u32 32) u96 96),Z269,Z269⟩,⟨(R u82 Z1114 82),(R (R Z5240 u32 32) u96 96),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2136,Z5830,Z2136,Z2136⟩,⟨(R u128 Z2921 128),Z7257,(R u128 Z2921 128),(R u128 Z2921 128)⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R (R Z4827 u32 32) u96 96),(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R u28 Z1350 28),Z5374,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2347 u105 105) u125 125),Z6785,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨Z3326,Z7459,Z3326,Z3326⟩⟩,⟨⟨Z657,Z4959,Z657,Z657⟩,⟨(R u97 (R u65 Z1689 65) 97),Z5501,(R u97 (R u65 Z1689 65) 97),(R u97 (R u65 Z1689 65) 97)⟩,⟨(R u82 Z2596 82),Z6897,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3569,Z7721,Z3569,Z3569⟩⟩,⟨⟨(R u82 (R (R Z911 u66 66) u81 81) 82),(R (R Z5089 u32 32) u96 96),(R u82 (R (R Z911 u66 66) u81 81) 82),(R u82 (R (R Z911 u66 66) u81 81) 82)⟩,⟨Z1928,(R (R Z5643 u32 32) u96 96),Z1928,Z1928⟩,⟨Z2720,Z7045,Z2720,Z2720⟩,Z3786⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4679,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),Z5272,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2222 107),Z5855,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 Z2955 121),Z7278,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z546,Z4863,Z546,Z546⟩,⟨(R u28 Z1404 28),Z5404,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2423 u43 43),Z6824,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3388,Z7486,Z3388,Z3388⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4987 u32 32) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1764 u66 66) u100 100),Z5544,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨Z2649,Z6924,Z2649,Z2649⟩,⟨Z3620,Z7783,Z3620,Z3620⟩⟩,⟨⟨(R (R Z966 u67 67) u81 81),(R (R Z5124 u32 32) u96 96),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5728,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2774 62),Z7077,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4761,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1209,Z5300,Z1209,Z1209⟩,⟨Z2255,Z6681,Z2255,Z2255⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7332,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z573,Z4898,Z573,Z573⟩,⟨(R Z1470 u61 61),(R (R Z5438 u32 32) u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2477 u64 64),Z6852,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3455,Z7613,Z3455,Z3455⟩⟩,⟨⟨(R u71 Z742 71),Z5019,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1828 36),Z5582,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2670,Z6973,Z2670,Z2670⟩,⟨Z3674,Z7808,Z3674,Z3674⟩⟩,⟨⟨Z1002,Z5176,Z1002,Z1002⟩,⟨(R u71 Z2013 71),Z5748,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2852,Z7150,Z2852,Z2852⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43053 ok43053)
