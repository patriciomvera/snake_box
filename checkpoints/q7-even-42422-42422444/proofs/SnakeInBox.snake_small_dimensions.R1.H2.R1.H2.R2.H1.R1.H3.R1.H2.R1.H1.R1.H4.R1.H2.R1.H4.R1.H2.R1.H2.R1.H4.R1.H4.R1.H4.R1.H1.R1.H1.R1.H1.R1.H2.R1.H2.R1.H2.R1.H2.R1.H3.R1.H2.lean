import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s41008 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244363) (lf 7453340380972290916390) (lf 90117)) (node (lf 10625612834976808796176) (lf 1117012562409111563) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9445602263833815416992) (lf 13691781184) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123709890896033) (lf 999876089399148556) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1206973497100812292) (lf 85771235524636) (lf 909834889216999492) (lf 1206973497100812292)) (node (lf 2751782949) (lf 8265042150715703230492) (lf 2751782949) (lf 2751782949)) (node (lf 5973286981) (lf 1103478675124649996) (lf 5973286981) (lf 5973286981)) (node (lf 130857655943338) (lf 8191246162823429537812) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10403094675) (lf 123156846174304) (lf 10403094675) (lf 10403094675)) (node (lf 3288719401) (lf 14630469672) (lf 3288719401) (lf 3288719401)) (node (lf 16040714439) (lf 1103490772168654896) (lf 16040714439) (lf 16040714439)) (node (lf 17181687998) (lf 7674566195271317061658) (lf 17181687998) (lf 17181687998))) (node (node (lf 120409073885339) (lf 12483387450) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276715) (lf 1117012562409111604) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 7453160222693544607756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326241) (lf 7674701306558673305632) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1138823) (lf 3440987) (lf 999890383050309670) (lf 1138823)) (node (lf 12953329809) (lf 1117019160754192486) (lf 12953329809) (lf 12953329809)) (node (lf 8338874188302428700867) (lf 8043735289215570313288) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1053968771877191842) (lf 6272586620770541846548) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 253969) (lf 981870486713761803) (lf 7674728344649111994430) (lf 253969)) (node (lf 102815948431523) (lf 15704752156) (lf 102815948431523) (lf 102815948431523)) (node (lf 1486230763019452426) (lf 1103473178237517846) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 7449944113) (lf 7453178242589612261398) (lf 7449944113) (lf 7449944113))) (node (node (lf 10182981046450943836164) (lf 13690634251) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 112163609215048) (lf 3959873587) (lf 3959873587)) (node (lf 8265082710607389065360) (lf 1103509464806129726) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3350935) (lf 7453250302382673575962) (lf 3350935) (lf 3350935))) (node (node (lf 1279038238836817932) (lf 12886007872) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244535) (lf 8265042165009354391606) (lf 35738356244535) (lf 35738356244535)) (node (lf 999920078253801626) (lf 8781343810401557757964) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3309867) (lf 7453250307880231714852) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409392645) (lf 3539303) (lf 8560199070791429079082) (lf 1409392645)) (node (lf 15235080355) (lf 819740897712701468) (lf 15235080355) (lf 15235080355)) (node (lf 954873085387358340) (lf 128657894506592) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 131407143526599) (lf 7305631310497920057364) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695883) (lf 102263909990440) (lf 1044942872669519940) (lf 1695883)) (node (lf 97318390243469) (lf 119852807651368) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 1103503965234642976) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 7453250300183650320406) (lf 1859795) (lf 1859795))) (node (node (lf 1252030385236402194) (lf 864791193341919286) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 34638307581975) (lf 864791188308672564) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 1103512764146368586) (lf 14698569923) (lf 14698569923)) (node (lf 3293453) (lf 7453376403172240179226) (lf 3293453) (lf 3293453))) (node (node (lf 8117414157133615939732) (lf 13422362635) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953575583) (lf 9150566945342316298294) (lf 12953575583) (lf 12953575583)) (node (lf 12913153249393756454942) (lf 7305658327697637818380) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522871) (lf 7674728330355460833316) (lf 3522871) (lf 3522871)))) (node (node (node (lf 145140366835716) (lf 3424633) (lf 7674737344151785357360) (lf 145140366835716)) (node (lf 56628540203047) (lf 8264961085922410414108) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503794375) (lf 8486511200076538052698) (lf 15503794375) (lf 15503794375)) (node (lf 8121032745) (lf 8781415872393642328084) (lf 8121032745) (lf 8121032745))) (node (node (lf 3288604689) (lf 11543863348) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 1008911876090232872) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 1103486373450989606) (lf 6376005711) (lf 6376005711)) (node (lf 140754200461496) (lf 7453376400973216923670) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12349259924) (lf 128655075401782) (lf 12349259924) (lf 12349259924)) (node (lf 855785096552431766) (lf 12885426228) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14967005335) (lf 828743704692031500) (lf 14967005335) (lf 14967005335)) (node (lf 3293463) (lf 7674593220167616217120) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 1008922873824018516) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389105) (lf 8265096210403906191418) (lf 106115691389105) (lf 106115691389105)) (node (lf 1827023) (lf 909828289194442764) (lf 1827023) (lf 1827023)) (node (lf 3506497) (lf 7010555472807673069606) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3260753) (lf 882796792335859750) (lf 155659)) (node (lf 10805829789) (lf 15033524320) (lf 10805829789) (lf 10805829789)) (node (lf 5570601027) (lf 9150539929242110165056) (lf 5570601027) (lf 5570601027)) (node (lf 1153045214564941984) (lf 6124994653782087483412) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 112710479126669) (lf 837755301658050588) (lf 936857586492899398) (lf 112710479126669)) (node (lf 3288670245) (lf 128656551936028) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 1103496267310956556) (lf 7047159881) (lf 7047159881)) (node (lf 7449927759) (lf 936830092259754004) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013723795) (lf 136350985551883) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681310224) (lf 15435874344) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 5436465225) (lf 1103509463866605616) (lf 5436465225) (lf 5436465225)) (node (lf 2105569) (lf 738675007189975066) (lf 2105569) (lf 2105569))) (node (node (lf 8043492070650799079562) (lf 1116994971229945914) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 855787295844221098) (lf 1916980) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558297154224209946) (lf 5903651734897633214476) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309861) (lf 8781559994178788212768) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204363) (lf 3211615) (lf 792726998811541546) (lf 1204363)) (node (lf 8265006124671624773776) (lf 85765396955164) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1459205866317692932) (lf 119860189937736) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 57731273252903) (lf 7231817312605183361044) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385035) (lf 10469212171) (lf 8781560010671462629438) (lf 385035)) (node (lf 129205167055019) (lf 109962706092072) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206509478091) (lf 134702523695130) (lf 129206509478091) (lf 129206509478091)) (node (lf 663601) (lf 6493992586751244533782) (lf 663601) (lf 663601))) (node (node (lf 117108525670547) (lf 116557561364532) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388643) (lf 123158993928288) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229187940496) (lf 1103503967650562116) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3547567) (lf 7453277323980437848090) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638235) (lf 128655746490432) (lf 103914654638235) (lf 103914654638235)) (node (lf 34638576148527) (lf 13691699254) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853205) (lf 828750301761896460) (lf 14832853205) (lf 14832853205)) (node (lf 3244337) (lf 7305703376888051138596) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3309935) (lf 891813893100847152) (lf 4630683653)) (node (lf 29139809902627) (lf 112160655441948) (lf 29139809902627) (lf 29139809902627)) (node (lf 43435608825923) (lf 8265123246295321624660) (lf 43435608825923) (lf 43435608825923)) (node (lf 1071984270166999238) (lf 6493992585651732906004) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1433759) (lf 109960491499560) (lf 1044943972181147718) (lf 1433759)) (node (lf 792728653582860428) (lf 864791188308672552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510062301381) (lf 1103478676735262756) (lf 121510062301381) (lf 121510062301381)) (node (lf 2040053) (lf 8781415873493153955862) (lf 2040053) (lf 2040053))) (node (node (lf 1302679) (lf 112162400288779) (lf 1302679) (lf 1302679)) (node (lf 11437512780695877238806) (lf 864793387331960884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1531272257522516036) (lf 134705073340504) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3244303) (lf 8781587012478017601562) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 116561923891284) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 9150593966940080570422) (lf 12819325087) (lf 12819325087)) (node (lf 15101321435) (lf 8560036924712169029644) (lf 15101321435) (lf 15101321435)) (node (lf 3506491) (lf 8781541981979301953572) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 3539321) (lf 8191264192615101841456) (lf 1138699)) (node (lf 10847144912193109426215) (lf 7379535384781250838556) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1646665) (lf 15705260122) (lf 1646665) (lf 1646665)) (node (lf 136355080093896) (lf 8560081965106489327636) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11879456909) (lf 102266125246522) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 1035937872303685672) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 1103496269055787046) (lf 7449731147) (lf 7449731147)) (node (lf 2105565) (lf 936831191771381782) (lf 2105565) (lf 2105565))) (node (node (lf 32437673631771) (lf 864793392365174842) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 1008916274136809524) (lf 16711688377) (lf 16711688377)) (node (lf 14899888278) (lf 7453151215494289850380) (lf 14899888278) (lf 14899888278)) (node (lf 3244315) (lf 828759099197227040) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 14227767307) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744801) (lf 8265123232001670463546) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690018337) (lf 855760900920426508) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195205) (lf 7674638259462424887334) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 7674755353052736733222) (lf 548883)) (node (lf 15100813471) (lf 15436144742) (lf 15100813471) (lf 15100813471)) (node (lf 13624713411) (lf 123158187999296) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 7453160227091591118868) (lf 1859683) (lf 1859683))) (node (node (lf 112711552835717) (lf 864776899690758172) (lf 111063023157322) (lf 112711552835717)) (node (lf 10920940892388331929636) (lf 9150539909450900865052) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 128107132035269) (lf 1103472078591655956) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407411994799) (lf 1044916484390453268) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7748434236364146507923) (lf 100064886702132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995961004) (lf 1409076) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912858317001) (lf 134703463465030) (lf 114912858317001) (lf 114912858317001)) (node (lf 17248821441) (lf 7231871359099246788634) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 112163072073792) (lf 1286173) (lf 1286173)) (node (lf 855786745484361882) (lf 8043618185729653817398) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 121510733439131) (lf 6493947545257412608012) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260711) (lf 828753601907441700) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597587) (lf 3342687) (lf 1044936280029069354) (lf 1597587)) (node (lf 6644080675) (lf 900805692213231644) (lf 6644080675) (lf 6644080675)) (node (lf 117111747289283) (lf 15705112648) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798886) (lf 693635712381304852) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9961593105864873607178) (lf 128653330571292) (lf 891820484265033796) (lf 9961593105864873607178)) (node (lf 8633913990596238000266) (lf 1409064) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129206509461699) (lf 1103473178908606496) (lf 129206509461699) (lf 129206509461699)) (node (lf 974899) (lf 6494001593950499291158) (lf 974899) (lf 974899))) (node (node (lf 117108525670533) (lf 425995) (lf 117108525670533) (lf 117108525670533)) (node (lf 837769598262853778) (lf 1117009267364134996) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6107586627) (lf 1103496271203270726) (lf 6107586627) (lf 6107586627)) (node (lf 3227913) (lf 8781442897289941483546) (lf 3227913) (lf 3227913))) (node (node (lf 121506572230797) (lf 112163608911944) (lf 121506572230797) (lf 121506572230797)) (node (lf 11732417495893667069982) (lf 8265096208204882935862) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101305037) (lf 7453205258689818394636) (lf 15101305037) (lf 15101305037)) (node (lf 3391797) (lf 8560081973902582349860) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 1071957878195994672) (lf 11074183301)) (node (lf 11544076450) (lf 10469408796) (lf 11544076450) (lf 11544076450)) (node (lf 1468216364308684866) (lf 123159530176596) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1071983720075411622) (lf 828753600833699860) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187857) (lf 1105960) (lf 999913472794493008) (lf 1187857)) (node (lf 1433647) (lf 1008906378532012072) (lf 1433647) (lf 1433647)) (node (lf 990906280989769924) (lf 1103492970386636836) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7986798647) (lf 7674638250666331865110) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282224791) (lf 981884780365135883) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091735) (lf 981886979388424244) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 1103512766159634536) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178773) (lf 6493992592248802672672) (lf 3178773) (lf 3178773))) (node (node (lf 6375612447) (lf 1671307) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 7822284280641524072506) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 765688908372852748) (lf 15101321375) (lf 15101321375)) (node (lf 3244351) (lf 8560226089090658467876) (lf 3244351) (lf 3244351)))) (node (node (node (lf 614411) (lf 3383707) (lf 8191291214212866113584) (lf 614411)) (node (lf 127005875298467) (lf 102265050841116) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 126458870415456) (lf 48933703852103) (lf 48933703852103)) (node (lf 136355080093896) (lf 101165002588180) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14027202705) (lf 109962706092043) (lf 14027202705) (lf 14027202705)) (node (lf 12819226795) (lf 1671208) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 1103478677137915946) (lf 14027448523) (lf 14027448523)) (node (lf 1810621) (lf 6051252716781923729434) (lf 1810621) (lf 1810621))) (node (node (lf 50031738740763) (lf 112162669420602) (lf 50031738740763) (lf 50031738740763)) (node (lf 32439015923739) (lf 1671220) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287332425) (lf 8559955859918876213260) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391773) (lf 8560081971703559094304) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 1117009263874179083) (lf 14966841503) (lf 14966841503)) (node (lf 106115288670369) (lf 9150593969139103825978) (lf 106115288670369) (lf 106115288670369)) (node (lf 1585320401457315872) (lf 891789697939456012) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162439) (lf 882806693175001126) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 8781559997477323096102) (lf 1138821)) (node (lf 15100813469) (lf 1917067) (lf 15100813469) (lf 15100813469)) (node (lf 14161600707) (lf 15705047104) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 8781325800401094754324) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046280383705464964) (lf 954848891969896476) (lf 1044949475108126800) (lf 7527046280383705464964)) (node (lf 1342104577880973322) (lf 123155772080156) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 127556839325892) (lf 1103490770289606676) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040911023) (lf 6125012669280108625942) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465157) (lf 105557411659787) (lf 29139004465157) (lf 29139004465157)) (node (lf 105564995944592) (lf 128655075672118) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724066449) (lf 134705745166440) (lf 114912724066449) (lf 114912724066449)) (node (lf 3227907) (lf 8560036932408750424090) (lf 3227907) (lf 3227907))) (node (node (lf 18143888187405) (lf 981890280943468608) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 105565330604086) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 7305604284502109274124) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162411) (lf 747687704002871332) (lf 3162411) (lf 3162411)))) (node (node (node (lf 106501) (lf 3514795) (lf 882798991359115306) (lf 106501)) (node (lf 12013838499) (lf 10469310492) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 14631403610) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108608643239) (lf 6272613642368306118676) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433745) (lf 11543863336) (lf 8191291225207982391364) (lf 1433745)) (node (lf 97318390292621) (lf 105557411659816) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634004080183119200394) (lf 1103490771094913056) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1666396739890462770) (lf 7674593214670058078230) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1252030385236402194) (lf 136347495333899) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1387137825643986964) (lf 15436447846) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916691) (lf 1103512763877933126) (lf 14295916691) (lf 14295916691)) (node (lf 3178765) (lf 101165405241370) (lf 3178765) (lf 3178765))) (node (node (lf 103914386137229) (lf 981894679258415176) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691405471) (lf 8265123229802647207990) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832738461) (lf 6493992581253686394892) (lf 14832738461) (lf 14832738461)) (node (lf 3522869) (lf 7453340379872779288612) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1368199) (lf 3539315) (lf 7453367408067613327408) (lf 1368199)) (node (lf 1368103) (lf 7084369465202851627036) (lf 1368103) (lf 1368103)) (node (lf 1468229558850871362) (lf 15705210964) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 7047274537) (lf 6494019607249497178132) (lf 7047274537) (lf 7047274537))) (node (node (lf 5435957261) (lf 15704612904) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 981886979388424232) (lf 7449485359) (lf 7449485359)) (node (lf 990906280989720716) (lf 1103509463061299236) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 206716307161176) (lf 909828289865531414) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12416458901) (lf 12214255627) (lf 12416458901) (lf 12416458901)) (node (lf 105015642742935) (lf 900825483422728244) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098995421161226388) (lf 6051198665889813790732) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162391) (lf 8560027928508030550048) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 136353133191288) (lf 4228112407) (lf 4228112407)) (node (lf 1441187619047604256) (lf 109963645616186) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1827035) (lf 7674638245168773726220) (lf 1827035) (lf 1827035)) (node (lf 3375425) (lf 828755801064947750) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1663115) (lf 94568469200907) (lf 1071953475720118320) (lf 1663115)) (node (lf 1035927981061849222) (lf 105563585773596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028807) (lf 16644915320) (lf 7047028807) (lf 7047028807)) (node (lf 131407411765419) (lf 7453367392674450538516) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812111379) (lf 116559776407636) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 14227767336) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 1103509463463952426) (lf 13893198023) (lf 13893198023)) (node (lf 17248805055) (lf 7010483408616565243930) (lf 17248805055) (lf 17248805055))) (node (node (lf 102815008792731) (lf 981886979388424203) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414162721943142426) (lf 1035944469373550644) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1549291054346960968) (lf 6124994649384040972300) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3178785) (lf 101165807894560) (lf 3178785) (lf 3178785))) (node (node (lf 53328528793629) (lf 1035947770123173978) (lf 53328528793629) (lf 53328528793629)) (node (lf 9445602264933595545776) (lf 8265042170506912530496) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025212065) (lf 8191264172823892541452) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293511) (lf 101166210547750) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 7674701309857208188966) (lf 155653)) (node (lf 10625756950164884652048) (lf 1117012563684425818) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1597507) (lf 128656552230976) (lf 1597507) (lf 1597507)) (node (lf 141302345375905) (lf 1044912086343942156) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1206980094371930122) (lf 819740903148535836) (lf 936856486981271620) (lf 1206980094371930122)) (node (lf 3288670247) (lf 109961632350236) (lf 3288670247) (lf 3288670247)) (node (lf 7047028805) (lf 134702523580428) (lf 7047028805) (lf 7047028805)) (node (lf 129207784521898) (lf 7674755343157132083220) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 12013707411) (lf 1409159) (lf 12013707411) (lf 12013707411)) (node (lf 4362477615) (lf 1117012562409111592) (lf 4362477615) (lf 4362477615)) (node (lf 16040845519) (lf 1103492971191943216) (lf 16040845519) (lf 16040845519)) (node (lf 140753462083774) (lf 720660608680460314) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 120409073901723) (lf 1035930178205564986) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 15033172020) (lf 105015911276699) (lf 105015911276699)) (node (lf 50033349713947) (lf 7674521151578461880332) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178789) (lf 7453376406470775062560) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204359) (lf 3490139) (lf 1044926379995103270) (lf 1204359)) (node (lf 15100813457) (lf 136355146301451) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 8265096218100487585864) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 6493947549655459119124) (lf 1892455) (lf 1892455))) (node (node (lf 385041) (lf 981870490002604060) (lf 7453376422963449479230) (lf 385041)) (node (lf 129204227498147) (lf 136349911810076) (lf 129204227498147) (lf 129204227498147)) (node (lf 1486237360290619402) (lf 1103478675795738646) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7449747505) (lf 7674539171474529533974) (lf 7449747505) (lf 7449747505))) (node (node (lf 10182981059645083369476) (lf 13691346996) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959840803) (lf 13423181896) (lf 3959840803) (lf 3959840803)) (node (lf 941365585509941392) (lf 1103490773510832196) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3449251) (lf 7674611231267590848538) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305586188) (lf 12885426187) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356244527) (lf 109963377180726) (lf 35738356244527) (lf 35738356244527)) (node (lf 990912328639266970) (lf 6051252709085342334988) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3326251) (lf 828759099465662500) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2483134469) (lf 3162479) (lf 8781559999676346351658) (lf 2483134469)) (node (lf 12013887651) (lf 837755296490618908) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 15436709990) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407143526567) (lf 7453205263087864905748) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302663) (lf 105562176487464) (lf 1071964470836396100) (lf 1302663)) (node (lf 103915728511117) (lf 123151745187880) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510062301387) (lf 1103509462792863776) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859763) (lf 7674611229068567592982) (lf 1859763) (lf 1859763))) (node (node (lf 12282159251) (lf 900819990092513334) (lf 12282159251) (lf 12282159251)) (node (lf 11437260579116744491030) (lf 954863182198259764) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14698569875) (lf 1103503968455868496) (lf 14698569875) (lf 14698569875)) (node (lf 3326221) (lf 7674755346455666966554) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939724) (lf 13422911560) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 105015911309471) (lf 123157516910646) (lf 105015911309471) (lf 105015911309471)) (node (lf 1576312652513886238) (lf 7453232280287582666764) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3359035) (lf 7453376408669798318116) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188989886728896516) (lf 3449251) (lf 891809489148756016) (lf 1188989886728896516)) (node (lf 10846928735012546469922) (lf 100066027552796) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 15503777987) (lf 1053965472737525850) (lf 15503777987) (lf 15503777987)) (node (lf 7047028777) (lf 7453277320681902964756) (lf 7047028777) (lf 7047028777))) (node (node (lf 5436088337) (lf 100067101294603) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 12885426216) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 1103489671985922086) (lf 7449747535) (lf 7449747535)) (node (lf 136905574121656) (lf 7674737329858134196246) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 12349341846) (lf 1116992772206690358) (lf 12349341846) (lf 12349341846)) (node (lf 855784546461073558) (lf 1116998268757737524) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14161600663) (lf 7010429357724455305228) (lf 14161600663) (lf 14161600663)) (node (lf 3326231) (lf 747685504979615776) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 1008922871206674443) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 116560715481146) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826975) (lf 101164465717260) (lf 1826975) (lf 1826975)) (node (lf 3522881) (lf 7231916401692590342182) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 286731) (lf 3342673) (lf 7453376409769309945894) (lf 286731)) (node (lf 106113677910173) (lf 1117015861950873696) (lf 106113677910173) (lf 106113677910173)) (node (lf 6644342851) (lf 8265123235300205346880) (lf 6644342851) (lf 6644342851)) (node (lf 9445746397716005126304) (lf 6272568606372032331796) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 112711552868493) (lf 837755296490422283) (lf 108863999901766) (lf 112711552868493)) (node (lf 57727649128485) (lf 8043735265026314502172) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614661) (lf 1103509461450686476) (lf 114912455614661) (lf 114912455614661)) (node (lf 1648378493358686254) (lf 8560226080294565445652) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14161207443) (lf 136350985707640) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 1916968) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223439) (lf 1103512762401538096) (lf 6510223439) (lf 6510223439)) (node (lf 2105537) (lf 6272640667264605274138) (lf 2105537) (lf 2105537))) (node (node (lf 8043618172539944263818) (lf 1116994970222805003) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 855787295844221082) (lf 16643981364) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558295504352788506) (lf 6051225687487578062860) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162407) (lf 936836689329520672) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335435) (lf 3244383) (lf 8560081977201117233194) (lf 1335435)) (node (lf 1335331) (lf 819740897712603164) (lf 1335331) (lf 1335331)) (node (lf 11953868501719538221060) (lf 123158724870216) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808365607) (lf 7305604288900155785236) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 385055) (lf 10470121500) (lf 936853182003937342) (lf 385055)) (node (lf 129205167022243) (lf 13691617320) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410282221763) (lf 1103492969715548186) (lf 120410282221763) (lf 120410282221763)) (node (lf 7047094321) (lf 7453223278585886048278) (lf 7047094321) (lf 7047094321))) (node (node (lf 10537312389) (lf 119855827861556) (lf 10537312389) (lf 10537312389)) (node (lf 12282388627) (lf 1671340) (lf 12282388627) (lf 12282388627)) (node (lf 1728595) (lf 1103509465208782916) (lf 1728595) (lf 1728595)) (node (lf 3383707) (lf 7674638252865355120666) (lf 3383707) (lf 3383707))) (node (node (lf 86322065875085) (lf 1116998269764829248) (lf 86322065875085) (lf 86322065875085)) (node (lf 34638576148511) (lf 128656552149046) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832853197) (lf 7010483400919983849484) (lf 14832853197) (lf 14832853197)) (node (lf 3260721) (lf 7453277329477995986980) (lf 3260721) (lf 3260721)))) (node (node (node (lf 10000375941) (lf 3342703) (lf 909828291610361904) (lf 10000375941)) (node (lf 29139809902597) (lf 954848888547082268) (lf 29139809902597) (lf 29139809902597)) (node (lf 56629748359235) (lf 119860995244116) (lf 56629748359235) (lf 56629748359235)) (node (lf 1071984270166999206) (lf 7453223277486374420500) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1695903) (lf 116553870016523) (lf 936859779073704010) (lf 1695903)) (node (lf 846773498580123788) (lf 900819985864507432) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724033677) (lf 1103486373316771876) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007253) (lf 7231916392896497319958) (lf 2007253) (lf 2007253))) (node (node (lf 1499287) (lf 112162400985142) (lf 1499287) (lf 1499287)) (node (lf 105015777091763) (lf 900822184887795764) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531272257522515988) (lf 134705744511064) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3260687) (lf 1044919782925336602) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 119860458741850) (lf 2214846491) (lf 2214846491)) (node (lf 12819292335) (lf 126456051843126) (lf 12819292335) (lf 12819292335)) (node (lf 15101321435) (lf 6494019602851450667020) (lf 15101321435) (lf 15101321435)) (node (lf 3522875) (lf 7674755351953225105444) (lf 3522875) (lf 3522875)))) (node (node (node (lf 106507) (lf 3187075) (lf 8560199074089963962416) (lf 106507)) (node (lf 10847144912193109418018) (lf 918836589034422300) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535120453701) (lf 136354072559706) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644907238) (lf 8781442893991406600212) (lf 16644907238) (lf 16644907238))) (node (node (lf 14026940557) (lf 105564659515403) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 128656282812456) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 134701315194918) (lf 6375989319) (lf 6375989319)) (node (lf 2105533) (lf 999881586957287446) (lf 2105533) (lf 2105533))) (node (node (lf 50029859676187) (lf 900822189384204346) (lf 50029859676187) (lf 50029859676187)) (node (lf 136352328261814) (lf 13422362676) (lf 136352328261814) (lf 136352328261814)) (node (lf 14094483606) (lf 7674512144379207122956) (lf 14094483606) (lf 14094483606)) (node (lf 3277083) (lf 7453277327278972731424) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 14228217940) (lf 14966579355) (lf 14966579355)) (node (lf 106115557171377) (lf 119859250413626) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332689952801) (lf 7453367388276404027404) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 792724799788285990) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548899) (lf 3539285) (lf 909818390100131878) (lf 548899)) (node (lf 123708011454623) (lf 15435874315) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161584323) (lf 8486511185782886891584) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 7674521155976508391444) (lf 6913024067) (lf 6913024067))) (node (node (lf 112711552966797) (lf 900805696441352220) (lf 1044946176573243466) (lf 112711552966797)) (node (lf 1400875) (lf 8265123215508996046876) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 1103473178103300116) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943823) (lf 1071938082557329428) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 102263641554996) (lf 1220629) (lf 1220629)) (node (lf 97318457409680) (lf 136350985551924) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085573325) (lf 134703731900490) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162371) (lf 7453232287984164061210) (lf 3162371) (lf 3162371))) (node (node (lf 18143888236565) (lf 954868683179196480) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559227) (lf 102266795671606) (lf 12953559227) (lf 12953559227)) (node (lf 121510733373595) (lf 828747003226963980) (lf 121510733373595) (lf 121510733373595)) (node (lf 3309863) (lf 7305658340891777351716) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3408225) (lf 7453340383171314171946) (lf 1597603)) (node (lf 2886000675) (lf 954848888546983964) (lf 2886000675) (lf 2886000675)) (node (lf 117111747322053) (lf 136352864600136) (lf 117111747322053) (lf 117111747322053)) (node (lf 108203214782563847118569510) (lf 8559982885914686996500) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1187979) (lf 1116978477548142603) (lf 8560181070686570725444) (lf 1187979)) (node (lf 8633913991695749628042) (lf 15704883240) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129207314800843) (lf 1103478676466827296) (lf 129207314800843) (lf 129207314800843)) (node (lf 811091) (lf 828753600967917590) (lf 811091) (lf 811091))) (node (node (lf 954848892909928580) (lf 1138740) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 29140480991253) (lf 14631141466) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745107) (lf 134703462678598) (lf 1745107) (lf 1745107)) (node (lf 3260681) (lf 855785094605422618) (lf 3260681) (lf 3260681))) (node (node (lf 88521223348365) (lf 954873081225707592) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732412989545260630046) (lf 116560447045686) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101304989) (lf 7674566187574735667212) (lf 15101304989) (lf 15101304989)) (node (lf 3424565) (lf 909828290805055524) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 7453340386469849055280) (lf 13221666949)) (node (lf 11074289796) (lf 1035913683047710748) (lf 11074289796) (lf 11074289796)) (node (lf 12027736546106405347394) (lf 8486511196778003169364) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1908841) (lf 7453232284685629177876) (lf 1908841) (lf 1908841))) (node (node (lf 139277) (lf 327691) (lf 1044949469739286608) (lf 139277)) (node (lf 3288719403) (lf 12214255656) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 1103496268921569316) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2039929) (lf 792716003695263766) (lf 2039929) (lf 2039929))) (node (node (lf 10805764245) (lf 981884783653765174) (lf 10805764245) (lf 10805764245)) (node (lf 101717107859607) (lf 1008908577555300404) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 5534689831825006821388) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195157) (lf 7453223284083444187168) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 15705145355) (lf 2080595991) (lf 2080595991)) (node (lf 35738356162593) (lf 8265006138411358617658) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321423) (lf 7231916387398939181068) (lf 15101321423) (lf 15101321423)) (node (lf 3277119) (lf 8781587017975575740452) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1155211) (lf 9060024331) (lf 8781587024572645507120) (lf 1155211)) (node (lf 127005875364007) (lf 8486340029205837201436) (lf 127005875364007) (lf 127005875364007)) (node (lf 5436416071) (lf 15705309280) (lf 5436416071) (lf 5436416071)) (node (lf 16644907208) (lf 7453340371076686266388) (lf 16644907208) (lf 16644907208))) (node (node (lf 936845490254913676) (lf 13691617291) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16040452267) (lf 136353133035560) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 1103489672254357546) (lf 14027448519) (lf 14027448519)) (node (lf 140753864720572) (lf 6125039693076896153626) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 85231410240267290920763402) (lf 954865384644313146) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629418) (lf 981901273039798324) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 66526963769429) (lf 8781316788803793485836) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440925) (lf 855785095008075808) (lf 3440925) (lf 3440925))) (node (node (lf 8191210140627843104918) (lf 1008926172627337306) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197695665) (lf 15704997946) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457250336) (lf 8191246158425383026700) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211591) (lf 891813892429758502) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 936839987864404006) (lf 1204357)) (node (lf 106113677893777) (lf 16644104312) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235342531) (lf 136352327729216) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 5903651739295679725588) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980976582794) (lf 954848888546885643) (lf 127555697705048) (lf 7527046286980976582794)) (node (lf 10994520702000933650442) (lf 8486511165991677591580) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 127557309112518) (lf 1103492969312894996) (lf 127557309112518) (lf 127557309112518)) (node (lf 1076488969238724782) (lf 6272586621870053474326) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46732801187861) (lf 105562444922932) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 12483657786) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 134706147819630) (lf 123709085556881) (lf 123709085556881)) (node (lf 3252619) (lf 8781397861293667696666) (lf 3252619) (lf 3252619))) (node (node (lf 10477894764999764770828) (lf 981890281211904064) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12953559197) (lf 1053947878135300150) (lf 12953559197) (lf 12953559197)) (node (lf 120410684874907) (lf 7453178237092054122508) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 8560036937906308562980) (lf 3195179) (lf 3195179)))) (node (node (node (lf 172037) (lf 3539297) (lf 7674755355251759988778) (lf 172037)) (node (lf 15235063971) (lf 1116978477548240924) (lf 15235063971) (lf 15235063971)) (node (lf 954875284611965122) (lf 1035947774753685594) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 131407277777095) (lf 828750302298767380) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695889) (lf 9328558120) (lf 8560226106682844512324) (lf 1695889)) (node (lf 103915460059301) (lf 109955995041832) (lf 103915460059301) (lf 103915460059301)) (node (lf 8634058124478226456714) (lf 1103492970118201376) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2007267) (lf 747680007421476886) (lf 2007267) (lf 2007267))) (node (node (lf 152834129715218) (lf 136348770959412) (lf 152834129715218) (lf 152834129715218)) (node (lf 169328347742228) (lf 1917100) (lf 169328347742228) (lf 169328347742228)) (node (lf 1794259) (lf 1103496271471706186) (lf 1794259) (lf 1794259)) (node (lf 3195149) (lf 1044936278955327514) (lf 3195149) (lf 3195149))) (node (node (lf 121506572181645) (lf 1008916276754251848) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575611) (lf 119858981978166) (lf 12953575611) (lf 12953575611)) (node (lf 8265136760400524181660) (lf 8560027917512914272268) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3359031) (lf 7674701308757696561188) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1630343) (lf 3252619) (lf 7674728336952530599984) (lf 1630343)) (node (lf 30239724216359) (lf 7379517370382741323804) (lf 30239724216359) (lf 30239724216359)) (node (lf 113812943986883) (lf 136353669906516) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500755017) (lf 7453250299084138692628) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 270353) (lf 136348502523944) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 12482723880) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 1103512761596231716) (lf 1695823) (lf 1695823)) (node (lf 206716307046488) (lf 7453340372176197894166) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 101165808402580) (lf 12214951990) (lf 101165808402580) (lf 101165808402580)) (node (lf 855785096552530086) (lf 112163071459380) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9003002017000365523092) (lf 6124985642184786214924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211543) (lf 6494001599448057430048) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 981901276059746388) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 13691732026) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070879) (lf 792710506137124876) (lf 14967070879) (lf 14967070879)) (node (lf 3408193) (lf 7453250308979743342630) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1155085) (lf 94568470110236) (lf 909831590682116158) (lf 1155085)) (node (lf 1035927981531652230) (lf 8486367050803601473564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852101) (lf 1103463281961631756) (lf 48933703852101) (lf 48933703852101)) (node (lf 129207851638955) (lf 7674728321559367811092) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812127763) (lf 119858310889483) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 1035944469373550632) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966972619) (lf 134702523875376) (lf 14966972619) (lf 14966972619)) (node (lf 16040845503) (lf 7231844337501482516506) (lf 16040845503) (lf 16040845503))) (node (node (lf 120407194837147) (lf 981886982677020730) (lf 120407194837147) (lf 120407194837147)) (node (lf 105016045559987) (lf 1117009263874179124) (lf 105016045559987) (lf 105016045559987)) (node (lf 1549304248486494280) (lf 6272568601973985820684) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3211553) (lf 999900283084193824) (lf 3211553) (lf 3211553))) (node (node (lf 53328528777233) (lf 1035947770391609434) (lf 53328528777233) (lf 53328528777233)) (node (lf 9445602264933595545760) (lf 109964048269376) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490641) (lf 8560199054298754662412) (lf 141302345490641) (lf 141302345490641)) (node (lf 3342663) (lf 999900283486847014) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 7453367402570055188518) (lf 286725)) (node (lf 10625756967207516225552) (lf 15033491552) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4765294659) (lf 8265096213702441074752) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942032) (lf 5682272796012252938260) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95117487743109) (lf 819740897712504843) (lf 1044942878038360132) (lf 95117487743109)) (node (lf 57727649128487) (lf 9150485866255372320796) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973352521) (lf 1103490769752735756) (lf 5973352521) (lf 5973352521)) (node (lf 1071985919098699946) (lf 909808494495481876) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14161191059) (lf 1409035) (lf 14161191059) (lf 14161191059)) (node (lf 35737416572945) (lf 15033172008) (lf 35737416572945) (lf 35737416572945)) (node (lf 1712209) (lf 1103496269726875696) (lf 1712209) (lf 1712209)) (node (lf 15973728446) (lf 6125057707475405668378) (lf 15973728446) (lf 15973728446))) (node (node (lf 120409073868947) (lf 128655343173643) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 1117015860944044084) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 8559964867118130970636) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195173) (lf 7674755349754201849888) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335431) (lf 3539291) (lf 8560289140584953397286) (lf 1335431)) (node (lf 15101075617) (lf 136355146457208) (lf 15101075617) (lf 15101075617)) (node (lf 46734143692867) (lf 116561655005256) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029942616135) (lf 828747003763834900) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647185) (lf 1008892084880637963) (lf 7674755366246876266558) (lf 647185)) (node (lf 129205167038635) (lf 11543150632) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175256455500754599946) (lf 1103486372377247766) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 860241) (lf 693636811892932630) (lf 860241) (lf 860241))) (node (node (lf 10537312403) (lf 116557292929076) (lf 10537312403) (lf 10537312403)) (node (lf 3959840787) (lf 1117002670294368328) (lf 3959840787) (lf 3959840787)) (node (lf 1008921229322190992) (lf 1103496271069052996) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3482023) (lf 765696604954247194) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397525) (lf 1035933476472012864) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356244511) (lf 1053952276181876790) (lf 35738356244511) (lf 35738356244511)) (node (lf 999919527894007962) (lf 6125039685380314759180) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178801) (lf 7010555471708161441828) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3211631) (lf 936842186887659562) (lf 4630618117)) (node (lf 15235113123) (lf 864776894657495068) (lf 15235113123) (lf 15235113123)) (node (lf 954875284611965060) (lf 1917132) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 127008828350631) (lf 7674566191972782178324) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 105562444922920) (lf 936857580050448454) (lf 1433735)) (node (lf 103915460010125) (lf 426024) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082829) (lf 1103473179177041956) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 765694405930991638) (lf 1728691) (lf 1728691))) (node (node (lf 1237139) (lf 900819990360948790) (lf 1237139) (lf 1237139)) (node (lf 11437512784544503578662) (lf 1008906378532012084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 1103509466014089296) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 909811793030365210) (lf 3162383) (lf 3162383))) (node (node (lf 8117414155484147122316) (lf 1117002667811340360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819325111) (lf 8486511180285328752694) (lf 12819325111) (lf 12819325111)) (node (lf 1576312652513787934) (lf 7674593209172499939340) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3391803) (lf 7674737337554715590692) (lf 3391803) (lf 3391803)))) (node (node (node (lf 145140367032324) (lf 3473785) (lf 7674755358550294872112) (lf 145140367032324)) (node (lf 10847144907794660253730) (lf 1053942378832248860) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 15503843527) (lf 9150593986731289870426) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 7674638249566820237332) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5436219409) (lf 100067101990966) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 1008916274136809512) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 1103490771497566246) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410180968632) (lf 891795195497594902) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12349341844) (lf 1116992772475125814) (lf 12349341844) (lf 12349341844)) (node (lf 12953526455) (lf 954873077803057204) (lf 12953526455) (lf 12953526455)) (node (lf 14966907031) (lf 7231790286609372577804) (lf 14966907031) (lf 14966907031)) (node (lf 3162395) (lf 828755800662294560) (lf 3162395) (lf 3162395))) (node (node (lf 14966595743) (lf 1008922874092453972) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744825) (lf 8486457139288823463994) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 1044936278015803404) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 7305703377987562766374) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 7674737338654227218470) (lf 548875)) (node (lf 123705863954589) (lf 1117015860944044043) (lf 123705863954589) (lf 123705863954589)) (node (lf 5033746499) (lf 119859653066816) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214564843680) (lf 6493929535256949604372) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 95118293049477) (lf 837755301926486044) (lf 1044943977549987910) (lf 95118293049477)) (node (lf 7046766629) (lf 8265096193911231774748) (lf 7046766629) (lf 7046766629)) (node (lf 128106595147973) (lf 1103512759985618956) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943847) (lf 8781587009179482718228) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013756563) (lf 100064618266676) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766673) (lf 16643981352) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223433) (lf 134702926594110) (lf 6510223433) (lf 6510223433)) (node (lf 17249018081) (lf 6494001596149522546714) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618171440365453450) (lf 1116994971498381370) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 855787295844155546) (lf 7084387493895012302902) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610379350219) (lf 6125012663782550487052) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211559) (lf 1044923081460219936) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597579) (lf 3277151) (lf 909828291207708714) (lf 1597579)) (node (lf 2617548835) (lf 837755296490520604) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342723) (lf 1053965471529566280) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808136231) (lf 7453178241490100633620) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647199) (lf 1035913685531148316) (lf 1044939574134636606) (lf 647199)) (node (lf 6862972516324592599178) (lf 116559775957032) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206375243971) (lf 1103509462390210586) (lf 129206375243971) (lf 129206375243971)) (node (lf 1657385142991847472) (lf 7674584207470803320854) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14295474325) (lf 119852807651339) (lf 14295474325) (lf 14295474325)) (node (lf 12550824099) (lf 15705145516) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 1103512763743715396) (lf 6107603027) (lf 6107603027)) (node (lf 3178761) (lf 792718202718519322) (lf 3178761) (lf 3178761))) (node (node (lf 103914386186389) (lf 1116998268757737483) (lf 103914386186389) (lf 103914386186389)) (node (lf 96111964126363120197550110) (lf 1117004869988712502) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853149) (lf 7231844329804901122060) (lf 14832853149) (lf 14832853149)) (node (lf 3309873) (lf 7674638258362913259556) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11074117765) (lf 3408241) (lf 101166881636400) (lf 11074117765)) (node (lf 1315073083908046852) (lf 981870486713958428) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 56630151028807) (lf 8486484175180238897236) (lf 56630151028807) (lf 56630151028807)) (node (lf 1044962122311188646) (lf 7674584206371291693076) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1695919) (lf 116557561364520) (lf 999910174259609674) (lf 1695919)) (node (lf 846771849111306380) (lf 954863182198259752) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510062301325) (lf 1103489671851704356) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147495) (lf 7305703369191469744150) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615985488019) (lf 954863185621057590) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957927) (lf 112162668757044) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531270608053633044) (lf 134706147213400) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3293455) (lf 1071941381092212762) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 119860458373131) (lf 2214846487) (lf 2214846487)) (node (lf 12819292319) (lf 15704965174) (lf 12819292319) (lf 12819292319)) (node (lf 15101321423) (lf 828755799320117260) (lf 15101321423) (lf 15101321423)) (node (lf 3162431) (lf 936838888352776228) (lf 3162431) (lf 3162431)))) (node (node (node (lf 221195) (lf 3219847) (lf 8781560002974881234992) (lf 221195)) (node (lf 100617059360931) (lf 7822257242551085383708) (lf 100617059360931) (lf 100617059360931)) (node (lf 48933166964805) (lf 1053968771272458330) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638249672) (lf 855785094202769428) (lf 15638249672) (lf 15638249672))) (node (node (lf 11879587985) (lf 105564660129856) (lf 11879587985) (lf 11879587985)) (node (lf 16040468655) (lf 1117002666804314152) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 1103509463195516966) (lf 7449731143) (lf 7449731143)) (node (lf 2007261) (lf 1044917583902081046) (lf 2007261) (lf 2007261))) (node (node (lf 50029725442067) (lf 112162669387834) (lf 50029725442067) (lf 50029725442067)) (node (lf 1531963) (lf 1117002666804314164) (lf 1531963) (lf 1531963)) (node (lf 14899789974) (lf 666609716570521612) (lf 14899789974) (lf 14899789974)) (node (lf 3293467) (lf 7674638256163890004000) (lf 3293467) (lf 3293467))) (node (node (lf 12819095703) (lf 128657088217099) (lf 12819095703) (lf 12819095703)) (node (lf 106115557171361) (lf 9150566947541339553850) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332287299617) (lf 7453376395475658784780) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293509) (lf 8560081975002093977638) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 9518817198302440800260) (lf 3178841) (lf 8191264187117543702566) (lf 9518817198302440800260)) (node (lf 10805813393) (lf 15436177510) (lf 10805813393) (lf 10805813393)) (node (lf 15235326147) (lf 9150593972437638709312) (lf 15235326147) (lf 15235326147)) (node (lf 6913024035) (lf 675621313871790100) (lf 6913024035) (lf 6913024035))) (node (node (lf 6346382602072256233604) (lf 900805696709787676) (lf 1071967774337515594) (lf 6346382602072256233604)) (node (lf 10994520702000933650442) (lf 119857237147676) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114362699792580) (lf 1103478675661520916) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040943791) (lf 5903651740395191353366) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 102258474123275) (lf 29139004465171) (lf 29139004465171)) (node (lf 864788446912544912) (lf 112162401255478) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573321) (lf 134704134553680) (lf 123709085573321) (lf 123709085573321)) (node (lf 3187075) (lf 7674593216869081333786) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236557) (lf 954868679756480523) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685107373) (lf 9150422830154240180278) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 7010456379322219577356) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326247) (lf 7453232293481722200100) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3440993) (lf 7453367404769078444074) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 981870486713860124) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342661) (lf 14228750420) (lf 112713432342661) (lf 112713432342661)) (node (lf 131407277777123) (lf 8781343814799604269076) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1187975) (lf 1116978478823964700) (lf 7674755369545411149892) (lf 1187975)) (node (lf 97318390292645) (lf 100059182432296) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314768067) (lf 134702523744288) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 7305658333195195957270) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 15704612916) (lf 1237015) (lf 1237015)) (node (lf 169328347856932) (lf 15033794656) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698586323) (lf 1103503967784779846) (lf 14698586323) (lf 14698586323)) (node (lf 3293449) (lf 891813891624452122) (lf 3293449) (lf 3293449))) (node (node (lf 103914654638221) (lf 954873077803057163) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691405495) (lf 1053958873251741750) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 720652912099065868) (lf 14832804045) (lf 14832804045)) (node (lf 3473717) (lf 101166076330020) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 8560145030894435418160) (lf 13221798021)) (node (lf 94569074278532) (lf 1116978477548339228) (lf 94569074278532) (lf 94569074278532)) (node (lf 1468229558448218178) (lf 9150593983432754987092) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 8121032807) (lf 7674593213570546450452) (lf 8121032807) (lf 8121032807))) (node (node (lf 2214731789) (lf 1138728) (lf 1071971067906162768) (lf 2214731789)) (node (lf 3288719399) (lf 864793387331960872) (lf 3288719399) (lf 3288719399)) (node (lf 990906280989769868) (lf 134701180977188) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1693419988264484952) (lf 8560081966206000955414) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12416376981) (lf 1008906381418037302) (lf 12416376981) (lf 12416376981)) (node (lf 105015642841239) (lf 12482723892) (lf 105015642841239) (lf 105015642841239)) (node (lf 1098999269653364932) (lf 5682263784414951669772) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227925) (lf 7674584212968361459744) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 15705145483) (lf 4228112411) (lf 4228112411)) (node (lf 175926223028272) (lf 105565599039546) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321375) (lf 7305703363693911605260) (lf 15101321375) (lf 15101321375)) (node (lf 3309887) (lf 999889283538681892) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1269899) (lf 85764591550475) (lf 999895880608448560) (lf 1269899)) (node (lf 819750800901554310) (lf 9150422815860589019164) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57730333745223) (lf 136354475212896) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407411962059) (lf 855765298966937620) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 13691617419) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 981901273039798312) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 1103490771766001706) (lf 14966989007) (lf 14966989007)) (node (lf 17248936159) (lf 6272613645666841002010) (lf 17248936159) (lf 17248936159))) (node (node (lf 85232590831888008332066826) (lf 954865381221548043) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 1008922871206674484) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426865737) (lf 5682272791614206427148) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490077) (lf 891813892027105312) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 14630469643) (lf 1318945) (lf 1318945)) (node (lf 141300197630113) (lf 136351925076026) (lf 141300197630113) (lf 141300197630113)) (node (lf 1585320401054597152) (lf 7674755338759085572108) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227975) (lf 909828290939273254) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 8191291208715307974694) (lf 1335429)) (node (lf 123705863938193) (lf 16643981323) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161633475) (lf 1117021363334217792) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 6051225691885624573972) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046286980775231620) (lf 954848892238331932) (lf 1071984267011932264) (lf 7527046286980775231620)) (node (lf 102816082665643) (lf 9150593952646429409308) (lf 102816082665643) (lf 102816082665643)) (node (lf 127557309112516) (lf 1103509461987557396) (lf 127557309112516) (lf 127557309112516)) (node (lf 909361) (lf 6493947550754970746902) (lf 909361) (lf 909361))) (node (node (lf 46732801122309) (lf 109960223064116) (lf 46732801122309) (lf 46732801122309)) (node (lf 3691421747) (lf 12886310976) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 1103490773108179006) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260675) (lf 6494019610548032061466) (lf 3260675) (lf 3260675))) (node (node (lf 1279039888305635348) (lf 1008911878707740736) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12684992669) (lf 7822320307239519846454) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253867210) (lf 7674539165976971395084) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244331) (lf 6494019616045590200356) (lf 3244331) (lf 3244331)))) (node (node (node (lf 303109) (lf 3424615) (lf 909820589123387434) (lf 303109)) (node (lf 11476983971) (lf 11544002588) (lf 11476983971) (lf 11476983971)) (node (lf 7822338331541218279556) (lf 128657491853402) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407277777063) (lf 7010483405318030360596) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302667) (lf 100059182333963) (lf 8781587035567761784900) (lf 1302667)) (node (lf 95119232770189) (lf 13690634280) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058123378647646346) (lf 1103496268653133856) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007251) (lf 8560036930209727168534) (lf 2007251) (lf 2007251))) (node (node (lf 152835740327954) (lf 837769590141796363) (lf 152835740327954) (lf 152835740327954)) (node (lf 1499191) (lf 16644407416) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 134703731114058) (lf 1728707) (lf 1728707)) (node (lf 3244301) (lf 7453340374375221149722) (lf 3244301) (lf 3244301))) (node (node (lf 6936696433977169445004) (lf 1008916274136809483) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953575607) (lf 8486484158687564480566) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 6494001588452941152268) (lf 1826911) (lf 1826911)) (node (lf 3408183) (lf 7305793448880598712356) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4899282961) (lf 3375481) (lf 882802289893998640) (lf 4899282961)) (node (lf 56628003282983) (lf 918834390011133980) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490512067) (lf 1117021364676395092) (lf 13490512067) (lf 13490512067)) (node (lf 66527500754985) (lf 7674611227969055965204) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 401425) (lf 136348770959400) (lf 401425) (lf 401425)) (node (lf 4228243499) (lf 1116994970222805032) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 1103478676869480486) (lf 5436465227) (lf 5436465227)) (node (lf 141303956185273) (lf 7453367393773962166294) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10738647188) (lf 128655075369014) (lf 10738647188) (lf 10738647188)) (node (lf 855785096552530070) (lf 954868679756480564) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1098999269653250196) (lf 6272559594774731063308) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227927) (lf 828753601639006240) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 981901273039798283) (lf 6375858207) (lf 6375858207)) (node (lf 106115691421881) (lf 128656552181818) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967070927) (lf 8781442889593360089100) (lf 14967070927) (lf 14967070927)) (node (lf 3440961) (lf 7674611237864660615206) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9887580933094851559428) (lf 85770967089180) (lf 104465953390654) (lf 9887580933094851559428)) (node (lf 8486322024707295297670) (lf 9150449837458353291292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416069) (lf 1103472078054785036) (lf 5436416069) (lf 5436416069)) (node (lf 130857656139978) (lf 7453376399873705295892) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5570256915) (lf 119858311290970) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 1117009263874179112) (lf 1450033) (lf 1450033)) (node (lf 16040714443) (lf 1103486374122078256) (lf 16040714443) (lf 16040714443)) (node (lf 17181819102) (lf 7305631313796454940698) (lf 17181819102) (lf 17181819102))) (node (node (lf 102814874558611) (lf 1008908580441292858) (lf 102814874558611) (lf 102814874558611)) (node (lf 105016045559979) (lf 1008926169741606964) (lf 105016045559979) (lf 105016045559979)) (node (lf 1549304248956297288) (lf 6493929530858903093260) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3244321) (lf 1044936279357980704) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293661) (lf 128657491288154) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595480224) (lf 9150485886046581620800) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123710025113761) (lf 8781559983183671934988) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162443) (lf 1044936279760633894) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 7674728331454972461094) (lf 548869)) (node (lf 10625756967207516209168) (lf 15033171979) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5033730115) (lf 116561118134336) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714698912) (lf 5903633724897170210836) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 95118293082253) (lf 819740903416971292) (lf 909835988728627270) (lf 95118293082253)) (node (lf 7046766631) (lf 13691486236) (lf 7046766631) (lf 7046766631)) (node (lf 7047094345) (lf 1103492968776024076) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 8781559987581718446100) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 15704883339) (lf 10403111059) (lf 10403111059)) (node (lf 4362477609) (lf 1035951066443415592) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412361) (lf 134701986283568) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105593) (lf 7453223280784909303834) (lf 2105593) (lf 2105593))) (node (node (lf 6862900449933387776138) (lf 128655343837242) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 102816351084699) (lf 15435874356) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275482) (lf 8781325796003048243212) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227941) (lf 8191264183819008819232) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597575) (lf 3162463) (lf 7453277332776530870314) (lf 1597575)) (node (lf 123708011454609) (lf 94568469299228) (lf 123708011454609) (lf 123708011454609)) (node (lf 11953868501719538221060) (lf 1053958874459701320) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029942616103) (lf 7010456383720266088468) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 253963) (lf 1008892087766876188) (lf 8191264200311683235902) (lf 253963)) (node (lf 102816082649251) (lf 102266124582952) (lf 102816082649251) (lf 102816082649251)) (node (lf 120410416455883) (lf 1103509462121775126) (lf 120410416455883) (lf 120410416455883)) (node (lf 860209) (lf 7453205264187376533526) (lf 860209) (lf 860209))) (node (node (lf 14295408787) (lf 116553870114827) (lf 14295408787) (lf 14295408787)) (node (lf 12550856883) (lf 116561924161620) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322158224) (lf 134703328460868) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3514795) (lf 8781415875692177211418) (lf 3514795) (lf 3514795))) (node (node (lf 88521223397517) (lf 1035933476740448320) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211759) (lf 9150485880549023481910) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305051) (lf 6272613637970259607564) (lf 15101305051) (lf 15101305051)) (node (lf 3211569) (lf 7231916400593078714404) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 1044928579018358826) (lf 2483200005)) (node (lf 1351717) (lf 900805692213329948) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 16644669560) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 720657310145576980) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695879) (lf 109960223064104) (lf 8560226107782356140102) (lf 1695879)) (node (lf 846773498580123812) (lf 136347495333928) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 112713566560397) (lf 1103475378200330276) (lf 112713566560397) (lf 112713566560397)) (node (lf 134155586912434) (lf 8560054944608236683286) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 12282224791) (lf 112162400952374) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578646) (lf 12214255668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972254741) (lf 1103512764549021776) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211535) (lf 936833390794637338) (lf 3211535) (lf 3211535))) (node (node (lf 8117414157133615890572) (lf 116561923858516) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819325103) (lf 1053965470321606710) (lf 12819325103) (lf 12819325103)) (node (lf 1576312102422429726) (lf 747674509863337996) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3440955) (lf 891802892078989348) (lf 3440955) (lf 3440955)))) (node (node (node (lf 145140367032336) (lf 3506553) (lf 909823887658270768) (lf 145140367032336)) (node (lf 10847144912192706764834) (lf 7084387479601361141788) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8486430125394151096454) (lf 126458467762266) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 792714904183635988) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10805715085) (lf 102266124582923) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 13422362664) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 1103492970520854566) (lf 6375989323) (lf 6375989323)) (node (lf 2105589) (lf 7674755344256643710998) (lf 2105589) (lf 2105589))) (node (node (lf 1269787) (lf 864793387331960843) (lf 1269787) (lf 1269787)) (node (lf 16711622839) (lf 981894675969933364) (lf 16711622839) (lf 16711622839)) (node (lf 14899888326) (lf 7305577262904345001996) (lf 14899888326) (lf 14899888326)) (node (lf 3195163) (lf 7453250305681208459296) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 14228185172) (lf 10671579287) (lf 10671579287)) (node (lf 106115691323553) (lf 9150539925943575281722) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018385) (lf 7453340366678639755276) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178821) (lf 7453277330577507614758) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 891803991590617126) (lf 286739)) (node (lf 12953329823) (lf 1117015862219309152) (lf 12953329823) (lf 12953329823)) (node (lf 13356277955) (lf 9150566950839874437184) (lf 13356277955) (lf 13356277955)) (node (lf 1153045214430625952) (lf 7231799298206673846292) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 112710479093893) (lf 864776894657298443) (lf 936859785516154954) (lf 112710479093893)) (node (lf 7046832169) (lf 116558702215196) (lf 7046832169) (lf 7046832169)) (node (lf 128107132035271) (lf 1103464382010146836) (lf 128107132035271) (lf 128107132035271)) (node (lf 131407411994831) (lf 999880487445659668) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161240211) (lf 100059182432267) (lf 14161240211) (lf 14161240211)) (node (lf 864788446912544912) (lf 13691617332) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396644407632502259728) (lf 134703329247300) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17249018049) (lf 828753601236353050) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618172539877081226) (lf 900825487650652224) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 846779546229620890) (lf 7822257256844736544822) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610379350171) (lf 6272586616372495335436) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227943) (lf 6494001601647080685604) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335443) (lf 3318163) (lf 101166478983210) (lf 1335443)) (node (lf 2885984291) (lf 864776894657396764) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853827) (lf 126457259802696) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214782563847118798918) (lf 7674539170375017906196) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647215) (lf 128653329661963) (lf 7674737355146901635140) (lf 647215)) (node (lf 8633859947400709554314) (lf 119858310889512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314784459) (lf 1103472079396962336) (lf 129207314784459) (lf 129207314784459)) (node (lf 974931) (lf 8560027923010472411158) (lf 974931) (lf 974931))) (node (node (lf 14295408773) (lf 123154631229492) (lf 14295408773) (lf 14295408773)) (node (lf 12550824083) (lf 14228488276) (lf 12550824083) (lf 12550824083)) (node (lf 5704933443) (lf 1103492972668338246) (lf 5704933443) (lf 5704933443)) (node (lf 3211529) (lf 8560081968405024210970) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230805) (lf 1116998270033264704) (lf 121506572230805) (lf 121506572230805)) (node (lf 11732417495893935505438) (lf 8043735279319965663286) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305045) (lf 7305631306099873546252) (lf 15101305045) (lf 15101305045)) (node (lf 3375413) (lf 792723700276658212) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221601413) (lf 3457393) (lf 1044936280431722544) (lf 13221601413)) (node (lf 94569074278532) (lf 1008892084880834588) (lf 94569074278532) (lf 94569074278532)) (node (lf 56630151012419) (lf 9150566961834990714964) (lf 56630151012419) (lf 56630151012419)) (node (lf 1071984270166769830) (lf 6494001592850987663380) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 7600842271574581133446) (lf 123154362794024) (lf 1044946171204403274) (lf 7600842271574581133446)) (node (lf 846773498580074636) (lf 981884780365135912) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793800333) (lf 1103490771363348516) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147447) (lf 7453277321781414592534) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 954863185889493046) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091751) (lf 954865381221548084) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531272257522401300) (lf 1103509466953613406) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3326223) (lf 6125057710773940551712) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 119860458774618) (lf 4228128799) (lf 4228128799)) (node (lf 7084410014100092207262) (lf 136351656640566) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843423) (lf 7453250294686092181516) (lf 1843423) (lf 1843423)) (node (lf 3211583) (lf 8191291207615796346916) (lf 3211583) (lf 3211583)))) (node (node (node (lf 352267) (lf 3416479) (lf 936845485422542896) (lf 352267)) (node (lf 127005338427555) (lf 8043618171436002656284) (lf 127005338427555) (lf 127005338427555)) (node (lf 4899528773) (lf 9150621008329054142554) (lf 4899528773) (lf 4899528773)) (node (lf 136355080093896) (lf 909828289731313684) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 14027071633) (lf 109962706608200) (lf 14027071633) (lf 14027071633)) (node (lf 11745452199) (lf 116561923440680) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 1103512761730449446) (lf 7449862223) (lf 7449862223)) (node (lf 2007229) (lf 8560289131788860375062) (lf 2007229) (lf 2007229))) (node (node (lf 50031738724379) (lf 112162668757003) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 119860458373172) (lf 34638576050203) (lf 34638576050203)) (node (lf 122059885166742) (lf 8191020978444014092300) (lf 122059885166742) (lf 122059885166742)) (node (lf 3375389) (lf 792721501253402656) (lf 3375389) (lf 3375389))) (node (node (lf 14966579351) (lf 1117009264881107028) (lf 14966579351) (lf 14966579351)) (node (lf 106115557105825) (lf 123157785346106) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585320401457315920) (lf 7674737324360576057356) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342661) (lf 855785095410728998) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3227993) (lf 8560199068592405823526) (lf 1106053)) (node (lf 12953329821) (lf 1916939) (lf 12953329821) (lf 12953329821)) (node (lf 13624729795) (lf 126456722931776) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 8559964871516177481748) (lf 15772475619) (lf 15772475619))) (node (node (lf 7526974222789667537028) (lf 112160655245323) (lf 114361558040656) (lf 7526974222789667537028)) (node (lf 1342097980609806346) (lf 8486484144393913319452) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1044949476249747652) (lf 1103489670777962516) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911055) (lf 6051225692985136201750) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801122323) (lf 102263909990452) (lf 46732801122323) (lf 46732801122323)) (node (lf 105564995960976) (lf 12215222326) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556937) (lf 134705074077790) (lf 123709085556937) (lf 123709085556937)) (node (lf 3195139) (lf 747682206444732442) (lf 3195139) (lf 3195139))) (node (node (lf 15944730714125) (lf 954868683447631936) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685107357) (lf 8265006136212335362102) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 7231817308207136849932) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457321) (lf 7674593222366639472676) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1089541) (lf 3490145) (lf 7674728333653995716650) (lf 1089541)) (node (lf 11476967587) (lf 1008892084880736284) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853765) (lf 128657089200212) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643271) (lf 6125039689778361270292) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302673) (lf 11543052299) (lf 936856480538820676) (lf 1302673)) (node (lf 103915728511147) (lf 102258474123304) (lf 103915728511147) (lf 103915728511147)) (node (lf 8043708269824413548682) (lf 1103489671583268896) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 679987) (lf 7453232285785140805654) (lf 679987) (lf 679987))) (node (node (lf 30238650327059) (lf 136348502523956) (lf 30238650327059) (lf 30238650327059)) (node (lf 169328347856916) (lf 1117015864433901664) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295916739) (lf 1103509465343000646) (lf 14295916739) (lf 14295916739)) (node (lf 3326217) (lf 909828290133966874) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682637) (lf 981894678989979720) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691405487) (lf 9150539923744552026166) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832803997) (lf 6125057699778824273932) (lf 14832803997) (lf 14832803997)) (node (lf 3506485) (lf 1044936279626416164) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1237127) (lf 3424627) (lf 7305793455477668479024) (lf 1237127)) (node (lf 11544076420) (lf 6863008536317934354460) (lf 11544076420) (lf 11544076420)) (node (lf 1468229558850879559) (lf 126458065109076) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 7047274569) (lf 8560036929110215540756) (lf 7047274569) (lf 7047274569))) (node (node (lf 3288473613) (lf 126453166161960) (lf 1071984262045827160) (lf 3288473613)) (node (lf 4228259887) (lf 954865381221548072) (lf 4228259887) (lf 4228259887)) (node (lf 990904631520952460) (lf 1103503965503078436) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 206716307161192) (lf 8781442895090918227990) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12416458903) (lf 12214919222) (lf 12416458903) (lf 12416458903)) (node (lf 100617327796375) (lf 1116994970222805044) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364884) (lf 5903624713299868942348) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3326229) (lf 8191093047033168429088) (lf 3326229) (lf 3326229))) (node (node (lf 6375596059) (lf 136353133035531) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028256) (lf 9150449853951027707962) (lf 175926223028256) (lf 175926223028256)) (node (lf 14967070927) (lf 7453277316283856453644) (lf 14967070927) (lf 14967070927)) (node (lf 3350935) (lf 1044925280483475492) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1400971) (lf 85771235426332) (lf 1044931877553242160) (lf 1400971)) (node (lf 1035923583015338118) (lf 8265006121918684200988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286983) (lf 136354877866086) (lf 5973286983) (lf 5973286983)) (node (lf 131407411962027) (lf 7305793440084505690132) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 116559775957003) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 1008922871206674472) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 1103492970789290026) (lf 16040730831) (lf 16040730831)) (node (lf 17248936127) (lf 828750302701420570) (lf 17248936127) (lf 17248936127))) (node (node (lf 85232590957989897410068490) (lf 954865384912748602) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814563866) (lf 14227767348) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66526963769417) (lf 5903633720499123699724) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522845) (lf 909828290536620064) (lf 3522845) (lf 3522845))) (node (node (lf 35736342749213) (lf 14630871130) (lf 35736342749213) (lf 35736342749213)) (node (lf 7121298999747529801888) (lf 7822320312737077985344) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123710025212113) (lf 909804096448970764) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260743) (lf 936849888703545382) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 8781587019075087368230) (lf 1597573)) (node (lf 123708011454621) (lf 16644137080) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235375299) (lf 13691846728) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 6125012668180596998164) (lf 15772442787) (lf 15772442787))) (node (node (lf 139275) (lf 981870489734168604) (lf 7453367415764194721854) (lf 139275)) (node (lf 129204361732267) (lf 126454307012636) (lf 129204361732267) (lf 129204361732267)) (node (lf 1663051) (lf 1103469879702585366) (lf 1663051) (lf 1663051)) (node (lf 7449944145) (lf 828747003898052630) (lf 7449944145) (lf 7449944145))) (node (node (lf 10182836931262867980292) (lf 109960491499572) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3959857203) (lf 1116998272247857216) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322191048) (lf 1103492972131467326) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3318163) (lf 7231889373497756303386) (lf 3318163) (lf 3318163))) (node (node (lf 1279039888305635340) (lf 1008911878976176192) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1564735) (lf 8043681236124437119030) (lf 1564735) (lf 1564735)) (node (lf 999920078253867162) (lf 693631314334793740) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260715) (lf 7010528450110397169700) (lf 3260715) (lf 3260715)))) (node (node (node (lf 565253) (lf 3457383) (lf 8191264189316566958122) (lf 565253)) (node (lf 12013854883) (lf 1116987276057837596) (lf 12013854883) (lf 12013854883)) (node (lf 918844288368394372) (lf 15034056800) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608413863) (lf 7231844334202947633172) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433739) (lf 102258474024971) (lf 999906875724726340) (lf 1433739)) (node (lf 103915728511141) (lf 116553870114856) (lf 103915728511141) (lf 103915728511141)) (node (lf 8634058124478159274122) (lf 134700912541728) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007219) (lf 6494019608349008805910) (lf 2007219) (lf 2007219))) (node (node (lf 152835740385303) (lf 837769595577647158) (lf 152835740385303) (lf 152835740385303)) (node (lf 30239992635415) (lf 837769590141796404) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728659) (lf 1103509465611436106) (lf 1728659) (lf 1728659)) (node (lf 3260685) (lf 855768597501820954) (lf 3260685) (lf 3260685))) (node (node (lf 8117288054694580748428) (lf 13422878792) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953575599) (lf 1053962171786674230) (lf 12953575599) (lf 12953575599)) (node (lf 53332690034767) (lf 828753600296828940) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424567) (lf 7453367401470543560740) (lf 3424567) (lf 3424567)))) (node (node (node (lf 145138219352068) (lf 3408249) (lf 7453376415266868084784) (lf 145138219352068)) (node (lf 56628540153895) (lf 8043600157037493141532) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893181639) (lf 123159932829786) (lf 13893181639) (lf 13893181639)) (node (lf 8121032777) (lf 765693306419363860) (lf 8121032777) (lf 8121032777))) (node (node (lf 663569) (lf 11543150603) (lf 663569) (lf 663569)) (node (lf 7449468971) (lf 900825483422728232) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 134702523793446) (lf 5436465223) (lf 5436465223)) (node (lf 140754200461544) (lf 7674728322658879438870) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 101165808402580) (lf 128655074705419) (lf 101165808402580) (lf 101165808402580)) (node (lf 828762948696850582) (lf 981890277923356724) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 14967005383) (lf 6493920523659648335884) (lf 14967005383) (lf 14967005383)) (node (lf 3277079) (lf 7453232291282698944544) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 981901276328181844) (lf 10805829787) (lf 10805829787)) (node (lf 106115691421857) (lf 8043735281518988918842) (lf 106115691421857) (lf 106115691421857)) (node (lf 14967070879) (lf 855785093665898508) (lf 14967070879) (lf 14967070879)) (node (lf 3473729) (lf 828759099599880230) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9887580933094851559428) (lf 85765396856843) (lf 1044939579503476798) (lf 9887580933094851559428)) (node (lf 26940786663461) (lf 7822320292945868685340) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 1103473177566429196) (lf 57730333745221) (lf 57730333745221)) (node (lf 130857656139946) (lf 7674737328758622568468) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10134659219) (lf 123156845821963) (lf 10134659219) (lf 10134659219)) (node (lf 35737416622121) (lf 1008926169741606952) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972615) (lf 1103489672657010736) (lf 14966972615) (lf 14966972615)) (node (lf 17181819070) (lf 7453205266386399789082) (lf 17181819070) (lf 17181819070))) (node (node (lf 120407060603027) (lf 12482723851) (lf 120407060603027) (lf 120407060603027)) (node (lf 105016045559963) (lf 14630469684) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 7305586270103599759372) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 7453340377673756033056) (lf 3277089) (lf 3277089))) (node (node (lf 53330676293649) (lf 128657491320922) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933327044768) (lf 1008918479602712640) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345490593) (lf 936825694213242892) (lf 141302345490593) (lf 141302345490593)) (node (lf 3195211) (lf 1071957877524906022) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p41008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49b60ea806d24d949c60668312a4df0d048c7526d81f649ae1a091bca4d30a6c0078172a4cf02c43a4885b0fea472a932c0390101498e05d8316a4c3478c3ce524f81ba1394927525f89ba103492ec47308a5496692c80b0a4b711cc22b52598e92495e8f18062a3730b048dc474f8e9e02c292ac0ff0265494e1d08200a4a30cf413a524f851e11e438d52098e8a02c212bc25704c9215643788550d711e4e03e92090f254936140803d00bd492e1b783aca49301848d4d1a90e59491e2658520a48b036c14182d5231d490e01f848300c149060e480b701920ec41e88316a31f471c417879304c6003c002918ea38f1cd43b091c68fa7211c3e951978162465c102523f816e032418b523d87e248ee1608318a47347043b4519b802a02c48cd8716a46f20bc3d051a380ee468a91ac0cd0a4d1fae42d87eaa46708dc16547fb8fae1fea918c3e1062d1c8639080b0a45f0134916c2bd245708dc12752298e8e02c28cec0b1233a05ca913d20307b548968f28200a4470f841b15221846a46c290fc0d300fa018490ed1e30e79486e07d8138852b0dbc14a517b80b245ea90cc06f0529485e07683f124091f1643787c4a42b036c0e682010272484e8e0877ca423211c3cf520f816e0c5a906c0ed062d482e3d09209905e1d02903c0e905820c3a902c2e9062d476603980e905824762901c8610fb948061608312a3ff0ba413a47b58f6a1e5e4288796a3fb211434551818162460403047278e4e20428bdc2e922f547ee29485f0a3f346443ce481f90de207a142c6cf0dae0d1414283d4a2bf0c1c1ea47c3a2be1f0a430c86310c11d363a680b0901b21bc40651f7863e0cda3d2c7990f4a0c228ddc2332376460a8fac3d50e571cac3e151f3863e0cd28bfc0e722fd1d4e3a9886d0e5d47c618f83750f8621c442e86d6a3df13dc06751e1863e47828f6c29723d702c48cd879aa3d321ac3cc51e790b61e3a8f2c77d23c7216c39851db8506476a8f0c33522aa0dd28efc8710f8547768b086d6a3b700ec02f473b90da1cea8ecc04d0129475e0378233239a46ee14b878d0f1721b43cd47218e8a21ac39c471f8ff602c4390874e8e2b1e2c3c987150e3e1cb43fc91baa3ab1d24058471b81621d143a487150e361cb43fa91bba376018a8e9c0b108a61d248e8c85b0fe9473e3c9882f0ff147361198264a39718b48e4c40d08b1471e02f800302711e9e03e83090e7621b43d351c580f2470e27880cea37f46fc05851c190b61d728dfc75d10b61d228dec0b10e92050638d875d02811eb638f87aca377001c22951b9809a093a8bfc073036645fa3acc86b0eb1092e1258b10a36f00f406d91b580be46ce0589181a3021cb28d8c2f500b20d3c13a51af908e1daa8d6c7f10ef1462e8c5878aa357074c09c51a98e2a1d6409d51a790d61e2a8d2c86d0ecd468e11b82b28fe321ac3f851a181621d248cfc71b0fea11428cec767233721b43a351998ef2080a8cbd1810ef1062e03a818aa32b03ec8c9c0b10e92464638d875d02751d7e3af88470f21463e09c805f231b1d648c5c86b0e5946263bd918790da1d4a88bc079222d461638f879284af1e4c058871f0e990946128801d04ad063e03a818ea30708cc131418f820e063a8c0c86b0e8945fe0258094a2fb016417a917b846a09d2427c05905ea08d413b47258e4a213a8bcc2eb220545de03a818ea2eb111c2b5517386ca052c194835ca27315dc286865f22711f0636584330b6a1552394c7290f8145568aa87c28dc31b2c3705171847e0904363513f873616e489f516f8d92199c36f516d8a9645ae40886d90e4f1c9c433516982960d7a8b3c08909b145960b7819ca2c716f428685eea29f453c3e1516190be1ec643787b08e47218439187dd07a91f6688c80348e571cac3ec515f8e561f641eb515d87ae0d1c8adc7d90f7721c43dd515983fa0f5a8abc6cb0a6616dc09685568f671ecc1eb87230fb9455643887aea2a70c7412f834490af215c35c480f90c6203a40ec81d10e21dba8a8c8711039453e438885ca29b1c8c3df8346a2970e2c1c6832d055d45268a186c6a28f1dcc8a2c8630f65450e01780310c41450612282f3055d44fe10d8089038543be35d90eea27b0bc4156513b85de0aba89cc6d5226f17bc294c86110c620d228fc51f017614a289ac239046e0e3a899c38b071e01dc11b82f1055d0aee11b82bb055944c61dd838aa1ff105c87f512f80f213e420b84bea25b311c32a8c428dcb1c3437247a590d61e92895c395071d1f3643587cca2531c2c893c3990de54496003800309be11c4228813b22471fdc890c8470ebd447e233911d8c6e1b1a88dc0c1018e00d288cc23904761b1a88bc4fb097d445628180cea22716c426a51118d8215a2887c70f0dc9209e435882697af02d40618228963f2c7c1ca8bd6a21b1b24370510b8bfa442627a8526a20f0c5c882c0c90451440e076910187e20c5a87fc07909f212da87ec6030c021bca2fdc5fb0bee1bca87cc079082243e287dc4f300b6122c2078466a1f3130427884b6a1ef1af487ac5b921e70e7437950f18d7a43be1cd90ed8b721bca875c23d055943a635e85b10de5439e32390da8a2b145428e80cea1cb043c0c450e38cca15dc36d50e18d9e1b6286fc5370a7200d286ec32107420dca86dc23d05de09f286cc25f0521) (q (ReplayFast.packedGroup 6 0x48960cb92248f4f035c02187a6a4d308b412652658e5e497639d807ea4a31e448908138a49f43f429352458f1a1e2c14b522581f221c290fd28924131e4489091aaa3ff473c229474980b21d223d2c2d30f491e9e03587a68f2701ac3c951f180d649428edc6cf23e1447e02d911ea3af01c492751b789ca4a42883c1cd236d21c616e9268852b01bc14a486f81be49da436c071251521ae170926c90c7139c8e4485b80d6487a42cc0ed220d215e02d929c90a7073409d4851839a4912425c4df24b921260359264908f0b6c8eb417380da05ca040c06b01010a5e037829682eb01b40ba417780da05da250c0710941128e03884a280ff01ac03f408380d6020a252c0710949210e4318856907b218c41e47bf90c61efa3b8c86f0ee11c6642d8718902f216c40b475590b61d5241cc86b24111c4e43587128ffb21ac42147e590d61ff23f1c7e50fc51f2e3f287ca8f731f943dc47778fca1dda41bc839106d208e41c8822902320e4408477590721dd241fc851107d1c76438871c8faf1f5c42548318fae20c240dc7d71035202e3eb880a8fdf1f5c3f7482f905e21223c4c82f0f1120b6423882c9033211c40c477f908e1dfa38bc86d0e2d1fa643687e88f0b21b43c246b990b21ae238ec8530d71005638e80148e331c6400a47178e2e0052389c71300291dae06d876aa35703ec8d5478f83961e3a8a0c05923fd44f603b9140a27701dc89d510f80ee44f2372c6c90dc90aee03b82baa2171b2488750eb81de442a25bc079096d0276039809c813301cc04c50e780b2439a13ac05904e912e603c84b8897b01e425e427d80b209f213cc05904f109de02c827684f7016413d42b380ee0aca156c07705590abe03b82aea1cb01dc87542b180ee0ac236fc6c90dbd155e365855688cf016c233409780e6025a04ac0730129026e039809a8abb1b2c2ae45598d9615622aac6cb0aa9156e365855a8dc71b2437150db80ea43920c4c0750311061e03a8186831b01d40c6509f80b2436a829c7090de51e8617c91ee8163427c058900120a61e847bf8f3d20661d1c739815520f51e963d282968e8f03843a347a182a639cc79e9053206603743a3c23300da0b543a3476ba44a017a14dc06f1b86394c07c81970ed502c684f80b11e523f9c813806d03aa0dbc170823305361e84417876d2096055c7b5878f02aa398a3c7c06d01f2064c0b940b1a13e02c47908fdb03aa1cc47b383d30f1e396c0aa902c8f9f17b424292748f37187401a47998996148a3c7c0dd032648948ed473182ae40b20dfc73110b61ea418440b1a13e06fc3cc80b10f1e38b40aa8f36816308cc03782d700ae07541b780b105361e6c43687cf259e05549638f76a59f0dbc0ea82d725a51e6616b8f131ebe03740ea836f07a64b3c72981551fe91e3e06e823300de0b5c3a3d1db0e5a21ac3cc829681630b5c037823306de0a6c3cd886d0e8e1e7442d878f0e621c640ea80f924d2064c06e8283007602c48e6801500c6136c3118403089611a42338f82a5a74b1c72152d190da1e6c14c52cf83264b363b38200837f01bc16b909f037e08cc0ab8153259a216c3ce829b06de3cda966c7311cde4b2e06e91da837f427c0ab8ff4837b06fc37881bc8f0f1e1c3ce52c3a58606540c98d68a58736c40cb8e42a57f0b5c07083d3061149a603781d506de4afc0b9476780de1dfc3bd884710da1e7c3b392688ed71dac0b9521b80de4b0a8c1c1d50682486a84fd1832002414c79e90331db6074c06e823300da0a0c16a909ea59303ec0e991a8a58b03ec960c1d301ba46a48ed509fa3ae0a5c311879d0f36216c43687310e8e017c03380b1007e113484f5183a3064b0214cc06f05311dae3b588470f3e0a628c1c2e123064adc1a08ea11d9e3b0403681d506de08cc14d879d0f36216c43687310f9e4b1475392c787a60eba962c0dd02b2476c70851bb80da06440d9817301f238428c1c2e123063ca4790828300de46ea961c79d052d4b067f38fdb1e263adc16b806f06de075407d91f90531460e0ea806d05c2460c8138ecf06de08cc07d829b02821e728c1c2e100da4b041b7823305361e7442d878f0506460a960c2e103aa3b0414180dd231d427e284909f214643ec85252bfa4220a6a95ec39507194846908876aa57703bc291524ba38e1f5641787d487ff0b840ea924b07fe460a95cc6e90de20fe21ffc78f10b61f421fbc3ff0dd60fda95bcff5256b0d0476c52b383b2463a3b2c86b0ec91e4e16a80d70f26460a03ec06b01ae010c03e478790b61e1c12652b1859a4abe0748316a55b00c422152ab80ea07ac94d52a9820200d2953c1e1019d4a9611a8252a547050c08852a188c215aa3a5c0b10e96211c41685c0a3d747ac14d529f8e9602c294ec0f109e6033a94dc0f1253313d406752518e4202023aec2ed062d1d26058874910b61d749288138a52f0f4c100529580de46f23fac0b10e92216c3fa925aa5271fc4396529180e21c7c92f528f8fca1f8c1ed528da34a1fca909d21304094a2e20684a4a5130b6c8c1528781e24a0a942c7f30fff21b43ff528380ee0b9c06744bb80f212ea3a2c0b10e8a21ac3968063000a095a940c0b10e8a1d24435885b0e5a1fd493fc06124fb001c228527b81d249e225fc079097d49e602c82e9019d49de23e850ea4eb019c939d1e50409) (ReplayFast.packedGroup 6 0x3ec01d903d248a0a041438fab20d61a74980819124220db4927903f019a13cc27b83cf20be41b419e862d258304ec3af826aa49f123c248905f20b2101409d8015a2420052922c06d03a640f407d82db0466487c19e924523520192922c3e303c6340c2349245032206d490892ff207d4916927804f2489493e073809709964916833848120b141062798520a07f039c927503d81ce0b6c039906501be40f4030872d10724cc426f805b20bd40f68328e79890a419a3d2c0b10f4a3f6c67b8f2105aa0a0c06e8e791cb6012c0aa8ec103a603ec0ac8f6710a20cf481f903b01d613348218fa1207a41041f282c5012a06e4379503d82aa3b0406e82832352019c244903ca08746a4926503f82aa3b0479081d300da491427184e120861bec81f524590721cb40338edd890a40f273cc0dd1e4201b416a839f01f200ec73c8f670396064c965872d0e5e1ccc3b28839230e1dfc3c78175023e0484101831f06e614b42df87c91046161273ccf2101f2055c9608ec08f4b4ccc14187a4858b0b1437944cd81d606ec26680968f4b491499987a51cf24c3471681551d42073476e4e79a48a1e949998e7902aa072c76ec0e101d608cc169806f052e1e743c591e3238248a402f806709b6000c01f84690a46132c4298edca66f07d40ae53358f9e12141e88067264a1cb2975d2eb0e5949f641c874f0e5a1fec93e5245a6660a0c99982330f4a038499a87a5266649140aa92478396038411982d3052e14243ce92471dcd49160e580e1046614243a38e828f4b4ccc3d292451dfd4cd67a1930d1c5a055475081cd0a114c3611982d326191426169806f052e1e743c591e324521424033527da4fa018a999c29b1e254cc6270933103e241a2998c4db09c6033c17c906ca33320e48cc532f8a8e0482996c19102654cae37c86f2a3f303ec11982d323f147b603791eca6530a6c14187a4a637009412747a5853608cc16980dd0f4a4c6c6d8931d852e48dc3a088489bf31384271931d1bf14c9e02f80391bc14c9611991a723d2098c90c833d26470db41e7531b8f4a037414d823305a64c6c0ac8de1264300e4970531f905a171298ec6fb1bf94c6e14d8e7984660b4c73c5315832201fa3d2c7a505364c547bb82d302aa3a9c0e9931781f64c5a98cd1a900cd4c5e11991f8a42305cc9089218a62b1e9414d823305a64c3472153139f0a138c2708f890df63e1a3d2c29b0f4a02c2987c501258b103c23347a583c6037411982d3258a1a74922930f03661e9414b83d10f3a478c033931181ce344c8489301090a423a987d24504660b4c737930da6164b2a983c11f260e0482922c23305a6056473cd24504660b4c8e686231cf24c2e3968e7da3d20a5a73cc0dd2596019c73c8e85090a11dc74190fb1cf94b169848fb3261205640ab8e4b258a3aaa73cc0dd2596017c01f8e78a613037416992e2a60f47cc297871d0f5d4c161e782f90df94c0e2028452a60343f411452ff86da03341e750939a26424c379862725fb1bdc84a52ed83a603ec09d52d38a02033a3c3c787052d404e207848d08811a7602680e7058a06d404a4415a24204ea14dc0b1082a3d7c34e8ff501c2404c6e1829b032a00e40aa807f1d6e1cf4923c0fb25fd404e147901705120384169901287cb0f9496950139fea3e5497e93011ca6055475b901303964bb43968779040617942f685e92022405407584f52606018401f90050922491a981c0eb08d2120429084cb20094c067ca92fd202603e402681cb260247a414b822b04a54c0601d872d0ea21de403081210ae2080a97ecff50322064c72981551d6e03ec80992ed0e5a4bf400282970f3a4bfe8e08852a5fb4bf4030848520214bf60268ce701d6025404b82c50996133480286f309020f9436e806106d61cb419e875923554bee08286c6a5f301fc0028296a5bb0db41e883ce85370b4c0708dc3032a4b740e5806f1ca60a6c07c804100fe1cf439c873f0eaa1d943bf8121023e05d4101852d23e61ebc41c91510b7e161234ec4151ebe0384058869d1b86065401c92f780fe4bd6979873c8d3b1a747fa47a585a601bc18487a50f520014979d1e300bd4bc60e5819300761daa34ec0e10d3a394c02581551d6e404c976872d00be019c01f8469090a11dc802901120164bbe265840f087d4bb607d92eb8eb2214a974c0eb09960262973c48520254b962078440a5c708bc01e92e1852e498402f469d81c2072c169806f032603e401d805f0e5a1ccc3b288390efe05d410185bf202a1bec34e9018a5bf141c10152dd808608bc905c07f24160a5a8fcd1f9052d105620a8dc301ae00e47fa815702b23adc72992db83a603ec0cb807f23221cf2963c73b0101105605892c7082a4b5c7298ff505123e54026833d19ce0d441a58eb701ba00ec8d591210e66018423490130902121480290110826132c21f52d782b23fd220ad2c701624b5c7fa4413882a104c36352d983ae20e296bc33d06a2056475b8e5301ba00ec96ac05f231a46aa963c0b119ce4b1c144828f1f2a3fd480b83e325ae06d40db92d4a5af0f8c02680e703c6025404b8229058a16c496ac6f325a71b741b552c7a58e3fd2967c70722194b1e06e92c702b2394a963c15725163ada94ec3cf05f24a4638485cf0df94a2e01d80f903a649de8d4805ea4eb0d14936c7bb0f5d))) (q (ReplayFast.packedGroup 6 0x19c8e684db007e00e4234844d0c4637ac9628dec889f02c43b383ff1f7e41ec7df82db25f2113c7bf8fc302aa39ca851d15b07a93f0e16d823300de03e401d819300be4844396872f06e2469c38991872512473430986d125c64c1a227c07300ae0b6c119806f03c245fc73980f90076017c39691a710721c4c8e684db089e033c85182ed2152159427790a69f7f0b6c119806f06de4bbc90c81910f3a1e2c8ec91e323ce48a4926805f00ce473426d803f08d211343118fbf258a3f0a76dc19700fd37de9128e6e87ff0b6c11983ff1db60dbc977921903221e748f1924d00be3aac01c930c87ff0b6c75b918f068203ec8218fb907fe48ec6fb8de687ff0f4416d823325d63b6c1b792ef07fe48640c892b50f3a0fc48f18ea7249a398c755930da3b23602975c3d105b6463c1a0907b07e20fcc1f58f7f25e239cc7318de725d64be616092e31f714bae68f804b012a06ec37948b18d0622c296bc1951eed4a9e0f682eb07c20d441e750198396074c75350158e761e2c97c500b852e1e748e0813ea00b0bb41895001a56e4a227edc3eb06313d7e1b783ae9e27015c9534eb783aa074c76d4e5383aa072c7bf476781623c4c7ed87671b8600e480082eb1ca64bac75b82df20320c5c05d80f12022216c234848708fa11cc80b90052016103c31d84669d6f02c478987671b86400496b8f5f0396394c75b80f1202a4042923d26500c140560698039202a491a75bc0b11d6e4002975c3e11fe94b5e05892d720014056036883909c6138480c86fb20294b5e1f3917985d64832800c7671b86034c01c8fdb1e2640048bc92e1248f1ce403f51799e261d9c6e18e53832a065c7af92d71ca5412e2fe82289f2b1c2c37f4767816203a43b38eb785d648c47fa47679d6e3f6c789900125d63c4c7ed91791ebe400416e8eb701b60dbc82583d103961d9c10192e10e5a02c4074806d00c2491c91d8f94a48f11a42f2822f24321e2c91484db0a0e149c80851799d6e02c40748fdb1e2645e40d98e53248e4004973c2eb24ef0f9c18b524781f249dc4384eb7816203a47fa92450162064478991791ebe064c72991d91f2a3fd47ed822f20020b7414a879d2382491c07d8eb6a48f214c75bc1551d6d45e60588ff51fb63c4c67383f10c06404406f924722f24002923d1d91f2a08bc16e836f24321e748f192468c0703a442c83190c06180416186f2a48f47647ca803d00c2491c9739010a5fb07c41e752f78b6a1bca977d2e10e5a017c975c003000a21c2970c36f05ba1d948f4924f001e4862966c3e705d6481a93bc22b045e46e47ca524f86de07540b9524788d203a467383f1062e0c6406682c3207d49161f091f985d60c5a1dcc3b9019d4456341823b04a5425617581f12535424e0f887468f0f08bc3c350918c2e1a0a3e0c5330f8142062f6850ea097072c966469d880a1142058c69d0162412a3d0c1ed00ae1e82836c62308cd409e1018fe780fe3dae39d877a81631a74058902c9cc700e40ca876a8f4b004c228474785f2445214dc7550e7902c634e8f37053608cc16a80b1052e48dc3a080d7265214260ca808281631a7479b869d1bc24ca414d869d0162072c3a387a50506038416a8ed903da142405c8e628a1307b414193091f66012c070823300de0b54284908f099a3dac04a8099032206e42659081007e1dac02f83d10e5a1ccc8d38839264a1dfc8e684db05f2080c84990950bca13b4293848f210d3dae689823300de0b541628297108e1e2c914868925f9142607085089e5312142f6806723ca080a731c0eb211e4cd484847478e8e39ba3d2c1cb23f11a7634e87a51fce3ca48138dd705b608cc7318f6b20d7065482f50698eca05d2731d0271e52375c83481591cc541a616d823320cf065c82fc03901a6482a6fbc03901a608cc16d92e08f4b1a7414d82d50f4a03846fb8f211b3608cc14b879d23c60a0c73cc03900bd37de6fb8dcf0072065414180e125ed37ee18f83729bef0b541198df7007239e26fbc28301c21d1c6b481551b0203ec82f803f1bd637dc92388470922188c3364df781c20a0c6c08dfb2592019c2448df6a0bf4bac02f505982aa35a27d5c33d079d3b3e2da85569cf303840ca920a8f4b0a6c16a869d0f4a3c846cd823301ae4c723d2c29b0d3a4ca46e78f670506035c3d281571d811e9601c92c900bd0a6e789829b1fb51a76058839f00e61e947f38f29204e08cc16d806d0d3a3dac0e580db1cf24194075924505020a1c7d5906b20b2419c767805703da055473180f9032648441b892ef1072136c06782f920da13bc27690690aca417a82cc04d007e41642658491087e49260198252a0cf03ec06d81cb249201b40e580fb249e3eac93b9066a5df1d443bc811f04020cd43d887db07a949de240847720b2417c02692eea48b03ac06d81cb00da0b6c1198073073e491402f872d0e5e1d948d391e91072461c94491cd2432136c19086d124ee3b3c1a3805703da05543de80cf1cc6207c17c80f903260484836871302ea14bc2778584a4ef03ec93b524585b608cc01f9059052e211c3ce878b0c46478c91490fb00ce113482f4e7981b6072c9228ecf02aa398c01d81931cf20184399877f20ce4bfe2f68202a48b0b6c98b503da232094a34ecf2900da409c16d82331a06078c07383e302ae05647678e6303a6) (q (ReplayFast.packedGroup 6 0x180c6fcc1b521fa0c5c18c80cd012614926c0c23306de48643ce91e32382479c38c80652306473420184690896188c770879f89e6119a1b8ce7306e23842390c233214a0dbc90c879d2382460c7738157211d1126299855486e30d0490f41698ece02c40b48371089240b2283c52d0b0911261758f2107c236041408fa1240e113c6e7903b0072112472d879f1dba216a224c3e105d636041408fa1240e373c01c8f21032e11247608721235e1cfc03f44499b020a047d083e105d6481c6e7844f20763c840cb86b9206a0154224806d03a646ac19e825b1bf2141c7b34df985d603b40f1830f079e0afc89a82529b033c846c08e5b1bf2373c01c805f0e5e1cec3cf807e9bf3396c0aa8ec101f6074c1f082eb240e410c7d04d818076017c39687651e424a2c760872182ae4a9c7b3836d0f1d0dc60b4902d02d23c84819876719ee02c41b882811f420ffc6e787210f3e11248c181551d811e7e0ca81591ecd1c8667b8fa107fe373c79081d505c201b472d81970892460c760879f01da03c47b3903b0a0f00e442d807f0a0e1c823cfcf2119ee3e841ff8dcf1cb6065c03681571ece00e442d807f08d21ce439f88390efe136c2838203207617942934449807249743ad43ff81d20ffa1b8cf2120660754170926f1d8211246e7803900be1cbc39d807f032e0dc2224d03305c23c840ea926f1d8211241b84747845a49348c5826288930b840ea926f1d82112407c803b00be1cb43b291a702e61d1c1d08263045608b48dc8fa08e8f055c9788f668893055c7b3819306e3055472d41698ece02c411982db02d20bac1b884491b3600e479b83e10f3e113e078831688930dc4175844905023c1c79b83e1240d11261b88f3705d60f849038f0705b64b8a1b8c2eb1bf2072c1b88f7701da49da1b8cdf90396074c22482810e8e0b6c119844f1b620dc482f444f9bf2072c0e9844905021d1c0ab823305b63604227905f032e38423a3ce531f664b347bb44499bf2075c0e582db08921d1c80c8db11f0e00e402f872d234e473437d8f890c5a15947c1474788923adc6fc81c905d60b6c1f38e8688933adc6fc8ed9089203a403981d7039602b40e482eb05b640647c380571d061d1c84a84ff1f123e147c1862d08e61c548e64ed98396072417582db249a1cb499283e71eed3ade6fc81d30396072417582db07c24c94396924d00be00e401d8e5320b23602729c3e105d6481c75581571ea537e616d82331ca637e46f08ed901da3ada7afc48d08cd3b66175831707ce3ade8358f769bf347b492280f11bf241ac75b45078a0e409a75bc0f101da4c4a6fccdf91be93a8627088389d0f4c9439693269ca70b6c729872d046639f2741c05703da033a729c0e905d6493495783e124023eca224d2cd1f6505a60b48f3d0892073c0ec8eff1bd73a840ab8f36889305a405887671bd63cf42248e528f3f1e7c7a184851e89394e79b8e5305b608cc0aa8ea10682402a729ceff1b360b6c1198e2d0332417a224cf3d1e6e366c01c82db04660564224879fa6160182224cf371b3600e4716879f08d20b6c119806f068203dc09c875b0ec2448438b9185253e100c224826b09b641b47a04deb9e7a03a46f581cf1dfe394c1408f07247a3cda729c1cf1dfe394c396924d00be3c1c01d91d9036638b2729c2db0466469c8f49289075648626f5c0e919563cf46f58eff1ca60a0478383ff1e6d394e79b82db24de3a841198e531d061cb439991a723d21dfc944925324313a0e02f803b02aa38b2729c2db032247649718f069bef0fac3794deb9e6e03a46f58281247a3c1a6f5cf3d05b649bc3cfc1571d41142638485cf0e0105a63b380b102d203a407680f10a12379c7bf81950e8308cc16d905e8d7300e423e92468a13394c16d823300de0dbc90c879d0f3e1e2c8f191c1235e1dfc914918306e2493c00180f900c2142435c81551eee4b7c84746b99d4e4b7c77345099c864b7c7414371a58637dc6c081951d4d05a60b481d51ca63adc0ab907a82d31d9c0b4828105b608cc05883710a1241ec6f386b920d63dfa35cd06702b239ca284c0b10ece05a4140837105b608cc1b792190f3a1e7c91b91c1235e1d048c186b91bd614246fb924f0006055403f8de09bef055496b8de08a1336042848ea69bd74b0c927800301f201fc6b446b98ece0b6c119836f24321e748e09183016205a41408371089a054c227c1591db1113622681571bee3782226cd81244a38421b8c3711a3e3ee483d83ffa3b20b0402680990b720ffc7ed86f287ff0fcc18c437185b608cc037836f24321e743cf878b23c647048d7877f0fa648a48c1837107fe1134927800300c23d7c1e8923b08d2136c7a982030bca141c2938fca889b06448ec8fb31ea6064c0aa8e4a87ff015c26d807303c2033c17683ff032206d4927800301f2018423481b309b6326c74384e3207e3a0a1ffd1d902ae3eca1b8c36f1d564764160819123763a9c10083d1063105a63b382db046602c41ff8135089a07540b493211bcd05a60ea8e5305b608cc03792f922fe39cc07c803b00be1cb439791a723d21c4c8c39289239a486430986d106e205a4090852f0d721ca41a3444d81621d9c1ff82db0466113c226921906de379c01c805f0e5e1cec76d8e7302a63dfc0ca807e889b0b6c037879d0f16478c8f3922900be) (ReplayFast.packedGroup 6 0x361a730c05b1c1601047308ec31dd23a8c169819710b601fc24087391dbe47a42078e67006a01547564e6180820a647628e9b090a065c42d429980820b4c14c879d23c640a2705ce151c16384c24282d30072018439691e9243208cc13a8e089b430cf46d091911cc2397471782d3233939860358f271c4239840e980fb05b24602793c2d3233a38c4242803900c21cb48f48f2704ea387a8cec1d301f604ec968875aa32335746b98d551ad601bc16981d301f6460627191929b430cf48c080f71b42074c09d91210e6600ec965902904ea37126d0cd9d0d4636828c0c33d232246047a48f23233a0b6411992cb24c248628cec2751e29464602080f720521cb48f48759027602ac0e98f2704ea4642793c6a31e4e08cc90c51918d463c6a7a6c6a31e9940a6965806100be121423e828904ea3e648048e5980aa094a35cce590d7241e476990291bb641bc79684e305be03dc037819703a6467235cc03b23221214030872d0eca1ae46e58f1d1d7e065c07c81d302e546466ec8ed11e56460607b81970ffb074c8c8876902e51ae602d91e90ffa3b5c16f8e671da21ae4754840f1cd7015401a47fd8ffa1d648f480f7027602ac05681d31e62486434582330c4609f47864e67845e486272cce671c1a39946af8e6b1cb2388c242806b0072138c16f81d32301494e38486fca4a3186436346b99afa38347658e9d032e1ae291ec30d0732022c165523b85a608bc14b522589da1894229444589f211128dfc1cd237e04fa90fc1e9070a0bc41e75211870a443a18cc0e901310c4618c80b90621482e8a287dca40f0ed41938388a40316e404981c6a3d72e2c8ddc661158946e62d78554a35f04040c351838a6a15528bfc0eb0a4944d638790a986d24432222c41708cd10ee21d801f0889429e0758098a14b16a429a8556a11f14d42ad5087829615ba83dc5330ab141b62998556a0d71f1c8a291f6a0cf052c1ae505f854a44aa82cc5ab095e167282bc14b0ad120d64198835101a21842a586af0db1412e2b9854b0a92044c21181c709b2410e0fa85050be940ee0c090358a76167a819c3950de5087690183d6841b087410680cea05b04b42ab501985f21a6a805c11b0341400617c87009fb713dc3024fcb873e0f5a7e1c2a50cfd3efe41185889f7317643804fb3854a0e227d0c31f06f13e2611b82ae9f0f01b40358f8583fa067a7c1c52d0b153dfe3fc91d1230a475400582649ecf01c427488389ea701cc07380ce9e8316e489f839b019e01cc0e14f3d8de21342790c5ab0b453c1e02780969dcf01441294ee181de412a76ec0df01a603746ec4ed9851e3b0620684791d6f114c755d29300c53a9e0f280ef25313a1e4319123027139ce16b83d3075939be01f80dd051e120c0314e5b8c2e19f2729c2d707a61d343ea83ac9c9716cc0e34e43807e11bc2298e11a52601826fecdfd20c6120482b4dfd88de11dc82e4df99bfa18b46f64df585da13dc34d4deb8bae379e29d859c9bc3079c08381868c1b165c86d46078c1a1ba4303452f87a6073c3b5433f85064c2416d823300de00ec96580f70e5a1cbc38991a723d2461c94491cd24321b4419f83410c2647841ba81230f8e14bc4214db181ba0a0c16d82332641360629d85a70b92167268fc10103be06940c34cf785b608cc9054cab81b201140404c9b830e062c087859c90e303c4189479b807a018a3b3c61f0f351cc632086c68c43188436347218b6e1bca226c70d0de510662e7860487ff106c20c86c682d31fec22840b180de0b741b791ea813f02c43b3816901a2028c04f80db01be034c7b3903b1b9e3c8467b83ff1f420fd48ec43ff889a0ffa301d18b04c90ffe140822d20660dc43988ec086e30d048c1875f04c5027e0b480a1014603443b380b10466036c06f80d3013e32ac77f8f431b360ffc1b88e2d009645fc0d984cd05860fbc14b93010f3a078c0f0815923ce400479e437187fe01cc01d837105d60f9c0f18857264a3d04396806508ee3d121ffccab05023c1c1ff8f3686e33cf46f5834101ee4944944409f82d2034c06f80db01461d9c058809f1b6237d41b881591bc10dc61b88de7089b0f9c175844e86e308cc1b792190f3a47048c1844c813f05a406f80db01461d9c058809f0c060dc439082eb07ce078c8bf81b302b24c9416182c11f661cb401e931100c9180e140887122fe06cc1608fb319a23f2c1f8860286e3027c0b480db0ece08cc05183711efe0dbc90c879d2382460c75381551eed0dc611982970f3a479c944815302b24adc83d409f82d202c41b8809e90e332ec7a983ff1eed0dc606f80db06e21c867c28f7708970bac1f0844e86e30344973409f82d2037c06d87670466027c05080a301620dc47bf8e431f0a0dbc07c803b243248443ce819123c6479c38c91d908063d4c1408065239a11a422586230f3e3e0a1b8c767046605a405080a301620dc4140872120f639bc7d9836f01f247640c892108e431c8407c88711a3e0ffc7dc487184660dbc90c879d2382460c438819123b2055c755472199360ffc725437182d2037c04f80a30ece02c439083711cde03e401d8d8120f50fd60db8df907df0fd41f786f29b0308cc1b792190f3a478c8f3871900ca473420184690896188c3cf908686e3055c05180df0e42027c1b880f9007636041f88d1f01a2)))) (q (q (ReplayFast.packedGroup 6 0x372c342811f079e033c1bd834305fa0b2c483434383c61ae436281570ad215ac09b805b09fe36e41a18ebf08963b0a1a1c1e30d720f8c36281570ad20cf42b5833f0bb204dc1f2811f0b9e08a40c8805b09fe033c37d8db90d86372c342831b03ea0e7c3a083430f7e1f741ec89a8823f034c01c81e307c613fc02d8db902ae056418d839f05a20bd4175811f1c1a3ac475f819719ed047e08f87fd1dc1047e7098ec31d72065c08f47fd81a600e40c880830e7a478c02f8061050611a48758eb88107034c04143e58d8a055c2b581e307c615a427f805b1b7235f42ec8e9b1b0e27541e782f505d63a646d88e9c826f0cfc069803900f6078c36281570ad615a435c833d07c635f437d81590ffa04dc1f284dd13920bd417589cf0e5e1cdc39d880b00fe064411485e50a1e12147a68f2c939f017c03084851e5a0a0c78b49c987c6056436281570ad2078c6be85d90ad6016c27f85bd03ea0e7c1e780cf0b9e0dec11481c522ae16e44e48991139e14b42c383d70fc620921f2c7fd00721b0c0f183e30df613fc02d8db91afa17646e58f45090a173c114819110b504de19e81590d8a055c2b4856b0d720cfc3fe86c303c60f8c37d84ff00b636e46be85d91b960f9405580ad1b0e06444ea83cf05ea0bac09b8f1d1c423c2c79192cb0e5e1cec6ec413781a600e46eb81371c6a3cc478d9265259504de0698039026e33dc786413781a604dc87d90150c4647f26ebcf151b623caa4eac37b03c61bec27f805b1b721b0c6e5868500f605640e285b9078e275406743e581a601ac1f28dd90e7a1ce48e0813b01ee38d47108e2d05be3d9a1f2ce2f1e863c8c7a480f705be0f923fec0d300d6078c27f805b1b720f8c37d86c303a603ec09d875b2242469439d8dd70afe372c6ec8ddb1c1e3a141e785cf06da08a40c887fc9d0b0b44175929f20ca13a48394e0f8072034c07d81d30276448439980610eb61cec03584851db63a126edc0d3007203ec0e9813b22421ccc030806b1bb612147078e859d0a397c74982df0811383e01c80d325b537763ad873b1db5376e01c80d301f6074c09d91210e66017c14482830eb61cec76d8e55244239326ecc0d300724c54770440981be13748c943e589d2464a19fc33d03c60f8c36281570ad215ac27f805b0d7236e419f83e502b235f42048f53078e078c2fc86bf253a1be40da82289baf078c0bb817506da064494e82289b7b01249974db980ee0bc4067440981f6074c03681e30df6361c0c891570ffa0db41e782d105ea0bac6dc8dbd0811374e11982969b9719fc8974dbd81f6074c09d875b234a05d42bf91210e6601b406e91931b7a00fc01d8d731aca13a46e3d0f91ad136f606e806108d243aa6dcc13b0eb6461c6de8d5f1bb6372c6ee803b0466048438b85470806374c6dc8edd091643aa6dcc13b22421ccc8c9924d00c2138c2748db908d237646eb8055098210f26c3c1e30b9e08a2204c13b22421ccc76e919100764b2c0308dc7090a371219fc3e5067a0f8c36281570ad21ae42b58159067e0cb420482f504e9102619f838103c635f402d84ff1c1e361c17584089c1f078c02d84ff078e3d4a6c8c4810a8e15e219fc33d03c635f435f83cf253a0bd417582f10df208a46c385f9036b06d4379413781ba0cfc7148e311c6a38847168e1f007e1204203806f046601843968f67026e1c4a19fc0dd01ee00ec6c892cb0e5e461c19f8f1f0242151c792433f81ba03dc19f8d9180763c5c78887538902151c3a980609b0f363c6c88d55067e36326bec10d070618ae2ec917688130cf40f186fb0d8610222ffc0f701f635521f2c33d03c60f8c36281570ad21bec35c856b00b613fc0ac86c30bfe18ac1f28d7d05d610261e780cf0b9e0e041bd83831b0d0f9635c86c502ae15ac02d856909fe0f8c0f18f5305d60f9406f84091da11d4e3a981208813078c77081b50bf21afc99543e5867a055c362856b00b6078c2b484ff1ea60bac17a8eb107c61ae42fc83e500761bec76b82f11d7e0b4418d839f1c1e102411480f9034e3a721f2c6bf0d8a0a1c1408ed51d524464026824f07ca0b12707c1571b431b146bcc5cf0ad117e62fc81b704511026037823300be1cb48d38713239a100c30986230da2189c23383471daa1ef4246885508123b2a315c1e31c1a354c1758f528bff0cf40f183e30d8a055c2b486b902b21afc6bc8d530c5608a494e85ff0bf20dec379462b8d7e06d40db932a81fb017c397806f0466017c39691a7239a188c368862b0c4e0d1c70b87bd10aa03f438b84030812119c2468e0e9af30cf40ac81570d8a15a42b584ff00b61ae46d082f105ea0b440f183e3073e3aec94e86f91af208a26bdc10d22ed35e60c8831b1af206d47624d799af6047c6bc4ec58d7e3b1208fc03b05064b2c119872d0e5e47a48d39187239a1b441a387bd0f621f14984921923e6047c07c83749d8b06dc3794ebb82ae1b142b486fb1d7536860f183e30df61b0c1e7838106f60e0c6d04ebb87060dec1c086c502ae15ac02d856909fe056436183c71b413a8e96580611d72121475d4e618e2e1cba6d0c3e303c63d4c06785cf1b0f01e41148685038a16e44ea4d838fb60f5a35cc6c502ae15a42b5815907c6078c19e80b30172034407780e701da0f3c37d836d07020e0c197832d0d7236847308d830d46) (q (ReplayFast.packedGroup 6 0x1034730491f80e601d448f8e30924715cc8b589229e8701d445389e5125e05bc08d8e249e730d1c36c8f318e5221a2795c6cf0642378e0b7894586ea45343e3492380e601d429685730a96247e78181991b3d246e05e897112d204d405f811302aa054c769891b073e0f3c3858ef11e2214cc2aa891f12463c946f18880924744a4472491f923e25542bb8944923f3c944978577123e10cc4914f11805200640994ef18b9e182248dcef712363bc40b5839911f93bc6788896912e23bc44434f11923625c44b481351e223bc60b7802902aa054c4b489711da600640158331026614cc7784f278a4e1352778c0c1005a01d46d18ef108d2122423b8f3b223e3cd2788c1131e2222441cc887a9e230e8479288809237246c4b88ed30de505ae0a9815512e2254c0b588a29da700a400c86cb0265246e77b891b1da505ae0b5899a9da7054c0aa89711da63c4428488a69e2305ac3858f109cc70e847314ef780f201d429d85a29b9b1c2c448491b80f2054c014815512e2006403a81330a66168c6e68911110205ac385891a9b9b00a44b88019026614cc2aa815302aa044c4b481351b4615dc6e64e638e16266a6e6c31f00e601dc4a286cf1e4a0e841d583370f5e1ee43dd886906921b5c778836f1b9a3d941438e629de301cc03a8ef71b2603544ecc039132f018490e8848928b2514219894a92e325a409a807300ea27644b88f27132e1ba43758ef09e4f25c405e8969026a030405f802100e601d41cf83cf042e3d040de81131296248c792c6cf06420cdc785d26d068d277e4ef857313e5265e4cb839b042e0fea778c1c302a607124cbd15700e601dc6d18ef1073a0b2c1668f0b05fa091c73689971a1a1bcc1ea85b90fb61ec48f98922929f253c2b98954932f265c2b9899e9e1701cc03a85b30432070a778cda322ae3bc47858f1f932e15cc788c509133d3c2e367832100e601d41d0897b068e07d43de81bd0f62044c19b88e09de3455c4a785731da714244aa4e6d9c6e15cc4cb83a1129d38de4cf83a112a9368e03b80751e7240bc1b7907c92f71b3c19083a122b925c64ec89710dd60e744bd49d980e601d40ab8155037925ee886890a92e301cc03a897b02a6055c4b881c492f701cc03a81bd038605544b8c6e90b7244344ec496980e601d44b4888d12e205540a9897b131a443437486eb038525ee4b4888d12e2054c089915712ee24fc03980750d9e368c0e185ad0b6625ec4be852d0ae645b2393c7270a95368e4b4888d017a25c448b893f063a044c8ab8977017e0e6c19b83cf0f7221a487085731da525c64b4888d12e20e74474497180e601d40e285b912e136760cc81931b3925a64b48e6d0e1624fc4b48e6d1b16263436781351b460e7c46086610dae21743dd8347063a245a6f1c07300ea3ce46f181951ef1369603980751ce1368e4b48e6d1b16263403980751b4608940a9897d1e2239c26d1c3fb073223a26c5c70f221925a605e80bf1b1626341b483cf1e1625a26c5c93f0d9e245c18e815502ae02fc00c802b00ea230413a8d8b1b4636940cb8ef30502094c7784da5866e3c7c71b4da3918201cc00c802b1b4a0a041298da29b17230448b80731b16064c0ca83371e3e356a6c5c8c1122e01cc00c802b00ea3c940cc8d8d0502094c6c54f2580ea3c8e19b8e1f1e3f1ee414388690dad3c7671381991b293c6e0c981951ac536d60cb8db49e2315dc2b9896b12ee41ec21989709e1700a40aa8157127e02fc039802b00ea1b24460827506621c1c37f85090e021b7c4be856103fa1b1c31a898304be369477981971c6d39b673692cf131939b64b4893f017a02fc1e7807900ea39b40b58edd8a7617642d24e6d832202f405f83cf016614241144ddf9e66377c0cb8e6c82d701cc76e8da9074205ac4bd4da99bbe06547b9416b9dba05ac03c807300d20e9c284897d03fa36a47bb85811ef615947bc8f7501a615dc20684e523413b7603a8ef71e6607f41d08ed38a1225f2738ce711e72065c6f14ec985de08f413b4ec5a4863b0e8c681389d7f0ba475d4245848609143634ebb846a09da755d0a7073a025a751c4e5081a116494284a49d3b03c42924e9b845a1c4a749c40f1ebd0c3e07683f1061d3a1627491ca9c6b18b422b4e2d897212fc2d590349c3301c427388389c2b0b840ee91d49c27179c2e24e0f83d20e140c34e0d81da382e0f180ce9c130fc41884ddb81da37660f280ce9baf13cc2914cf785ce33da6d8d03905ce41726c3d04505ce41ba67bc2b513ab08dc15649c983c60bac1f383ce935314b42c343d980ae0f623fecdb9019e01d41c746b99c2211421f2c57d10361cda1ecc05b0ad90dee28086fc868703bc0738d6a867f137c23982999d56115a0b9c64704f904de0e980fb02e5047e17583ce81fb1b140ab856b067a078c1f185690df613fc02d86b91b72056419f803901a604dc1f2811f01fa0a64030848523f23b4a14cc73710161cbc39d80d3007201fc0c881970452385470c85e5090a138c28740fd8d8a15a437d80fd0d463b2207ec50501a60cf436285690df615ac27f831b073e03f417a823f053103f616980d300720d0c70c8e09050603f21a1c0d30072065c9328ea2853314141e7836d0532382a08fc33d0d720cfc09b83e503c60f8c36281570ad21bec2b584ff00b636e4361807b0bb2) (ReplayFast.packedGroup 6 0x23060c883151da63c44379889d8b6a23d218ac941113a0dbc18a433980e601dc165429191d2259404f8369115a24fc19c888d07321b3c05f807300ee00ac03a82751182198449d88650f2e25c412382cb05fa0f841f88291113a0c541a0891b0326065c6bb4971873218d24b2c09f06d222b449f88e906720e647698f1112ca25f438885af0de52596460811312ca217c3d8891711630c7419b4339843e22c44be824712e2044c48b831d06721ee44348965118125c61cc807300ee01d40de83f1059525ae03980750b6e25a609681c4843f0e6c0398075043d259636790e121c61b5c2b9896b0cba25dc4c18533254125562d7906c92a7198446a431580e601d418a889c92970dd43e388611275251603c80750b9616824a0c077129625040ca81971c7125064a5807300ee35740c98da69277198436b421f8b66087c0e1491f8a5a152a45ac07900ea16a445a491b9c0a354c0ca8e069223152c19b88c58f72204a45ac5350b4522c61cd8634915b0064015890b073221de129863580e601dc16645839e0a0d0474b43a986820a0474b4315929e0d047028e95033235d204fc07300ee25a44b8809f062a18d41d4858310ee4a9c1b4893b116a280c0b791e1048e0b2448548778c6a25a44b8809f062a1c2c2c18d8b116a2594501832102de0dd43e4882310ee1abc3688587144216f437e868d144921de4b4831512e2027c31a8d8b116a259419085831162280a1d4c3a91b1621dc45a48878e161c0243bc07300ea246c79981531b510ea61b483a9116918d618a809f12e225a401480bd026a02fc059807300ee00ac1e788770642221c1d488b50662220431a83470f7a1ec419a824710f6228e18b82c88c6b1b2436888ad0e0e1bfc38086df0ac218d43634887a59e22d403a8583140605bc7994877817a02cc443896507524434374870d1dee08a445189528753055c0aa889c862b027c4b88969005202f405f80b3005601d41cf8583062a0ea40b788770a1208a471b89450d921c1c37f87010dbe44342b0856502aa247c13a83310d8e18d44a788c5128224440fe8e1b1dfa11dc6c448c58742231412f89a6929f01cc03a8ef31c3e06646c6494592ca0e844d748778e1621da491c39911db01cc00c80770056224612982cc90ef42a404f8a1e8753221c45a83a11122373485443159406254c73183a1221a0da44cd409f92e225a41d4809f10ee248c18a816f0b0623f218ac0bd073e02fc05980750a12253c18a8229128a16d47368f2d1e060f4c476494f873e02fc05983130de21ba495c815707f9252e039807700ea363c77a81991c4125164c883a1129524d6165892f817e02cc18b492989ca3b02491c3a900ee01cc37882cd119b0064015825290ef1bc40398077110e1b3c43d82cd048e21dc33086d710be1ec48f98880813f25c44b48135013e221c367832110ee19841a385a59e621b5a2c1c07900ea3b720b5c07911fa3604480409f875205ac4b4892312521bc409a807900e601dc03a892f0596241c34186810d82184437d85a5017e00ac13a807900ea01dc04f86cf064223343de87c510aa0dd42c188fc925f25a41d4892906421bc409a80bf016601e4039801900ee0c4c1668247222a23343de87b1066a24d2494c6f100f201cc00c807711ca0b3488a89609247248c37886e902aa054c1fd4923913a055c48dc07300ea377a466c6cf068d05ae1d4896902d62504378807300ee239416582cd05fa091c1ea87db0f6247cc488416b87521bc44b88969026a01cc03b83210d9e05ac44883470f7e1f741ea82fd059621ea0b5c0bd017e0f3c4b88969016601e4039891b02d63604114889d02aa36a403a8f32913b01cc03a8923119905ae0b5889c92371b3c19088b1826a378a451c075110e25044aa816f03fa3be21d5c39f0e010ea677b897112d204d448d906d0756254c4518321113a0ea41cf892913be1b3c79c43a99dee254c83688b10a1227cc4ef892f0752247a497c07300ee0dbc6e881971cbd22c603988b1124608944ef8e75032e37a2491cf1b1c7a065c6d548b180e601d479f8e271b2a277c0cc82251df122764b489711146254c3678321026a02fc05e8073079e266c1d0897b068e3c6c1ba87c50f790eae05e891b20da25c44b480bf07560f3c44e8509017a02cc1148922913b24bc44e85091cd9227609a889d02de01cc03a8e271b2a06644bd8f1e913b1b3c190807900ee2274448852d07420d1c3de88550c2222c2497c6cf064204d4497889107423ce2497c16f123e055c6d243ab875624a638882251de1233678e8ef88757246c836897112d204d40398075119a055c49483ab129e39c21d5c13520da055c4948f430d9e0c840b78135128a0ea603a815700f201cc034839f07520eac6d285770e161c042b28f371b26389479a803b01a6018427291b29253221c453889d0ae624a41cf8da292531b3c1908f38919b246c836897112d2248c38588cc9247221c4a7816f123d23361e8906d026a02fc039802b00ea09d4455816f123e23344f2892f0aea046c6aa8f251c3600e40698061075649ca466c16f123e01d4367832120da04d4795839f124624a446687010aca15dc7918d8980f201cc034807700ea046408a8f451b12366c6c68d8f1b3207ec7304f4580f201a403b807503323bd477f8ef31dfa034c730c0610466))) (q (ReplayFast.packedGroup 6 0x39fc73089e708d236ba740c05b1d1e3a0477e8e969d1f3a7c2348e8f1bd211cc7828e051c993c1602c8e55119f0a044674e8f88ee11cc7478e891dfb015c77bc5fd02b93b763fb91d122424754004813a9d3f179474f4ec18d8215aa74fcedd0ca6143477b84771d3e3b0277cc2e124dd3b0677b84771d82143423488ef018e02d402c80250a4e406c7738fcd0502236a77bc50d08d223bc77b85770ae239844f74ef7818e02d402d8ef89dbb143423480c7016a016c76e8ef709123be629390c49def11a406380b500b6149c8634edd88ee11e42868469018e02d429390d29d83143423480c7016a3b0476e84790a4e3a2a77ac7b106753b762868469018e02d402d85271cfd3b4e2da906c9d8311a447786729d3f44dc36d4e9788d237a26d7c027002e110214dc199053536666cc8efd032e36ba6ccc1990326366274ac4af0cf939de04984d88e3f1c7c22c4e7583a64652739c85f0f620cd2731c2910db50a6e03f829b0241386e00980051d6d284621487e90e5d279e02d847308fa39da4dfc72d0fe21142477c8ef259e0da446880c5016a016400b802504a626fc7cc82891cc526fe06280b505020a0c18b8fae91df234489a88ef133b0d9c96748ef933a141402d88ef137e126c3338a10937f267424289be93431ec43ed8903860e0f6a477c99d13ce23bc06280b5002e009412983171cd923be2a285050da6031405a805b004e005c01288ef093612542218253062e386c36e89a1016a031418b84df01be121402d80570ad6377c40c857d0bda0c1c02c8f5b12062f5a477c485018a02d402d805900ae263c4dd856b0bda1c1c18b830713623d6c5eb90f711dd390e2028e429cdb016c02c8e5f9f260a247f2499da59e44d41b38e6d133a279e73089e6934b016c02b856a933b1c1c46886df1cbe031405a805b00ae0c5c7398307133a15c44c7856b0cce39d44d24e73818e02d402d805900ae3fa42938e730ad539d631180c5016a0c5c3368e73060e2682739c0170a8a031c05a805900463fa424885251fc6151c7278133120743dc4814e5f802e009412980c5016a0c5c14082831f5a397c508c95704be2842736d135002e00941298e7311a20a047364e73802e009412980b5018a0c5c02c8f991fd60a244684e6d9f9a0a0c7364e7180b6015c77490c5068218b485586fb21a939b60628017004a113c1298fae9cc70c5c7f54e6180b6015c299856a9cbf031c05a86670a4d38f622790749c771fa42134e39873a480271bc7b1066d389e38386de9c4b031405a83169c470eec1c983fc9c4316b43794e1f9cd20a1c7274e1d918a47da70dc0591fbe0a247c84e0785060a047d14e05802e00941294de9818e02d42934de380b2015c1de836091231bbc4484ddf8e661fdc239927e9ba3001c0304dcd839e39ca6d5d18d027d1c5638a82649b53456c1eb4da785660abc1938da5872a0e2a6d1c40508da11426cac22d1b1b0b8c1324d8b900236263f584289b0316dc2aa4d7788a602bc1324d758a1e495c4034a25a236119a510c50108cd285630b868493e718fc75d49e5898e277e20884b6935f1c6490d45978b2e45da315c3bb0c55269e8b8827493370e5c87649918b0205da4c1c1db0e9925f607381a7012925de29e841f883e1b1a4b8c2db04d525a60ec813892cb087436d495b8c0a0f6428a460b844e146c305494b820245da4a2c4fd0cea107c25c45838e12255477881530b0523d610688f492830e4c903493f80ae08940ae491b80b209dc01580ce9223161c485c81d033d241e29986c691fb1c4489348f98d5e1ac448848f58b66182a474c3bd110d23960f18db891c30e7404982ca91ab006c956409d809e027245ac07900ee424244ec0211b1619ac46a8a15113a02fc01582750042256c12f8ffc915b1184326489d92a60084329910b143d05ae0b588e88c07180c031416b82d6242c3878021221921ee03c80750b5a1682308c02b04e9160e2998d788753145c307430f80f201cc0168019127d087e2dc84d482d70084472816b11f2087c43d83210d9e01cc014801900ea0c3c48088e10266046c1128e3b1c4a06546b043158b4e2512187c07900ee15cc36c885f11ea0c3c42a86110d06241a187c07900ea14ac2968f2111f9087e367839b043e2404187852d12ca16b447e430f8ae601cc03a86d910be20342a58113038a16e447a416b804202fc039802b00ea22d447e8275117222740b588e506421b3c04f807502de3a7c787834112950a4642f87b123ed05ae43d839b12d1008604f8369115a0a4449188e5064202fc00c802b00ea09d445c8021061e21ec0b5891b07ba0fb412788e1062a044c7888337116a1ebc47e91df02de0dd42c183a905123c3248dc32112362404388894092cb01e403a852b0a5a168c47e494180f201cc01680190de623d4365893f89ae135428b844092371b3c06080b300f201cc2f288f509ae135449f88f90ae6246a49fc4330a4d05ae19086cf02d6227447c416b90f622e400c802b00ea1514788891b0ae62404112816b049e23840b7811b129e388c13f8e1c9237238408d83370f7221a436c48c1906a17c2187c8e50d9e0e6c10f896b120223e42b986d910be203410b807300ea070c0de85ad0226247c47e4021817e00ac13a892311ca030405e802100ea0fcc1f083eb061e230443d8f4111e9) (q (ReplayFast.packedGroup 6 0x9c4d9526183fa067292bc23d05de0aca915c48f0ca219aa90dc0b9016e0acc0178186a40f04040994cc183be08a265fccbf0bce17b4660454b8a96352635b8336997f32fc2f58d48a40315c42b98b6c9aeb037c6ba4ed989ca3b62794c0df1e5102c60ea80b08f9f037c3e74ee389fa3b8a6efc0df1bbd18ae0f5862aa3fb036c1014e1389c2384a19fc0df067d47e60f88d7c9d0f076c743437185c20dc28dbc0df236d449e0769126a07f141481f504581f241127a2c04301013d0e7a18f449323075c4c849078d96241a71ac4ed1c6947360788dd68bf307942fc4e0d85d63832778c7091de1472e16e829490db139443651b98072216a8c0c5ad230144ce11f91329e67015479944a589ba12928d9c1eb1b3d422e020908a9cef16e473b51af85da440a187c5b1061d05ce17b81729d5703ac755503b8b5a40ea770c1e51dc121260698848a2630e4c898515d8e1645722cbc1eb0b2d380631c8e0085770bc415d51a18e1a44328cec1eb0c19133602584cca27b19dc89e51958e0e1bfa872c2ef21c946463168714a30306042d0516d80da01bc7d0516b846a09d21adc32706b545761de86fea29b0ba413d513b805e006c1295137a502000400686b8a2670d3413c512787e208a288dc23504f144560068450a217037438a50ed8d8a0d7a868c72d00c143368c68060a18b101422a50bf81d6026a70dc4fd05e619e434d47159c361c524b8c23312e142ce29d85d90acd429e2ec90349e071c243804db580a204ca0adc15b1b6a3c0a83ec5af0aad418607880ed0c0d195e32b865f18ed40fe23990aea0430e3c15a91329e732dac612811b15053a0679c8e809fab198c619866115cd198e331865f16193d7e6198655185d165e08785969e9b1d7c09f4f49845a0b841314f33856a48aa78ec5350b3d3bf60f591ae9def1b1c2098eeb8c3600d2252c40709493b9631d8a209dc719e47164eb5847a44ea74dc10f0b3645da74bc1e9070a0bc41a88107079e45dc29d862b0acd397e72f8283214d3a3e30e84ad0cf939c601d80dd00bd39b611a827c9c7b0a941634e05842e0e6c38583fa9c031aec3608de9a2e236361748276941701b407d81d32335233e3168d8c804f015c2348a0b004e11dc2398ee91bd2015c0138a0b119e11dc2398ee902263ddc77b8eea9be716e40e34df18b6a156a2a4c52d0a9136be39186da9b3f16640c442bb86fa0aea49fc1cd1be11e6619e921e8e8f448c22c4027919e03dc505811300b211dc2398daf004e406c49f8e2520de0374965828305aa1cb43ac91a71c0a3f343a3822d04ca35fc73890d0804f36bc46780f71eee173c013415b8332064c6cf402788d2282c23b846f1e66056c4678113217e009c3cc8f1d1ebe282c23988cf007611dc0628059204238048668e3d00d61034965872d1d3638147ea4daf88d2031c05a8527141611cc237847708d242dc7308dae9be303848c944198e1210626f7c3db0bea37b641b87e087db0fb43794799818e02d43cc415b9e9a3a5c0ad4dd581ee04ea6bfc1db0275282e02d8a0b20fa11a47a490b31bd1282e83e88cf08d2016c87690c51afe418c242906100b6282c6ea80d300b23f946f6872f249a38147d44ded81a600ec9634d7f88d2431483e88cf0076016c6bf8a0b1dfa0a0c965872f0f0a38149348e8e804f009c00b84c121f23706852843c9aff35fc06e90ed007611a402d8dc11dfa4b2c397873b010237bc2428df09b83044c06380b5004e005c6e0852112aa10f26e0cdc11c0a39b26e0c4c101ba00ec02f872d0e5e1cec7028dc105aa0204875805b1be637b40ed8e189aff037401d805b08d2016402b8eb51dca0a0c2428ee300be1cbc39d8a0b010235fa505ca0b018e02d400b903f09963aaa862d07d00b642c474bce97216717f41ec50afa15e11f424190c6a15f42bc24390b2a1230afc84850b1a162121424090aea16342c423e90c4a1db0fc471250a983b23be278fc5ab09a9056e467811300ae056a44fc5b9113d39b678f805b1cda429e1408fa8a12f015c0ae507da0fa233a848c0172635422e0cc908a8e2f01bc1198716a117035403f507d80ae044c0ae50758b6e41b2822c041032e048278ec027002e16bc78e50398b6a1572817c05b00b21932814c33d027d40561f9844ea01f0d044284fc7a63e1fda6fbce2507e70fcc6fb4f93845a098a7bdc39703113de6362856e919f233c7bbc5bd07b13dd636b9161066d3dce06e828305aa3d9641c91930e5a000c02f4f5f8e221bcc1f686089e9b016c7a4cf4908ee11cc84b4f49a11612148444f459e8a42c424490b29e8b120424190c89e8711bc23c847721813ce623b847308f2434a79bc23304ad3cce5058d269e5b0b6c8e64f2b85c63c8e14087469b833c7c06e805b00b23e4c6e0803d25ea212278fc2fd050639b271ece3d21a13c762d8843c9e370fac2274f118a6646e2786d1dd1161233e4678e9f8b9e0f62505c027002e1b2c22049e183020c9c1c548cf9cc23a7c4778a0b13c215d446784691b5e11bc2398469018e02d429390b69e0b11a433949e78b6a1122467ce9f13ce3c14282805b004a233c77e4f059d3e279c06380b508d2149c02d8059004a4034467cee7119e3a3a77ec05b00b2403c242900c9d1f3f1c2428fc49d033a04242848721913a068628489218d279e747805b1d02) (ReplayFast.packedGroup 6 0x4340c4421d843a1b5a253c4a70b3951562d88baaa8a70bb46ed545187820efc067539b87264e6aa27c2cf059a0c2c15952c7856a0e3279fc087258d3c5e33f90e50ca13c267848f3f1e2e3a941408ef8a89b01cc03c84d6a8971b141ae5441813e058a95bc0b7042a51022d1c5ad0b4537ae05f92b6976f469439745a3a822168c6f581eb019d2e765ce8bb6a8930cac8bb5447806a05f49d24fd79fae0a0481149bb9366009c2b989baa88b01d403b838ea8871bac0e35441a2ee070aa1dc07928750e2e0f8838aa77f4ba49df540d82fe5032a1fc2e705da19faa1ec1e922ed50ee2088034a873002441c543785e20aca9d5c41d096d2e769d5857717391ece3d98334a2d3052c8b4835d286b0bd413b543389fe119aa18c36306d512ae25584d0974f05ec2cf48c7804e381c4634b9d973a2e842b98ba6a85f00f419f542da5d21b1aa14c03b00c1506e0e691929c0f506c7038f90a5d30ca4a144b37809e4ba2592cb25166e15c4598542b86d605920a1c14302b9506e144941aa8530cac01a452189ea1482a13c027118d509617b8276a847411c856836f1e9550860bd82090381507e82782831ff9507629f832b0d8d4eb60e381c5041245da5fec14b20ae15b429e8466843f024c10f4bf982960d825dbd3ad176d2dee5bd8bfd181215c460a4b7b96f615d42b98bf8a837381c7ef54198662104aa0bc5b308994bee08192faa637085498d5415851e0a1c7ef54138b72135aa08c5ad0b39108629e8420a5731f6c95c85f2a81f1b1c084856aa81b150c2cf415182a215baa05cef510991ed63da90d88773174430343b7876e0ee2a04c39d010e0c3416554038b66500aa03c1810b4550161e28508a80708647785401877614229ffc7ff10094ff6386916ea7f70e5c1e4817907154e5e1e3939707114fe628d8513019d4fde2db85569dd71b1c30cc6191dd54fd635b8586a7e72d6c3e08b58a7e31b0c32453efa2a226a29f6c5e10df94fae09a92a0a7d323142a653c5a78a1eba9f3d38d019d4f960478df2a7c7059c0e053e186ce44329efc12b011e07129eec2f323294f6e281870088b7116c21053d982aa055c0e053218bc2117c2b645118a224c82969c05b25a54f5e7e58700a7ab194c71353d38d0e16f49c253d185e63e529e7c39f23294f3629e845d08414f2e27d84baa79314f436353c7a30e1fca9e2d1510b0d4f0e02781c4a7831a1c9c246e386ce1b8a8a5c3bb22954efe29d86c6a77b13ec25c53bb8e261f9c21453b988c219229dbc39f276b161c9d9c5bd0e014ec62f483daa75f052c1b1435b876a0d6a81dc5d920754eb65e48571174d480618e86cf06892dee9d68c0496db31942968c5496cb2d945b68b850ae22dea5b2d3af240215dc5b253af96d215d45ba53ad8aee2fda9d5cbb10aea2e82793c07300f202cc0608f26a7534e841c4516781de459a959c2e10682037495953a789f613f49c253a587160e3403b93a0a74701d403b838ca7430cb41978034a73f01d403981c4881301c4204539d85c23c8a8a5c38d00ee452a9cdc3bb07f54e6617382aea2971c2c1dd914b071a4e5e17986fea27b0e2489e86c6a72b04848c48202a727104425c53918cbe1b6a9c7c7c10a4d35266a48586a71b086c1fe424fa232093a97cc1670b15107e27e86e725f2107a9c5c327078a0e2a9c4c327078a0e229c3c035065a3bda8c1c5a923054e1638386fca70714cc2b3538180960252977d2ef0db54dfe0fe85f0a6fb044c836537b822642929bcc61b0d8d4dde36082710ca1480e0fe9202a6eb1b0c1c451fba3f61b629b9c327120d4dc6029843e8ab7044c45845358b5214d402a80510ab51c8e39186d6a6df0c9c1c8535d85fa4d729b6c41d0acd4dae37884d8a2cf16e48b3536983620b329b3c05508814d9601782aea6c715cc5e1536181ce02529afc6bb0c9139ce73990e0a6bb07d41ed535b88c2159a9acc31d06694d5e35e86f2a6ab0e4c19383b507154d4e0899308a6a315cc9a7c11b26114d360268096a6970bf416353498ae64c2647c9308a68f03ac04b5345a2c21b52786c6cd0cba3c329a1c3c50e014d0620b84f909714cfe0ef81e3071939ce18e8e72a67302dc99c533d89e2149a99dd1f7066e0c745c9465b8cca196c584441f89fa107c25f52a980f215542ab841125514ce60c480bb006212fa99ac1fd266714342fa53318e0e1c024e2c0271389263e013898ea65f0b9c159532b842e38e2994c1671f414c9e2b9904b0db54c8628c80ce889b1b24226531f8a7a00d298ec2fd07b5489e91386d8a63708240675317878a1c12825c5b910be219c406883720954c5638586fca62713f417982b3006612fa988c53f00694c360a5856ca617079c0838188a6131b642a5c85f0f6220342a5530781de149a97cc53d097d4bd673986da910f0eec44352f190c21b6a977cef510bd4b6e08d92daa5d700d419792e78a7e1b1a971c14f25bf14fc08852db83fa4b5e458920ba4160f6a901c3db24061b5a968c01f04a54b3601280c505654b1e18682ce8a5317d429486daa5873e848aa91f2a5731aa41ed52b7818a00d295ac5170c094ab602a84d8a54f10d426c529d843a438294cc1df019d4a2e8a288b0a5030154167491d804e2472542c5710ae62a1293fc5710ae630ca93bc2f323460b3a936d1470675224e01388929367))))) (q (q (q (ReplayFast.packedGroup 6 0x34aa576c6c915da2a8aab7c6c91716046c551556d83b23752ab5cd19091a343aab4c0ed059d559e06f946c842308442e88608aacb1afc37780bf288a0f3a10ec6cf043952f6aaa8ae70d7a52f40674b258d921b2c592556398b649fc63a555f8aea557aab0cc2b24fe3092aafc57718a1556636592e4aaab1af40f281e10ad1554e57386ed0dce182430785d10a2947ae32a8c5695db1b2c5478573153128ee35f86ef14752b9e35e89a49477511404f48dbaaa6556446d85750ae628ecaa986c91472046c8f54a3b82261af451d856b00ae2b9c08986ed0dde4e7c32986c92aaa196251dc6ed0dce2c1410c860911bb15940ae48dbaab21b2432c86c92aa62b1c08d8a3b11b6237432995550cc62bb2aaac1130dda1aec37786bd08c215ac2b386490c9a0524aaa555d8dda1bbc98d80cf01d2071aaacc6c90cc6554c32981130dda1aec37786c90d7a19845c58a1b1866287c08d8aa32ab215ac2b381ef2aae192432695558a060bdcaaa955b2636071aaadc0eb0935556623095578d921962aaac05702961842aa9c6c90d96554c3308c5aaaa71b2c57c55518dda1b9c28e954f8446183a8ffc04923fd5536325865108c219caaa5c6170cfd552630b868d0cfd551e08091b2a6970e8486e83d505264d2a390c6cb073a1c822cad4dd0ca1107620e8595097d5516150912aaa871a3432455418d0e1ab2a8fd51f20d954fe346915ca8a7140ca29553d8d1a4e128c0c4af230154ee2f18700aa73140c27d8e5a871707ac1c555378d1a192aa42c53b2755458e12f94849f93458c3804f9b9f360a0c1408fb09f373e6c1448fec9ddf074c0eb8eee9f8b54dc7e484e31f8954de26f84ed1fa53db606f80db1ed954d606e82d3253d1e9e1e982d70f4d54ce11a8ee6aa6353cc14481beaa5f14cca96c14b0ad554ae36585a90de54e5607b81cd272954a62d385b30311549e37882ca9b17101c6c584a0aa4b055483655238a66415aa90c9550b5e547e0298554aa3b1b3c49d551b854a0e341c486c3021a46cc34155198e763d12a8bc07705e62582a8ac6ef0dda0702a89c2e104d146462769190aa230fc43ae4a11807e101c508950f81a6018a9edd3db0d35543617982b2aa171b4412f947aa3eb43741d091f49df71c2ca2887009b5b181407786089b2f365c0cb81931b59365e6cb81991df538ae7158d669c6335b471881951c8d38ae72081951c551966a8486591619542633086551611196632c8c769ed703540cc908b1ed6081a308c611019d53ce01e94f2aa0f0a3c0335505807a0182a81c2f5134d1eae3bf87aaaa030a0ca3554ffa2e209daa7ed1191dcd53ee1cd81c2a9f309141564c9b83d20e1464d54f78afe0622a7ac6d30ce5465e16b9196a9e70a2402f54f18efe0812a77c733103215e2a76c40d09ca114aa75c03900c14e4e2789392a9d316bc30754e38036538aa73c32106e95396037806d1b1d538e018843ea83300cc0189418a42707349098138a9c308b41325417873a505aa6fc70d0c1d4bfe07192fea9bb08f41778274a9b731c462b857318ed53667bf845329af00340098256a99f14cc2b4508188e2420200ac015299d3c862578f20a9ab0bdc13d54d38b52429aa68c14b02c5533e1a2834903b204eaa66c4fb096d532e3628568a99317040ba91a51051531e25a859ca98b14fc2b554c380aa50ea8bfc4c522fd530638686dea97f18b4313908ca2170b5488554bd9d4e13cc2b354bb85520a7459d51c383be01d407791c2836b06dc0da54b983560622a5bd17104f122e603b8073059222e2a5ac63f1d2552ce01d80f90326036c0ba8bb700c152c60ed8dd4a95f13ac6d154ad89be368aa55c07705de033aa54c4e5081a1142a53c481248d52962f481d123f91d4e08391b287d300ec3a943df87d20f7c37954a383b604e28ffc40508da47faa50c0eb09e2131404b801f096d5236a4687da9e3b16a478e53b3a76617c2a41c1cf2905527e1cf93b2a93b0374031549b8e660182a4cc6171f85525e069803925a90eb617083aca92b0e84a44549381ca0f6aa48c4ed045a233aa47c679097152363e29488a917046c4585489863e0dd2a43d14f06e952161908344a907036c10091e500c152062118505092951fe23790baa3f715cc8fd547d80b6015c29d85d90add1c7618f871c8e4f1c9c36a547b86420e841a254798c9a1b0c1b14fb3872a3eca6f1c3651bc551de7e182a526e951d6362856a9b4f0bcc1228da6a8e7191ca1252b58b624ad26efc4df1bbd4e6e385939aa827024ca0954078b5a501a816c5b720594c4e33c93129c7b0e5471e4f4581ae3d128e6c48f239917e607385f8a0031c1c800540d8b5a5032a38c70d27c1273e06f89cea60303ac980524185ca4902729c1cf1ca50fd607583f4a64b0b6c992429b80820a6aa37c40523ff151c21548cf8c5a47fc467546d88fa00fc030546b8f221ccca34c05f000a099235ccddf08e64484429801100061ae2a33c06d1ce9482e90591f6a8cb0c3418580ce8b0716bc2c154638b9e181aa30c39f22bd400680086fc92bb2eac2d8895d1de11f5e3eb868aa8bf1a6437f545d82de161aa2ac24705260b227edc11b23ed10f6029843c92c303bc8f7495d8b9e3c0c0f187090dfa0be4a2a896112ba088c7ed80cea8b71a9c1ed5459a2ca451e8a391f6a8af1bfc1799397071a) (q (ReplayFast.packedGroup 6 0x175c36485a50cde1dac65380f7150a351406f8aed80c21cb43ac956d027a348419e83e306d52a1635e85690ad613fc9834a3b8d7e1b2470683f124f250c23b5c5d70b4a081c46d86bd08d215ac2b484ff164a12149838d4484cf08b414082668cdf1b243398d188baf081c46d81571a322c9410381570076236c68c85d71a2a037c030872d0e661fc440c876b0846151c2bc85e71a2e19bc4adc565092919be364866f0aca188c8628d108ed7081c0ab803b0bae345406f80610e5a1fc446d876a8baf081c2eb821711b6055c68c85a512b6151c54284911a1d256e10385d70442055c01d814b147652f4acb82d107a21bbc373830b07f233ec17a80dd19be018414181be8baf052c51d820702ae00ec46d8d190b4a175c10a8aed164a32a468a80df197a256a654c20702ae236c68c8b2515da08540f085a50d761b24a5e80cd195232f406980dd190633ec176927b2456149a65ec19100760fa40308011196f38ec3974ca98d92343c2488672964b1b247824aed840e08540ab803b11b634642d286c90a8e3c144adcd1912b6345406f80610e5a1fc43b5cd190d921dac339495b9a1e52f424892348baf081c0ab803b11b634640f085a50d9208a406880e701de320c68a848500c21cb439787330fe2461c40c85d70a8e2a143b5d56b1a22137c22b86230cd5175e1038157090a41142bc8ca90bce4c2c68b85990aca344ca548d108b4b2b9c2eb814b0b49175e35e8d788b9b1b3c8ee93588b4b28ecac0420791b6044c37686e70d921b2c0b2815d00ae16942a385cd040e179430481ef02960dac51d83d10aca175cac68cc31a5610ecac48f6b1915175e37686e70c1e182427a84692aa214542eb82d105d2256c1768cc31a6e33b46a880db27b1081e103876b0b49295694984568ed71b245c185731715173610385a50a8e044c0ae88db0d921b2c0a585cd04a232bc66c8ccd0ed62d942488cd30bda2e0a3b5c6ed0dce183c248958c8b9b16942a3811302ba015c0b288db0dda1b9c364836b14761734307860909ea07bca3285650dce1bb430481ef00ae1b2c2eb958d1a563364315c055249211022ebc6e70dde554c1fe45cd822605740b282070b4a17342eb8b83032215ccab745d78a8e1b242eb8a4f0ae629522ebca3b0d920dac08986ed0dde071ca8a8e39010e023401d862a8b9b081c089815d0b4a236c2a386c90d962d94ab88b830aca32f2103c5a50a8e044c0ae816511b61bb437786c90d96046c08e958f06d628ec1e88aed038e54542e685d7040e38e4043808d0c5615943b5840f08851dae6668d29196e0b0412981d119fe08d43b5828319c518ae02b86ef0dce1af42b3862b199a32dc691922f0582094c06d8cf307fa33fc11a847705a6424c6718c271a5918ae1e886ef0d96110c21d803308d2094ca4183e11d2e0b1a103c6cb04a232bc66c8ccd01b62cdc0278cd3202617b466782070efe377a2ebc15d2a2a079c08386ef0dda071c51d86c902ca0dac02b86bb0dce1af431583fd0bae2cd42b98b252b32159cacd955d24f60b4417686512afe19ac59b849aab371aec27d85030cfa2ceaaccc5652b35175e37686bf0dde1af4a3282b9071245dc2eb859d09f2159a315c24703ce1b241b580570dce1af41f0862b0ace566c1bd9598ab372cd42b98cbd2ae22c92accc6ef1e7e36e4163462b820e18aaabfccb719c634b469180db08ee4f6614091908b9b041c51d86c906d6015c37686e70c1e18249ec80eb0b9a17241db943c95db563c089815d14761b240b2836b0b4a015c376957f02362bb2ac7c11302960572ac4c6ed0dce1b2430783a9099619cc69553d98dce1bbc364836b07fa05240a28a3b00ae1bb435f860f0c1203c42e685c928ca4a0c1c4917727b228f2a41ccaf2906332aaa9c6e70dda182430784f508d25544aa9909305a2256c17a8cc31a6e33b46a88d0901b6309e14191908b4b044c0ae86cb0b4a052c5d945a58b4a1b2c5bb45a58b4a1b243658c5a8b4b0c74089815d067a28ec364816506d6236cac785a52b12015c09a86bb0dde1b9c36586bd0aee1b3c36b885d0f760d241a38259073e0ff40a485672b2e519427a84fb0a06194433e8c270cd6126aacbc6cb165d564e364866a8b4b563c089815d026a236c37386c90d96564c0a5959718aa2dd45d886cf063a16941d5834690831ca442055978d9232f4acb95951985565e65e86c90bd2353cacac48f0ce5564e08988dcab1f044c0ae86e70dda18242f286c90aca563c33988db198634dc01d80db08ee5646a778060ab1f044c0ae814b14761b240b2836b0dce1bb430485650c1e13d40f785e500ae236c23495512aa615e440c873312b6330c01d8a9d81b601824adc6bb0dde1b9c364866b12b60ff493c82ed0ca1256e35d86c912b60bd49154a858d921b2c5b2811b150a2a742ba8c228537035407b829aab1b1b24339558b8fe22052ac4c6cb18a1561e230866aa7cf51949f35585a52652a2ac1c4c501d613c429155818dda142494884191de20be4aaa896092b71bb4373909305f2256aabfc5092522106477883bf07822582abecd2b00aa5562abdc2e305aa342aabcc22d1a870b541324c239846046c5404cbfa526019265eccbf1a8632f2abbc5e50a491f9e3f887e69a8717a42f68d42aaeb131c221555b8932126caad957389963c1aab8c48b091e) (ReplayFast.packedGroup 6 0x32406180bd18f6471c1468d591ac208d48b596311d7e0cf41a68d670c8a1b1c0878e6b1aca490c76294390e59471e6b784ef238e0cf48bd8d59220e58d6a6e806f1ab9471e6b180db0392471c3ea9240a497036c1e9828f24960ec2b19c0c90c8e3aeab18c0db039202dc064847909d644dc16b82dd1abe357496ac2b5062507ceb1681c900da07cc6b3862509da11e438d8749051a08d46ac41f383ea04d40b381f318f6566407d962d01921d2427184e91ad635a496a841703920324061895318f645ac19e8ec51aca015487d943b25d21914973474981f601b40e480c90e9158b606480a305be0b9416c8d5d1ac6357c11e81ed03d2354c6aa962d25ab356401e828d25aa58be19e8274ac5b45ec1e18cf6ac57016c4a980cf05d6584a65fc62508f232fc22b554383c607c46ab95431add58a633f841cac4f254cb128d632c4e571eae38d5cac4b0b5c1729624ac4f0b4c16f96259abe35cc07884f724f1588e311925aac4313ec6b7561f85d23afc13d95eb1ab1587626e84070941586e17b85010d35586626f880723a2368a3a3c747027d585e0048138ac2b1a7c6b556138d42357a1ffc3ff08cd5846234848308ce103c6b252c183b20d0496091d5237a479c007826aa583002400592c0ac1f0b4417482eb1ab6358c119834124134824135560d9ae602e427184ed09de13a46b58d671ade35a4aa58461225e172488454e185025382554c2c905122aa2b05cd5306b2358aadac6471ace18f46b880d1007a11e414680630e5a47a4ada923b1abd56d60788d6b2b6a137c2718d670c8e35caadac0f11ad600f431195b5067e359aadac0ed1aae034403786471ae60b7c88388391aa60744ada5609845e0b6c1408264ac0f03c46b584df09c256d46b3518ba316018ab02cc7b09be13846b395991add4b76169953125ba4862b01c7f12b8a439c84f8d670c4618f422b84791ae1580624480dd0e5a541aaffc6450d8d57f66b092211ab157ee008801302761d7c13255f98fee1fe489091850276003c13255f786da57d60c88186abe7073c16b8838abe301bc16e91d4abdf055c6b055eda31609a2943c2d505b6357c9438d5cabd70a046b083531ab539ae2098e6aabd307646b083531aa5579e3558d70abcb35bcad4c6a32b51578eae88d5f01ca0a2401e80630e5a1fc4af18d7309fa52a46b455e38d46357aaf0c3432ba20a2401e95d2abbf0e6416655dd87c23582aedc6a31ad5576690695d787e23582aeac6ab1abd574e06f8062aba311c46b655cf86a63582ae6c4ed08ad572e0328287051a356cae4d16b1ab1571ea6e95c5869e358279bc06f1e6d570e19e95c19aba487c6aa55bf80de01c46ae8d6909e236e2adec6a11ae156ee07282e3050656e62399190a72713049c955598b3244ba301c6270c065562adbcd532b6b15946b746038002002c301526fa4de354aad9c3971be556c67088d60ab5f0a246ac55ada3a2115aad5c4771ad9384670895a6aa071bec1a18e978d4635ca708c1cb03a2073c6aa8d6f1ac6158463d8e112a06356a708c5651d2e35746b38d6d08ee3844ad4c6fb1ae53846ad48e35000e3842ad4c4ed0c5a08cc03782e300ae31ec4678453050247443fd8d590e6e56a48ea81571c8601846ab8d65006e072c0e881cf1aaa35bc6b18075020e158488c91f9082600d2ad4c0db2b4f055c6ab55a58c5a10142768458ab4741aca44523985822cda09bd1ab247204daad0c48d1dc9567e1ce8087038d56762378473216d3d5e2f685e71ead566e6088573180d56662af9170ab2f036c100512b872a44aaac7cc0914fa046c5b14ba78b5a2e9a7cfc5b909a13e76ac78f9d05ae3e7aac7c2d305ba3e929eac06f27a956260d9957cab0f073409f557f80aa110a4ecc0d313b155f60258132aad7013c365956aaaeb20143ff84a0aadf014c099556b882255d2aacc2e3050e1d12aaac2071a95554e1038c98aaa33b2475f82ccaa8713bc88355158d920dac68c5483809e5562a22d1931dba50c60088450a83f50547db82811ff95056143828d1f2144ae89581e907114f9e9d584b7208a1b1a9d2d415283d395e0f5858f0315387e70f93a50506395a9b7c10d030d3e6e9b78f9aa45700740198440a29f07f48b2495392a648aa8a5c393229538c6870914f21b9056e0ad8e30a7b322d450c53d585ba46f29d2c287051e393a9cfc3bd0a11285603c8077142942be3298479215d4dbe143828f051a3e3a715c07700ea0c9c8954d999b3238aa966c07700ea0f149b752bd832a080a946c62308b149ee03b80752469492603b8075257948d61c9838ca4574f5450f486390c64a344c851dd8c2e550a822c03300620cc27b5c2cd059e4b349414f05872a0ae4175838f03d2033a694c39d27cd345e1ca8d1705424ea268bc035030a4e9265ec2a5072a38f4654c2cd164b03a404b4aed8bb21bf251dc6cb19fe404c68045d78bae3512448d21d109119be239847d0cdd1dae254867c8cdf55f469b45d788e634da2d2c6bf0dde00ac03b801900e65114448816a840f2b9c08985d702c219bc2eb85a5040e044c35e876b2aaa15ac22f8a3a950b117c2b5476b8ed619bc2eb86c90d7a561c2b548db81be0374682476b840e1dac2eb88db0d92329c684803b01ee0374576466fab1a19ba51dc6ed0dde449c076939f147519be01d88db040e))) (q (ReplayFast.packedGroup 6 0x371a14ac4eb1dba359a0a3c2951ac6078c0f681e91aae354c2ff81472242214a0a3c1471ae20a546b181f11ade07b46a981e90bfe078c6ab80db0e9237d46b38edd1aaa01b40068d5b03921ccc9268d5906e24a7a76ec4ef09ce35cca6c8d6886e300346ad80c905b60b541b84df5852a358c0f48d5500da078c6ab80db03e235bc0f68d530bfe00346ad81c9019213ac6bf8f731cea44846af82db0e663574926820f1ab11d2623484911aca00fc8668d7e852b051c6b8800d1ab6072406482e10e92354c0f381ef03c235546b78d5700da036c14a8d5f1dba550c3bc8df4aa87072470c88391ad213bc2758d731ace123ca6cc4171dc93b761e8844e852b1d246a981e11aae036c0f78d6f001a356c0e4828307a60a546fac2050bd235b214ac7491aa607846ab80db03ce355403681ef1ade00346ad82e103921dec3bc878b10723b742758d73052a359a3a4c00d1ab60d040e4813f001a356c1a082e1039203243b087d5230a1d241418d5f089e21c61e883b08e9300346ad83410392032477c8f49251203746ac83719aba357c107c2b510e1051e0068d5b050e1d2406d8d5703c2077c0f18d531aaa358c1a0814706e21d848908005230a1ccc10786232a251d263a4800d1ab60a1c0e48df51ace18a423c94d905c2358c23a8ee3a31a019a6facdf51ad201c43a48d6d1c5b00346ad82871dc635bc24480670e5a478c3ac8e1508ea358a6fac00d1ab60a1c3a481c91c5a11a42458d65007e4c746b98ec505b60b546ae8d5f0cf211846fa4ec5801a356c0e491b500da35540f381e91d894c7614382e30c0538b620b800d1ab60a1c77186530196032463d84450c464c746b2803f0906018c39691a71e5a3574aa1912f1c5a14ec0c182450565550e30b86790c954c7606580b7220d1d260068d5b050e032c05b80a51dc635bc2738d690e9211a42418d65220f130429147499dba35cc0528ee31ade13ac6b3874922031cb40334ee3801a356c0e481ef03e2354c77c8d629dbb0294057800d1ab607242778d6f03de07c4762d26f1ac5371e1a08d628e931d648f480a5001a356c0e484751ac60a546b781ef1df2354a14ac0a5015e00346ad81c90b7a139c6b4841724de079c6aa8ee31aba08cc14a4475839207b40f484751aa5083e02f806501be120c23c8d6b1aca43ec6b3414783c2077c0a3414d83da07a40a3d62d1aa500360a6814703c2355c06d81e71aaa07b46b1800d0192017c39691e92a86573c0a3414d828e032406180bd18f600f401f8d591aca08d413a8357029a39aa0a3c00d1aa6051c6b987491d8a083a56ad5c51ac528b631f82768e93354c00681c90192083c06d8d6d027e4484399806700be122423b803d1ae2359c4f98d58828f00340a39337046a08f46ae823f001a02dc6ab81df03c635541c88d631ac20dbca8882c9154d083e6ab81e31ac607946b781df1aaa0034064820f04ea051c19e8d73235613bc17287610e921f5406e9106841f355c0f18d6303be355400680cb0192030c05e823f046a08f46ae839106de4c6c1078a2d15aa068c3ba87e1154e4c7416444758bfe04ea0f9c4ed1ae500360e480c9001a3aec13b8ec904f6356476e8d5d067a0a24af58d7300de0b7c6af8d531ac211d41a7844f1b8e35ac6ab960501be077c2ff91bc801b07cc6b881c90192188c31e863f1ae6359c276800d1aa607b40f381e11ac635546ab82e500da036c72192291aca1e2c880954384ea537411591cb1ab9440606180bd18f609c4af58357029a39ac6ac400d83e635c431e8d730c7e359c276800d016e032413a82351ab20a246af831708eb35841448d5f07e20f846e38d56801b359c6b9862303920cf409f87630ff6115c22c805d001a00448de82e505be571c6b141f3816e0324146828f1ab235846af916b06a60d3c6a981f32202355a0a3c0c904ee18f46b894731ace09d419e8623039235b423a81471aa604fc3b191210ff61ccc22a800700c949068628d649dbb356414682891ae23b746af4fc79f8e52ba883d2411abd3b1619e80c904ea537411a8d5d1ab201bc16f9543067a53746ae82df00de032413a82351ab209ec0f991071ae213b431f8d669b8f07cc6b880db1ac607240648dc7067a45aca6e827b1ab2357431f863d1ace35cc27695f123c656aca824dc783e635c406d8d63019231ec6e38d590512357c76e8d7305ca3b146b3863f04ee3b246ae959900de35bc27791be9dbb02dc064863d200a0c5c76495de9d8b072417284ed1dba46fc037800d1aba11643118ec89b8f07cc6b880db019208d44f98ebb1ace188c31e8d7309da390c72c8d6483e7036c6b181c90192030c05e8c7b03e635ccb099637051a35646b0823522d63afcb19834d067a188c3218d670d8e11e4b188d6f03d635542ff91ab1d8a1d8c8908d650ff61ccc73580610a86001c42584531ad613946e35637ac2607cc6b980db1ac607240649637067a45ec6ac803d29aa09d4a6e805f0c8e08ac6ae872d23c6359c16e95f123d213ac6b781eb052a3552b1bc0db039258dc6ac803d1b56017ab1bc1f31ae6036c6b196331ace11e4b1880671ade1cb40f587592c5b46ac6aa56139ac607240648d5f05ae54c419e924aaa63358c1e982d701b650e68b595311ab107ce0f99612a38f53cc6ac41f381b607cc6aa81eb1ade13bcb168d630392) (q (ReplayFast.packedGroup 6 0x3463d80cf10ae03440768d6b1aae073409c91bd224201b400087331aaa0184086810f08d2121c88f8d70abeb471c6b9864704ed57ae17495d9805e58baad3c33d04f135d619592de8edb1db491b8d74a94711a488f931d9ae24b9e2448d6c8e8b1d1492c931d0c4600fc6b88e931ac949363a6882f0d15472e1a88d60a21f112c6b04eb586a238426d3c40d094135d611991ca976f19d43634991804600a400680d101be033c27b8d6a8e6335ac0788d5f08f2541a321c02f04ed042e01781730cea5072054c0a90c862b54195810b18f60b9416e8d731aba19dc973464381520b440178274821702a4168802f04ea02a40858d7305ca2b52085c0a905a203d4017864309ee140428184fd1ad6359c6b78d690e6209f419e95d10216354ca5191232951042e01780a905a21cc413e8c7b020e042c1ac8d631b4e569a398c6970c8702a41688023005200bc00680cf0c860acc6ae82dd1ac609dcada95fc8c8700a41688023015200c400d802f18f64e8429f827706fb190c36342af9b4a3ad41c840a981460b4407a80310036008c0148d5b05c60b8416a82db1ae6358c6af8d5d250e35ac0548e0d1aae0abc1b693a1070a0df46aa910f2042356437d869b007a0a046b785eb0e62150c25f8d69249a2edc4c84731815e31ec3988d6708e635d2887cd5b05b6357415780310052008c00d82e31ae600bc63d867725d50abe6ad82d51abe003401482d101520b846b18023019e0b6c6ae82e31ae600bc63d82b3221e19dc186941d079d02a66ad82e31ae613f46b485011ace10342818d6f05b6357416a8d5f05c2358c05482d101ea00bc34982af05660ad41b683851ab2355411689910ed200f438c528785c635cc00684f7250d571e33b86c6aaeb077470883511ac530b622284850bce138406f95751abe571c6b8848d185a3592ae3c0df2b8e54140338d59050e3afc6ad55c789c2037c23ac4750e6d55d627c91cf1aca3a4caf351cf8bce13846e5c0df185b51b439b880b10dd090663d95991ade09046b685e71ae608f40198c2d08ce52d42348d65239e372c29d9170a39f138c6b491cf080e55d2616c4f908be1a142f38485252230b2925c66b0cb235c28e3c4e309da13a46b58d671ad201e442b47d185da033c18b850311d10ec66ab81cd067a03440598d5f05ee00340798d61069e358cb1283d324960ec46b887d10c7a478c75d91c6ab4f0b746ae554383b2550c6d5837181be0dc4030554383b2037c0008007000600f409c8d590ec6470475f87fb0c46212c6b386471ae6536627182e523a9513e6ae806f0e5a20e46b092179ac607646a981cf2b4d080639687f10e5e11a4225848f0922358c6b38d6505c210141078d5d04661c5c07a820105da35cc276862d08a508061078d5d0896358c399877f0e5a47a4006844f22060f446ab92192396073c1b68d552bea0802107c2e7041d484e141949ca3df57646ab51cf81be35a48bcc4dd0a1d211e17691ee8c9f1014276846d0c46114c3fd8737007e2a746ab88471ab6193c866c2831abd211e01f840509da11b431184530ff61cdc4238d5f1c130374030484788da00fc54e92171aad193e31184470d0e03c463d8d5b0c9e0b8c42382811ac2356422591031c120ad415f8d63019a357487e82330a4e055c2488d531aca0d0413591cf2b49211e6ad86231ac2440c17388471ab91fd63fa81dd03a2358c6ab95dd22f11fd623980df09da0b7c037929f10721d3c890872d0ff643343fa862d1ab63afc8a68d59067a00f4031961f1aa650c4a5147f580de0b7c27680df0fe9433606f874f0ff6588a7a6c2e906260c5c26f84fb016235a492f87f9105e3d346ae82df0d153d3617484fb1ad2497c3f9878b1dc61fec39b84730732037c15a94dd047a3564a9c944f007a0ed40318d632bd60b946a981d9236d3b8e76482771aba08ac76ec2df052d02c631180b11ab60ba418b831307325542058c4df01be00343168d730a060bb437d8d631d8a4a0c0678d5d00ea08cc0588d549d8b0b8402b8d5303b20d0471283d107621f443e991c12c2e4a7a716cec91ab5384e6af8d710d4235ca6fac6fb1ac517fe1a08f4d2a25051e8c28970801b00340a38d6b06e312146b6414da8da3592006cd6d001a356c0a38d6b029a13846b781f11ac607bc6a9834103ca355c0f585ff01be17b47629212829b051c6b581c9029a358c0f681e903e2354c2ff8d6f1ada04ec3b188311c2505360a38d6b01be05346fa83711aae00346ad81c905c24a7c3bf8e2d1aa607bc6b785eb040a3b1605b80c907a20f4c18b8d5e9c5b00346ad81471ad6037c17092c09beb051c6b580df001a356c03680a91aaa079c0f48d532582358a1b8c1471ad6037c0068d5b039207840ef81e31aa635542ff8d6300da0b84935414d86e200346ad82e104c209746b18ee302990dc631183711ace00346ad80cb1ada37d46b28e931ae20a1c71680011d8937d60a38d6b001a356c0e4803f28da3b14396825f0eb220e403680091aaa04e40f38d5286e300346ad83711aa607b46b182e10392079c6aa806d028e35ac0f08d5701c607bc6b784df253e20b46e3c5eb0b8921ae235869c86e335b40a38d6b09be00346ad83711aae077c0f18d551ac6037c4354371828e35ac23884df01c617b41b887498ec611d6405850e86e300346ad958708ea) (ReplayFast.packedGroup 6 0x354c0e9806d0216359c0548d5f01ba1cc43a787fb022213f427b8d691ad605de20695d108a104466af80dd028a354c0e980a900da1cc43a7883124521e2c0888d5b081235841a08d63067a05dc0b98d730df635bc3b68d5d0222356c11981451aa605cc6b981d3015200c40068c7b0dee171c2e2857f0b0235a425b921906da0f3c1f183dd1aae1bcc2f584c31ad51db60a28d5302e635cc6af84090222356c1a08d630df635bc06e81d3015201b4398874f106200c42e3857f0b0235a433c84be8e6305146a981111ab610241a08d6302e635cc0858d6709d6105637d8d6e8813357c0bb81111ab6042c6b381451aa6008c014800d0812136c26f80cf068621446ab44099abe0374204417781ba05cc6b981111ab605146a981d30216359c07a8031019a0be41798d631aba0d041b7876d081205dc272857f1ad21a5425f41738222356c0a28d5303a6042c6b380a90c5a13b40b987311abe037420a83411c26358a398c1730216359c0888d5b0c5a05146a982e72c1e35720b9c10b1ace04446ad862d028a354c07a802300520034398882f01a2037c06e8173019e35ac6af834109ea13c46b18d611ade35a41f0932310c520be0a28d530222356c0858d6709da074c054806d0e9a20bc316868a9aeb497c6b44415821610546b347318216359c27681111ab618b40a28d5303a601b405480f5067a46f40b9c10b1ace05146a980f5004600a400680d101be033c6b584f509e235bc7438d68822300bc088817301ba36346af417382ce04440b9802f2b4e10220b9c10b1ace051401784ed1ae60bdc6ba827c822300bc08882f52b8a09d2088c145005e044406f80dd1ad6357c8a082e9089e0cac1ae83f101b6355a088c6231ac604446b886390c7a05cc0858d671ae610562768409828a354c03681d301ea02a48de41738216359c6b984ed028a354c0e9806d015203d4018802f067a57ac6af80dd04ea5374914874f019a35748d287fb06de05dc2bf867f097e47246b4411182ce042c6b381451aa6008c014800d0ca6044417b899102e6136c26f80cf1ad60d0c39880f11aae1cb46af875923560cf4a984173828a042c0b3865302220bdc4c88d5303a601b4054929f224257648d54111a7e219243608110828313cc6b5410b8216188c0a0833d028a354c0548031004600a463d84091ab60d046b18d6102e602840ed81cd03a635bc6ab8d5509fe0f8c086810f243e38346ae8d5f04660a0c13291a70e5a528c0334173828a354c0a084091ab635841a08d6302e6042c311833d015200c400d80230052003463d8e13082a357c42b83e11ad60f3c06f93a123520a1c6b886370c761b1c6b9810f1aaa01b492651a9806200a4011801b028a354c0a083411ac602a4085862302e6384c19e800d1ac210546af83e1079e4e8442b8d6b01be3cdc6ae921f25bd10560a28d530216188c05480f501ba0a0c20a946a9c270bac1788d5f1aba03741418f368813042c0a0833d005e191c31f91411c2505ce0b984db0216050419e81451aa600a4017800d081202e48d48d71051e0a1c6af92791ab546a631f863b1ab635cc1a0828309c6358c6af910f1ad5102600682751ab60a1c1418d711abe18ec8e38d7282e705cc05280ad0216188c0a28d53015203d4033813b224251ac6ad863f263905ce05681451aa603d48d4414d828a354c0118029001a5402085c1451aa603d4018814d08ce042c6b58409015a029409d918d02e51026018814d08ce042c6b5848b1aca00fc0a2848f1ae211a46a980f5004600a400684091ade076c09d949b2242034406e8733019e357c03282e9050e356a204c10b1ad605340a081451aa6008c014800d0812357ca80d09501e2358c93c83411ab51026018814d08ce042c6b5848f1ae205146a980230052003406e949b039a07646ab8d630686424cb158d72821705340a28d53004600a4a5a8d6f021607340ec8d571ac63834ad48d5e821700c40a6814501be119c2348d53015203d409d949b081244842718d690e6635cc085946d00ce356c6b282872b4235c2a5ac53f028a16f42b4549b806205342338469028a354c05480f50276464c8908001293505360a28d53015203d426d84ff09f213cc6b78d691ad6076c03880df232505060a28d53015203d40a084db09fe13e42798d6f1ad235ac0ed807101be46f20a0c1411abe0374018814d08ce188c0548d6d2c26448439995011ab618fc6b884892a0d0506a5a8d6b006205342338023005200340a080f110ae211c941960ca96b00c40a684670c4602a406f8d6d296a584c2428d5f0ec24484afa91850e66356c030800504d552d66b680a92c261d848909185090a1ccc921961f1ab50536234961322421ccc0a68d5b2bea357c06e81731ad6490e06e946d2a0e359420ed4b51ae105ce247848b1ae2490c6b2410b828a00bc63d84e309c235cc6b7817302160cacaac841d022157d6017800d02820ba4afa414dac2644843998761230a11a4054961f029a357c0528140829b11a40549617050e35c4247848d029a35aab0bd61700c5587e14192132c2f00141315613828a354c07a813c828305146a980a901ea00c4b0982ed05d20bac1738d731ab6358c6ae81d900de05048ea80df1ad6587c2478d710c4e585ab0fc4670c46585e4b4875f12e1584e0a28d53015203d401880230052)))) (q (q (ReplayFast.packedGroup 6 0x57c2204c00d05b248ec8c88d5d2956356a1d8c477232238b2100c63b0cd105de55d8d6d1ae218ec6b38623081208046af84f71ac228941d88d5b05060b546ab80dd1b1a019c885873502ee1eb41848d6f07a637d255dc4090402357c6b884f71ac228941d88d5b0506355c06e8bb71ada019c39a87ad1576123c2488d671aca4afc6b186fb1ade05dc0e885e91f8d2aee574867106d205741b38adf157604d456583d3063a0cdc3688f0a976f36346b643b1817218f413d83530762354a204c4f71ae200345db8d6d1ae235841008d5f1bee0b545128d5701ba13dc0068d8d00ce1ccc39a877f0f5a10242488d65007e386495f8d63212e033c736807503963552736c4f7001a033cadf81472369386617c92bf1ac5102606e84f7001a149c46494270bca033c17c8d63039e10226fbc4f7001a37da709c2831ab5289627b800d01de28946fbc283176f356c56ac2f70c7a246a512cd6d01de037427b8ad51bee357439691e9176e356c17b8a249bef13dc0338d8d890211dc6b28d670c763a4a5dbc00d234e4a240ab8d530682358c17c83e326492b56006951700b6009c6b38067252652a46b48e1b0cf2188c9c99240944b003402c863d29563aec6ae923b1ab1264620795a0840335c427b8c7b01e20bb44c8820112c240546b042018c7a356c31184690922359401f8d61235e112c6ab8d6301b62a74170872d0402469ca708d5893230bb40788d7109ee003463d891b1ab635848d7844f1e36112c6ab8d630626073c170912912c211a42488d6501b600fc03082011ab20b34140928300ae49ba4b0c5230b62149a438c8711ac5211e06d95ef1aad028e6a9895301ba357c06f8d6b001a17fc42b8d6708f2029405080a3108e35bc94d80591ab60a1c31495fb2bf2114a423cd5312a603746af80df1ad600342ff88571ace11e405280a112c2211c22b80590c52356a4b0c4790fee1fec8908737027e35fc19e80032b95218eaeb8d568bff036c6ab95ef1aa603746af82e91ab60bac6b1828705da35cc31380a10bfd211e00680d101be35ac4a980dd1abe211c6b98857019e359c2788731081a35a2428d09f1cda35746ac806f05ba00f48da482fa3d21a1c00682f510a235744178d670c7e27cc6ac923b1abe09dc015824110ae35aa428c4e91d921fc4311863f2392359a417c4e9081a1fc494682f523d23b8a3b6c7f129511d3e8bb8d548e6311e4912464383a2386222cc5e908130f4c1024295801a123c6b8895300b613bc6b981111abe139c6b480a50916359401f846900c61ccc3bf872d015a35b44b085111aae4d042f48679040a35741e883d3264a358a0bbc4eb1ace123c14a414d826a0572088c0f1108d042e6ab810b0222357c22c805b1ace13946b480a5015e01646ad8d61016a136c63d83411e4635648488df70bf6130c292410b828e003408582ed2535051e054802b003200b403c89531ad235c42728d670c76123c512411180b204446ad410b9aae357c08584db001a033c0888d5b0df60ec46b183d30216029405794388223403c6fa410b85ee0be46ad900f1ac502a663d80310216359c0888d55021a043c05484db09da13ac2728d731ade35a42cc8bb7097d02a60888d55028a354c05480f5004600a400694b51ade051c0a68d7302ee140c06784091ad60d0c9558d57127e357a204c10b1ace57440a68d73296a35bc20481451aa602a40a3873102ee49f40ec8df4881305346b986431ab652d46b78023005210246ab9453219910260a3814d1ae605dca5a8d6f0e6205146a980a901ea506a0a6d4b51ade051c39881111aaa042c6b381451aa6008c0a68d5f255635ac20486b91aad10260a394b51ade05346af81451aa6190c6ad87310152042c6b3862d081105360858d670c86356c31694b51ade051c39881451aa602a40118029050605cc0e68d571d4e56ec6b541478c86356c0858d67028a354c054874f028e1db46b9862d2582358c17582f11abe357414186a31e5a35ac3ca87fb1d0a56946b490f91ac9051e06686431ab652d46b7810b1ace05146a980f50142037c06e8d6b1abe053417682e7027235cc6ae87610c5a051a3b6c6431ab605146a980a901ea0be41798d631aba07641a092948e9f190c6ad94b51ade04446aa81451aa602a407a85991ad201c43a7876d1ae60be46b181d924d51db60888d55296a35bc2cc8d690afe190c6ad810b1ace18b4751474f819a52d46b781451aa603d405080df01ba35ac6af814d02721d6c3ff874e8c87190c1778d5d00de02a41748d5f01ba05146a982f51ac6076407a91928e9f04446aa810b1ace15fc2cc886d1ad1190e3a7810b1ace05146a980f5005e11cc321862308ae1fdc8908275067a25a456a474fa96a35bc39881451aa6008c0148d6b1d4e355c0e694b51ade04446aa810b1ace05146a980a901ea464c89b807108de35a46b2859921f11cc60118029001a034406f80cf09ea35aa2e3d315243d11668878d6288134b046b18d6107c248320bbc1111aaa00c4017806f00e235740bb8d6887bb18b4141817282ef13f433c82b3030a12fa0b9cf7f29ae1162088c11102e635cc0a28d5300da042c6b380a9004600a400682ed132205dc06780f11ad6137c73a417782e635cc0a28d5303a601b40858d670152136c27e84f70e9e35a46b587fb02ed04460b98d73028a) (q (ReplayFast.packedGroup 6 0x5048db82e10fe905060e681d902810fce6b380b11ad6031c6b4925f0ff2461406f86710c22356c16d897107e646dc19e95b11aa5184633882931ace02c46b580c71ad2497c3f987ff0182028c6b8800d00b23804174861115aa49e434289411ae601d416f886d1aaa46dc0b889868ce3031c6b48d671ad619c43e9d2051ab519c6058925f0fe61e2c119875d1dba35ca063cd671ad6137c23980df018202c406384651aba0c5c6b082eb1ac6485cad695f088cb00347129282818f0304006807924f2356c6b384df01be02c40638d7305da033c01280571aa60fcc6ae867905660eec7628d6287e7137c06f8d6107c2358c90b83412be2479c4b840c789be11cc06f80b105c61f4c1408d591ac20fc41f08d571ac6073c7518d5d289e57c48e88dd108a503066b380cd07e60c5c93884db0162028c2328d5b2bae355c06d80c11ad6031c6b9850309fa19c46b78d6923a201c470a87f5abba358a063c2e30fa60a046ac8d61056a0f846ae92170fea46dc74340c1abae355c06d84db019a031c060800d02ee4a6c27892871ae635bc6b481d100e2499a3e9c0df2b7119c60bb84fd1aea35aa232d2710de2028c05884db019a35c4aa8863d1ae611946b5867123dd1db6a6e917b059919c606d8e431aca1244264851f0b5e10ea232cf4d1ade1fd46ae885129b90f9e63d83e687e7033463d831707cf0fcc6b0431388e6574a0a0c3e71ac502c60a08d5b0c46028c6b880b10eba35cc3168d67062611142328d6b239a43ec279896109ad11960518d7101621d746b981411ab618b46b38623062611146b484651aca3a4c066831688cb13a401f847d1b150c4e23481411ab6028c6b880b10eba35cc171848f091a35ac6b28313001a016c941803f1ad6037c271846500f2033c175944f00c111966b584e301be35a420384a11002478ca36431389fe1f4c6b740b18282356c31180a31ae202c480283131ae6033416882eb05ce18b46b38e931aca00fc23291950ce111960518d7108d2123c6b580df09c6513c1acca9d10c502c60a08d5b014635c4006830b08ca35ac06f83590162359c02d848d1aca00fc3b68d5d05b608cc3e98d6f09fe033c03a80791aaa35a42b284dd080e282c6a947d3891a35948e78d6c8edb016c006845f250502c605181411ab60c2c2328d6b0c4602c43b6924a8fa300f43c4d58500c50d6605181411ab60c2c2328d6b0c4635c433883591ace02c43b6d5dd266117fe12687890e690d660518d710c4619c4006835909fe4f042808d7286b3016c1ac80ce88cb188c6b8800d02ee35cc3168d6709e6215c2478359805a119a0a0c62305d23afc76481411ad6113caef83128283188c7648d5d001a0d646b982e9123605046b387f5016235ba1acc2e9123603048a680590fa1028e4a980a30c463c6c1ac8d5b1bee3afc4238d59007a05046b3862508f235cc03184fd0e5a1db46b4414185d238640a043598146254c00686270c5235cc6b382bb85da4b4a14cc267007a462a051cd610532028c0629230814701646ad828700ae028c6b182e115950a664a980a9001a31ec15d8299050e0a346ad8d591ac249e48bd823506a6488426d834d014639ac6b283591c86359a1acc4ff0e090a6615d8d7312a6003414c8d5b1f8e4a0c0678d5d0bfe3cb48d3872d25ce019a14cd00f057635cc4a98653001a49e426d84651ace4fc423c82991ad613c427a96271ad235bc20687310ff61cdc1ac917b1ab200f40324359881a1cc43fb87d300e211e4174833d1c5a1c6c06d80a31aae0d64438920c853311e44a980a918f6037c14c8d59046a39ac6b28e85007e1fec39b95d2a01f254c006900f1ab637dc1748ebf1ab2211c14c8d6710ae38646b5429988f200f426d8298a01f0aec6b98953001a0b8c7e39283019e35742ff8f2d234e1cb48078d6709da3dfa807d61100cd3f1e1718953001a033426d88471efe359c42b96149eff11e438a4847908e028a15dc953001a04441768d6b019e037c26d850109fa140c6b38d691ade497c03887f923a2461434b8f1b125200f46ac8ebf1ab638547968d631aba1a4c67b82bb070a0e048104f1b850e0a346ad8ebf1ab10f9e1f38d569e17201c2874ee39abe3564751c2e725a93a1eb108d689b9b37340c34e8589be11ac9814e759ace037c3518d7309fa35a4ae894a90ff61cdc0334e6d85fa08d4af18d589c5b076c0ee960a9c3338642808d7304821a7c6b84241848228b270ccc27001a246a709c00d09fe384c1748c271235384e6b6848509fe31ec6af85652b32354c921872d0eb209e413b833d05ea04fc0ec8d629bef003461392789b9b0db46e64d8d890235b2613d14d01e235ac428cd61067a0d4c1a78d532a86358a13ec7350f5a1cb48f48c271ac621446a9835302ae09f40e78d5690a31cb48f48c271ac61cd43d6875903b240a413ec0d10172214413e960506864afc6ab4c2781723aec6ac80d1001a0d3c13e909f04564b746ae4bb7807a034454e80631aae0a240768d5e95d30a0c06e91e300cd2b7e20786ab1ae21a8cad08d729597354c0ec926e876313b46b682d901ba11dc1d88d5d00de2b2c6138d5a959735b423b92212236358c1a98d5303b251121d8c2d901ba0ec47648e12957711dc2408d671aca13cc7494409807a0b6406e919100c6356c396805923d21022512cd5d039e) (ReplayFast.packedGroup 6 0x35a401f844500be123c3968d71234e189c7964241848235bc010802d1ab60b5406e828302822b2c6b180a31ace016c27184dd1ae635a403c909284df00340518d6700b6051c6b984e91ad2471426d8021005a356c16a80dd050605045658d631b7258320a3c2411ade00840168d5b05aa037414181411596358c0518d6700b6051c8494241804200b46ad82d501ba0a0c0a08acb1ac6028c6b3805b001a138427784e71ad635cc6b482f92389050605680a31ace00840168d5b01ba15946b68d6f09c213bc6b58d7302ee051c24487a115d2358c3be8d6102ae11646ab40a3814602b40a040a3805a356c0518d6b02e6008416a828301ba56ac38a420f89e211920b9c62d048105060a0805702e613941078d6882e7028c6b58021005a356c16a828301ba05cc1ee82418c5205dc6b9420f814635ac00691c52b56028c6b58021005a356c16a828301ba46446b9817705e618a46ae8f2d0f2a469c3fd872d08aa001c9094141814635ac2238021005a356c16a828301ba354c0a08623041e35cc0bb865312a611e47bf84eb1ade09046b190931d8240ba120c2830682544c3c891a722421cb44b480032425083e010802d1ab60b5406e820e828300840168d5b05aa03740a08d73041f13b41ee4141814635ac010802d1ab60b5414180dd02ee18a423c91d71ad2386c6ae8f2d234e4402051c447004200b46ad82d50506037400695bb1cea11cc26f8d730146357403b82f3019e015c6a9814110e649f20a0c1d9041e358a051c02d1ab6008414195bb1ae6111c73a80a31ac60be40a0820f1aa63a0c03a8d5503ae1052107c1db082905a62c78188828300b46ad806f09be11cc01082d50506037493e40a3805a356c119806f09be11cc01082d50506037493e84df08e600840168d5b05aa0a0c05182630f2a469c3969213000e05a2051c1d91aa6008406e833d2b6100b6010802d05ee35ccaed802d05de357417b8d73004203740518469018e35640a0828f1ae2358424784911ace35b46b2864f0761050623482f71ae603743508d71091e12446b38d6509da101401f89bf00c5031e01e828900c61cb48f4923a814700b417b8d73004256f463d80a31ace18fc3cf841b279244cc6b040a3805a0bdc6b980a3019a008406380c11ab256ac20440c785123564060c2351cb1028e6b2846f014600b4177802105fa030488d8aa91ab103066b2846f007e028c01682f71ae613b41778d5d00de0bd46b182d1004203041448d5907623582060c0dd2bd24962051c02d05ee35cc27682ef019a008406e86230c7209bc0608d6908ca359401f840508de028c75b40c19ae60bf424f868501462bac2378d651cb20b2455940a3851235646b08e591aca193c6b6402d80b2008406e800d014635ac8e28d6900e200b46b380c109ca1034147828902ee35646b08d731d7648848b5835305b2188c6b18d5303b21c7a016c0a31ad6016400684f3019e00b44a98d710c7e123c3cf40c1814635ac02c8021001a03046b784f5019e254c0bb8d73018e11a42048d591d76285446c40c7ab562322060d5ab09ca01c40518d6b00b2008406e80c11ae205dc6b982d9018e1c6c92c8623007a3aec6ac40c783ba358c41791008183008406e800d12a6033c27b8d730c4a0b648eb82bf1ac1028e01082fd014657546b840a38042028c058c63d1d2d028e0518d670042003413b8e6d1235028e31f82410c7e0034280891a8043357c0518d710182031c6b580211ab60ba431f8e188043031c6b58d5f0182016c006820f0042138c26e8d731ad20bb403c80ce80430d6410781411aba0b6c0378d61018e35ac06f8d5f0182016c058800d23aa479c4b8833d07ce35cc176875d019e00841f0927a87cf357c05881411aba0b6c0638d6b01be0d64037924c86b335846af9245242d083e0a08d5d04660b6c6b080c71ad6037c6af80c109b613fc2808d6f1ae6083c15fd57503b6354a107c06f0e9a48dc76e414182820a047714141818e35ac06f8d5f0182016c058800d1ac2083c941814109b613fc27c85011ab235bc6b48d73045a01c46ca82e3230a0d6412b420f9ac2031c6b580df1abe030402d80b1014635c40068d5d00de0b6c79691e7230a0afc10780cf09b613fc3a68d6f06b355d44c18d52841f01e410788d6857f357403780df05da0bac6b98d63242e5362107c6370c761a1446c41419d46357a063cd5f001a028c6b880c109e605046ad80c700b64a0c6ae8233091e149c4b081771ae602c4107878d0f163b72107c3112c1225c46ac833d057e3584226836a82830ba431f891a818f028c6b880c109e6123c1ac40c18162028c6b88d670182031c0bb8d730282083c1acc96107cd083e2488d65080a12446b2803f08d213b422987fb0e6e0d620a0c7d3014635c406380c11ace083c6b484651aca11bc6b380a31ae20304063820f1ad211946b2840502ee35cc27680b108a605048e8910f07e60c5c6b18d5705ce036c51244658922441a1f9cd670146031c0bb8d7309da35c406080b118f60a0488783111ab235846b182bf21fa149c24881571aca354c202834103b21d1a107cd670146031c0bb8d7309da02c420695ab08a61fcc3c5831705ce35741198edc828313b44679491046635641078d5c818f03046b380b1001a35ac0638d6907e6357403b928324f2356c23280571aa6))) (q (ReplayFast.packedGroup 6 0x22f20a0d635016300846a98d6303b2001406880b501520cf40a08d5b02e601bc03880091aba35a411e80b11aca530c6ac81771ad603c41208d5e82ef02a40378d5d047a01c46b48005016a530c6ac800900020cf40108d530a0a21446af80f302ee1cb43ac896882ef0a2400280d10176018caf08176848304e48c694f2816305cc0048001067a00846a981d9000a03440588d5f01e235ac23e8ec300c102c60b9806d1aaa01bc6ae8009067a00846a981d9000a02a400680b10686355c1e98139242a1d840c887d51b9902c605887f12bce08f400280b91d9228b412b40b18e5a39bc6b880b11d9105ce19e80211aa6076400280d1017220e48ea872d0ef247448e0824110a205cc6af8d65028e39bc1448d711ab227cc75d82579ace188c74242418042354c0ec800501a202a40068d6b068603c46ab8d5f23560f4c7298d552bee565a0b9c0211aa6076400280d110721cb405d80b5016602a463d850510a2357c0798d61069a05cc6ac803d0512578492c81779ace121c20e4173846a39aa0a0c33d0042354c6b181d9000a034405d8ef91e460a1c1418d591ae2357c0788d6b0157028c41c91d5237a1cb48f38003001e51b4030826b1aca11cc3118e931acd028e00280f11ad600846a980d100de00246ae81391e6644846b2873328d900860b98d5b0282095c0518005004203b46ab80d101560a046ac8d6106a2358c0e782e1107201bc6ae8cf704820f440bb4257800a581c010424182e6356c05582811ab2008415a8310815705cc6ad8141067a028c3e68005004203b46ab80ab06da472c6b181cf05c20eca055c1731ab6028c8d38141067a4a246ae8827000a00840768d5701e235ac0688cf71ab23c8c7a4960701560b8c6b18d730df6371c6b7417782e6356c0a0833d01461f34002802101da355c1b683b51ac6073c1d64173ab9e05060b981411ab505ce002802101da355c0b98d670aca35bc0e880f11ad613846b685ed090a418405180d102ee095c2308ae5174226f41204257960e2f14509824184b620e20bbc005004203b46ab80f11ad605cc6b38d6d0bda15948308d6f014603443118c2d1ad2190c12e826115a105ce05187f1000a008407680f11ad6034423984df1c6a52a422b8d731ad2188c70d8d5d05b644dc70881648283028c3f88005004203c46b580b918f6309c31189a70ac6359cb03925a814735b400280210146356c39680f11ad6034405a80b3015231ec2428bb728da35646b2917b046a0d5c73540a3902a1cb4002802101da355c0788d6b01a2028c14382811ae235646b08d6d090a17b454e946d0af200dc6b285451e66357480982db1ace137c89b8eb5242d028e002802101e235ac016c0d11ada121403340219abe00846ad8283005a359c2b18d6d01461cb4b008d71028235ac0a38adf1ac9050600280d1016a02cc0548c7b00ce53cc02f8abb1ab200dc23187d8814735b40a08485014635aa0a0c02d1ace15946b78d6d1abe00846ad800501a22ba440380a31ad613842f3850e8147209c0168d670aca35bc6b68d5f0042356c16a8283000a034405c80ef1aae07442f486431ad217142e184ef052a15fc6b984450d1a44ba016cd5f0042356c16a8283005a1cb43f891a72b56028c0b9826500261152051c0052bde03ca016cd5f0042356c141800501a235b423b80668043001405c8c7b029600846b38563134d00860a58d5f000a034405c80210e5a53ccae440218296357c00280d101721fc46b081572b5645ac07994a91ab235a414494f304fa188c22b90c509da35946b993932b6a19e46ae40058482358c0bb80051ad600840168d5303b65792016c0051ad605040518d67005a356c01080dd0aca35b46b784850bce2ba4785424182ee028c1378d6682ef05dc6ae8077000a35ac0518d6700b600840068241019e0bcc74b42418042028c6b380051ad6140474b4177800a35ac0a080a31ace00840168d5b05aa0a0c06e806f1e6e475431191e3028e3594207817714423a5a0bbc021005a356c2348ae8828f00fc23e95d2800b05040518d6700b600840168d5b05aa0a0c06e800d09e600140bb8953019e0bcc6ae806f028e475479b91e30c4639bc87d8d64828f00140518d6700b613cc006817712a6033c17c82be800b028c6b38021005a356c14180dd000a188c87d8d65007e051c9798800828f09040518d6709e6001431184670806051c6b48141094105c60e68d56800b051c6b480a31ace13cc006805b000a0afc6dc8d5d005a356c119814100420b5414180a91e5a1e343c587ff24320db4251857f02e21d3a002c1471ad201c40028021005a356c16a80dd028e35a403881411ae6028c6b384f305061d141ac8d710c462aec6b64005828200840168d5b05aa0a0c06e8257000a46d21accd730d42008215fcd6304df07640ee95b6848335cc0518d670042123cade41479ae605040518d67004200b46ad82d5050603740a38d6304821114234848f1ae22b2c301856503ba35ba120c623005a028c6b380211ae6051c6b181411ab60b5406e92c11aa6159438241478146359c279805b004200b46ad8283001a36e4b158d5d1ae2123c222862308ca3cb46b291a7007e1cb46c692128283028c6b3805b004200b46ad82d50506037400684db02822b2c6b18db91aba09046b5814704de35cc87d84e91aca) (q (ReplayFast.packedGroup 6 0x1c2430843b183660ec21d9c1a507652ace03594e4955314cca90418f83ce063a516c0eb2ae528961e3945694170e5ca2349ff882e4db24fec3bf27a127ee06e8ed8895716ac25543a98b620ea24fcc5ad284127ce2dc93de937b0ca49bc460b8e22182a4d3c0e71e0d261e24590408fb301443ec498381aa4af24b4c4f1220d258602b807503ce145248dc03d051a574a46cc1e91b7105a60f58101035e05a246bc599222d233e17986791f11232685884772b3904a609881290c3121ce17a827a90e307f46f748638b6a40ca42bc5ab214d214630a93ba8b871c2c2e14847846e5432417c12f086e1562400c5b120a51fe6296891f0b0e1fd608993e28fab13dc05147d38a12028c94847a787961bfa3cccdad0a4618123cac23b1dcd1e4608d819c8ebb13dc29345a38bba1a4c98a44b38b4612cc06785db8bb62e9a3a7c68d1cb5186e30b861b05651d1e2da85548e8b0eec38ac68d232919c61ae835f05ea53fa1b7cfd906de3fba31cc307251d170e2e187008c5b18b43388715165e2ac43a28639259e1b741b38b3916222c5c368825f063a4b6c51e874707aa1d368ad83448e8f2c5c36483a11636266c59547458cce2c8a1dac3b5064e419a38fc3bb0b86221a38dc39f29cd1c5659e86b98ae62cba338cb2f0ce215cc59e46858bb2221a13ec39f04f919c631c8657860e2ac2327c5d90a76416231cd135163918b62b88b2e8c534f84604462789be1ae2312c63d29a918462e986038d2e1bf22e1c70b07f60fe4a2986fe8a9f1f1440f93f506e9098627d8260897f13642d584bf09a514be27585e908a2562c2bc44f9a60a1c02052c7f30e5e1144052806089470a24297446589021166a5291e51539115e97f91891b79107607c83e88837070c02581c0882b078c11480b9079d102605980bd04510fce082931e87cf04040c443dd80964d1a1d9c10103be06221d8c0e7075b012c04b43718d060b3427e89e486b3195c7af42b180660ab415882f31d1d0d5e1ab828905023d6a1abcf5105063d3a1a6c2a5072a0b321a1d35512820ed40838ec906c50afe21c8df083e707cc62f42958a6641b4a978555025e049c23192e91ded09f6149837283e707cc948426f873a0702131c53d08c615aa12dc6eb0de20842120d07f20620dbc79d41f383e6090412d8c6284c3104425f425d8446181a12dc25b0b6230f212dc7090d2e1a6436789ff13fa2efc2e78509079a36b406742579ef60e22120c1f30d9a31b20f9c6cd0d9e1a3434a869313f62ef463089f90b9e1c2428483cd019e07cc61d85b10c0907ce366851b187506fe27884c5097505de03c84fb1bb105ce0f5917682e30c9ca24414d8cfe12fa0a0d4250cfd04e630b8668821718749e440b1823638742a740af886640e2055c2a50d0502a62578682814f03ac04a40a385f2382a016c101297100860cc87a6801b0e6c1fe400b8dd2510a004c0e31d410016010815d001200140768d5f05ae358c1698d5d05b235cc16a8d5b015e002cb01872c801700140768d5f0016359c00482d71ac60b546ad95e12bf9002e00482d71ac60b4c6ae82d91ae60b546ad95c521cd0026010800501a2002400580a306861384271800d1ade35cc6ad8acb1be9002e0168d5f0506002c6ad40a3804205346a9400b805a357c004800b2b5d00b6010800501da0572006c00d1ace13842718d6f1ae6191c709400d8042354c00284df09da13ac6b583431ae6042c6b7400b846a001405c82770016357c1478d7113e618f40f98d668017001405c800d01e2471c6b58d7309be191c6b34009801600b46ad80092b8a00846a9800501a202e413d917d1ab20a241468d5f1ae203c4076863f1ad6355c35c8d66801300846a980a302e2028c0108d5303b635bc005802d1ab600240558d5f2a060012051c00b005a356c00480211aa6001406891b5000600f48de8d59067a05ca004c0211aa6001406880b90152003463d806f00e201b40538001001235746b48d5500be08f41c28e0f0e5a48448bb87590b2604e4acf83df1f5500b6051800501a202c46af814107a206fc051800501a2017c016800102ed05060588d5f0146002c0a08177000a00846a981cd1aae0d0c0ed8d6f2b52002a016c0050042354c0e68d57005a0d0a0bbc0b11abe00847b98d52828300846a9800501a201bc03680a71aba35543cc918e8163028c00580211aa6001406880ed1aae07348c78d61067a0f84055806f00da5702055c0211aa600140768d57039a03447b240a3801600846a9800501a20a0c1408d5f1ab2358407880ed07c235ac6ab81cd014620e439683710006464a051c0211aa600140768d57039a01bc03695c30145002e0108d53000a034405d8d6303b2002c6af80f11ad602c46ad83411df20a1c7918d7101563562058c00b1abe02c46b1917b1ab200f400280211aa603c46b581d901a253746ae95f123c60dc2005c0b100160a2414181771ab208d46ad400b800a03440108d531ac6076400591d523ce47040a08d5b068209040078968828302c40a0803d1ab205ce11a8005017209d20a0c0211aa6358c0ec800501a246d4005c0b11ac600846a98005017201bc000800b1aba05046ac823702ee05cc39691a7048245ac6ad42418682098a0bbc00501720a0c13a8d5a82e70014068805e828302c40108d531ac60a240a08d5b0682) (ReplayFast.packedGroup 6 0x363448883db10663e123e9c1fd063e1b6c97a885f10d2091c3b887c50fc63e141bc83db00f61f4a3afc6f1022641b4536825b0c820e743af8829189205bc546482984b60e7408d8a988f0f199451b475f84b61bc4089906d073a14c43208a6d0dd61d7c1cf878702362a4c29687010b7a161c410886117c21b6a3c3c25b0de2044c8368c508ebf4784a448d6b0f8e1f243e288610eea208c3ed86db0db20f5414586af03e603842c3858b03a2139c2e2882910621cec3c0908b0406402c57b45318de2044c8368a6d04b619041ce8787184615d46248a8d02de14c4a4487c50fb60f541838af68a631e1c378811320da0e7412d8c230aea2a3408a811914da1ca43698b9d02960e7c1d193370c82096c1ce8c4913c62a340b786eb0e0216f4488831f033e01ec3af83db0fb61ec43e2881f0a611d7e37587010b7a0e7412d8a8d0c8231240b789af1f421f1c3e4886110461d7a4d7c2fd05260b2412391f30f5e1ee48a888690ebf161c357875e92230c7c3b9876f228a45448ef8531a3e6161c1bc8531045e26ba3c3c6f1022641b4320839d14da0c7c37585730aee29fc610811903fa05bc6b5839f07460e9438085bd1b1a0f6c4198f8512221dcc3b786af228a21848ef86d723e60de4145878690670bf42de839d14fe1904610816f063e01ec35485f310661ec43e291f328aa0de26c6c1fd0fb61f843b8881f106e3e142c485f31b0b03646c64d6ba91a0f5a5f0c65f15052f4635485f4959f1bc48364a6d82261bc48368ace8a53197c294472994da1ca42a28acf872a2b361ce825b0da6318a536c6f1072a0e743948113159a41b45364acd8de20e641ca839d0e5229d4367833d02261b4c12d86eb20da2f840fe8bd10dae2b3c0a48acd082a54ea567c33d072a0e643758acf0de20e641ca839d0e5229d435285f310761f8ca2d4bd18e52096c1ca86eb07320e743788a7517c207f419e886710d220dc3f1915907b60e7ca9d84f9177b16f435485f2959f16f427c4a758226299c5a4811b20da2f42394c3990e5229d4567811b16c12b3e1ce839914f129d61cc872902261bc44bdd06d180d1ca61d083210d9e0e6453a87c521ba539c39483d712f61f7497687bf0eb60d143c588bb85b6374a394c3210d9e0e843698acf068e1ca43df88690fba22ea567c1f5067a044c09a8acd86d6057a53ac3a10d9e1f6c42f88bb87aa1d7e35386d6850b1b3c1d083211e4a0cdc7ba87af0f721ec43dd91df10d21f6c90082850caa1d7a3eacb571c2629d212dc25b072a0e6437886eb0b9e1c0477881e309f11e4e5668acf1ace28aa338c307159d181603982c884b7160c1ca8641073a096c0c5814b0ce20cf42f286f10dd618142e787012522106477883cb1b5a0f6482b856d22220e7ca8b85010faa3d4c8e2868312a61a6c57486230c7643b45de82c9048e35ac3c991e11e320a0c45d47939dde03e46e6813d1b0a3b1c75e803b0506065c3c94dcd8ec644844188733259640946fa90169ad73fb47978ed520560b6c6e6498182de313c08d8b808c0b173c30247d3852635aa302c3950c820e7412d818b02961bac1cc86f10c0a36b430483d920ae15b488884f31be214fc0a5833d0e024a441e587d31b723d4c00c89530d0604cc34d8ae9000a18ec7198e17062e387ca4b4671872a26042e786709b4300c400f8132955319ac7cd46718ce21bc437586051b5a18241ec8e1d1c3615b2338c39d0de21bbc0a586711ae236845544d71802e008c7054aa9a0ce35c49484671829614cc55489551e2239840938e530c3219c2729c9071c4a4ba271ac1f31ee938b6a198ec09c4b103ca974e1d82ae182270dc4f30fa5359e0b7811b1acd38660b793c523ed37666ec877c971b2e34a458b489c2b43fc9d5856a8c5318a45b18c0f2b1e35ba709c11b17cd384659f8a5702362e3a707c0552025382e09981609c03173c9824df7891e3b926fac58109ce17026f8c6eb238a105c87f912f256a0a7c33f86910f3d1eae07083090f5608126ecd1c125d937460698e788c6f14cc48386370ad5373611992089b1b13748f84d4988d2018a0cec19d0ee61dbc8a291511a9135d60f1953a9ae71c046b8c4190faa3bc26b7ce1d123d35b68b893ae9ad70bf41644d6981aa02026b0c3a129cd19c636186708c830e741ca86411ac1354e5c18a5103fa2d8233ac6ef2bfe0d8a320c53b0de21bbc37585d915da429c3808d530796167427e8de10cea19042b74d61872a0e6437886eb0bb235848534d67a28e1e426b2d28b0ee5355629d85d91aa9358e5f1948b14e11906320869a9ac31c040f484f89abf0acc1644d5d8dc254942b54d5b85c20b747ec4d59a0da355e7308c3a9aab40d46f085689aa714ec2ec90a70e021b1c0f4936e99ef29e408d8c0698f72a0c5b58c3326a230aa636caa1171231cc63c935118b1318e5aa8be317de29c49a88bf48ebf539c1b992ed0ebe3cb21bdc5e106f530f6086818c9877049c09780349307072c4c147d581de1f521a1c32b068530b60e594b288cb00fc2324c2795ce5602604c3952a352f161cd938c977f01bca9a4bbd81de54425dbc0dd2a0d2e861cd8f3e9237121c48d475d81e21d7212ec51d04b921ae26f886a95d3191cb0d40bd817a5592572c6172a6d2b7e06e8f6c95ab034ca754acb8072543a55dc4f122fd182e2d8860a8c23)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa143c390e3269228ca3c3c787151a15d436d428582a2045418d8675004e0a1418f825b073a1bc437787d3114e1e1c5308f750d9a0a5454d47d382a2045418d91f70f7221a433a875f8aee4e4233ac15106360454320839d0de21bbc3af8813050a20a433a87d3089241b43e08a5d115620ce73087c1085e10dc093853118891f4e2998893112a1f4c52d46758a6647dc3d887db0f6e1dd437886ef22b2453c1cf8833136e26e45cf906d0cea1552419c7c1187120a60a881150636204c8fb87b70eea1d7c320839d1066453c4144833822a05443af839d26922a3a414c6eb269247dc3d887db0f6e20dc54581fd22b20c1490548138ebe054408a839926922fec60387c1073230023e9d52f2a461acc2aa840f137a50ca3c1c52d27691d7e0a8831b063e045412d8641073a1bac54c8c2b18be05bc8fb87af22a2477c1ba839f0e0216f42c3852d18a21f0461f431b872a096c18d8bee8e530c1c901431b872a0c6c566471b881e50ca18dc39507320c6c5ea46b38a6641b4a978c3b081e155218dc395073a054408a86f10dde1acc18d857714d21f04535431b91122234299906d024e04bc2aa871b10be1ec419b831b063a3bac52b95232a5e104ca1985310f82311238dc889111a1b6487086cd14ae0a5453946b382a204540fe86b30e360f6c91387db0d6238da38dc6a703fa1b6c433883717a11ace1ca857717b21f045ed4639834601ec1bbc127072a1bbca0c87d9187609141644151822a096c320839507321bc437786eb02a20ddc5a98b4916a218e45a7853320da1554359857716961f045a646b383fa1c6c1eb929d0fc22cfc41b86b32a451c6e48b8913073e19d459f90e110ce1c0441b86b38b7a4dfa31cc1fd0ae608c441a937f102616f43f193d68be303fc2b4437784b62e0c12d8641073a0e641bb85f10d662d9c2bb86388d671f045b745f182a219041cc837716be07f412d811516e61d7c41a85f50d4a1f4a1bbc6eb073204540a8837703fa17c233ac12f0a6654bc729840f0d8635b461d45f187322d821bbc16f22ca1dcc3b787770eea203c8ef883b0fc208c41bb8b5d0be216f4a918b410e361c022f8c5f10aee4fca1bbc3d707b60c161cf8bbd0e0108c62b9891e82a3096c1ce8a4f02a215dc2b98a4714961f04524415182a2217c8dd86da82a31bbc3788399073a04541ca8a430c8229340a8887d1102203448f8a4b0a6641b4a978127025e15542078531171105465228a290da629041b586cf0742438442f885d10d220343dd87e3123e51ec1ea8a4b04fe14cc8368fb5024704bc81e41158cea08c4089814b266e19d40a58395073a19040a8825b0da61c4c08a8b65073229b439486b30dd6048c31c4151831a043c0188150824705bc75280f7027a1d6c890803b230e1ccc0918783060a0ddc5ac430582de0c141bb8b68860b05bc182806106ef19941bb430581be0c14438478380762ae45618e7100be037c43846b3822a096c369871316ca0e741cc8a45148e293c32f87d28c732d7c5be8a4d16ce2b040fe86650fa508c633a871304b619041ce8115073229b437582310ebe2e0c0a5857316ba292c55f8783073e1bfc38086870c7214ac35986af105215ac9508865088e2de441f865d0c5d18e62de81fd02de161c31c8824905314ac35792a10dae19745bc478383fa05bc1eb87db0fba1f1443083750d6224ea3afcb7d0ae62dca118c71304b60454320839d04622dd4527875f16f908c6389839d022a0e64414823116ba1e0c52548298c820e7408a839916be29343c1c1fd23761f4a118c1130cea052c1ce811507321d7c5228231022a46ea3afc6750296045453686eb02de46ec1bbc52d0db6217c3e2881f0b0e3e0c2de849f0e0244441cf837705261a0c5c44675822a1ca41ce8a410e262d0c1cc825b16822d140fe85730fa6198455a4151987a062c98580cb03d605440f4867508cd14c697480350c3e241a08ac115073a0e64298854519ed14c6298871382262b3a298c399180e045608a81130de241b408d8af90c82096c0898a6d0de241b408a811b18a2046462581fd0dd605bc6b5839f07460e9438085bd084b3634481427d8d9a197436b412183fa240a08ac39d0de2044c8368a8f04b60e7454c839d14720454320839d1529045608e811508d20484330852d0ae61b6c42f8867101a207c41b85490b0a17bc26e8d8a8243044c369825b073a0e541cc86eb0b7a1c04090836b09f210540a4815e8243044c1ce85bd0ae6052c9868461024208c699b87d28243197454f4115873a045408d8641152a045408d811d022e1d7c298825b0de2044c8368a6d063e1b4c29681210db64bd442f87c5101a45b42a48829084a08c4419839d18da1bac34686ff04fa552a118c6db10d21f8c433883710be1bac366885504621c4c3c18fc928c20932419c39d153d20a61ce8f388243197c1ce866114610456378811320da0e7408a8a7f0cbe1d7c29886db10d21f8c433883710be1f14536831f25ea011c1ce86f1022641b408a8a7f10520e7ca44837307aa03e411782d3024239f43a848298dd63f223e9c6db10ce20dc3758965293e17c208ac75f0a621904378811320da1bac0fe81151842197c36d896510ce0e7c41b93b2822b14c4536875f03fa045408c86f1022641b4375816f1ad60e7c1d183a50fa6197c4da87010b7a) (q (ReplayFast.packedGroup 6 0x1efc3ee915e8523153437586ef0de20e540a881f3075619041488bdf189a2bd40fe86eb27c20c145d742918a9a0eac0fe86410dd60e540c6811b27c2153c9058fdb0f621f6c14883d68a9f2e4456c830725b51536320825b073a1bac37786f1072a05440f983ab031a15346308be915fe2a4c6248fdb0f5e1eeca8593e11771153637586ef0de207cc5f786eb0a9a2a3454d852d0a9e4f8453091f7146e1ebc3dd950a8a9f229418f811d022e4f8453086d1074228dca8587bd0f7e1ec43e288550fba4d6486e86150c261c643ce923b07a91536375816f0a9a314c9f08bb1292a1f1c57b87bf2a1515360b7852d0236359c7ed81f70f5e1edc8a8877510223e0c2c3900b0a9a139c0228d690b8a209c39c43ab831a054408a825b0c820e741ca83990de21bbc37583ab17a6302c53b8c1502de07cc6028fdb023614b43d787b722a21dd44088f832016153424f807b0846135c5ff43ab8c820e646068399022a306c1d586eb0dde1bc41ca815103e60e6460343ab87320e740c6839507562f5453c816f1ace3f6c2f493ef0f5d0eae0c68151022a19041ce839507320eac2a78b1f02de29f22a7c6eb07320e743208151031a1bc41ca854f022a0eac0b78a788a9f4f8438943ab8a8a1bc437583ab0f7a153c9f08629163d153e2968713063e35bc08d811d022e153c53d8a59111e26a43688821145e210c12f8615002b184c00a471394ce29d45c68675918a247a2a7c5bd1ade046c3808a7b14b20e7c3689163145d0eae29687c5101a207c48f858714ea16f41d59488831b0e645b0839502a2063412d86410cea153a0f9c1f30dbd19d6375867527c22ad45618ac1156e07f40b786648ceb1bac9f0871283e74f8429984491aba07cca0c86748e270c1c5aa87130fb60f6c1ea81fd07422d12389c7c50e262df45a2816f1ac11c4e18381fd07b61f743df87128e2b1ab49e985f28e272d1ca858b868ceb1234a19454f872a0e74521815114a606343758a29060e4f8452083778742428ca854305874236a4a8541f38a661d7a0c6c1151715054637581f302a216f418286fc82a304540c6839503e62d5c0a88641170205bc1cc8b6304b62e140fe83770a9e360a31bc1eb03150dde375839f0dfe0c163468b8883f71f1c3e4880f0eea208c48f87910bd226a20f9c399022a06340f98b1f02a21904607816f0dd607ec1cf94890f92307434686fd1cb616f424f8fbe83f71bfc3468c1c83e7096c08a818d02a20e5437881fb0c6e14cc1828bf1131226340fe81f3172a22c496b87b705fa1dd40d1906d00f60ddc2aa41f3831a04541ca83050c6e26244c681f2860b18dc0fd825b022a19040c68151060a28145078c6502de19c40f98bc88ce322c48aa8d608c6f07ec12d81150c8206340a8839517ea1bac8fb87af0f6e45448ef8775063605bc632830583fa47dc3d887db0f6e20dc375920b060a0f5a18dd48924c20e7c6328b6d276907ee12d8115073a19040c68151072a1bc43758113023607e40fe87130faa26046b5839f0dfe1a3462e41f9a0da31520c6c15104b60e6437886eb063619c40c681f903f618dc089811b20da3144378839904b6054418d8671031a1bac0fc81fb0c6e044c836811b02de07f46b5839f0e2a316231bc16f0f0d07ee0b781fb23ee1ebc3db915123be1dd4a449165073e304436f85e91352161c2958c07089235744c8919483f3063433881510636096c320839d072a0e6437886ef0dd619d40fc81fb8226046c4bd41f9982205bc8b78d6f23ee1ebc3db91df0eea20dca449165073e07e40fd86371f922fda31bd10d0dbe14cc8368d5d2a4a18dca7e863f187a3c2233ac31b02a206340b7867104b619d43c3c787228e49823c3c16f0dd64f848fb87af23be35845e1467582a219c412d86f10226046c8368c510de2044c836867102a2046c18d818d02de1bac0fe93e10cca2eca0c6c15104b60e541cc86eb0cea2f545f7916f03fa2f640c68ada8ebf1b84a9285688ceb0e541cc8bd504b60e545f786eb221a05448b783950de207f456d89030fc220dc5ec8bf30ae2143430b8be30be6241ca9285bd299519c61ca8b5507322d841cc839d04b60544375831b02de354c33293e1168d19961d087c31ac10c6e3208399181a096c37586f1072a19040a88b7f27c2317c0fe8beb16022eec18392db24164df46254291874219c20a8c39d022a2a8c37593e102a107ce37886ef05290636183850d1bdd05461ce825b15320e7408a8aa30dd60e641ce8a7922de1b7c3298a39073a0e545388a6307420e7454183070a1a47d41ea82930fbe2a84aa587252a81045612d839d073204540a8831b0cea07cc0c68a77052228ba0c6c67502a20c6c08a875f03190a16299828485230a44871418d83e619d418d8151022a096c320839d072a0e64605816f031a1994570418d933e302c5028469063e1b4c37886ef0dd606343c38b7b052a2e5c3e9c6cf1ee91e1e18f86eb23ee1e1c3d786af22a2477c3e9418d98261b34369818d0f0f4d148fb418d88d22dec299906d0aaa049c0c6871b0ad6549423b8f348e37103c1bd8466850b1554a97871b2a4507ce33a815106360c7c08a86410dd647dc3d7915123be0a143af87871eea1abc0f9816f0fa74edc1ba47878cbe19d23afd1f70f7221a43af428582a2045418d91f70f7221a433a825b073a) (ReplayFast.packedGroup 6 0x62a00bce9f11de234400b89c51d3e398400b8025004e008c6f18942804726cc4dd83d9004a24749a78893042e0e6c870885f103e203401385bd28fa26dc3fc85b91361005ea3e8e9f004600941b28a051cc2005c49b8925121a24ac2b990e110be219c406883704621524089842300b6015c46340179436008c0128365002e3a7c50283ed2a3a030c4ed89cb0ae64d3c44f43ed929a251c2b9934f0b72220a061ce9f002e008c0128365140a217c40680c311120fb43678956818728140128057018616e410b89c702ba044c118488992e625b42b9934f0b7222221f6c85f103e1ec40128f77140a016c02b91f7022605742b581f5042e14ac8fd945d1131008e730802500ae263c10b8d70802f39844c6802500ae008c00b870b15ce264c09983ed02b9264e02b898d1ae1030e061802328fa0624012805b00ae51d4898498d804a1c2c1cd8ae70de5230e2d4908e91830e5c4f040c5a34e1cb490940b589be114202cc57f02e900964688025002e23044618253131a0d9c06280b500b20c5c554498d9186016c02c80570ada269476086c50ca21bec1b147d3863a1f4a4b1c39d01260b3a463c15d20861252461c98d1185231638486fe91870dac460c9631326281446188c1118e016c02c80570ada263c46285bd03ea044c492856b21da2534367831d11623dd43db8653106e126c28285f29327030c05a8057118a058c096822892c739844b148c391824b3c4f7805702c62314096858317ad230696788c3126e2304502854512c523064c9857300b6015c2b688c50b7a044c460499383ea263a461c0571186044c0b0496380ae264a461c8c3259e151402d805900ae0f642de899902c635c40fa8219140a15ac876896311621edc3d88837257126661ec93490b9e28124c9c99f02c5231e463898f80ae058a463d2cf138a015c4c989b3118e26ec48e935302c1231e4c7802712863a7c96789c5132607d446189bb123a438443487e31ce60f6c12382fd118d264e0fa80271332250c4c988c4933f08646b8499980b654ba4c9c113259e271436788c3123a0c747ba92d7051e509a463c059118d263e02b805921da016c2e790869187230c4c689ab0cc23ddc4c7805b28fa26641ec85cf140a39844c985730db6217c433880d106e1524a4085ee931b3a7c47749898c2e1a34328498180a64f0a4bdc2a520be0e3435f86c30de61bdc7e149178d8e0e1ca7c471f87260eec9d1871e922751442e14911a07e51fc86348c580ae0582455c39f0b85229e1d091631e6209f2452c8a5032e065472248a5800a064c6d948958d3e1aac83c488d802a0b1a440c075253121f600a82ce90db4c541e747e78fce10a2421c1cd03b23e0241ec06b00e2366a12bc25722ed1e4e07b879290770e541c448358b5e1572414c405105120ce2028e3b0fe520a627691d2902730ec2ac442b8a8e0124215480f809251ba3eac19123651f1e384945e8a83150c2a047c3a54214f498845418a8200d23dfc0411db51e4e0ec93d48f0f113c066819c8f0704146da475f8e1235ca267c4cf1e0d1d3605584fd1f851c4e02682528c83187c151867e87230e5415282ca84af095c1c8463989fa523a314c06d25b117160f4838326dd161e239910a8a9f02dc06585268a9b187430f8c3a89573854a66814b0c3a25dc33f838127cd109636592f6875738b488843a58a7615a218dd0d50d4241ba182c6ff28a61c02148c1bd038e16b4a1e425b885a12aa0fcd12325d907ce03782d323a906760788526831b21b494294a882db1c2c1dd800c82a3165c77e8e570aad04660b38d6a822b0cac9514015802a0e7408a8aa304b604543208015075606340a8839502322fc4378816d18aa067408981f8833b31940b78a0f0ce206745e4416d98ca05bc375854502363f6c3d787b722a2477c3ba831a823304543208015075606341ca81fd023207cc0b689a1160507ce1ca81f302de005408c854504b60e7463141f3831a04641d581fd022a190400a83950dd61e443b9876f0eea45148a887e107ae0e7c3c1816d9fb62fb208cc11902da0e5400a8115131a14cc0c681510de241b42aa81f3063a2e54419828483e71bc483681130a6615541ca8015022a26344c483ab03fa06340a8819d066e2e543db92d70eea0bf431c416d8de2054400a83ab03fa0454320818d063e05b46378a03160606745e086d104be0e84314419d8a660a1483688330aa905b60c683ab02de07f437886eb1ad60e7c38085bd26fa067208cc3ab03fa04543208015031a0e543758c4f17ce2bf40b78d6b073e0e941d18424802b0eac0c6815104b619041ce839507321bc437786eb03e61534148830503fa153c88686df0ca6161c5f28ad712ea4f845c7831d0da2097c314839f0dfe1714343816d1206097c368831d0fb61f743d887bf107a22c49ac86310232092400a46298e9a0f5a2e2c39f2a761bfc380818b29aa16f4779819d02ae449c77081191d323c54ab6918d139d161e3758395073a19040a8818d07561bbc37881f30a9a0a4418293e103fa05bc6b583a3074a0e7c3328793084b1c042de819d023210922a7c11b03fa153c3db87751022068c48f857113b1153e08d93e126750c161d5839d0dd60e540a893e114c628e454f830514e10a461d58641073a1bac1ca8151052229bc54b8a3527c2297c182c3a12a16))) (q (ReplayFast.packedGroup 6 0x12da525cec91495296604584d494af2664113839907f9294e0268051038d293e2ec8de6949b14fc0a7856a9487198432a8a43160d292e13b82e9058d292605c80cd0a4905067648140948f02ec0658228879b0f342ea8700948b450ca0e4a438ae62bea520c435097d0f2e1e580ce92570054166455daa3e24aa218c5b50aba155c2aa84311aad15762da853706e6355c21c855c946f0b1c38982ca8f8f07c406742118c221f1c1084a3591d2140c8ae47ed8a060bb4067405786ca015a051c2230145084638482110a2a1fb23afc7090ebd23061e288c09467140c4d94a318d321a5c06745c3877a170a514ca0f0da628a47ea4a2f88c254ba514c6532a12286e23091dc941f19845854a0b872a51da502c3b7133d276e29693e923ed183e2d8860e896b12d433e49c3873a070e04985b903850da62dc83688d1f1a3c34880ce92170b2c88c8712855f0c9c0f781eb055e0d8a431d30b06c51996485858a8b870d942e14295a7b61bfa05ec295017a1b2c60f8b230b6a44a214acbfb0cca02f4383886305291fb6aa780ce8ccb30cc3328295017a30c45918863054a0e542a1870927120d646178c2b140a1b34123920305fa38f2332c9db15050a565fd89db0fda02f45ec8a83185607f414a8ba30cca059c0b794d318510a564e180bd052a16d460f42958d960a1614a82848ebf1d7c37e48638d96307c4318b22940b30cc5b585cd1745280e05c910493df1a3438249e382f226624f0c5e1019d14e62db90a50aae14e49d646038bc2180a4edd1570179273e12387448c2739cc36782470c26489a4e5d3591162271e12389c582261d124e0d419087d1f1e1e587c6937b1d7c9c24881895e1d3a3a2ce3926ba258a309c2fd12c50c961ce832483f74ac416340bd83f602f430988810e8a30c2440c0270c2730944408613110207ec05e8c1f138226f461949c18e16266c3398fd51a9526f66158b6b1e724d22440c1fb280202f200bc0171101244e00b89128e3f005c38f475f802e1d7a409c01710251f0e00b87c28a9b005c2a646b3802e1aca298c0170a611f6600b87d8860b005c1824129802e04a2259c0170965236600b88d88b87005c2e14295802e0a520bbc01702ed0fce00b83f28c33005c30c49bb802e47124dcc0171cd526de00b94c28223005c08840a3802e028a4dac0171e0926ce00b8d289363005c68b49af802e50b24d5c01725d5269600b955c9343005c77d499f802e4ea24ccc01728c9264e00b9450931f005c8e1498d802e514a4bdc017141525ce00b931a92db005ca1d4957802e4efa1dbc017076d253600b93f8928f005c9744511802e14424a1c017274124de00b93869257005c95448e5802e2392492c0172505247600b8dda921b005c6dc47fd802e1ff247ac0171c1923be00b8f52841b005c10648d1802e3d02463c0171d4d226600b909290a3005c84a4791802e4a6a067c017019d145600b8514806b005c01a4373802e437a05ecc2517f6214444c80bd0e0e07ec6158a8316d63ce40fe83730ee61e440d18b2302ce01ec1ca8c3107224e2c17e92db17450dce8a288b106e522ae2d8889e9133226405e489f802e227a44cc7070d9207ec59190330b62307a428c0bd0d9207ec383899b183d02f605e8c7b0fdb307c2e79291002e16c442840bd817a16e460f40bd817a07ec60f903b072e30cc3098c2b185214b43f6485587da3f0a05ec01703f614241e483c70e12173c9a192910f32266c05e93f911ea13f4349821f16751e6694885cf0e12106427b879890a3270c3af47ed9646024c618904b054a43849c48ba28e4f0f5414982fd11c119c62ec88e883f7307c0fd864f186118be10c94de8c2b16e404492b68c2749fc61543758566543417886fe86d30e740499413038a127c97c43238c2e3c5a0fdcc251646184c19187070d92307c1cc90f510022f6400b8c2913862dac79c8a8318560c7c0b781fb06ea0da445546138646307c5ec8b2318521b2438390f50e0e2fec79c8b6b150605bc3388373a7c22e8a191cfd5002e0c8c60f8bd9138630cc591839916d60c7c1b98ba3077a0d942e1437396d61b3c7ba811326563ce2191cc25064630c2192c09305990c8e60f8c2917b230cc5fd8323185e1a344638b231faa1d3c24f852d064a16f42c292f110410c963468705073e2dac18f83730db50c8e6148bd9186614b44e086550d9a0c9446387270daa044c42f8b23101a207c19185490d1201246c585850b1616f40b3816f0dfa2a0c37486eb01260712192cc330d9a2f6461489c10d0e2c8c468832324fe2262191c6cd0a5a1c9c36a885f10ca1f14406883f0a92012419186b50c2a184c21488510fda03e491b837506f20e8c14b432390aa18bc1928323080a4eea468cbd918520e7c5b5831f0dae0dce42f88690f8a1f8c1ba837307aa05bc14982fd11c22a0a463d27f252230aa44fc5cf0ebe4a4244cc5091855224e1ca897a91131bec33f4767854a4dd405545a78b4e0e1479045a7895e1bec34040a9a0b2460436085ab095e02a464d85a08a83005c2a094c700690c562d383148b971b1c1f6c0170ecd0c5600b85cb062a1d7c1f648838bb20e922a1c68d29310fb62e5925287b30f1c34a86fe84631a3437e40c38bb24cc202dc5ab095e41642d090f10a86061a02bc3bd1c09009e3368e26804b0d3ca6e4023870a) (q (ReplayFast.packedGroup 6 0x31145958a2917b21c2c5e9830d076e3e54346889d2a762e325eccbd916560e644e885c297cb0e6471585c297b32bc45958be5188a0e643858b7117ce2f64a958bdb13a22a1c5d48c392a3a05bc42f91db0f8a0e7c7d0953b167e0a4c4cc82c6964f26645934be78e160eec5c78c4497cb2f94578454b8aea152a5f2d291165650043698509188a0f043468693113a19aca6a8be193323e6a5c7cc090e012c9e11083fc918b1a34948474d8d1a23121dbce3d069a2e84039808d13c60edc3a686c307da05f482f48c3854a32f45938b5d0036007c4618bdf0d862e3c82f4bdf81561d3425b4bd9987e2a1c9a88c3493c70a943b39235141613f44f14bd78cc22ac25e9c21700192f4666c828119d92f2617c83fc978f41144bb4bc180ea01e42d04a4b872e4e22136c26d149528160258a04977b16a45a885d9149e4dcc4a29316977314cc4094bb584e20d8a0b8c18f02e12e161de915d06ca052c8b98bf9289651cc2b541318b6e006c09893ac876b0d941da48f98c062e122a5c11b11f2152c36a4bb18baa033a448c8911ba11eae16b83d30f552ebe29f940e97571bc41674b27997a013c1a64b21964e15d4590426d9d9209b40fd4a0596860eb405c82b290c7218c6d242a7854e28125d2d39907c20e225d1c911173f125c05e437185460dc25cec51109b11ae659e86b916692e6e288849a914701dc03980b3017e228a45ccf9b11712e5e524844e888b111451086808f3f02f47a1879f15b202f25cad0db261615a2381c4f709ea1c0a5c8c4a9019d2e3e89581888c43446431045c7aa9227bc34685c6971b1a5434980ce970b27844d04319809a0c625c0c24506e92df638583bf28bd2dd62b986cd16e92dee25785ab1e42168436086f51d292de663a8aa303fa306a5bac307244d2db6384868d2a9608c4462829f16d92dce4a69112861f16c4187889e96df400434d49d58d0619f434a89d494b7296c3414b6d8baa0f3a5b5c2f116cf19fc340861d096d2d960c581e903d61c022f8c9d91c050fce01a83f30be12d8e2588b5f8d2619f25aeccbd00960d32189c03d06252d662e78bfc85630fb41588034896b2b8403b83ed096a00d25abd1110d052d4e2868d8a94e717646aa88830dd229cc27c4b518b5235521c7c38f169a0f9a5a7c6170cfe43943254b4d871207a41c74b4ba67a135a5a4c61d05630ac458f4b45aac2557cab14b4399520b1a5a0c68315ce19f259fc69327d92c7e2568682963310bc22e8498960f4c3c7404aff8502406a56ccaff09122b62237cd9908de365c0028b07032a38a2583ce3f08de390257fcad90902121485d429180621102005c00b05220ff256ccad908fa120c8694afb80aa10fa57bcff308e63fda573c2f305592b8633f868100f20fb256cd0c1090e42da56bcad705020a0c7d74ad79fd60a247cc4acf80a61102533c43b11911ea606e82d506121ea48f191e728d1299601d80390009273e06d8204922342bc48849af890211dc6fe82891f79186630c848708fa42124b2ca6712c90c6e18d90d720ee1a8c8694965a13211cc846495d85da1a6a30cd0990906420a2add2510c3226ba072c55b12ba2b5c2ad8bc7139e29945cd8b8926a22ed42da80e50aee1f045d240e5a6a22ed40fe895f141e1b6c4b2886710d220dc3f185f526fe0f6c27080e503ba0b5c914873b26fa2b3a56bc55b1755273e4e7855b12b9273e2ad8b190ab62eac5e39157176a15cc5cd8a0f17121b6c560930910d21adc08987e3139e4bd2567c6db10be1dc49778f45034524d69b18bb28ab7156c59d491f80ee01cc49a455b97120c7448f855b0d9e283c7ba8acf1542046c62c4acf8d9e283c5c4831d1eea044c769455b923e156c3678a0f0dae217c3d88acf1711156e56b86cf141e1b5c42f87b10ab52b5e48f86cf141e1b5c42f87b117122b3c3678a0f0dae217c3d88b891162044c48f801520f62a2462086cf1806283c36b885f1712173412387b11162044c48f86d324060bf416789a728552b3e544948b186d247e3678a0f18321b5c42f88690f621f8c62289cb17110da648f854902260da2566c2470b992b0e06f8060865b0e5419682a1071e44ac1f34ac1873a024c993455b92aa156c5c44abf859a4cbc167421f9cee25b410f49e18bc6278255ac0e327290f0e0698ab4855f0f0c15747bf81b21efa453c6cd114d2a6e2708a9a957313ecb14466f88d219ba54bc0e3152d189e06d8626804707a4011462f8b6618ba3b3c3950ecd0f3638483cc907b01b441e437186e219fa55bc4ed197d26d603989b4944b03245124ab5808a529a0ebc1d7299112ce29d84b2894700f42514aa981c257ca004c1d100112a6e0e88dc685330a0414c466f890e19ba54bc4df21012a4e07794bc936349244d8499fa746267a546c4131517014c22147fd87920f1c3fe438b87920e2c3804a839f2a17844c9489587760a5218dc89506350da6211836886330b0418c43e3884a31121d4c5cf0a120f8c30342258e2208941d44a7f958615cc55f4a7d844a0592436c4f509ee21b253dc50920324a4253bd35114c529d694994ec94e707b43804a6f8d9e1b345e54a6da3e64d645c94a6b819e3a0c2f1856894d34d049c98498940b0e4c50248fd8d9616bc47e4a67890e11e48444a6181d64d3252fc5b3113d05c60b8836294bb03a41d64a5b8d26) (ReplayFast.packedGroup 6 0x36fc0778f5d01e23fc401c8481153a1cbc39d80eb010336fc01c80d1010103c60788fdf05b203ac6df803900d603bc7ae80d119be24fc7f984ed1ff211dc54e872d0e5e1cd43f888390e761eb40e881cb039a3fec7878eb3177a3e4403e81f71c0e0c225dec0ef02ca041c059856108a2100c3ec493f891603c47ef82d901d636fc01c806b01de3d7466f8c650aca3acc49f84e91fea130487c85c90a3d24fe0e6840f01a202cc8da893f1c0e03d461d8bbc98cb03bc7ae8ff901e23f7c16c80eb1b7e01ac06880b71ff617a427781d123321d2c0c881950afe2e547874c638e0e4e1497e86fe8ef31de406e85ed060e0812630cc9d0de531763648707133531560e28293265122d618f86db1cc64bd445a8868838747dc3d791df063e0e74192896305260bf41bc920b02ce07d40e14b07874204624d2c39d059e0b1c04689a4908f258c42388e0938b0f04a9d48938b5a060444948b5848e1f8c4e247278dd20e7404395692b3d046608c811323ee1ebc3d891df0fb61c9c6fd41198b72024c1ce8e39038a07d408c45418e162e3a10fc5110a82087a347c8b50d1d28fe38686071c4e28fc62992ce94cf299c05e4ad9960e2b62629c1570ad92ffe80d828320dd2c4e31e82f71d7528fe772910d0a7a055c2b449418b3253323e3c4f50f8d16062c081d686b728fc58942abaa7e0e4c4a082ab064e2ffc1b2835a97bf2d345ef46578cae2c725dac6c51769313e5328060936f1b1c88c810d136d1fae06d806684ff0b5413f8f9288d711ac39e87eb080a10a2626c0ff08261f62624ca3d166a07f458e4c4180aa013c55f49e38e160eec4f18b8e987b417c36180aa9877157c88c4c3790de4ffc2524c33809a3aac2fd4c31817202dc1e7486f89ba21ba617d1571da63c1a1c1c3831af530ae3ac87f109d650c46bf4c29807e0184ab380db1ec1309626186f29847078c0f293309843047c175920e983f0a7c1664c1d819a498a164d4dd229a0b22148c01b052115664bb84b686e70dcc2ac4c1585d64652609c87329aa4652607c4f716dd302e1959148980b3fcc2758ffa96df2dbc9c248a5914a3c044528d9d1c5d300ea1a942523292ffe76494350711272628089c897fb44641224bfb82362e225fcc6c90e0e43d25fbc32b25c51ace2d786b2977b015401a484f909e3aec17b919496630e549c54a3f9662046c51f4b4b811603ca258cb4b0a3d116e258842f08b510fe767843f0ab104ae1cd821702552e461938b41072a4e5c1e2829496f718741d54245848a2d0a5a0c327078a3eca565cf571f9d17762ee80ce934b0a8c1fd497b8a7a00d2489c6bf21e9234621a849482ff05fc4bd460580ee1812092c3970b7204923fac7b10f8a1fd23b5c5b9011e4ab22a0c5b9011e4a9a256c4ad006912a690e8aca894f16e41cb84a726ae2e42092c12b024a2ef2253c18116f50fee2d6940d0a81082e256842d0c3a4f320e0c3fb0416086c1cd870b21de1dac489412582fa04940e043fba73605ac1fd44018bba129a1fdc5b907361c2c9cd86f307f6100487790f105d60f044688bf7005e04945a084a91349234638590ef227e1dac4684bf18b72248c1cd870b22521afc51990ef21ee024c71c94fb02022fdc5f883fc97ef50f474a86fb20b128ce385839b07764fec9cb888714661bfa5f8c7010dfe07ac176879122ee166426a4bd9969a1f624f1c9e307212ef6747867f055600d2095c12b27c92e462579406969f19fc33e94bb17212d3601992d092f7190425a47f5a3ee1fd4a4445318a6225ea58fc25100851dae5c6876a8ffb5524a6e8ae48d030e54152834d0122022c2d380731286267c5a687fd171a12a4340459581221102298c2ab133d12ae3468b4e8797185c346954908c21652054c4af01561d9c36080a8843b00c40c44115988a2dc410e8a87079630fc0218c0126a230d45de8c390a661b2c5b88a8703fa274459588c317b65164089907b20da54b4a9186e91cae103c1bd84ab022a119c21b8530843b010c10e865301ca1b4c896865f0c2e1a349dc80bc843b010c6008a87079630fc5d480e526a230d40fe821d07422f6c4618b2a87972dc45ec8c4514521c2454389d10796160c61a854b163e02f25eccb7100862a1c0728ba90da62f64462912d0fa52f66089811b12aa30d25d0c66116012db612f8b8696c707f44818af8940b281455f46318d1218c21e5c3cd171a1bf437f85d307952c7e2e7825c9573150c5b64a578b7a0e7c4f744ab8d1a08c472d84ab0dfd27267838494936b1b249e444db8506136a422c61d16c51a2e3608ab88b4f187458f44ab89f612aa2c3c0b314ad15065e085408153169c05444db89be161a063c0dd018d0ede07489b4808728a45ec805714522f6459583b70086211418684db0d1a1a5c34544db96560edc1dd884500860c341e0889d09b521165148bd907362cac19c83b700860f045d084db971a3112021ca2917b22cac1db8bf10e16010c5d083c10dfa136c5f6868b87760f041cd899300e63daa26dc8b52a722662021c70b14522f6459583b707762fc44e483e1077e0f040c886d30cd621cc44e8fb71ffa3df44cc8c4509b6427417186fd09f61e4427f8681213252fc15c80e30d163794422804324b92fc61db8a2917b22cac1cd83391742264c5f6c5e126292fa63858b3e97cf071c080943c876f)))) (q (q (ReplayFast.packedGroup 6 0x3aca1aac86b008a20ca111c7c108d23fdc2a2848d1fe2460c01f956721fe1cbc7fa87e904450c4e2348ff903e63fdc2a280011ffa254c09687c1075a36fc24d845d1aae0c4c40c873315a90c4e66f85790af6179c08a8c3b1ff5090eab38407196d07ce0f9851f04860c4c7fa84691fe2101c2a28449099a36fc02284270fde1cdc56a431383e60c0e00082f2848707cc000824305e713c42924243848611a40f98001130e3fcc7fc85451fea0bcc7fd84f50a490bce206852f029a3d741d88dbe855b562c2bd42438a3e07ce00081f31fe613cc9c74223880e109a102d2ed1e1d07ce7fc89e703ab132c2608dbf1fea053623b8109881a13944df8ad481e30bcc7ec40ed8d3e3ffa040c8cd17b1002627184e11ffe26347fd4001932e36fc0748fdf00023fec0408f5d03a203c47fb85eb01da13840048c9d01a202dc0a68fd902120af470387eb0f561cb43998fef0efe0e0c1028f0f060618a20a6c1d10bd613845df81f30efe478c10283070fd504264cb8dbf01d23f7c0008ffb01023d740e880f11fee17ac27080090d861b1406880b919be090c156891707023c3c7f7806d07a6465a040c1090e7a02dc05c80bb11de0202084c0b7017202ec4778dbf193a478c56a40ed80020024362857f02120534787859f0de216ac0ea8dbf032a065c7ae8e5101da088c0288e07059e2aaa111c0090afe04240a68f0f03aa36fc0cb8e510206000478e932c83ab0004004857f029a3c7478781090322039c7ae81931ca2040cabe414d821206440788ff700023fec2708009016e04342e281871fde0e1c0ee8fd9029a36fc07480e71fbe3d745df85eb07a61dfc4e7414d801204240c8810d016e061c1c385c51fde356c0008ffb03ba03c47fb80011ff61384068803923e104260788ff700023fec31c81091b7e000468b410981e23fdc0008ffb09c203440738f5d0bd607442e088310f02080a056c1990e85000600480f11fee00047f895670e5a1ccc39b87f10eb21f943bf880b10d63fcc2b28ff91d6607549768fef1e1e55b40ec810d1ca202b47ae80b5876615fc2cc84a51fe902b62f691fd10de06448d98ff4800303c47fb8001015a138c26f84dd1ffe3fcc7fa89910aca3fe47598ffd01e23fdc05d80b9016602d47ae891d18dd02d60788ff70bda02d439687330eb21dfc42992ed23fa03d43ea8f0e816b327456a87eb1b7e03a49d240019ff200040048c9d01e23fdc05b80b51eba17b41118eb3021215940b28ff300a6377c3bf88190af2151418981cb02990c4e99692fe844703c47fb80b51eba17b464e80d10e92075600492ed23f23c3a05ac009193a02ec05b80b911de36fc56a872d0fe21d6405a8eb325da05366be8f0e816b00243618c9d01e23fdc05d83550aca3fcc1118221042a02d4a5484150df6100c7fa838121660532000c0090d861b1464e80f11fee02ec05c80b319be3fbc0008dbf074e3d7448e8fdf05ae15840ea81d91e1e3acc2b28ff315aa1cb43f894a91fea26dc1894561807201ac0048c9d01a2496470382391cb10e9e7f781cf000236fc0358009193a03c47fb80d100723fe42f68561153a1cb4399875910721dfc6ad83a7130647f409f8f0f03223acc1c38de0800332740788ff701a203a40738fdf1eba0f4c0e78ff90f9e158400087788ac317b49398a9c801332740788ff701a23fe44cb8dbf01d2039c7ef8f5d0bda15840048a9d1fde1ccc1e981cf29e100264cb8dbf01e23fdc0748fdf00121a8c37d8ffe8ac3200c7f889971b7e039c7ae800901e23fdc0598cdf000600ec01e8e511f22233c7ff8aa91fe6189c759856118992aa64018ff1132e36fc0738f5d01d2002464e80d10aca264475993a5039a4c62467c9971b7e03c47fb80e917791de60e78aa90ef1200e7fc89971b7e039c7ae80f11fee17b40748fdf0012327461487330e6e1dfc40586a31ffe32f405689cf07a631923a1c1f71ca10c4e7ef8f91062648747a2400981e23fdc7fd80090c73179c7fc40099ff600243a18dbe89731cec42440098c723fcc7fd80091fea10340788ff71ff6327440184b91fe1200e01f886f1b12201a25ccff5081a039c7ae81d101d23f7c0788ff709c2327406884b91fb2467c0f944b9809e3fd407480f11fee12e491683139c0e0c4c7c844b9881a03c47fb84e1193a26fa004c0f11fee138464e80d108ea03c47fb84e1193a034428780e71eba03c47fb84e1193a201c40191d10972445400444b981d23f7c05d8cdf05b20b4c7ff8fd90cf2233c4bb84b8919f03a47ef82d31fb20b647ff80f1119e3fda31cc0f11fee3fec2708cbf19ee3fd420b8d171b7e03a47ef82d905a632f47ff8fd9100e18e48f188cf8116131c4678ff11c0e051a68bcffb0e8703c47fb84e110921d0c4058cbc99ef03c47fb84e1193a32f4403880523c61ffc67b8fdf01d203b46df8f5d00722a7267bc2d9193a33dc5db8ffc99ef3ffc0788ff7132258747f84cbf81e23fdc7fd84e1132e36fc0738cbd1eba03c47fb8c9d01a232a265ecc9d01e23fdc068850e9953201c40191e3001200040304997807232740688996993b03c464dcff718f712147fc4c6f8d563f7a636c82715352ef63518fde81e303c47ff8bbd1ff2120424484771fe23ff44c88ff298cb1bec7f74bbd81d624fe4ec8dbe83ef06440ca8f0f0202367a078cff901d6) (q (ReplayFast.packedGroup 6 0x3c3c0e580030bca06447fb80e304061e04405877d23c606e42d98c9b0fd654147c8844d03360c649d2848d0ce5066e26383e4831b06440c68f5d03363fdc63d83868337066c78781ad031a3d740018ff90322074a0f9c48b1bad074e01c80d319be01fc2fd873f1ff61dfca52419b831a3d7401c80d3000606442f28fe71305063610c8002816b43fc2b3400383e611a400180b51fe206340cd819103a613146df804510b5074e00183030319066e0c680030002066c26283ac834b13b46d1419b83e611a449f418d9ff2074c6df819b031a07dc0d2818d016a07cc24c81d31b7e3fc40c881b31eba11942b28ffa83ef03fcabe41d383e611a44ec41a59fea000c0f98469091e3fcc0d28ff503e6000c2478ff309ca02d47f88001031a00fc038846900e6074c0c881b303563d7478780db153a11940e5872d1ff620e427a81ef05a2033a0e9c04b033649540c6cff5016a3fc400181f308d23acc0e9848f1fe600fc08494a91b7e1fdc3fd91210e6e4bb454e818d1e1e3d742bf81df0059074e7fa80b51fe207cc2348ff903a6012c0288dbf283e28420e9ceb3016a3fc40f98469033600fc0e981d50e5a1d64976822283ab019456a93a5283e47646df41d3816a3fc401f81f308d206441e18dbf036606ac7ae8f0f25922a7205ac00303e611a42458ff3016a3acc0e98ff5021252a46df87f7145a44840d5820483a73fcc7fc81d5060502d60018001016a130417940b583e6000c2458ff308d23fd405a81d30356069205acff503e6000c2458ff308d202d40e9ca2d034b04246df40b5800207cc00184911ffa254c0a98f5d1e1e072c2458ff31fea139406d8ff908d2064405a8ffb09ea07bc06782d1226d02d618994a480073fdc7fc80b50bda3d740a98eb31fee000c7fd81f308d206947f983a71bbe15fc89092ed1e1e16640c68ff4834b3fdc05a8ff90bda3d7428582a6816b02d47f88ff703e607dc0a98eb3034a137c26e8ff31fea123403c8ffd001231ba0d2c1f7016a3fc4029819b054e3fcc17f81d31e1e069490342a780063fec0f280b51fe2014c7fb81f30002103c24684ff1ffa254c06f80cf05a2519c7878101034a347c66082a700690bfe7fc8ff703e611a489280110e5a2b0a008c7f10eb21144008813a83ef3fdc7ae80e300063fec05a8ff103e611a417f83811b7e2b541c381630e6e07bc40581f707cb45e47fa438181c600041d684c71fea13742878807100a478c3ff8a9d000f001c25042ff9fee3d747fc81f308d206441c38dbf03563c3c0e592ff0efa470417f8380870f038c01c924685ff06440018ffb1ff23fdc0d58f0f03964bfc3bf85651bbe3fca001c0b51fe23fe47fb81f305fe064400183871eb9000e0018470870f179c23481d1294a3ca43be877f102e377c2be8ff30cc21292001c2ff03223fdc2708ff90bce02d47f881f308d2076c1c38759087a04ec7ae800308b10bfe7fb84e11ff2179c05a8ff103e60bfc7ae81531d6610f41c3c469070e0f947f984a5891a3ff221ec1db0eb2209c97685c11e1e15fc1d943e581be179c396881500ce19842be438781be076c8928c2b21a10bfe7fb80e309c23fe42f381f308d2143c0e880e3100e202465491e30efe2b540339505139e36fc17f8f9123b23f7a05acff91fee07cc23480b51ff60e1c7ae84e10bce2a6c071882d1012143a1c3cff7016a3fec2708ff90bce054c759838703b63c3c1d9857f0b8220ac8f19566870f3fdc0a98eb306ab4bb489087332acd02d60f9842306aa3d744ad8eb31fee559c39687590fca02d41024355884607cc1aa895b1d650d5609a81f502c507e60fc886a83e707cc114c6731faa3ff20f9c3550da63fe40f98ff10002443438791091fee11ecab3872d0e661fc43ac881910d615f47f985ed0aca3d7475981e525da08a40d28f0e86ab1b4c88686e90dd61c3c7fd8ff903e63fc40008cdf007e12041c38f5d06aa179c7fb84b10a9e06cc98043559ff23fec0f98ff1007e12041c38f5d0afa054c40a8eb3074a1d641aa43878bd20f9454e4223a40e3c3a0f9c22303e63fcc0cd8ff908ee0e1c0ea8ff709be10f47ae84a50ff61cdc56a95891b7d12960f98ff3033611442018ace88e3054c759443d89be11dc54b880723a2478c228800715390e1e0f98ff308ee066c000843d08223fd40a694a91b7e1fdc1d88f0703561dfc7ae81911e1e52940e58ffb25fe14847fb4313a35a52a2111c19b052107ce02992e50337044c2a281f31fee3fe411184711d66121406f8313025a058c5b48a8103ea15e440a88190eb21ccc9768ad52a0a49b40cd431386263fcc1c3840f0aa615440f98ff701be3fe411184711d66121466f85ed0bce3d747fd9433094a3c3c97691210e662b54a828dbf1f2201cc61d8d58894b014c03a81a5020224dc77e438783e63fdc7fc84711d6612142a28ff12306559c3968759094a17b41c344a5a9de559a238cff903e63fdc2428ff903e63fdc1898ff30a8a15947fd85e70af2054c40a8c6d1eb90c4e7fc81f31fee11c418985ed02a63d72238c53322e90e9e6ef862722420e1e7ae8355a5da0ecc78743139ff207cc7fb84710a8a15e440c8dde844714cc81681f30626088c7f987c108d23fe47fb854500020eb46df83551fe210bc6ef814d224220647fa85790bda179c7ae8ffb12823c3c0a98381a5da) (ReplayFast.packedGroup 6 0x3820afcff903e63fcc23b8ad503ae057c78741d79ff207cc7f9847715aa1cbc3f4849f03ae3fec0018e510b3207dc87c880f1fe107de24f81d71ff616640f981e5034a064486d87530ad507ce24f81d71ff6000c0b0c56502c107460018e5100823fe406a81d1033217a481341d781a6012a056cff90006394426290ff214a560c245848f1fe23ff42a380dd1fbe0c64a0a8af880973fd47fc804b1fee179c24284e10006394401d847500c1012e7fc800109e2012c29284f10006394401d800119be131426184c11b7e3fc4240806110b61cb40c88199032e1f343ac8f5d1e1e52c400b8cc11d660b441e883df1bc23fbc1b681dd075d012e7fc804b098a13046df8ff109022762025c5e51ff2000c728803b0096017c39687330eb2209c40c94b11d6602b46c88ff0815b179487c857f0b7a01e40018e510076000410789691ffa122c7f98c05156e17047ff81dd0f423fba025c00103ae083c4b493a5283e122c18c8ff31b7e02b40258f0e83af17947fc80031ca200ec7f884810a8e56420e9d58500c1069664d91b8833710446e090fe831b131c0008f07000641d42638411009e110a0b1c06b0006394400080f703b6464c6ea82d10eb6005c39d908b1eb9057e397873b000639440cb808282a74c2cad9818e820f000c7288193020e3fe2070c001137613c40018e510ed21e3c0708fdf124a0bac1b740e18006394407c81cb0ed205d42bf80011376054c7ff80e104063fe487c8ff10006394407c80e31b7a17a43a88ffb0fe215940d28ff282a70bb417c8fdf01b23fba083c0031ca2072c97f8ff701c6036ca52841d1ff63fc42b290f91fe615fc23b8c2c81c707d4001815e81b3038494b40ad89d613c42f2807900063944000807b008202b47ae81df002e3fe416880d9014207740ed8fef1d660bc447a81071fb23f7c071807f0322061c1b68477189e1cb48f487f10f4a4862071cfd91ff2000c39e873923a247a4a578ff1082243e426090a5247655fc7c840d99ff201ac06984eb23aa1d2c8e8857f295e43e47f840ad80d613ac0018e510002074406a81992332080c168877d137647040f38dd51d65012e0018e510bca065c7fc802d8006394407c84eb03ae15fc87c8ff1295e4f1c6de400792a60004355869f1fbe0aec7ff40038006038c003804b1d6603fc0168ff71e22066c056402d800e000c0168f1100963acc07f80071fe23fe424080d8805b00b400381039fe23fe4078c481017900b639787e9000e3fc4234803f005a100c214402d805a3fcc2478ffd12a6000c372851700963acc07f80e319be03c436287d9283e045458640f1805a3fcc00080e30006145c1d68dbf01a61ccc3bf91e30e5a012c75985e502a63d744c18f0f2616258416885651ff603c4321859b1fe903c60258eb30006258416880ff03ce54a40718de1261600040168ff3091e054c7ae8517075a36fc069806b1ff618242ce81d10dd629a48ea82a909de0e2437b8ffe809700b47f980071fe2038c66f804b0062040c08281011e1e03c401f81631fee063496481d4831b13cc247911e82c7012c0808f0f000e0d547f840f1820a040c018802d1fe6001c7f88ff919be11a423d847f03a5012e0038ff11ff212040258f0f1ff2000c2f292ed0ec6448440d87330af2151406cc0e315aa02b6abe8dbe8097001c7f880ad1ff6076c06c804b1fee13840c6404b81c6347c00383b323060db42bf802d1fe60004279801702660b4400185e5009601446df8f9100d62b54069872d0e9647a42778e6701e23ffa06cc13502c502b609a80e303d646cc1f38ff50afe058c0038ff1000617942fe8c371fed011601f8a9c805b000c01680071e2100b607180451b7e00b40fb8eb2805b04d400080e3008a36fc9c08447000e3fc40018cdf0ada17242e88015005a17ec78781f91fed011622380e30006179406c8ff7008a3acc2b685c90ba217f41f38f5d040a3c3a022c0450006001c03d85b1015a135a022c1f31fea139400080e3075a36fc0038ff1008a10147fc846d0fce1a720f9c00101c60eb46df80d91fee111c00185e5015a3acc0f98c050bfa3d7410295471e1d08166ec8982815b03647fb8ff9000e3fc4236800315aa1cb43f894af1ff617f40f78f5d015a0f0a0f9c0e31ff2001c7f8846d0006179434e87f722422064976857d1e1e04540808db481b33fe40038ff108da000c2f284df01b25864287400783e63fcc7fc8477000e3fdc0718a2d1b7e014c56a872d0e661d6440c82290a8a04cc07f8101040a3aca114cff9000617942bc41f38006001c7fb848b234208a2003c0071b7e066e7fc848513b1001e7fc80e300020eb451684c71fee3fd426e80df090a066c403880523c61ffc00380608337038c5168ff700020eb47fc80030bca037c242819a83a73fdc7fe84f3223d063600185e51b95038e0718ff1031a36fc0d98f5d03563c3c0e580030322179401f80db04061df48f1806109023fe2071c18d1b7e06cc7ae81ab1e1e072c0c880030002038c26581f31fe6179406d82030efa1dfc8f181d31f225414111c4771ff1074e59b84cb19be48e415e8c331fbe3f646028bbe81c706346df81b31eba06ac78781cb00da064400185e51fee038c101877d0f02478c40581d31fe6137c8cc8af70fd654140cd83011f220c647ef41d3831a36fc0d98f5d0356))) (q (ReplayFast.packedGroup 6 0x94482780971daa3ec41258f9b04e2036c19e809b00b2018204dc5770aea2cd459793d90d65025e1a98f9a80b31cb43ac9586809b2ac400b83110cae413c7b881571daa0dac59e804904a23ec458e804b0c460cf41ed87dd10c2056473480f7027a1d848c282671fda0d3c2848b3521c62cac35c80af1645012e02583db0fba218436b86cd1671012e0fa904f04a23ec406d804b02ba3b5408981cd009a09641a78ec920aa40ac16e8ab1162208bc59c86cd04fa3dd443291ed0d6a20fc318404d9f363fb458490a90d9a1c8a025c33d06a60d447f6939d20a9012632b80170622012433590768093195c188904d0cae2cf400b8049163a0c441b5804b0ce641da025c6db1b5e0e7c42f880d27b22cac5588b3b0496185c588824900962cbc057843108661d1c0aa8bb48097341c98481170096152482e8b33086a10b44ab404b920a11a49dd840508c2418a024c65704a20c447d7402d8b6216cc08a401797ae2cf2004c95d17a5001e05f870b22ba225444e400395064c52000c00108d2000c728803b0096001c7f8848b1fee037c0308737101600b47fa84dd091a3ff47fc80591eba143c2f38ffb03ca0122003cff9000211a40018e510076012c02c8f5d005a3fd466f854704863fdc24780070e5e2b5403281d51b7e0fd49d24007800639447fc8547005a3fd42038001007611a471d4001820600047fb80df005a3fd4025800713223ffc27480031ca200ec7fc848500c21cdc405850f0bce05847fd400180960004279852319be000402580171b7e13cc0168ff5000e26447ff84e900b23d740018e510992002475985650ac63fec2ce85270bca43f40268f0f03524c2a026c0f9032e1602004c0010096005c6df84f3005a3fd400389911ffe13a400480971ff5002606980031ca200ec0ed81631baa37747874007809600047fe80071fee43ec0048eb3002e36fc02680031ca203dc7fe8953005a000456a872d0eb204ecab681db1fde3fec44c8851274a396c57540178996375a004c04b21f613cc7fe89530006394401d80591eba00b47fa8071000207842b2804d1e263fec16884e700123fbc0ee870502223f7c9d280dd2369002602584f31ffa254c02c8f5d00021e8447a864b274a185c57540079ffa012c02c8f5d00123acc0f0800680133ff424380031ca200ec06f80610e5a1d648f1850512a6012c02c8f5d0002375497681db1e1e3fec27f8009002d012e7f982230006394404d804b005a3fd47f980591eba337c08494a91b7e1fec39b942901ba0fd47ef409b95ee3fdc06f802d1fea3fcca5487fb0e6e000ca148e5080973fcc0168ff5000639440258ff715ee00ec06f81d2809700b47fa8ff3081a000c728803b1ff2053423b8dbf014a28b43f4804a81330e14a1b409780b243ac7ae401188ee0184008872c80b307d40018164809b12247fc404ba3fe3fc2024c95300021aac34f8fdf0fda3ffa004c0c91fee037c00080491fde07640258009124a57c47ec404b9ffa31bc7fb40499ffa3fdc17c80ec805b01247fd81071e1e01646df8ff9093e0004025815301ba3fdc7ef84f1098a02b418c8ff308ee01340c89577005901360018e51145a04547f88547055a52ba024c0031ca201646df8ff9009213142638ff71fe2559c39787e923fe05847f9404989f6000c72881071e1e03e402c8dbf1ff200040868ff10092026c04c8191003e36f420e84b70ea202842bf90688093000c728810d1fe2012427d81071e1e03e403680591b7e3fe40008097003e013425b93bd1f2215fc2408c2d1eba05dc168829f1fb208bc14b879d23c61c64ab38061080a3fdc0568ff2812f04347f884fb000639440838f0f01f201646df8ff90002025c0c88dbd0ea21d940708f5d036e057c25d857f02ea02841f440e1800639447fc81071e1e03e46de87550396115c7fb80e103de038a0afc39d03223c3c001800119be09bc3798177053e3f6497086f91fdd043602c818d1b7d041e02c8dbf00f200040af8ffb09f616640f580cf020e06448d9818b005e006c018810d012a235c7d9829d072a0bac51b4107820e3fdc7fc80591b7e057c7fd84fb0b3227947f8847b000639442a3804903d6000403c80cf03323acc07b8dbd0ea21d5c8f487f10fde52b47f99559084e004c0d28637034e3d742f68ab4834b0b441b682a924323f620ccc15f1ff601646df80030ea6069c0b2415f820e3fdc24f815381be012a083c0591b7e127c0008cdf098a041c7fd81530b26057c0c890bf0096037406d8fdf1eba0fbc16190fd1981057e0a9859b000201646df81071ff63fe40af8ba703be28b47ae84651fe1057e0a985930006429400080591b7e041c7fd84c509e23fe424f8e5102be025c85f8a2d269a012c00d8ff1022a03740c3854715223f7c1ca844d1d39057e00080591b7e041c7fd849f034e3d7406d804a82a7000402c8dbf020e3fec26284f11ff2000c72894a113ca43fc25b81a71fe23fcc2018f5d0a8e11b42974107898a01e42cc81eb128206fc018801f0c3a45dc04c8b8d1f8501667fc80031ca2000403d815f1eba06640e881a51ff60164787859903d643e44dd8ff10a8e041c14d8eb2820f16643a98153031e0e5c7258a4880b3057c7ae81d11ff6000c7288199034a3fe407c81cb01c607bc07087551b7a041c7f8877b21f2469402c40e18efa) (q (ReplayFast.packedGroup 6 0x1b2c33e868300ee00d40a88553081e1bcc37a856682a300a4361868300ee0504194832b006a4f34365816527c210842318f110cfa054405e851f04022b620a8c14f0d0601dc218414f80f212b20a0c12f02634294a978029064e050409886c30a660afc87f867d20f601544c8811502c6311a0a1ca5b0cfd04c600c80150e42023409885350e4e307c259414180520cac1948015028218d401a8e2500520ca400a81410c6a0dca0a0c0290652094a014c141120e187c00a85330d96052c83d915703aa00a421b82530c6a172a0a0c907024e187430f80150a661b2c04086351aad04f65c687048053053c29f856901c22fdc018801b005200bca628299091604f436586ed11aa050446b84d5028625f40ae41438dda2fdc01888d709aa1bbc37381eb029e00a404580cf110628945b24141827a1b9c0a780e117ee05044418b4116c9050609e86bb029e00bc29f92a101c22fdc2b4832b0282484444441418d7605041b1413d829e14fc95080e117ee15a40f58a45028641b40a886e90de20f145c7813d0dfd050e0a7853f01c2531424681f10ad2235489d814f0a7e4a845fb8029003600bc14c81eb0656050c3718013002a09b49d788f5058507c60708bf70a7e053c2b492a1068619c431b40e1806200a40178d57052200bc00d8253029e531424686e30a7e2a142b48029005e006c3e182a90062355c156836502b223541218469029e0cac07a802f275e07c40098659002a3abc7ac82c3039a036c4ec82eb255e038498c42a9805e00a40188d570202044c29f814f0656006c211833d048e0ab41b38365298a0fcc27f829108d21f0c24688d505764ebc0f882bd0df6004c32c801505860bac95780cf0be20344164892b283a302c33d8f2120be2dcc1548a7f160a4d2457c42c999da3cac6a842c3859e28dc045890c857b091c7cd82eb019e03a44ec80e08577091c00d802f048709dc76480b905d2090c43e8012855b0cac0a78031003600bc0148d57298a45a4230844085532c0c57e8add13b62b1a153c05509290a6e5f489a100061a544f0429988be53144bd856a850b11ac655427f846a1c4a135c5e915950386070828d050e36da133c50907520f041df85148497110402782ce82d305540b485688487223404a4229805e006c8a189aa81ff03fc1d592fa832f065ca71422791ea0c12111d1f717dd08668f58c5a84270c1c53c421193be12520f9c1f315a1083e1768c14840b46545b58c62840747cc5f741ff873a4da20cbc02f005210c4148413782fa169c4cd83ed133e1bdc33f40fb863a49d445840418082052c776404180e6380c03b904700ea3d2c84d833d235603ec3ad91a500823a4409b834f215a493c0ca81591f1904de03a8f4b23561d6c3c58077208e22ec8114041867a01d47a591ab0ec246143ad873b01f601e486780731c0601dc823909b032e01043df813721a6508c1a790230e2e25c420684070c46432487d90c083f328a436b41f7a0da1ba437041f3959207f451541e1a70626449c241df8cea22c206cc1cf01b1012e1ce804a83b7446c16441d78a6e116a0eac61716f506660658198831b1c440c64045890201120e9c5ab080107461ce8634839707a41c141bf81662e6a0dbc3eb1749069ea268b9c80170e6c00541a58b060c3a0ccc0cd10d9064e14187a8831b02dc2c34175823614b40b78e19293e568a0b2c6e90509058e83686e90dbd031601e80c504fd012600a804882c3152c628415f901a207c04d41078d1a55242a1810682a71c1c5c8414d87361c2c5e283fd03ca28c209ec3c5064e44f4306938a82174114085410d87761bfc3468b3a82131c1c7104107853e318a081cb8d10a903e63858e2281ef173c9c240eda9ba45f416340e3a70a303c51f40e19b760a046e440c9864e218a05ac6f30d7e0e22057c22704262df430880ce815b07fca4985f4814b0054365890725f6170c19883bb0a81028612f8000813714b41b440978c9e2dfa02cc5b9073a024c62a8324809b521405a404b811a0b2a024c5b10899004e59e80170092012c33980130cae19ac026836b04a22c741ed87db0fba218436b86b1012e016459a802d27b2084204bc7b1012d013632b83111ed22c741ed87db0fba1ec443086d70d62013404bc113066e2c42026c04d166a01662b98b2f015e2caa026c251005a086408a85170831004e025867308d219ac31180490cae005c59e82510622013404b836b0136028454e872d0e5e1fc48d387e900b23aa41a9815506a23e3c7248fa505c209ac009842b1f4e12442468fad10963ea202cc46900b22a72050c03f00763e9c7248491091a05547d68fa90c4e3aa204dc09b04962ac204dc469012e07d4311809b02ba0d4c1a880db153a0a6439787331c9e3f843f4877f039e02847f48491091e3f8c4078fe4814307d412885ed25fe2cd40c9894f005a084204dc0db08d2025c0aa809b0c462a7414c872d0eb202b431e95871dad026e234809702aa11a43118a9d05321cb43ac809b014a028431f80adab0e3ac2052c4ed2b0e390c76540a1953a1cb43ac80a081371d642348155091a026c050d5871d99026e3f886232b99025e31182511f4600f406d8a9d05321cb400087f10c7a18fc82895cd209101360fa833d06d6059408987d31621012e0248657002e2cf4188904f163a0dac025804d1562) (ReplayFast.packedGroup 6 0xc20c7c18f156500c68bb80310202483471c84b683df0bb416541e581964e120b9c0cb013204249899384819704240eb8173019607ac0f281ef107a270c70a4173821202640eb86c900da01ac0378bf904024f2ca66803112ee042c0b98d8f1b264c4c1a5919484031b24038806b00de373c41e91771af6165c01786c704021c1c1ba867727c20812100c06b00e201bc6e780cd0a0613fc30d82291425026662e81d700d601c4100806f1b9e0a84152883d01320a743839195052a009c36f916f0c76147c5334201821208ec1528200847704240eb8ab3048608ec100d3cb0401090e0e593a70d92156211dc34d141625145ef42299bf209dc6e14109873a1b2408441d7873a1b243838e2103ae1c1c036807112fe27d4498916d0f921c844118f8313d1075e0eb8087011a024c1ce806913a6088e82f82a5065e0e341e48102843b259c8b6891883af1c1c0eb418f831e43fc3648f790ade15640658e9a840327fc25e41d783620e7436486f283ab01a452f419b9f0620748054197a01624e20b4d16d12710596835916c828b44d450e41418c7a509209cc9a5053e021c2ef85dc824f0e742d689a514a60fea091c6d3002503fe2d591288157088c5c1409fa2ae1b2c29980150246027c055813916a2059409380290216001c0a080ff0289059688c861f06e105160858331028a07543634141824e1b2c01481230156042c0038533087d04e604f81270d9600a409180ab0216001c3468a151cb6185c320803525f610c40cd8bae813f00a405581230d96042c04f868d142a19045dc409f8052001c09180ab0d96042c04f8907024e005429989e720f62ff407f8330813f185c30f8bb9013e0eaa093c01d003210c40038027024600a4055801d00360cc436580850a661b1c05e81390b06147c623811500aa0dac30c40858246005438584252a5604c4476829b061a049c0428140824f1b2c01481230156042c091801511da1c2c212952b0262001c09380348157048c2c180070a661b2c05585b50d02446479384308157455c36585330246230c88c80ab0b52534c2ae8a4e8157048c1528007002a14cc0a886e90aae15541c793710d8610440554151854a2cfc5c78b6707921bec5ca804d1879009e0918029226a041c00380268247048c383801507c5048e0148c7901ca054407c812282a300a463c80e50b6e08020a0c015003e4a045dc40f9802a1c2c44383bb0bb2178c2f093a3144a26644f0822101f1049e01881971771048e0038029002a14cc365870b084a2e04093892b02461b2c83d80551381049e00a870b084a049c1868a5d185e41ea093c0150a661b2c48582c6814b267c10e838c810348cc16740078f82005429986cb22ae0504224907b2306049c0528007067205445dc832d010205920a8c01508ba2d3416784cd0929001e0a8846108be02940b4830d12ba001c00141698a6620bc3e09157164a05042248029002a1db40a8846108ba41ec05281270dd21b2c07281d7221a02040b4891f025205920ebc36b18ee2bcc0508bac82a305443e081411e223a745cb84f709ea4c520a8c141092902960a091830f820294098c03302a102960a0907b002a14cc4178131047615348ab80a4826305047888029002a08a40eb807500f204c461e944083af05048c187c10a66075c0a8881283af050478887c108ba41ec2a681d70892049c299882f00521b2c24a84cd1d3a0e4482285ca8453050483d81270a6620bc8ab87c1005200540aa92a1123e15341148b5d16860a8c5dc8331163226d43354229828241ec09385330d9602020a0c533105e455c3e08029002a10bc0a08229048616bc2d4855302a2051495094cf0b7a09140ae81f5134e291c501891d0ad60e44167848d1c4e091c6238a6f187e2dc453687b70f7220dc43485f30d4a1b5a122c229002a247a0a2c145261600d44b68c3d013d054630f8150848741b409386cb002a05043798229085e14cc41791570f8200a4121854d1ab20a8c32081430dee26c45394243805201d403b8079187a2b8404f86f5299d08a61008141085e14cc41791570f8200542d48553045208ee0158876845308a4110829a845300540f88b43054600d40a2815c84031b2c89441f184a608ec0a8c2a3028505068ab87c1028204540a8913518f105468ab87c102a20504299882f002a1b2c1224151828210bc0a888a31ab105460a0842f0a6620bc8ab87c1002a1b2c2a98635168607c40a292a104522afc15980b9099d0506299882f0d9640f2094c03512865512014c129028200a40a8952f08c614cc3659119119a44ec4dc8bb882a3548ca9784ff0d960ffa014d52f029604a40a080290a661b2c950845d0c4104a6014815122ae04a408a8c788253052c29987c113ce3b3c21c812883e3005483d84370c6a00d2094c0150c6a0504299856b0ad2103ca1985330d96241c2ad812901c105960b28a0482a300540a886cb0e0e1bca0b2c01d0489054637493e08283054429981411b0105460a0832b06520c9c01480150a661b2c4f3907b010228120a0c32b065205040a880731c4a00d20a8c14106520cac0a8803500520c9c00a8b4d157d05461948141002a21da0a0c329064e00a400f8019002a31045dc413192d61022014c02906520cac0a0813100f200d420b952e826300a43618329065604c40a080150a66))))) (q (q (q (ReplayFast.packedGroup 6 0x974486417383f21b3451481730db506265c2812282e71b4ca6d416984a2045200dc5e303124d9400d4031806220a20b2c031233505360189258828b00c48de410f806246fa084c031253d03a6018883881c737ac13b40cb919a0742061d1350cd5029e98383f6814b308c1dc409598962a549a8811b1c690166a0280e480132ccc04a800913ee22ac61c400980122dfc6068c3900b2317c04f8c4b269215cc9a88113152a38e40fa861317762d046344059813e2fac62f8c4b0ae64d4454a8c39145222d2004cb7f0012029405e8beb073227dc2e18c5f07321c2c06180a7048e2eec36787d30dae044c42f87c50732010c212805918964d4454a40c38ca6283c32a8a1b18cd029e2e689f70b862eea052c0bd044a30e2004c0f9077649241cc870b110e1bfc5198503122600245be814d136607ac96380428013221c1dd870b0dfe140c924800900db0eec0368540812b0254635409980b21cac3a2409596fe025405e809916021c1c8b792cf06ce1b241838c4b18ce2eec12f83770da231a45998beb014a266c61c40a5971e2a541cf811b01f5026689a8c0c812b027c59940718d6e4c9a037c2a50d0207fc2dd401b8316062400d80a480db0eec1cd870b13c60a943808a0b010e0e340f58b8c80d7044c02c4069a6c2029c04a8f3d01d20ff2018c03100d6217c03481f90d9a284c51486db142e01b446288ff0ae615dc47b8a2f11e101b6018806b10be01a40fc86cd1426285c01488c5006201ac42f8a2901321b6a034c03100da01ac42f86cf0dae19545098069142e150c482406d917a00c4035885f04fa284c0348a170a865474471406980d6217c0188069127a1b3c49d88be80d301ac42f87bd142e00c403489590d9e51ec36b82590ca62b9432a8a1280d701ac034803107a2048a035c09f13d2030c40f806d00e23e0c03589f5142e02a43e2806e80d701c4036881f1f061f143b88a1700d62734490916d201625bc4498896818723dc47988df00e201b440f8f8311f61f143b88a1700d645b480588e7094e21e204cca070ae627a2034c03100d2030c01889a30d9e1b345098099121e54fc5c4409980621b3450986cf13460264065893d07763e54346895e819702644d183b51346261401886cd2a7e284a04cc099170a268a04cd16d0f92208c01886cf0d5e026403680710b16254204cc9a30062026406586cf0d9a284c2ec870b0462257a065c03100d2030e49d88d2813319c44d1406f926245b44bf406990be1f144d189050e160e640348a17126245b44bf83bb13c60a945c79235036202d2018c031028a01bc475403180de237c03788b7006201bc04c810911fd026604c803100de51c418a80e30b0623da018c06f006221e2037c099004e01bc0618031028a01b4038806b019624b448c887f1706249c29681fd0cc9032e04c870727c2032c03780c3028a043c071c06d00d6402c071877312a24514a45410f98a2265446581099f0e07f43ba87e11205038e036807100d6066a065c06f01321c1c06186c9006201b403888a111363e0c4108825228a1f2c8b6888b206616ec4ce888526b2091c34088ae80df026438380c30d9200c4034806d00e201ac03785af20661d7c2de80e3104a1624450892d12f245b40b287c902261dd40cf81f50195038e03780990e0e1b242d79033018600c40a2806d0eee1f2c10e80e322da3584a38890e81c701b4035888b033e06840fa810880df026438380c3006201a4036807100de1dcc3b7914522a2477c0718f83124e45b44ba88ab02a227b2071c0c30062228449689dd22da046c4bc88b1280a2542037c0c3006201b403580e300de2284496900b13b9038e018814500da01ac447891920162652037c0311152026471394710e0e030c018814500d201b4038806b033e07d403785890b1616f4295938520024cc4303860909ee29ac2d885671af20134618851d0c764c2c61e80e280df0264a3889e9104a1f2c04c86c900da01ac037900b121e437448a839510022482084c1130195030e08480990062051418a887f12322e0c7c381fd0eea1f847e580c28213042404c814500da01ac08781690e0e05cc4b383952a562654805811b1ac905ce087817301321c1c0b481090d92051403680711f0e07f43b98775228a1f84458935929160f6c1eb8113048e0bf41cf9331214a25d41ca9033059e163c2c685f91dfd05ce18a8169021e01b403581730f6e1dd48058c5126f606820b9c3151162522c9bd8c5082d30264383810902d24f8449e416981321c1c3648395206616ac0b48948821f042404c86c90062222c3838395021e22148198169a716163c9a1410f863a026438380310186176457686df073e0e9434390b30ca621d409a84470c76284c368825f068e21043194109813200c40a2836d0e0e29cc9f080999212288c04c81090ede477c0b4898b0152275a084c099028a26b401888b31f0e0c545064099806222cc0a289ad00da01ac50080991f0e28340d08113021225544f84109806222cc036806b032e026603680710ede45447c180991211032e2d794e9106a41f451690f90c12467441e4099813e27c2018ca1d028a075448286c900e201ac03781d70212026406580311b9e20f49989385200250f40e5802f021e571c1594031a74e032c04c810903ae05cc0f2839d156607bc0c788e1247e) (q (ReplayFast.packedGroup 6 0x29c0428093000602c4507860314de1b5c42f8b890fea2f6a058c0bb21e62e3435d80b08007006c042808d012602bc053805b000602cc05b40b18dfa13ec5af4003803616dc02b80af014e02ec1cd8085012602c41dd86d3141e010c5a6957f000602ec51885010cd6124c07040b78262030a058c2c10085021600d83bb00ae016c05885b9016e06f40218b4d048e01440f88a0f0109030e4228034816f006c02d83bb016216e4a1e80b3a276010a058c39b17ce53ea057c39b11d9029e00d89991326021c079405780ae006e5c2801a80d3045412387b100832dc400fd1f317b5006e0538169003e006c02080690796029c0b5829b0f8202e428c86d304a2030c32c827b093a1ae42118fd70161029e020801b003e0f2c053889d0536088418685191695029e08a8247003e01041e586d30cb202165b885cd175101a600f8225022a094447e88cd227636d41338a7c80832e14020801f16761c2c034829507820e7c5378a0f0da61b5c5c48bcd1432217418e85cd0f760d1c1a28247026a0964990866b17c22c2a034c0cd077e3e544ae89fd141e2cec1cc8b89179a2b34163404180820f0400f8b3b0e16180c5be93d9188a2664067851104422d2a020c70b2a761c2c37f8b3b073223b4518870b0dfe1a5c3808b7d0166068200dc05b0e160e4c1dd80f900822df444386ff0d1a006c8a5404181f20eec1c986d30e1650047ca8b3b0556010408a84250cb219aca6a86b91fae2ac2020c0f904a1007e02d870b015e007c1cc804107762e3c3858a251129010600f80a700820214369818c8083007c053915d29ea01a40208923262a178c5f689990635010608580a7003e02dc5f68040816f1c2c289851b124602da0c6d2911689042e00f8923014e088400140a7815e53d4053810b022a04345a68a2115f62e8a086c4f72575042e05380af0da60d6400f839929ea02f4385810b07e23464400875d124625946ba837b1331042e00f80a707320ce408590eb09ee03bc4d0410b815e53d456c80bc81c302f448885d728324d9c12540a78e16007c1cc80e1015e042c34d8501014e53d474080bc8217042c00f8693021a04540c688cd13310636053801f073202f438583fd077a1bec03485770c0e30fa086c693003e042c053870b0732038449189991696033a085c70b1389029e385801f0732038427b80a7008217541e0870081c30bb45e440a789ee007c057869b0082063444e801f0082063447e80af29ea253421d8c2702161e7a034c115048e065a020c01f015e1b4c1ac8399017a016c385819d0a4e147c19c83fd01d610942e1839f059e091c5378b4503361b5c8b0818e803f0104a0080af0da60d6400f8a6f0dae217c3d88041162e28f4588933b2916044c4aa8b2e80832c44057801f017a196c58b8b350b9a091c08a87d3022628f49a88ed3165d007e9cf8041003e0ef451a8365014d007e1de8a35015e53d43858b1f021a007c0708417258a01a426940e181c202f2086c0bd29ea02bc51a846701c30d944b24041963e45749cf875d146a02bca7a80bd008200cc0864041a2ba4e7c3ae8a35015e53d405e80e10082007c086c4671d01038638f82ab064e06da020d15d05da4e7c3ae8041077a02bca7a805b0e162d94573829516920ac42228bf701c22e8a020d39f145253d405e89010aee0102057c10d0d1a02bc59d410da5220432057c10d015e4a420c6c399077a0f340c688ed019d067e00c8876815f0434057861116fa0eec443927b031a2ec2057d3d90d1a0e64086861116fa1c2c057819f07fa1bec4c9860b022a468c0868611015e0e64385819f07fa264c30581b10229067e4cc830d033d06c61658a6128c504365be94f5021a06c41cf83bb0782072c1cc87fd03a21a5c9ec8c45019e266491e808b24ed074638586fd07322df436993d9188a2f345c483e30d9e0c745a286d910ba1eec1a282590c96186c91e89e0839706c41dd94f509562cea0d8c70b0dfe1a3459d87010a062df49ec81a187321c2ca9d8b2713c104361de915d2a7e052c0868ae906ca0d82086c70b00b653d40868b65017a052c0168867106e23a42de953f077a28a4a3c925706ca42341208bef08e611dc2f7410d8e162f94086419f8baa26820cdcb4716fe29445c18b550aee0c840b794870da9063e8f98e731725032e0658998824f1c2c4918b8d016f264c37f405b8bb21a14385818f0336067c05b805b031e066c2d1819f163e086c05b887b073626640438081024d067e2d1887b1341066e385818f0d0a1c041e0805b16561c2c342818f0e020f0402d8115048e0c5447482310da60e64a958b71187e065c2b98935043217320cbcb711ce62ea20c7c6851676311438585ab22522f0435e81d30b3e1c0498a8993061a48f4423921a8317080c5c141738b9e053e51f929082870e5c29841098d1a1c143a685bd22723142058caa5154e289c0588aac81b3073c16b80d90efe0422016cb85005a00a4091402d828628a436d802d02e61184526930d0bc6062c2b98a09187e053c639418b94521b6c0b989eb186a31640a7c9890e9e09cc138814f0a2223420b9c6d3168900b60a18189002a2e1428485cf25221c24308814b261a415c230853f21d21e6401685b3123e36d4051815c828705cc94885cf0a120c541e6814b034a4c3482b91110a0214f453d8b590286) (ReplayFast.packedGroup 6 0x4cd454740598032015c016885f103e1f143d88a29003e1a3430b8041017a557c984811b147a2d0433f874f14e20a4c24f831f23e637ec123839f022a27bc44085bd0a0e025202bc01f0032016402b8bb314ee2f0a02bc05900ae000c00f8019008202f4aaf86cf0db2217c3d880691892016a034cc07291629e202dc01f0032016402080bd2abe1b3c36c88690fc6217c3d8805707ae0e7c084948b14790166001801f0032010405e955f1706354c5a38b7716c21b3c94e8a5723f5015e001801f00321a3430b8041017a557c2a1867f0e9e0a4c24f805b0cbe1b6c42f87b10f8a207c536933b048e0ccc08a8881012a015c6fd8379073e05bc4f785bd0a0e2a3a02bcd631c21010602b83cb003e010408a8251005a217c00f804100ae2d040344057988a01060208b3b27b2010402b801b00b2052c2308015261a4a84a6282631d8219442f19377006a495c139851101220a9c16640598082006c34c8a190296118498692a128ea1bec2f189e1176a4ebc0a081be80af007c020801b005a217c40f83c5064e4b34598883b053a0a8402c8057003e010400d802d10be207c02c83c5064e20ec14e92cd262e1bfc15786e90a22135404589e080b30f14193883b05420a745988167259a11a424f8059262e16f42cc8589001101661ca84fd00b21444518808b2672096c0c28a41006901661c58183083d015e02b93430dd201640c181e7019251cc2b640598a2229645184057878a0c9c41d829d16624b34157919d0a2228c404584d51e3e1bb41be80c880830f2c234888100121a3472d849f005a217c40f846102964c3495085bd0a561612015c08f0b7205e40be818100ea0e5c02a876b14a6135c8b3898f171a52ec1e38b4f0d86095a00fc02b0082007c1cb801b0322000c36982a50a86012c1c882cd1d7e19aca84836b206237943a0800080970e5c0398087011a088c0be81790205010600f839d0056015c2d6807100b201040254059803629bc2e390a6809700ac00d805700e216b45e0805900061b6442f87b100d602140258695032e091c16680870965012ea0687050cfe2b84360804b0bb6047a042d40d0b5a19e414f82a30e0a12d41e781e903c6106a035c01b0b5a2f0400185a1282205ec36084f90cfa1a0c5c6829300b6063c035933a80e3176402b406b848e044c39340598056015c327801a80af28a400f802b0082000c36d885f10d21f8c02b806b00b22eec0af8ba880d730340af8c0080b31f143d8839d00b2272c0af8b7e80b3065c123934b17b5015e3d88c0717662ddc4e58c348083006401580030da6006c49a8b452b361b3c1e58a430dae217c43487b10fc601042b98be300ae30d2020cb83139630fa015c02b00061b4c02080479682004a020c041000600b443487e310be011c6038b2f17c6015e3d88b7723e6271c8fb40478082011c5888019170615cc015802d10be057c04b4047808200b442f87c50f620064023824700ae2cd45f7806b0155015e0018019005601040238247005a21a43f1885f0ae64d24089801f073a024c0af8e390e8a015c31a8c1f12e6303429581d280af28a45604047805a217c3d8818b005a217c3d891f314522c6c19a839d012601c2020c02d10be1ec402382470081011e61a801900562f6c0168867106e217c40f880d0f8a1ec45958c3f16e227441ce8573269247cc089804700b20b1c02b8293053e30e46fd8fa10a920e7c0b3800d0b7a1c0438286e90d2625cc137400d8bde003428340598006300401688690fc6217c40f880d14520bf46d783db073e07d402c8c39247e0e7404286e90dfe1a345c6826d010e05c40de4085873a1fe4acf85bd027901661ce85ad13f2567c0e3826f171a02340bf4057873a0b1c09c82ce805731140018019167600ac9668a4b29760c9c9fd839d271605f4150821f118200b442f86d3168a31640af8c68805728a46228b8918e62fcc62c8c190ae622d200cd4030031007e001812280330c3c00c801f161d006602c9405003e045402b802b0032095202bc01f0036015c384805907b2173c59f85090792033c12e8b2080af0454123805680b31c2400f8b2d167e173c284811500060c540c48e0103da013488889d4803f0c3c284839f010a01645a08115000600b443487e310be1ec400f8abd22be2d6a00fc247003d0166042802d10be1ec402c830f022a091c5c491f317b901660018058810b000c369801b1572021432c8089034a2dc2044c5cd048e069408a4085862a1c2400d8b4717662eec5318175172606940a8405b96c22d1c7188b5480af39cc58a401b80060392006c50b16a5002e31e915c80071c2c4e280031676000c02b801b0736016c385800b0b721bcc87890ef0b4a070414d80b9043644fc044812b1be604040aa86150776221c05a812502da050c2b586790d1a1e44105930f1f3d002e58f8003801a02141dd83bf0006015c00d839b00b606640578131033e085c4cc80cf008602cc7738087001502be5f8821b024d003600d8003001a0eec0588043015e015c05b400d8e16085c38180cb001902de1df8199234650244c940b18036016c3858913124628cc10b89c3129638e2001c01b042e000c00d870b015e0034053c9990e02140c37f408580361c2c04280af001a266434986fe8007000c042c2170035000e1dd839f00ae006c1cd870b015e))) (q (ReplayFast.packedGroup 6 0x18c202872d0fe2469c22984ed1a9a18f467580b3845a35da057c08d00021b2405e80af016219cc6a540b1817a002c365848108ee348c680843b09960a244488c84815f333c23b8cd4811b011404686c92b2902366a5846100df1bb437786e7017a01bc0468053040e3182056c0c719f102ae23b84eb0299026600580dd00d60ec4044c2071929011637380450e01021e0ee84ef029901e614484a91e8901ae00580dd01a63202022c6bb0dce011403b8079017e1a0c14a40458002002c043805b2b2634ac6848cd901ba0a2402290eb118e17f423480630e5e1cec3f48f4519162aec69f8407084e002c37686ef0dce352c2a38c610366280c0ac83f8808b002cac98d090002336414480dd1a42021c695805b1986011439a87ad257d0116031804500d5021e36490fb010e124433440878002002c6848cd91a4234dc06e8289007a008487588c70bfa11a4524806309961cbca8c8c8a804300f40058d0905120b5c37686ef0dce1b2c66181cf010e139469f956b082213046458a8b00423182043c00b1a120374044814c8003021c000408988ee352a000c0010d921964000809908c2194c24c40838c461962000c09908d2000400586ed0dde1b9c044848f2ae2342401f80ab18c254cc67692130e5a1cbc39d875902aa329c0ac8cc3039a1b2c09d92ed01ea32b46da81ab0322020c64540ab813202242479554811302640448498814f28dc128408981321b2435e866b27d61b24000866b0c46094489d88cd00161bb435d86ef0dce1b2c04495331dce36d40aa81590ca23284040823711c2328c64f84f7032603ac292860907a6226465240898d920004335862304a20264234800b0dde1b9c0538c97191e325401f808906d6055c1e883fd032603b464940898016325419e83530112324a053c6c9000219ac311809908d21af4950803b04a2002c0ab80ab067a0d4c0538ce3011233fa055c00b0dde1b9c364836b07a20ff4076820719d6064c68340a78076002c19e8353014e33ac0448d06814f0d4c19e81570076002c2a380a719663374022872d0e5e469c39d8971211633c49178c80814f055c365833d06ca0d4c1a88089180e33841e98cb08133563405e806f00d5025e3648fd481231b2c20884c10885000600080871a1d0236365848b25c9021e02a800b0dde1b2c1288b4d04a6110c26580808003002c3648cfb007e021c68c86730cd6123c23486231a2202340009213011f1cb43f890c4811b002c67d80dd1626346c045c4ed1c85022614182d52bda484a043c00b0d4e33ea037c489090234aa035cd270906352a02dc03f007a3332023c64d0cb1010e0d38042801701bc0a5800b00de016c35f922306bd002e037805b008e002c037805b06ca011c03786c90d7a34640358fd4810b1aec3648653115a3f52037c05b0b4a011c03a830b061a1b9c47c405b810a01bc03a86ef0d92011c35d86bd05d6113c957876d2a9a016c37d935a810b01bc03a8c1d0dde247c91f86c906d6011c3738d0d0e021bfc7dc822728be1e443468cb5255e34540e7876d1906000402d803905c211846c28d1304c2125203ac6c90d9601c60068b3c80df1afc03782eb05d24eba037d20d067a011c364844f062e4abc068806f00e202f4ac68fd5198635142eb8d190c8e0d3c1a98d511a42329c27182e5021d01c635e806a80df1af402d806b88c254b202dc6c9017a19cc7ea8d45191619bc5e88890808f1b2433586c90cb2011c68c83e10dce54ec023805b00d234641f080590dce029a034c6c91679011e02c86e70d92196460e923f2a2a346419e814b194e089c66181cd027e4484399806905da04449578047191611a456a4069867a1b9c6a886ff0dfa1e9c1a7879113c233b46a280d105c6138c087405b8d96003202cc6bb00ee01e43418a18808f351405e85d7261e11f4695404182260262016c09f0019007e06b830880332cbc00c800d18b6007ca388bb2803f006457c800d18b62ddc00f8c07060e00b405e93fd18ae006c1bb8c59073e2f8ca0b8c091e0500b600c800d18b60cf400f94c108d219b455c8c58803f003489a8c5a8033003462d87070d922ddc89a8c07003202f4886916f06ce2be462b8bb3060e0ddc62c8b2f17c60e54152903300360e7c9988767171e0e342c6899b00de2d344a0401b8da2457c8ad91528033003462d91350e0e11a436f910d06ce19b462c8107165d0036006801f154200345c4801b003200349a88c728037000c006801b005a21a43f1801918a22d8c603400d8082007c00c8003001a31446038af9151e315c32e86cd0e510036001801900b21b4c00f8041001a0dac0238a63153e29e451c88a7014229c451e887304f208fc7d94047a6a2046c5e18b051e1a31c2006c059003e0064023800d17de4d44538400d805a21a43f18867106e217c40f880d0f622174001801900b2007c02091f323ee3f6c123811d022e2a7c54c8a79147204543668573049202b48af89030c9e073c1d18a950a5a1524006871d0b7e102c0b2404780061b4c023405980322e0c001801f00822b145bb8d5316c22dd45c34057871a4c2ca654041803e010405e80570036283c0168867106e2e2455080030032557c0b09351266a301a02bc057005a219c41b8019008202f4aaf801f0006016c02c8b831aa64cca02dc0030032557c00f8c51180e) (q (ReplayFast.packedGroup 6 0xf441288623003e1a8c66d8289007a0cfc69c401f9a8e34c466982d9051200f4056872d0e6a1fc43d694ed003e34ecab58c88806f00c401282510042005c3118001008a18f402180371a6101162eb8b9e8087016c31186bb0d92192433984690d4634e46968cdb1d0a4a4c05640318042005c000863f0c8e35143518d50804b008400b8001004a34c469b863d0d4634e2012c021002e188c000800b0dde00c431e8d450bae02f424b80c1059e3364ab5803d015a009469f40318042188c00086bb0d9219243398469006200dc0218d2d007e3a143f987fb0e761cdc65580ad191a09fc66d40438d46008201bc00b11b6351c0458d248063002c37780c1059e55ac0188cd31a7600f453a80ac80631a8c66d8d41007a02b4012d29324bd008600b86230002002c3778d091a0a18fc31e80df1a02342c2398021006e320403a82c729ba33ec012835319fa328c17281d9006246dc0218cfe806f002c68280210dde1b24365807b059e01c2010c00b01824a9413f8cff006e0a1464040178016005c0008d05090e02f432986230d3e342c3238d01092e121c00580c11992008448d4043aad6340a010c4df14a9005e329862300021a843558d470c8e34c423c80bd092e0304147800b11b61bbc3648cd3007a24a469d956b059e005a000c04700020084329849908c20112000c04700420004245804300b201ac031806f1a79018e00586ef2ad6130403182cf022a01a2037c04700d6002c683800119aa00f42458d33004227ec311804480d7011c245800b00de01dc035807901b60264659406b800201ac0108653008e122caad806f008601642348953010e00f405680830e661dfcaa9819101d606cc65c84a3294a34743e38d34810f03740c880eb091601642348953199e1394041803b192206cc6578bb701b21ccc665877f0f8e529466b406b80ee01bc0008021008e122c0358079010e333c63e80390105021e00586ef059e1b2c46a84690d9200f4056872f0e76020c642807d032255bc08a835b1931020e364808313f501e6000802100161b246808cc9051a00f4041892880ef01bc0008021008e122c234800b099601ac03b8d0119920a343e8407780d60a3c03b8ccf18fa00e43c44077807a02b4396872f0fca1cec7a28c8509ca369a037c04708d20004005806f0982132c6688d0300f2321a037c0010042011c245804300b211a44a9865300161b2c03780eb2ab655ac02781911a5e33446818443007a02b4201872d0e661fc43bf87311a8213dc29280cf0bca08340e491fd197501be0008021008e122c021805908d201bc000811500161bbc167806880df01ac005819100c633446818c8705161e6c90e807c80c71bb437786cb082202445458981131e071a02cc6530d760bdc3249556808f025c0104045aaae0082021c0210ca61aec364804680431af401084f30111008603780010d9200846a58cd5091e02d4335402180de11a401080010016016404680770922016c021808700c60114396808f1992484c662408f88d2002c0568cdd05020192022c00b0fe2469c04780450161023e0058cc9198a331c1418f2c810f11a4043872d0fe2469c0478469001602bc058cd0119ba33fc2028281016502be2348045851255e402290c519c5010e000806f0042016404680770922016c2348043047a46c403180870e5a1fc468890c51a1d021e0058a9d196602b4657406381de2392021c2f5092211a400586ef058e018c396808708d22a7400586ed0d9202b465981e311de2cf40218012815b0a24a4e406380161bbc163849108d21fc4047806319e6431467a408f88d2333c8628ccc80c71fc4234800b00c634048628cfe80c711a4364828901ba0b4c03187350f5a0c241e8801280ef11a40058d0919b20a2406e803d00ed023602c806f08d20084000800b091e122c6848cd900b60a2406e807780c61cb43978759234e1cecabc8ced015a0bd466c800b1a121bbc11e807701de03ac66182cf1916484403e8195195901de03b8e8311b2329c9768cac80b301bc2348001011a122c02d848f19b2002c684828901ba018c397873b0c46008402c80ab01d6023c67680c5067a264ca8a40ab99b2002c6848f451915023e17a827b15260d3ca68408d80de11a4000800b0dda1bbc373808d1a12336424c8d370512037401e82070f12318469f8053012102363119592811313d42b3406f80021b243398cd91a9601bc058404580163404abc8ce4804301143118001011a02bc234802119b2333c248805b199a023c043c00b1c123322010c0af08d202340228623001600f40108d011a6e347414480dd05ae018c3968735234e1eb4abc8ce50c7a34e4063808719ea34d403b82ef118e4afc65c4021807a011404680af016a11a4311800b0d7602242488d091a4219349af828901ba0b5c01082f700c602ac077872d1a9e1fc40bb94ed1a7d022601e8045011a02bc05a84690c46002c24c808919fe0a2406e80630e5a1fc48d3957919c618f4ae68d2c815707740554089807a11a4311800b080a02dc05c828119f6337431e8d0b09da114c3fd8737153a32cc0ac8088817300f423486230016019439687f1234e114c05984ed19ba18f4685406588d2019205bc405007a11a4311828901ba018c39687f108a902d623486230016352c6838d33092200f414480dd1a4e) (ReplayFast.packedGroup 6 0xac02b8c78802b00240158b8b17ea00545518b790042359c0898ed318b500565fa8009005631d45c58c1b143e16e463c8b3d002a005c58381190126091c5e7839f23e61ebc3db9151102201b462d806b0136059c5a289c313e607140a5820b128e05641ae406d81260054096853880572cf40158a1f00da31e2015c02b010a311a015cb8b17ea0e64385800900562a8c623842502ea316a015c70b0105009e01385ad214e00ac63c4027967a16b40134089967a31e40548c468107011c623408190ae0022039cb3d143e150c0258b4113c631dc0ed8bcf06d60284586405580960d32015c05702ce306c02a8b8b143e311c59e864f002a027c0048c5b00d600ac5fa406b8126005c12391f325861ebc3db87b10526454440887db059626a404d82fd276100ae34082a50056020a02bc0550bca2cf403580570c9e311a02bcaa31716027c62d811b002a002401082a51812015c7d9406b95462e2c60d8055167a027c62d811b0bca2de41cf83d7188e1f6c32787b1001222c401083c5179d015663a8b3d002a01ac623404d80520062024c4e906821e4a018c0150049008e9488049017a389ca388625004644d4188804d00624b3c2e78c531de216c45558ad708ee397a024c04d0092389c96784910b9e314ca31404d8092389c4c880f68093012402a8e27091e1c348b792cf062a173ca31850906f6069453d804d04ba055c4728b5680ab0124011808f0a2e2caa024c5091c4e0124948863b0cd901260b992cf0896173c02480bd28e200c471380230e1a4e1430486250b620224555404982e617f43009385137a5134086403184a2008e386808b0092008c039808d0061008e94885cf00aa012427b808b259e44d43868f032002182422586f10102247c77380230a3a3a0c0ae402380aa1c3430480491c4e4b3c781844b011616c42d78b4d2afe37dc37880811dce549c2d98315004602f4336846f2a7a2a2202ac049011617f430088cd1379012604588cd0092173c9c285010c0e028c7814049811e022c02a8b4d0092160c221408f9192125405e408b8116023c2e79060811f022c1079135062d022e302808b1756227a045c08b0de20b1c2d985b10c0a02340528091011e174c9c289c9029d0246302808b011a039ca31408f819e24349ee408d8b6616c430080eb07ba17dc78193850f420572045c605113d02264d78ad680030004127408780022f1a042c00101fd020e000813680f300046124077800230ea03ac001151901c6000911c80df0004710406b80022002034c0012b31018e0008de880b70004a7e405980025062023c00121e9011600081b480870004a5b404180024bea01bc001133500c600082c4805b00042094027800244a2012c0010de500865518b79171651645fa401f8b560022005c00b001a027c58b400b8006002c8ab800c8013007c0048b3317f230e200fc021003e004a010c02d18d5007e0018c6a802f01040e140099666002400b8c6a801300240248c38802f003400f86d3002600a400b4009803e303462f8a9503fa0024286802118d6009443883071601009628685711c4e194c01281fd02420c1c3ef87e10e4a20dc38a402595ea009c55740218a1a15dc294401f800644d4635401797762e845bf831d012a17343e9824702263b4c08a400b8016194c19e80e50ffa5422005c00b0b9a091c08a87d302263b4c006400b801a027c5884001802e000400586c9003e188c0188021004a33c466e88db1e5a469c396806708d2198c3398d08804b1b240108031003e188c00b800100161bbc0128251146e08ac46d803719d2350c8d3872d00ce11a433186731a8900de00588db006e02f4355800b0dde094451b822b003a0b2c5a6913b0c46019c39691a71a86010a01bc6c908d219cc33740218062007c00b8001004200dc00586ef04a228dc00e82cb169a44ec36488db051e0a0c6748ced0ce6010e2348ced0c46010c67195670e5a1fc4742846119c9010e3658e0f2ad655fc6728ce70126497c09987fb0086324a01bc03100161bbc00b802104a228dc00e82cb169a44ec00f862300021b243658d0519ba236c1438d090ce611a401b8cff147655acabf8d030126497c09987fb192a010e39b9428806f188c00584611a02137c72140318002002c0188237245e094c02a80371a0a32040218cfe806f00dc018823704a60154917801700020a0c6748c7f19c6010e23e89d8806f00c49178001046e094c02a86ed09b22bc2018c01f002e002c0128031010a3422018c00b004a332400b8cdd045a00f400088db1a0a1b24010801f0c4619cc234879b0e5a469c132957b0c760cfc6804025803e1b2400b8021004a188c000800b0dde236c0188ce90d561a8c6768cef0ce62ac431d8469059e33943cd872d0fe2497c7428ce72ad6338a018c01f0d92005c0108025007a188c00095790f1a469c39d872d242611a433180430ce635140558147290634aa012c623002e00046628cd309b61aac3518ccf19b218ec66d402180420a241418cc48043002c664828119b9007e000800b0d9219ac32c8d090d52351200bc00b0dde1b2400b866b0cb23b24684801f19b20b1c1448ab0803f002c3778235014d005e00b8031008600940108001003e00da021c0010d9211a433985d6803f0944311801f0c7a351469b8cd9051250ba00fc6c90026)))) (q (q (ReplayFast.packedGroup 6 0x318c006409f800e307204ecbf90019026e609800c8133001c3c34097800e291a049c0071405022e317800c80ff001c6a9407d800e13e203bc007082901d6a9e800c80db45bc0064069a70a0032033d331001901968ca800c80c7001c42c40618dba003202dc7070019015e0038c1880a7001c571404d800e301a021c007180101060038a78807f001c608403d800e2d8201cc007182d00d6333800c8067001c5cc402f800e0c4200bc007163900460038bd4800b0034713800d000a000c039801106ce003433380730dba05540ac802f1d723d8406d803300b6000400b803d00c21cb439787590e76010400680730dba00d4045957c806b35a46e24033800e3fa418880db020a00cc1608dc5000200e46da806103224992019c0070d8a3fa418880db183a48fc00b803d00c21cb439791e90e7600d47ee8033045e30841db836d069a48644ae82df203d00d615c82b71b8a009403f8191032a3c54a7b806c8067400c7ee822f05ba0a5a017c00d0cce4534a998ec90c4a010c439827b1f5a3b4456f907305a200f442180610e5a03a47b384ef20ca1a2c83840179f2e45347d640118022005c0068667002600b65b68b46802f00441408073000a502c00680070cce005c60b825f06ce2e6200bc00d0ca61ab4343833b0f621f6c9e7915e8023001c0068653000a00445628ef50fb62134356868715c64f3c1ea4011812e1e143978064800b03740088283000a00f411685ff1a91004e4ce800c801f1b7c006400580020044001800d00e61c1c71381550cce056400780511dce44ec1288795000a04cc11b8e77073a023c03b837b002e2dba007c0dd0506019c39988190e5a469c3ac82d51f9a3ab47aa90a9039a3eec074813b0026003c0268d430df61a247e9401d802a015c2b440118002000c031801d00a6004401780332ade001c17e844312c6195a008c00d00060074029806301ba0bf40398011051e0a247e88f970cce12340a091b11d9244cc13c8fc51f763e74016833d06a6038c75680f503b20512008c00d0006007403180350cce1234601805301ba01cc7cb901b201a00f46a4872d0eb205540ac8eb91ec2073409d801101ea13944b69010806b000c00e805300c6037417e8073007e3e5c45c803d1a921cb43ac815502b2126c75c8f61081e00d4020c0f510a500fe0068c03001a000c029807306ce09d424d80bf081e19140208034803b1274006800700c6007403480dd000601cc3338075200e3e5c80d803f1a921cbc399873b103205647b0807d14722b8c0fe801280fb003403986dd032201f46e2808b837206ec012407598060032034c00d01ba01cc14782891fa23e5c7e08667286a00fc13c8fbb067a0d4c75681d91b56018200ec02f003a018c0018073026605640c8808f00ea0a247e68f971f823d5423280691f9d01d6006849d0cce01cc1b3806301ba019c3978785182608ac8038f97007e0932031c00300e601440318ee72a6644ec0ac90071ec204cc047901b0322119403b901c80c7000c17e8b4d00a23b9c128913b088608dc4708132800b003436e8ee700b608e403a8782800700340318003009e199c04580051ca9022e427800c800b022c73280dd00c6000c14180670e5e1cec00280931cb9001691788490009024e39691e91175022e006800700c6022c001804f0cce01cc36e892f247e307415a82c11d7e39740028e5504660b6c113913b1c8a035453280610e5a1cbc8f4873b243201fc1b68191030e2292031c007001a000c027808b1146393433380730dba024c7328c1d0132089c10792af062e001453280d1050239540308063229a1cbc1a781530e764cc403f8597114902660498007001a399410792af11220012049c00d0006013c0498e4d0cce037401e8d490e5a1cbc8f48785012e3954764923b1cb9025e01e9268812b0d9c006409385123932045c0070622195c732404f9c4e0032001ce890006022c73f4003801a024c027807300063a2c36e871a809f00040018e8b0c7e3954311809313223a34207844126ce013c72680050502365425c878c81273a240788e7a8007194c001407580ea43dc1284091a15641bc80d8ee917fe4aca032c03d00c901ce967800c80d7003400383950e0e0a941ec81fa8047008c006402b80020062014c1750055001e89a800c8003000400640039d1201cc745400180023b4c003800102c619b40008ed320f6538c83681f700d614cc9fb89550a3e000c2b5814902ae53dc04f809d005228f2001c00102c614cc038800120f6000c0b1899120da07dc374809f03c21bfc2b2815d01fa2c5a000c12f0a6640b4048913500464b3c04f8e27000205540ac83110cda15ac31f809318920d5a049c09f156102463e08007800e2caa014c15b01062292001c99d0052000a046c55f011d008602b802080c311a4030406788d2019a009c4690025022e23b80bc811311f405e405d80ba02f2042c50d0179020e24280bc80e7122405e406f8ae202f2004c4af001101b62c8800880d716a400440578a760022026c1f504d500ae3278008802b1764004400380062cf2009c0030af9003600180148017185c14f943f0d220bea001c6d3000600342a2800b009a004a013c4d50b2a1342010c59d0011005e341806f21fe084200acc47143e22ac00a80270b5602246aa4015802a005c0398c78802f) (q (ReplayFast.packedGroup 5 0x1edc41b8015004207f404e8a38804300243d9949f0be50056000809d00321aa496d8a38801f004c569400d810a17ba005c01300b6005400f808100ce01f4010837f00f100260308072800f000403980090142013c01a86230876022c047863f001a009401d8027008a00bc8818007013e23d417382d100164d0404190bd206e42d41198edd09d2003a022c08320b500ee0419006804f01cc16a8025001a013c01a80a1001210ec047862301ba020c14180050076017ca35872d02ae44848d38edf296209a485490b92142023407e8070804b003402780350142002421d808f0c7e40240128af105064172012c073009e00d4004843b0116003486180a1011e18fc80482e3216e138c31182fd220636c41198edd001f1f5c3d1400d809e00d40448073001a013c01a800901562bc4050843b011e18fc045800520de406c86a802f2206001c04f88f500ba002c6c390ab2682055c865804901590036027803501e100260118073004a011400080a1009e07d403180970126055c04a8077004e006401a800900de003c047863f0019003e9158275001900265c18bef15323f6c08d8d670f6e007c3ba800f0346021c004807b097e18ac9158d5e808b0004050804f006a008c03180970126009c1ca809100322a84639808517f60012013c04f00c6028400c8a3d006a2cd400b80850c5a0014837811b004d0096039804f00c200dc0398025009e01840238001006a004c02282912456082419880710abe01f2022c073009e01841048215006e2cec3478322804b01cc02780610b7201140d48024808b01cc0ac85b9014201149b581c4808b01cc0278061008902ae578830700850286027803521d6028431d8068814301cc027803521d6314a048c391054a4cfc477408b806a18ec086808e80b3011c5884027860e2a92007c4d100b2009a006c085012100160118003800601cc002805b001e02543368b35014a31ca001c02b000a01cc001805b001e022c04a854500de02a4047800d17fe18fc04d400d815242dc047866d005e0034003863b0c7e028402880aa815318ac7e68289050241bc80d922b2281022e001807302b2025400280010116368400c802300b6003c05880af011e01bc77280691f16005405481df158902c66d08ace815f008c582408b81162c14001807300b605540578ee9016600940dc81ad016102ce03981551dd206ec0d780b19bfe3d1c9648dd0815f001402d800100de2ab40238aee815b03c477440ab81e22bfc7e64051872a01445a6913b1b6a04a40d78024801b083c0064007800e24ba054c00703e5029e0038212814b003400381068147001c32b40a1800e) (ReplayFast.packedGroup 4 0x274622809d009e194c016830706ee2f6a016c0550096091c1c8935905fa1ed2014c0130002016c0c880190012046c0078021004600a4368825f291603ec3d8839f07421f6c0168b8f02422fba016c12118e500a6000801902362f0c18381fd0242482c3ed8b930f620cec5e6824700d500860008021003200240518a3d002e004c58b92db004b008c59a402180262c5c0078623013600bc02780170002016c12f8023060e0ddc7f5862d165200dc5f74009801e00940048015170d00260128b87000e013c00480210052183c5b84029804200945c3804f005218ec0038b83010a001408988dd00d100860128b87009e00a431f8021007a0c1c004850500462e0c28f809910e22b5c528804704a100a60278021007a0c1c0048023170602144388a510052016428f40298002008404780130151009601280231705009e336804e804b013c00480130c4600b401e830712661794010809b1fd6027c01782271ec62dc404e807e8043000401e805b0046004c0278b830ca60c1c0108b870c5a2d1c1bb8b8916aa01ac12390d90f2e1f7c5b8809d00fe240a010c00100da01bc5bb4015806a013a007cac50002003c123804f00122ac45788b0b003202740358a3900522b6a005c1df0a9e002a007c05300462c145628ab115e2003c027831d26b2))) (q (ReplayFast.packedGroup 3 0x1a3463940078002001400c8027001e001c9ec800b03fa002400b802500b6046c0ef801f0061005e00980231785002e02d8001000a002400c811b060e240c7238f6f25ae1f6c01787b100264cec5e680510d0100160218001004600fc0088039009e00d4042804d00de004c0198009002e010408d800b0009005e02d8047002d004602d801b0042004402380428023000402d8029001e097c3688009063a006c02680210082046ca4580fb0f5e0e7c3dd8349026a015c5c7801102ea0072014c01b002600ca00dc05b002600a4004800f004200b453180a700360ddc1cf8aa1171e29c2016c0130012003c010809d1752) (q (ReplayFast.packedGroup 2 0x310c04e8b38800300040018b3b013a3112001c0230056004c013800f000a02943468075166a01942de806f073e00346f6915e8003000400c800700122a1c08d80230a3e000c0428c3e800f009c0038a3d0026029455040078002001401380190012001c03780130046003c5e1948b0f621f6c8af839f00ca) (ReplayFast.packedGroup 0 0x1002a0044015800500262f2c0118c710012003c18392db153e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41008 : (runProg 6 (evenMask 217) (s41008,get4 s41008 0) p41008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h28 h30 h46 h54 h56 h64 h68 h76 h84 h90 h107 h108 h114 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s41008 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,Z7599,(R u1 Z4 1)⟩,⟨(R Z779 u12 12),Z4643,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1658,(R (R (R Z5602 u38 38) u50 50) u114 114),Z1658,Z1658⟩,⟨Z2495,(R Z7031 u108 108),Z2495,Z2495⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4060 u90 90),(R Z7742 u28 28),(R (R Z270 u22 22) u38 38)⟩,⟨(R u4 Z973 4),Z4995,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1833 4),Z6058,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7155,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4228 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 Z1189 56),(R (R (R Z5166 u50 50) u84 84) u114 114),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u71 Z2022 71),Z6506,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z7302,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z635,(R (R Z4400 u50 50) u114 114),Z635,Z635⟩,⟨Z1484,(R Z5395 u90 90),Z1484,Z1484⟩,⟨Z2310,Z6911,Z2310,Z2310⟩,⟨Z3475,Z7456,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3737,(R Z7627 u108 108),(R u65 Z24 65)⟩,⟨(R u76 Z801 76),Z4704,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1706,Z5664,Z1706,Z1706⟩,⟨(R Z2556 u114 114),Z7056,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨(R u7 Z304 7),Z4091,Z7771,(R u7 Z304 7)⟩,⟨Z1054,(R (R (R Z5043 u50 50) u53 53) u114 114),Z1054,Z1054⟩,⟨(R (R Z1894 u38 38) u53 53),Z6182,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u56 Z2885 56),Z7182,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4271 u38 38) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5247 u22 22) u38 38),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2078,Z6594,Z2078,Z2078⟩,⟨Z3328,Z7337,Z3328,Z3328⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4446 u50 50) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1554,Z5447,Z1554,Z1554⟩,⟨(R Z2345 u125 125),Z6931,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3524,Z7506,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3792,Z7676,(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R Z4937 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1762 u114 114),(R (R Z5734 u38 38) u53 53),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2651,Z7075,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z326 71),(R Z4136 u84 84),(R Z7813 u108 108),(R u71 Z326 71)⟩,⟨Z1114,(R (R Z5080 u84 84) u90 90),Z1114,Z1114⟩,⟨Z1951,Z6338,Z1951,Z1951⟩,⟨(R u121 Z2961 121),Z7232,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4320,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z1358,(R Z5314 u90 90),Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z6670,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3378,Z7377,Z3378,Z3378⟩⟩,⟨⟨Z701,(R (R Z4491 u50 50) u114 114),Z701,Z701⟩,⟨(R u127 Z1589 127),Z5486,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2423 u43 43),Z6964,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3579,Z7541,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u12 12),Z3860,Z7713,(R (R u4 (R Z163 u3 3) 4) u12 12)⟩,⟨Z935,Z4959,Z935,Z935⟩,⟨(R u107 Z1799 107),Z5818,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u56 Z2684 56),Z7117,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4192 u22 22) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R Z5120 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z6414,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3120 u108 108) u123 123),Z7272,(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u108 108),(R Z4356 u53 53),(R (R u76 (R Z596 u68 68) 76) u108 108),(R (R u76 (R Z596 u68 68) 76) u108 108)⟩,⟨(R Z1392 u123 123),(R (R (R Z5346 u50 50) u90 90) u114 114),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u107 Z2228 107),(R Z6891 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3428,Z7418,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),Z4562,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1637,Z5544,Z1637,Z1637⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6995 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3618,Z7579,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3692,(R Z7608 u108 108),(R u1 Z12 1)⟩,⟨(R u76 Z785 76),(R (R Z4652 u50 50) u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1668 1),Z5615,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2503 u108 108),Z7040,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z288,Z4066,(R Z7749 u28 28),Z288⟩,⟨(R u4 Z982 4),(R (R Z5008 u38 38) u53 53),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),Z6082,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u56 Z2831 56),(R Z7163 u108 108),(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4247 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1203 u22 22),(R (R (R Z5178 u50 50) u84 84) u114 114),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u56 Z2036 56),Z6526,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7316 u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z647,Z4414,Z647,Z647⟩,⟨(R Z1495 u125 125),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6917,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3495,Z7478,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,(R Z7639 u108 108),(R u65 Z28 65)⟩,⟨Z808,(R (R Z4905 u84 84) u90 90),Z808,Z808⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z5681 u50 50) u114 114),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨Z2623,Z7060,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4099 u50 50) u114 114),Z7786,(R u7 Z309 7)⟩,⟨Z1064,(R (R Z5061 u22 22) u84 84),Z1064,Z1064⟩,⟨Z1900,(R Z6254 u28 28),Z1900,Z1900⟩,⟨(R u56 (R u54 Z2894 54) 56),Z7204,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨Z473,(R Z4276 u90 90),Z473,Z473⟩,⟨(R u121 Z1276 121),(R (R Z5261 u22 22) u38 38),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2082 u120 120),Z6618,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3339,Z7347,Z3339,Z3339⟩⟩,⟨⟨Z681,(R Z4456 u53 53),Z681,Z681⟩,⟨Z1564,(R (R (R Z5458 u38 38) u50 50) u114 114),Z1564,Z1564⟩,⟨(R u126 Z2380 126),(R Z6936 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3547,Z7515,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3824,(R Z7690 u28 28),(R u1 Z44 1)⟩,⟨Z866,(R (R Z4941 u38 38) u90 90),Z866,Z866⟩,⟨Z1766,Z5761,Z1766,Z1766⟩,⟨(R Z2660 u123 123),Z7084,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4144 u84 84),(R Z7828 u108 108),(R u71 Z330 71)⟩,⟨(R Z1125 u118 118),(R Z5089 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1961,Z6358,Z1961,Z1961⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7237,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4327 u38 38),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1365 u28 28),(R Z5327 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6690 u108 108),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3385,Z7391,Z3385,Z3385⟩⟩,⟨⟨Z705,(R Z4516 u38 38),Z705,Z705⟩,⟨(R u127 Z1595 127),Z5492,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u107 Z2428 107),Z6969,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3595,Z7551,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z194,Z3864,Z7720,Z194⟩,⟨(R Z942 u3 3),Z4967,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1818,(R (R (R Z5824 u50 50) u53 53) u114 114),Z1818,Z1818⟩,⟨(R (R Z2713 u114 114) u120 120),Z7126,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4200 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R Z5133 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z6430,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3202 126),(R Z7283 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z602,Z4372,Z602,Z602⟩,⟨(R u76 Z1439 76),(R Z5356 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6895,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3445,(R Z7434 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4567 u50 50) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1642,Z5559,Z1642,Z1642⟩,⟨Z2461,(R Z7005 u108 108),Z2461,Z2461⟩,⟨Z3633,Z7583,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,Z7618,(R u1 Z16 1)⟩,⟨(R u76 Z791 76),(R (R Z4674 u50 50) u114 114),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1692 65),(R (R Z5632 u50 50) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z7047,Z2507,Z2507⟩⟩,⟨⟨Z292,Z4072,(R (R Z7755 u28 28) u108 108),Z292⟩,⟨(R Z992 u28 28),Z5019,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1856,Z6114,Z1856,Z1856⟩,⟨Z2864,(R Z7168 u108 108),Z2864,Z2864⟩⟩,⟨⟨Z436,(R Z4256 u90 90),Z436,Z436⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R (R Z5202 u22 22) u50 50) u90 90) u114 114),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2057,(R Z6542 u28 28),Z2057,Z2057⟩,⟨(R u126 Z3306 126),Z7324,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z652,(R Z4428 u38 38),Z652,Z652⟩,⟨(R Z1499 u125 125),Z5423,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2328,Z6921,Z2328,Z2328⟩,⟨Z3503,(R Z7491 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R Z7650 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z821 1),(R Z4909 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1743,(R (R (R Z5694 u50 50) u53 53) u114 114),Z1743,Z1743⟩,⟨Z2635,(R Z7064 u108 108),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z4108 u53 53),(R Z7799 u108 108),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1074,(R (R (R (R Z5067 u22 22) u50 50) u84 84) u114 114),Z1074,Z1074⟩,⟨Z1909,Z6298,Z1909,Z1909⟩,⟨(R u57 Z2941 57),Z7216,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z484,(R (R (R Z4291 u50 50) u90 90) u114 114),Z484,Z484⟩,⟨(R Z1282 u90 90),(R Z5275 u22 22),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2100 57),Z6634,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3353,Z7352,Z3353,Z3353⟩⟩,⟨⟨Z687,(R Z4470 u38 38),Z687,Z687⟩,⟨(R Z1578 u63 63),Z5466,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u126 Z2388 126),Z6940,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3564,Z7520,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R Z7696 u28 28),(R u65 Z69 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z4946 u50 50) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1787 u3 3) u43 43),(R (R Z5768 u50 50) u114 114),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,⟨(R Z2665 u123 123),(R Z7097 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z334,(R (R (R Z4166 u50 50) u84 84) u114 114),(R Z7843 u108 108),Z334⟩,⟨Z1129,(R Z5095 u84 84),Z1129,Z1129⟩,⟨(R Z1971 u118 118),Z6378,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3033 57),Z7243,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4339,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1373,(R Z5332 u90 90),Z1373,Z1373⟩,⟨Z2171,Z6710,Z2171,Z2171⟩,⟨Z3412,Z7400,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4532 u38 38) u50 50) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,Z5511,Z1606,Z1606⟩,⟨(R u107 Z2434 107),(R Z6978 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3609,Z7559,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,Z7724,(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,(R (R Z4973 u50 50) u114 114),Z958,Z958⟩,⟨Z1823,(R (R Z5838 u50 50) u114 114),Z1823,Z1823⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7133 u28 28) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4207 u22 22),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5142 u38 38) u50 50) u84 84) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),Z6450,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3209 126),Z7293,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z615,(R Z4380 u38 38),Z615,Z615⟩,⟨Z1464,(R (R (R (R Z5367 u38 38) u50 50) u90 90) u114 114),Z1464,Z1464⟩,⟨Z2253,Z6899,Z2253,Z2253⟩,⟨Z3452,Z7442,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z751 71),Z4583,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1649,Z5570,Z1649,Z1649⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7018 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3642,(R Z7589 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,Z7622,(R u65 Z20 65)⟩,⟨(R u76 Z797 76),(R (R (R Z4680 u50 50) u53 53) u114 114),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1700 65),(R (R (R Z5639 u50 50) u53 53) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z7052,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z296,Z4082,(R Z7761 u28 28),Z296⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5036 u50 50) u114 114),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R (R Z1868 u68 68) u108 108),Z6142,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u127 Z2869 127),Z7175,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z457,(R Z4263 u90 90),Z457,Z457⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5218 u22 22) u53 53),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2069,(R Z6562 u28 28),Z2069,Z2069⟩,⟨Z3321,Z7330,Z3321,Z3321⟩⟩,⟨⟨Z663,Z4438,Z663,Z663⟩,⟨(R u126 Z1541 126),(R (R Z5437 u50 50) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,Z6925,Z2336,Z2336⟩,⟨Z3517,(R Z7497 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3763,(R Z7663 u108 108),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z845 65),(R (R (R Z4915 u50 50) u84 84) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,(R (R (R Z5726 u38 38) u50 50) u114 114),Z1756,Z1756⟩,⟨Z2643,Z7070,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4124 u22 22) u84 84),Z7809,(R u71 Z321 71)⟩,⟨Z1105,(R (R Z5075 u84 84) u90 90),Z1105,Z1105⟩,⟨Z1920,Z6322,Z1920,Z1920⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7222,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4307 u90 90),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5298 u22 22) u50 50) u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2119 121),Z6650,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3372,(R (R Z7358 u28 28) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z695,Z4484,Z695,Z695⟩,⟨Z1582,Z5481,Z1582,Z1582⟩,⟨(R u126 Z2394 126),Z6948,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3570,Z7533,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3841,Z7706,(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z4953,Z917,Z917⟩,⟨(R (R Z1791 u3 3) u43 43),(R (R (R Z5775 u50 50) u53 53) u114 114),(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,⟨(R u56 Z2673 56),Z7107,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4176 u53 53) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5107 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u118 118),Z6394,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7251 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4347 u50 50) u114 114),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1384,(R Z5340 u90 90),Z1384,Z1384⟩,⟨(R Z2186 u108 108),Z6887,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3422,Z7409,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R Z4548 u38 38),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5526 u50 50) u114 114),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6987,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3614,(R Z7568 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4055 u22 22),(R Z7729 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z967 u84 84),(R (R Z4985 u50 50) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u4 Z1828 4),(R (R (R Z5858 u50 50) u53 53) u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2761,Z7146,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z392 1),(R Z4216 u22 22),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R (R Z5151 u50 50) u84 84) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z6486,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 Z3247 127),Z7298,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z628,Z4391,Z628,Z628⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5377 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6904,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3469,(R (R Z7449 u28 28) u108 108),Z3469,Z3469⟩⟩,⟨⟨Z762,Z4630,Z762,Z762⟩,⟨Z1654,Z5591,Z1654,Z1654⟩,⟨Z2484,Z7024,Z2484,Z2484⟩,⟨Z3649,(R (R Z7593 u28 28) u108 108),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,Z7600,(R u1 Z5 1)⟩,⟨(R Z780 u12 12),Z4644,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1659,(R (R Z5604 u38 38) u53 53),Z1659,Z1659⟩,⟨Z2500,(R Z7032 u108 108),Z2500,Z2500⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4062,(R Z7743 u28 28),(R (R Z271 u22 22) u38 38)⟩,⟨(R u4 Z976 4),(R (R Z4996 u50 50) u114 114),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1834 4),(R Z6062 u28 28),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7158,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4230 u22 22) u50 50) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u56 Z1191 56),(R Z5170 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2023 71),Z6510,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7303 u108 108),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z641,Z4404,Z641,Z641⟩,⟨Z1485,(R (R (R Z5397 u50 50) u90 90) u114 114),Z1485,Z1485⟩,⟨Z2313,Z6912,Z2313,Z2313⟩,⟨Z3488,Z7468,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7628 u108 108),(R u65 Z25 65)⟩,⟨(R u76 Z802 76),(R Z4715 u53 53),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1712,Z5665,Z1712,Z1712⟩,⟨Z2613,Z7057,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z305 7),Z4092,Z7776,(R u7 Z305 7)⟩,⟨Z1056,(R (R Z5045 u50 50) u114 114),Z1056,Z1056⟩,⟨(R (R Z1895 u38 38) u53 53),Z6190,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u56 Z2888 56),Z7183,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4272 u38 38) u90 90),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1253 57),(R (R (R Z5252 u22 22) u50 50) u114 114),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2079 u120 120),Z6602,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3333,Z7338,Z3333,Z3333⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4447 u50 50) u114 114),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1555,(R (R Z5448 u50 50) u114 114),Z1555,Z1555⟩,⟨(R Z2346 u125 125),Z6932,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3525,(R Z7512 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3818,Z7677,(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R Z4938 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u114 114),(R (R (R Z5738 u38 38) u50 50) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2652,Z7076,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z327 71),(R Z4138 u84 84),(R Z7814 u108 108),(R u71 Z327 71)⟩,⟨Z1116,(R (R Z5081 u84 84) u90 90),Z1116,Z1116⟩,⟨Z1952,Z6342,Z1952,Z1952⟩,⟨(R u121 Z2962 121),Z7233,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z522 76),Z4322,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1362 u28 28),(R Z5317 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2128 121),Z6678,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3380,Z7383,Z3380,Z3380⟩⟩,⟨⟨Z702,(R (R Z4492 u50 50) u114 114),Z702,Z702⟩,⟨Z1591,(R (R Z5488 u50 50) u114 114),Z1591,Z1591⟩,⟨(R (R Z2424 u43 43) u63 63),Z6965,(R (R Z2424 u43 43) u63 63),(R (R Z2424 u43 43) u63 63)⟩,⟨Z3589,Z7546,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3861,(R Z7714 u108 108),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z938 u3 3),(R (R Z4960 u50 50) u114 114),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u107 Z1805 107),(R Z5819 u53 53),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u56 Z2685 56),Z7122,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4195 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5121 u50 50) u84 84) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z6418,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3121 u108 108) u123 123),Z7273,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u108 108),Z4362,(R (R u76 (R Z597 u68 68) 76) u108 108),(R (R u76 (R Z597 u68 68) 76) u108 108)⟩,⟨(R Z1393 u123 123),(R Z5350 u90 90),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u107 Z2230 107),Z6892,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3430,(R Z7419 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),Z4563,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,(R (R Z5545 u50 50) u114 114),Z1638,Z1638⟩,⟨(R u127 (R u107 Z2446 107) 127),(R (R Z6997 u28 28) u108 108),(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3619,Z7580,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,Z7612,(R u1 Z13 1)⟩,⟨Z787,Z4666,Z787,Z787⟩,⟨(R u1 Z1669 1),Z5625,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2504,Z7041,Z2504,Z2504⟩⟩,⟨⟨Z289,Z4067,(R (R Z7750 u28 28) u108 108),Z289⟩,⟨Z983,Z5013,Z983,Z983⟩,⟨Z1845,Z6094,Z1845,Z1845⟩,⟨(R (R Z2851 u53 53) u63 63),Z7165,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4248 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1210,(R (R (R (R Z5179 u50 50) u53 53) u84 84) u114 114),Z1210,Z1210⟩,⟨(R u56 Z2038 56),Z6530,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7320,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z649,Z4415,Z649,Z649⟩,⟨(R Z1496 u125 125),(R (R (R Z5406 u50 50) u90 90) u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6918,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3498,(R Z7479 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,Z7641,(R u65 Z29 65)⟩,⟨Z811,(R Z4906 u84 84),Z811,Z811⟩,⟨(R Z1736 u50 50),(R (R Z5687 u50 50) u114 114),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2626,Z7061,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4100 u50 50) u114 114),(R Z7787 u108 108),(R u7 Z314 7)⟩,⟨Z1067,(R (R (R Z5062 u22 22) u38 38) u84 84),Z1067,Z1067⟩,⟨Z1902,Z6270,Z1902,Z1902⟩,⟨(R u56 Z2897 56),Z7209,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4282 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2083,Z6622,Z2083,Z2083⟩,⟨Z3341,Z7348,Z3341,Z3341⟩⟩,⟨⟨Z683,Z4462,Z683,Z683⟩,⟨Z1565,(R (R Z5460 u38 38) u53 53),Z1565,Z1565⟩,⟨(R u126 Z2382 126),Z6937,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3548,Z7516,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R Z7691 u28 28),(R u65 Z66 65)⟩,⟨Z878,(R Z4942 u90 90),Z878,Z878⟩,⟨Z1768,(R (R Z5762 u50 50) u114 114),Z1768,Z1768⟩,⟨(R Z2661 u123 123),Z7089,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4151 u84 84),(R Z7833 u108 108),(R u71 Z331 71)⟩,⟨(R Z1126 u118 118),(R Z5090 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1963,Z6366,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7240,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4328 u38 38),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1368,(R Z5328 u90 90),Z1368,Z1368⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6694 u108 108),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3386,(R Z7393 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),(R Z4522 u38 38),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1597 127),(R (R Z5494 u50 50) u114 114),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2430 127),Z6971,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3596,Z7552,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,Z7721,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z943 u3 3),(R Z4968 u38 38),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1819,(R (R Z5826 u50 50) u114 114),Z1819,Z1819⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7127,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4203 u22 22),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R (R Z5134 u53 53) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),(R Z6434 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3203 126),(R Z7287 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z603,Z4376,Z603,Z603⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5357 u50 50) u90 90) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6896,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3446,Z7438,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4568 u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1643,(R (R Z5560 u50 50) u114 114),Z1643,Z1643⟩,⟨Z2463,Z7010,Z2463,Z2463⟩,⟨Z3635,(R Z7584 u108 108),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R Z7619 u108 108),(R u1 Z17 1)⟩,⟨Z794,(R (R Z4675 u50 50) u114 114),Z794,Z794⟩,⟨(R u65 Z1694 65),Z5633,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),Z7048,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z293,Z4074,(R Z7757 u28 28),Z293⟩,⟨Z1023,Z5029,Z1023,Z1023⟩,⟨(R Z1865 u108 108),Z6118,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u127 Z2865 127),(R Z7169 u108 108),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z440,(R Z4258 u90 90),Z440,Z440⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5206 u22 22) u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2058,(R Z6546 u28 28),Z2058,Z2058⟩,⟨Z3317,Z7326,Z3317,Z3317⟩⟩,⟨⟨Z653,Z4430,Z653,Z653⟩,⟨(R u126 Z1530 126),(R (R Z5425 u50 50) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2330,(R Z6922 u28 28),Z2330,Z2330⟩,⟨Z3505,Z7494,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3759,Z7654,(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z4911 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1749,(R (R Z5696 u50 50) u114 114),Z1749,Z1749⟩,⟨Z2638,Z7066,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z318 71),Z4115,Z7801,(R u71 Z318 71)⟩,⟨Z1075,(R (R (R Z5069 u22 22) u53 53) u84 84),Z1075,Z1075⟩,⟨Z1911,Z6306,Z1911,Z1911⟩,⟨(R u57 Z2945 57),(R Z7217 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4292 u50 50) u90 90) u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1296,(R (R (R Z5286 u22 22) u50 50) u114 114),Z1296,Z1296⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6638 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3355,(R Z7353 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z689,Z4474,Z689,Z689⟩,⟨(R Z1579 u63 63),(R (R Z5467 u50 50) u114 114),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2390 126),Z6941,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3566,(R Z7525 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,Z7699,(R u65 Z70 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4947 u90 90),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1788 u3 3),Z5769,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2666,Z7101,Z2666,Z2666⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z4167 u50 50) u84 84) u114 114),(R Z7844 u108 108),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5096 u50 50) u84 84) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1973 u118 118),Z6382,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3071,(R Z7244 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z573 76),Z4340,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1375,(R Z5333 u90 90),Z1375,Z1375⟩,⟨Z2180,Z6884,Z2180,Z2180⟩,⟨Z3413,Z7405,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4539 u38 38) u53 53),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1614,Z5514,Z1614,Z1614⟩,⟨(R u127 Z2435 127),Z6984,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3610,Z7560,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3903 u84 84),Z7726,(R u71 (R u65 Z221 65) 71)⟩,⟨Z961,Z4974,Z961,Z961⟩,⟨(R u4 Z1825 4),(R (R (R Z5839 u50 50) u53 53) u114 114),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z7139,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4211 u22 22) u38 38),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1171 71),(R (R Z5146 u38 38) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z6462,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7294,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z620,Z4382,Z620,Z620⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5374 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2254,Z6900,Z2254,Z2254⟩,⟨Z3454,(R Z7444 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z754,Z4624,Z754,Z754⟩,⟨Z1650,(R (R (R Z5573 u50 50) u53 53) u114 114),Z1650,Z1650⟩,⟨(R (R Z2478 u46 46) u64 64),Z7019,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3644,(R Z7590 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R Z7623 u108 108),(R u65 Z21 65)⟩,⟨Z798,(R (R Z4686 u50 50) u114 114),Z798,Z798⟩,⟨(R u65 Z1701 65),(R (R Z5641 u50 50) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z7053,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z297,Z4083,(R (R Z7764 u28 28) u108 108),Z297⟩,⟨(R Z1049 u53 53),Z5037,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1869 u68 68) u108 108),Z6146,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2874 u120 120),Z7176,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z459,(R Z4264 u90 90),Z459,Z459⟩,⟨Z1235,(R (R (R Z5229 u22 22) u50 50) u114 114),Z1235,Z1235⟩,⟨Z2071,(R Z6566 u28 28),Z2071,Z2071⟩,⟨Z3322,Z7331,Z3322,Z3322⟩⟩,⟨⟨(R Z673 u30 30),Z4440,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1542 126),(R Z5439 u53 53),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2339,Z6926,Z2339,Z2339⟩,⟨Z3519,Z7499,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3764,Z7673,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z847 65),(R Z4919 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1759 u114 114),(R Z5727 u38 38),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2645,(R Z7072 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4128 u84 84) u90 90),Z7810,(R u71 Z322 71)⟩,⟨Z1107,(R (R Z5076 u84 84) u90 90),Z1107,Z1107⟩,⟨Z1921,Z6326,Z1921,Z1921⟩,⟨(R u121 Z2951 121),(R Z7223 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u43 43),(R Z4308 u90 90),(R (R (R Z515 u3 3) u12 12) u43 43),(R (R (R Z515 u3 3) u12 12) u43 43)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R (R Z5299 u22 22) u50 50) u53 53) u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6654,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3373,(R Z7360 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z696,Z4486,Z696,Z696⟩,⟨(R u127 Z1583 127),(R (R Z5482 u50 50) u114 114),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2396,Z6957,Z2396,Z2396⟩,⟨Z3572,Z7534,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,Z7707,(R u71 (R u65 Z127 65) 71)⟩,⟨Z922,Z4954,Z922,Z922⟩,⟨Z1792,(R (R Z5777 u50 50) u114 114),Z1792,Z1792⟩,⟨Z2674,Z7112,Z2674,Z2674⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4182 u84 84),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5109 u50 50) u84 84) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z6398,Z1977,Z1977⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7259,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z4348 u50 50) u114 114),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R Z1389 u123 123),(R (R Z5341 u38 38) u90 90),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2187,Z6888,Z2187,Z2187⟩,⟨Z3424,Z7412,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),Z4558,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5536 u38 38) u50 50) u114 114),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),(R Z6988 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3615,Z7572,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z247,(R Z4056 u22 22),(R Z7735 u28 28),Z247⟩,⟨(R Z968 u84 84),Z4986,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1829,Z6030,Z1829,Z1829⟩,⟨Z2764,Z7147,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z398 1),(R Z4223 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1177,(R Z5152 u84 84),Z1177,Z1177⟩,⟨(R u71 Z2018 71),(R Z6494 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 Z3257 127),Z7299,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z629,Z4392,Z629,Z629⟩,⟨Z1474,(R Z5380 u90 90),Z1474,Z1474⟩,⟨(R (R Z2266 u12 12) u43 43),Z6905,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3470,(R Z7450 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z773,Z4632,Z773,Z773⟩,⟨Z1655,(R (R Z5592 u50 50) u114 114),Z1655,Z1655⟩,⟨Z2488,Z7025,Z2488,Z2488⟩,⟨Z3651,(R Z7594 u28 28),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,Z7606,(R u1 Z6 1)⟩,⟨(R Z783 u12 12),(R (R Z4650 u50 50) u114 114),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1663 1),Z5610,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u108 108),Z7037,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z285,Z4063,(R Z7746 u28 28),Z285⟩,⟨Z977,Z5000,Z977,Z977⟩,⟨(R u4 Z1836 4),Z6074,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2771 u125 125),(R Z7159 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4231 u22 22) u50 50) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1199,(R (R (R Z5172 u50 50) u84 84) u114 114),Z1199,Z1199⟩,⟨Z2030,Z6514,Z2030,Z2030⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z7307,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z644,(R Z4407 u53 53),Z644,Z644⟩,⟨Z1487,(R Z5401 u90 90),Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),Z6915,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3489,Z7474,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,Z7630,(R u65 Z26 65)⟩,⟨(R u76 Z803 76),(R Z4716 u53 53),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1714,(R (R Z5666 u50 50) u114 114),Z1714,Z1714⟩,⟨Z2619,(R Z7058 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z306 7),Z4095,Z7782,(R u7 Z306 7)⟩,⟨Z1058,(R (R (R Z5057 u22 22) u84 84) u90 90),Z1058,Z1058⟩,⟨(R Z1897 u53 53),Z6198,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z7184 u108 108),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4274 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1254 57),(R Z5256 u22 22),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2080 u120 120),Z6610,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3335,(R Z7339 u108 108),Z3335,Z3335⟩⟩,⟨⟨Z679,Z4450,Z679,Z679⟩,⟨Z1556,(R Z5450 u53 53),Z1556,Z1556⟩,⟨(R Z2347 u125 125),Z6933,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3545,Z7513,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3820,(R Z7678 u108 108),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R Z4939 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u114 114),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u114 114),(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2655,Z7077,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),(R Z4140 u84 84),(R Z7823 u108 108),(R u71 Z328 71)⟩,⟨Z1119,(R (R (R (R Z5082 u50 50) u84 84) u90 90) u114 114),Z1119,Z1119⟩,⟨Z1954,Z6350,Z1954,Z1954⟩,⟨(R u121 Z2963 121),(R Z7234 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z4324,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z1363 u28 28),(R Z5320 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2136,Z6682,Z2136,Z2136⟩,⟨Z3382,(R Z7384 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z703,Z4506,Z703,Z703⟩,⟨(R u127 Z1592 127),Z5489,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6966,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3591,Z7547,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u12 12),Z3862,Z7718,(R (R u4 (R Z165 u3 3) 4) u12 12)⟩,⟨(R Z940 u3 3),(R Z4962 u53 53),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u107 Z1808 107),Z5821,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2686,Z7123,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z344 7),(R Z4196 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z5131 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z6422,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3123 u108 108),(R Z7274 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u108 108),Z4364,(R (R u76 (R Z598 u68 68) 76) u108 108),(R (R u76 (R Z598 u68 68) 76) u108 108)⟩,⟨(R u76 Z1426 76),(R Z5353 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2233 107),Z6893,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3441,(R Z7424 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z740 71),Z4564,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1639,Z5546,Z1639,Z1639⟩,⟨Z2454,(R Z6999 u28 28),Z2454,Z2454⟩,⟨Z3620,Z7581,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,Z7613,(R u1 Z14 1)⟩,⟨Z788,Z4667,Z788,Z788⟩,⟨(R u1 Z1672 1),(R (R Z5626 u50 50) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u108 108),Z7042,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z290,Z4068,(R Z7752 u28 28),Z290⟩,⟨(R u4 Z986 4),Z5014,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1847,Z6098,Z1847,Z1847⟩,⟨(R u127 Z2862 127),Z7166,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4254 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1222,(R (R (R Z5181 u50 50) u84 84) u114 114),Z1222,Z1222⟩,⟨(R u56 Z2047 56),(R Z6534 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3302 126),Z7321,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z650,Z4416,Z650,Z650⟩,⟨(R Z1497 u125 125),Z5418,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2323,Z6919,Z2323,Z2323⟩,⟨Z3500,(R Z7484 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R Z7646 u28 28),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z4907 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1739,(R Z5689 u53 53),Z1739,Z1739⟩,⟨Z2632,Z7062,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z315 7),Z4104,(R Z7792 u108 108),(R u7 Z315 7)⟩,⟨Z1070,(R (R Z5063 u22 22) u84 84),Z1070,Z1070⟩,⟨Z1903,Z6286,Z1903,Z1903⟩,⟨(R (R u56 Z2903 56) u64 64),Z7210,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4283 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1279 121),(R (R (R Z5264 u22 22) u38 38) u53 53),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),Z6626,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3351,(R Z7349 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z684,Z4463,Z684,Z684⟩,⟨Z1574,(R Z5462 u38 38),Z1574,Z1574⟩,⟨(R u126 Z2384 126),Z6938,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3550,Z7517,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R (R Z7693 u28 28) u108 108),(R u65 Z67 65)⟩,⟨(R (R Z887 u22 22) u50 50),(R Z4944 u90 90),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z1771,Z5763,Z1771,Z1771⟩,⟨(R Z2663 u123 123),Z7090,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4152 u84 84),(R Z7837 u108 108),(R u71 Z332 71)⟩,⟨(R Z1127 u118 118),(R Z5092 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1965,Z6370,Z1965,Z1965⟩,⟨(R u57 Z3020 57),Z7241,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z531,Z4330,Z531,Z531⟩,⟨Z1369,(R (R Z5329 u38 38) u90 90),Z1369,Z1369⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6698 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3388,(R Z7394 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),(R Z4523 u38 38),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1598 127),(R (R (R Z5495 u50 50) u53 53) u114 114),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u107 Z2432 107),(R Z6972 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3606,(R Z7557 u108 108),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,Z7722,(R u7 (R u1 Z205 1) 7)⟩,⟨Z954,Z4969,Z954,Z954⟩,⟨Z1820,(R Z5828 u53 53),Z1820,Z1820⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7128 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4204 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1165 71),(R Z5136 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z6442,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3205 126),(R Z7288 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z606,(R Z4378 u38 38),Z606,Z606⟩,⟨Z1447,(R Z5361 u90 90),Z1447,Z1447⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6897 u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3447,Z7439,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z748 71),(R Z4575 u53 53),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1644,Z5564,Z1644,Z1644⟩,⟨Z2472,Z7016,Z2472,Z2472⟩,⟨Z3639,Z7586,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3725,Z7620,(R (R u1 Z18 1) u3 3)⟩,⟨(R u76 Z795 76),(R (R Z4676 u50 50) u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1695 65),Z5636,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2522 57),(R Z7049 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z294,Z4076,(R Z7758 u28 28),Z294⟩,⟨(R Z1044 u22 22),(R (R Z5030 u50 50) u114 114),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R Z1866 u68 68) u108 108),Z6126,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u127 Z2866 127),Z7173,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z446,(R Z4259 u90 90),Z446,Z446⟩,⟨(R Z1232 u120 120),(R (R Z5211 u22 22) u38 38),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2061,(R Z6550 u28 28),Z2061,Z2061⟩,⟨Z3318,Z7327,Z3318,Z3318⟩⟩,⟨⟨Z654,Z4431,Z654,Z654⟩,⟨(R u126 Z1535 126),Z5429,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2332,Z6923,Z2332,Z2332⟩,⟨Z3506,Z7495,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3760,Z7661,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z4913 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1751,(R (R (R Z5711 u38 38) u50 50) u114 114),Z1751,Z1751⟩,⟨Z2640,Z7067,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z319 71),Z4116,Z7803,(R u71 Z319 71)⟩,⟨Z1103,(R (R Z5073 u84 84) u90 90),Z1103,Z1103⟩,⟨Z1914,(R Z6310 u28 28),Z1914,Z1914⟩,⟨(R u57 Z2946 57),Z7220,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,(R (R Z4300 u53 53) u90 90),Z493,Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5292 u22 22) u50 50) u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z6642,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3357,(R Z7355 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z692,Z4475,Z692,Z692⟩,⟨Z1580,(R Z5469 u53 53),Z1580,Z1580⟩,⟨(R u126 Z2391 126),(R Z6942 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3568,(R (R Z7527 u28 28) u108 108),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,Z7703,(R u65 Z71 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4950 u90 90),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z1789 u3 3) u43 43),Z5772,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,⟨(R u56 Z2671 56),Z7102,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4168 u50 50) u84 84) u114 114),(R Z7845 u108 108),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z5102 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u118 118),(R Z6386 u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7246,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z575 76),Z4344,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1379,(R (R (R Z5334 u50 50) u90 90) u114 114),Z1379,Z1379⟩,⟨(R Z2183 u108 108),Z6885,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3415,Z7406,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4540 u38 38) u53 53),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5515 u50 50) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2437 127),Z6985,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3611,(R Z7561 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4051 u84 84),(R Z7727 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z964 u84 84),Z4977,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1826,(R (R Z5841 u50 50) u114 114),Z1826,Z1826⟩,⟨Z2757,(R Z7141 u108 108),Z2757,Z2757⟩⟩,⟨⟨Z387,(R (R Z4212 u22 22) u38 38),Z387,Z387⟩,⟨(R u71 Z1172 71),(R Z5149 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z6466,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z3245 127),Z7295,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z621,Z4383,Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5375 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2256,Z6901,Z2256,Z2256⟩,⟨Z3456,(R Z7446 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z758,(R (R Z4627 u50 50) u114 114),Z758,Z758⟩,⟨Z1652,(R (R Z5575 u50 50) u114 114),Z1652,Z1652⟩,⟨(R (R Z2480 u46 46) u64 64),Z7022,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3645,(R Z7591 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,Z7624,(R u65 Z22 65)⟩,⟨Z799,(R (R Z4687 u50 50) u114 114),Z799,Z799⟩,⟨(R u65 Z1703 65),(R Z5648 u53 53),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z7054,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z298,Z4084,(R Z7768 u28 28),Z298⟩,⟨Z1051,Z5040,Z1051,Z1051⟩,⟨(R (R Z1870 u68 68) u108 108),Z6162,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u56 (R u54 Z2882 54) 56),Z7177,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨Z460,(R Z4266 u90 90),Z460,Z460⟩,⟨(R u57 Z1239 57),(R (R (R Z5241 u22 22) u50 50) u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2074,Z6574,Z2074,Z2074⟩,⟨Z3323,Z7332,Z3323,Z3323⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4442,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1546 126),Z5444,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2342 u125 125),Z6927,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3521,Z7501,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3787,(R Z7674 u108 108),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z849 65),(R (R (R Z4931 u22 22) u50 50) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1760,(R (R Z5728 u38 38) u53 53),Z1760,Z1760⟩,⟨Z2646,Z7073,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z324 71),(R Z4131 u84 84),Z7811,(R u71 Z324 71)⟩,⟨Z1108,(R (R (R Z5077 u38 38) u84 84) u90 90),Z1108,Z1108⟩,⟨Z1922,Z6330,Z1922,Z1922⟩,⟨(R u121 Z2952 121),Z7225,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z517 u3 3) u12 12) u43 43),Z4315,(R (R (R Z517 u3 3) u12 12) u43 43),(R (R (R Z517 u3 3) u12 12) u43 43)⟩,⟨Z1341,(R (R (R Z5301 u22 22) u50 50) u114 114),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6658 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3375,Z7364,Z3375,Z3375⟩⟩,⟨⟨Z699,Z4487,Z699,Z699⟩,⟨(R u127 Z1586 127),Z5483,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2401,Z6960,Z2401,Z2401⟩,⟨Z3574,Z7539,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3858,(R Z7708 u108 108),(R u4 Z160 4)⟩,⟨Z924,(R Z4955 u38 38),Z924,Z924⟩,⟨(R u107 Z1793 107),(R Z5784 u53 53),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2675,Z7113,Z2675,Z2675⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4184 u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u7 Z1143 7),(R Z5113 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z6406,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3115,Z7266,Z3115,Z3115⟩⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u108 108),(R Z4354 u53 53),(R (R u76 (R Z594 u68 68) 76) u108 108),(R (R u76 (R Z594 u68 68) 76) u108 108)⟩,⟨(R Z1390 u123 123),(R Z5342 u90 90),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R Z2188 u108 108),Z6889,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3425,(R Z7413 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),Z4559,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1633,(R (R Z5538 u38 38) u53 53),Z1633,Z1633⟩,⟨(R u127 Z2441 127),Z6991,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3616,Z7573,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4058 u90 90),(R (R Z7737 u28 28) u108 108),(R Z268 u22 22)⟩,⟨Z969,Z4989,Z969,Z969⟩,⟨(R u4 Z1831 4),Z6046,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7152,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4224 u22 22),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1182,(R Z5155 u84 84),Z1182,Z1182⟩,⟨(R u71 Z2019 71),Z6498,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7300,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z631,Z4396,Z631,Z631⟩,⟨Z1475,(R Z5390 u90 90),Z1475,Z1475⟩,⟨(R (R Z2267 u12 12) u43 43),Z6906,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3471,(R Z7451 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z774,(R Z4634 u53 53),Z774,Z774⟩,⟨Z1656,Z5596,Z1656,Z1656⟩,⟨Z2489,Z7026,Z2489,Z2489⟩,⟨Z3661,(R Z7595 u28 28),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,Z7607,(R u1 Z7 1)⟩,⟨(R Z784 u12 12),(R (R Z4651 u50 50) u114 114),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1666 1),(R (R Z5611 u50 50) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2502 u108 108),Z7038,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z287,Z4064,(R Z7748 u28 28),Z287⟩,⟨(R u4 Z980 4),(R (R (R Z5006 u38 38) u50 50) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1837 4),Z6078,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2825,Z7162,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4240 u22 22) u53 53),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u56 Z1200 56),(R Z5173 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2035,(R Z6518 u108 108),Z2035,Z2035⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7314,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z646,(R Z4408 u53 53),Z646,Z646⟩,⟨Z1490,(R (R (R Z5403 u50 50) u90 90) u114 114),Z1490,Z1490⟩,⟨(R (R Z2318 u46 46) u61 61),Z6916,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3491,Z7476,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,Z7637,(R u65 Z27 65)⟩,⟨Z804,(R (R Z4904 u22 22) u84 84),Z804,Z804⟩,⟨(R Z1734 u38 38),(R Z5668 u53 53),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2620,Z7059,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z308 7),Z4096,Z7784,(R u7 Z308 7)⟩,⟨Z1060,(R (R Z5059 u22 22) u84 84),Z1060,Z1060⟩,⟨Z1899,Z6226,Z1899,Z1899⟩,⟨(R u56 (R u54 Z2891 54) 56),Z7196,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4275 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1274 121),(R (R Z5258 u22 22) u38 38),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2081 u120 120),(R Z6614 u108 108),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3337,Z7342,Z3337,Z3337⟩⟩,⟨⟨Z680,Z4452,Z680,Z680⟩,⟨Z1558,Z5452,Z1558,Z1558⟩,⟨(R u126 Z2377 126),Z6934,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3546,Z7514,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R Z7683 u108 108),(R u1 Z43 1)⟩,⟨Z864,(R Z4940 u90 90),Z864,Z864⟩,⟨Z1765,(R (R (R Z5741 u38 38) u50 50) u114 114),Z1765,Z1765⟩,⟨Z2658,(R Z7078 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z329 71),(R Z4142 u84 84),Z7825,(R u71 Z329 71)⟩,⟨(R Z1124 u118 118),(R (R Z5086 u84 84) u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1957,Z6354,Z1957,Z1957⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7236,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4326 u38 38),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1364 u28 28),(R (R (R Z5321 u50 50) u90 90) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2151,Z6686,Z2151,Z2151⟩,⟨Z3384,(R Z7388 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z704,(R Z4514 u38 38),Z704,Z704⟩,⟨(R u127 Z1594 127),(R Z5490 u53 53),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6967 u108 108),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3593,(R Z7548 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u12 12),Z3863,(R Z7719 u108 108),(R (R u4 (R Z166 u3 3) 4) u12 12)⟩,⟨(R Z941 u3 3),Z4966,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1814,(R (R Z5823 u50 50) u114 114),Z1814,Z1814⟩,⟨Z2700,(R Z7124 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z362 71),(R Z4199 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5132 u50 50) u84 84) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z6426,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3200 126),Z7278,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z599,Z4371,Z599,Z599⟩,⟨(R u76 Z1430 76),(R Z5355 u90 90),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6894,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3443,Z7428,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4566 u50 50) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1640,Z5549,Z1640,Z1640⟩,⟨Z2459,Z7003,Z2459,Z2459⟩,⟨Z3632,Z7582,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R Z7614 u108 108),(R u1 Z15 1)⟩,⟨(R u76 Z790 76),Z4668,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1689 65),Z5630,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u108 108),Z7045,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z291,Z4071,(R Z7754 u28 28),Z291⟩,⟨(R u4 Z989 4),(R (R Z5015 u50 50) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1850,Z6102,Z1850,Z1850⟩,⟨Z2863,(R Z7167 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z431 65),(R Z4255 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1229 u84 84),(R (R (R Z5197 u22 22) u38 38) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2052 u38 38),(R Z6538 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3303 126),(R Z7322 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z651,Z4422,Z651,Z651⟩,⟨(R Z1498 u125 125),Z5421,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2325,Z6920,Z2325,Z2325⟩,⟨Z3501,Z7490,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R (R Z7648 u28 28) u108 108),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R Z4908 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1740,(R (R Z5693 u50 50) u114 114),Z1740,Z1740⟩,⟨Z2634,Z7063,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z316 7),(R Z4107 u53 53),Z7798,(R u7 Z316 7)⟩,⟨Z1072,(R (R Z5065 u22 22) u84 84),Z1072,Z1072⟩,⟨Z1905,Z6294,Z1905,Z1905⟩,⟨(R u57 Z2940 57),Z7213,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4288 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1280 121),(R (R (R Z5271 u22 22) u50 50) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2091 57),Z6630,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3352,Z7351,Z3352,Z3352⟩⟩,⟨⟨Z685,Z4464,Z685,Z685⟩,⟨(R Z1577 u63 63),Z5465,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2386 126),Z6939,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3563,(R Z7518 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R Z7695 u28 28),(R u65 Z68 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4945 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1777,Z5766,Z1777,Z1777⟩,⟨(R Z2664 u123 123),Z7096,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4162 u84 84),(R Z7838 u108 108),(R u71 Z333 71)⟩,⟨(R Z1128 u118 118),(R Z5094 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1968,Z6374,Z1968,Z1968⟩,⟨(R u57 Z3022 57),Z7242,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4332,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1372,(R Z5330 u90 90),Z1372,Z1372⟩,⟨(R (R Z2162 u46 46) u58 58),Z6702,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3390,Z7398,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),(R Z4524 u38 38),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1600,(R (R Z5497 u50 50) u114 114),Z1600,Z1600⟩,⟨(R u127 (R u107 Z2433 107) 127),Z6976,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,⟨Z3608,Z7558,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3875,(R Z7723 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z956,Z4971,Z956,Z956⟩,⟨(R u4 Z1822 4),Z5830,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2716 u84 84) u114 114),(R Z7131 u28 28),(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4206 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1167 71),(R (R Z5138 u38 38) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z6446,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3206 126),Z7290,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z609,(R Z4379 u38 38),Z609,Z609⟩,⟨Z1461,(R (R Z5365 u38 38) u90 90),Z1461,Z1461⟩,⟨(R (R u107 Z2241 107) u123 123),Z6898,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3451,(R Z7440 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z749 71),Z4582,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1646,(R (R Z5566 u50 50) u114 114),Z1646,Z1646⟩,⟨(R (R Z2475 u46 46) u64 64),Z7017,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3641,(R Z7588 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3727,Z7621,(R u65 Z19 65)⟩,⟨(R u76 Z796 76),(R (R (R Z4679 u50 50) u53 53) u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1698 65),(R (R Z5638 u50 50) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z7051,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z295,(R Z4079 u38 38),(R (R Z7759 u28 28) u108 108),Z295⟩,⟨(R (R Z1046 u22 22) u53 53),Z5031,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z1867 u68 68),Z6138,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u127 Z2868 127),Z7174,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z450,(R Z4260 u90 90),Z450,Z450⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5216 u22 22) u50 50) u114 114),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2067,(R Z6558 u28 28),Z2067,Z2067⟩,⟨Z3319,(R Z7328 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z657,Z4432,Z657,Z657⟩,⟨(R u126 Z1536 126),Z5436,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2334,Z6924,Z2334,Z2334⟩,⟨Z3512,Z7496,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z7662,Z35⟩,⟨(R u65 Z843 65),(R Z4914 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1753,(R (R Z5713 u38 38) u53 53),Z1753,Z1753⟩,⟨Z2642,Z7069,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4123 u22 22) u84 84),(R Z7808 u108 108),(R u71 Z320 71)⟩,⟨Z1104,(R (R Z5074 u84 84) u90 90),Z1104,Z1104⟩,⟨Z1919,Z6318,Z1919,Z1919⟩,⟨(R u57 Z2947 57),Z7221,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z505,(R Z4306 u90 90),Z505,Z505⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5296 u22 22),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z6646,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3359,(R Z7356 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z693,Z4482,Z693,Z693⟩,⟨Z1581,Z5471,Z1581,Z1581⟩,⟨(R u126 Z2393 126),Z6946,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3569,(R Z7529 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3837,Z7705,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4952,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1790 u3 3) u43 43),(R (R Z5774 u50 50) u114 114),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,⟨(R u56 Z2672 56),Z7105,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4172 u84 84),(R Z7851 u108 108),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z5105 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u118 118),Z6390,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7247,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),(R (R Z4346 u50 50) u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1381,(R Z5338 u90 90),Z1381,Z1381⟩,⟨(R Z2185 u108 108),Z6886,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3420,Z7408,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z720 7),(R Z4547 u38 38),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5519,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),Z6986,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3613,(R Z7562 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4052 u84 84),(R Z7728 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z966 u84 84),Z4984,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u4 Z1827 4),(R (R Z5855 u50 50) u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2758,Z7145,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),(R Z4215 u22 22),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R Z5150 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z6470,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z3246 127),(R Z7297 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z625,Z4384,Z625,Z625⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5376 u50 50) u90 90) u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2259,Z6902,Z2259,Z2259⟩,⟨Z3458,(R Z7447 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z761,(R (R Z4628 u50 50) u114 114),Z761,Z761⟩,⟨Z1653,Z5588,Z1653,Z1653⟩,⟨Z2482,(R Z7023 u108 108),Z2482,Z2482⟩,⟨Z3647,(R Z7592 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,Z7626,(R u65 Z23 65)⟩,⟨Z800,(R (R Z4688 u50 50) u114 114),Z800,Z800⟩,⟨(R u65 Z1704 65),(R (R (R Z5657 u38 38) u50 50) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z7055,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4090,Z7770,(R u7 Z302 7)⟩,⟨Z1053,(R (R Z5042 u50 50) u114 114),Z1053,Z1053⟩,⟨Z1871,Z6174,Z1871,Z1871⟩,⟨(R u56 Z2884 56),(R Z7178 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4268 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1242 57),(R Z5245 u22 22),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2077 u120 120),Z6578,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3326,Z7335,Z3326,Z3326⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4444,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1553,Z5446,Z1553,Z1553⟩,⟨(R Z2344 u125 125),(R Z6928 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3522,Z7503,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3789,Z7675,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z851 65),(R Z4935 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u114 114),(R (R (R Z5732 u38 38) u50 50) u114 114),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2649,Z7074,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z325 71),(R Z4135 u84 84),(R Z7812 u108 108),(R u71 Z325 71)⟩,⟨Z1113,(R (R Z5078 u84 84) u90 90),Z1113,Z1113⟩,⟨Z1923,(R Z6334 u108 108),Z1923,Z1923⟩,⟨(R u121 Z2953 121),Z7227,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u43 43),Z4316,(R (R (R Z518 u3 3) u12 12) u43 43),(R (R (R Z518 u3 3) u12 12) u43 43)⟩,⟨Z1355,(R Z5313 u90 90),Z1355,Z1355⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6666,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3376,(R Z7366 u108 108),Z3376,Z3376⟩⟩,⟨⟨Z700,(R (R Z4490 u50 50) u114 114),Z700,Z700⟩,⟨(R u127 Z1588 127),(R Z5484 u53 53),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2403,(R Z6961 u28 28),Z2403,Z2403⟩,⟨Z3575,Z7540,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u12 12),Z3859,Z7712,(R (R u4 (R Z162 u3 3) 4) u12 12)⟩,⟨Z926,Z4958,Z926,Z926⟩,⟨(R u107 Z1796 107),(R (R Z5817 u50 50) u114 114),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u56 Z2683 56),(R Z7114 u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4191 u22 22) u90 90),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u7 Z1145 7),(R Z5115 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),(R Z6410 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3118 u108 108) u123 123),Z7267,(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z4355 u53 53),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨(R Z1391 u123 123),(R Z5344 u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u107 Z2226 107),Z6890,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3427,Z7417,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),Z4560,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1635,Z5543,Z1635,Z1635⟩,⟨(R u127 Z2443 127),(R Z6992 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3617,(R Z7578 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4059 u90 90),(R Z7739 u28 28),(R Z269 u38 38)⟩,⟨Z971,Z4992,Z971,Z971⟩,⟨Z1832,Z6050,Z1832,Z1832⟩,⟨(R (R Z2767 u118 118) u125 125),Z7153,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4227 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1187,(R Z5165 u84 84),Z1187,Z1187⟩,⟨(R u71 Z2021 71),Z6502,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7301,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z632,(R (R Z4399 u50 50) u114 114),Z632,Z632⟩,⟨Z1476,(R (R (R Z5391 u50 50) u90 90) u114 114),Z1476,Z1476⟩,⟨Z2295,Z6910,Z2295,Z2295⟩,⟨Z3472,Z7455,Z3472,Z3472⟩⟩,⟨⟨Z778,(R Z4636 u53 53),Z778,Z778⟩,⟨Z1657,(R Z5601 u38 38),Z1657,Z1657⟩,⟨Z2490,(R Z7027 u108 108),Z2490,Z2490⟩,⟨Z3663,(R Z7596 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41008 ok41008)
