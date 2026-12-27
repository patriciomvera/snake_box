import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s14278 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 675621314945531924) (lf 155653) (lf 155653)) (lf 12886466742) (lf 3260715) (lf 1026915279751970860)) (node (node (lf 1302667) (lf 972859989864153110) (lf 1302667) (lf 1302667)) (lf 57730333745161) (lf 3441021) (lf 136347495596090)) (node (node (lf 2214846487) (lf 855785095410728998) (lf 2214846487) (lf 2214846487)) (lf 136354006221000) (lf 125353654534244) (lf 9150611998930776129622)) (node (node (lf 11611234469) (lf 7969903275824812474438) (lf 11611234469) (lf 11611234469)) (lf 8121147447) (lf 94564845453352) (lf 909831583300042760))) (node (node (node (lf 1597587) (lf 7453232284685629177876) (lf 1597587) (lf 1597587)) (lf 13356277955) (lf 3375425) (lf 100062403706934)) (node (node (lf 10134659219) (lf 999900282681540634) (lf 10134659219) (lf 10134659219)) (lf 5436465223) (lf 9060384792) (lf 1116998268757835840)) (node (node (lf 14966579351) (lf 909818391173873702) (lf 14966579351) (lf 14966579351)) (lf 6913040483) (lf 1116987273641295896) (lf 720657306387382280)) (node (lf 12282388627) (lf 16712122552) (lf 900825483422728232) (lf 118753162035208))) (node (node (node (lf 319495) (lf 5903651740395191353366) (lf 319495) (lf 319495)) (lf 125357547602052) (lf 3424597) (lf 1026920777310109750)) (node (node (lf 118209782145171) (lf 7453232291282698944544) (lf 118209782145171) (lf 118209782145171)) (lf 12544308436063486623812) (lf 136348502523944) (lf 109958008504392)) (node (node (lf 1351717) (lf 909834889216999492) (lf 1351717) (lf 1351717)) (lf 57731273498697) (lf 105558753935384) (lf 747682203089190920)) (node (lf 105015777091751) (lf 3211529) (lf 125351037075496) (lf 6272586616372495335436))) (node (node (node (lf 1269899) (lf 7969741119849947774998) (lf 1269899) (lf 1269899)) (lf 40136939708425) (lf 3285391) (lf 105559156588602)) (node (node (lf 10330573015638421454856) (lf 7453232293481722200100) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 9076798001593970114710) (lf 105562176651328) (lf 6845792332)) (node (node (lf 12215181446) (lf 7453376422963449479230) (lf 12215181446) (lf 12215181446)) (lf 974899) (lf 117653516222488) (lf 765703198936973320)) (node (lf 11584834534455804051498) (lf 3277079) (lf 9150404810258172526636) (lf 101164465848332)))) (node (node (node (node (lf 1106053) (lf 7010456383720266088468) (lf 1106053) (lf 1106053)) (lf 1581121) (lf 3408183) (lf 1116987273641623596)) (node (node (lf 1140957193) (lf 7010483408616565243930) (lf 1140957193) (lf 1140957193)) (lf 14497161412) (lf 3359103) (lf 125351171489850)) (node (node (lf 4228112411) (lf 101166210482214) (lf 4228112411) (lf 4228112411)) (lf 1558295504352788506) (lf 3892641816) (lf 1117018059967348836)) (node (node (lf 3154468903) (lf 972886378143219782) (lf 3154468903) (lf 3154468903)) (lf 7986798647) (lf 100060658843688) (lf 909834881834975240))) (node (node (node (lf 1409359877) (lf 7453340371076686266388) (lf 1409359877) (lf 1409359877)) (lf 13624729795) (lf 3522881) (lf 864791189650931766)) (node (node (lf 10403111059) (lf 7453367395972985421850) (lf 10403111059) (lf 10403111059)) (lf 6375989319) (lf 136348502523928) (lf 105559962058816)) (node (node (lf 4362346521) (lf 7231979454286396899370) (lf 4362346521) (lf 4362346521)) (lf 1876069) (lf 100061195714584) (lf 909808493555515400)) (node (lf 12349489316) (lf 208914994790460) (lf 1026926274868150312) (lf 6124985642184786214924))) (node (node (node (lf 1630343) (lf 7453178242589612261398) (lf 1630343) (lf 1630343)) (lf 56630687899719) (lf 3359063) (lf 1026920777310175286)) (node (node (lf 963870385950048390) (lf 909828290536620064) (lf 963870385950048390) (lf 963870385950048390)) (lf 1761367) (lf 100064886734902) (lf 1026930672914825288)) (node (node (lf 11611185315) (lf 108863999836230) (lf 11611185315) (lf 11611185315)) (lf 57731273269289) (lf 109956263641112) (lf 738678302235164680)) (node (lf 7010591510958326464662) (lf 3326217) (lf 6845792296) (lf 6125039685380314759180))) (node (node (node (lf 5167751181) (lf 972878684648833046) (lf 5167751181) (lf 5167751181)) (lf 57730333745223) (lf 3252619) (lf 109956263641146)) (node (node (lf 6107389979) (lf 101166076461092) (lf 6107389979) (lf 6107389979)) (lf 48934106603545) (lf 105562176798784) (lf 6845841484)) (node (node (lf 57727112224777) (lf 7969903271426765963326) (lf 57727112224777) (lf 57727112224777)) (lf 2023635) (lf 1026938369496236056) (lf 909818389160312840)) (node (lf 499771) (lf 3277083) (lf 94564040261676) (lf 7453367388276404027404)))) (node (node (node (node (lf 1597573) (lf 6272613642368306118676) (lf 1597573) (lf 1597573)) (lf 12953575609) (lf 3391803) (lf 1026915279886385196)) (node (node (lf 5435957257) (lf 828753601236353050) (lf 5435957257) (lf 5435957257)) (lf 44535388921869) (lf 3539327) (lf 900825484228100160)) (node (node (lf 6375858207) (lf 7305766428382346068006) (lf 6375858207) (lf 6375858207)) (lf 12913148743045081579550) (lf 5637472280) (lf 666609712007053320)) (node (node (lf 1417361) (lf 999910174930747466) (lf 1417361) (lf 1417361)) (lf 16577650871) (lf 1116992771199516712) (lf 909835981346619400))) (node (node (node (lf 10000375941) (lf 891794095449096212) (lf 10000375941) (lf 10000375941)) (lf 46734412161093) (lf 3260743) (lf 864791190858891318)) (node (node (lf 1220629) (lf 7969903251635556663322) (lf 1220629) (lf 1220629)) (lf 1513254010252492816) (lf 105562444922920) (lf 1116998268757950528)) (node (node (lf 2885984291) (lf 7969903260431649685546) (lf 2885984291) (lf 2885984291)) (lf 107598678076773038304034852) (lf 105557411708952) (lf 720658405899026440)) (node (lf 12349374612) (lf 3293443) (lf 109956800512040) (lf 7453151215494289850380))) (node (node (node (lf 79791760533807327459983364) (lf 7453205264187376533526) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 963880284776317062) (lf 3277151) (lf 1026920777310224438)) (node (node (lf 48929945346069) (lf 7453376406470775062560) (lf 48929945346069) (lf 48929945346069)) (lf 103367511432038939215151174) (lf 1026920779927552054) (lf 963880278265872456)) (node (node (lf 15369281669) (lf 999910180299456586) (lf 15369281669) (lf 15369281669)) (lf 66527500509225) (lf 1026930672914726936) (lf 891800691847462920)) (node (lf 9076653868811560468630) (lf 3211535) (lf 136347495645224) (lf 7453223273088327909388))) (node (node (node (lf 94567664820362) (lf 7453367393773962166294) (lf 94567664820362) (lf 94567664820362)) (lf 57729796874309) (lf 3449251) (lf 1026930672914726970)) (node (node (lf 86871821664394) (lf 7453367401470543560740) (lf 86871821664394) (lf 86871821664394)) (lf 66526426865737) (lf 963880280480464968) (lf 136347495743564)) (node (node (lf 10994520702001000833034) (lf 999903577860980798) (lf 10994520702001000833034) (lf 10994520702001000833034)) (lf 1728691) (lf 125351171489816) (lf 107764488110088)) (node (lf 1564735) (lf 3162407) (lf 864785691555921964) (lf 972854492306014220)))) (node (node (node (node (lf 1204363) (lf 7969714097152671875092) (lf 1204363) (lf 1204363)) (lf 106115624272032) (lf 3211583) (lf 100061195747382)) (node (node (lf 1319057) (lf 8191102050933888303130) (lf 1319057) (lf 1319057)) (lf 44535388872717) (lf 9328607256) (lf 900825485436059712)) (node (node (lf 14966595743) (lf 855775195645329446) (lf 14966595743) (lf 14966595743)) (lf 1826977) (lf 94561892663320) (lf 882782497342062600)) (node (lf 1499315) (lf 1693419988264583256) (lf 6040272936) (lf 111056043720712))) (node (node (node (lf 13221666949) (lf 7969903248337021779988) (lf 13221666949) (lf 13221666949)) (lf 125357748953282) (lf 3244369) (lf 7896107283534492270646)) (node (node (lf 47832447000599) (lf 6125057710773940551712) (lf 47832447000599) (lf 47832447000599)) (lf 6107619411) (lf 9060384808) (lf 109956800544840)) (node (node (lf 12013838499) (lf 882809992917844030) (lf 12013838499) (lf 12013838499)) (lf 15369535652) (lf 6845579288) (lf 909809593067159560)) (node (lf 11437512784544503578662) (lf 3514795) (lf 109958008471592) (lf 7453160222693544607756))) (node (node (node (lf 106507) (lf 7969732112650693017622) (lf 106507) (lf 106507)) (lf 1646665) (lf 3391845) (lf 900825483422728250)) (node (node (lf 18143619751945) (lf 7969903254934091546656) (lf 18143619751945) (lf 18143619751945)) (lf 122610110881943) (lf 9328869434) (lf 9150611991234194735176)) (node (node (lf 88859811084653856798556166) (lf 122058139566174) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7315693645) (lf 6040420376) (lf 101166075904008)) (node (lf 16711688377) (lf 3326223) (lf 819749694074175532) (lf 855785093665898508))) (node (node (node (lf 81605370723245044590002182) (lf 909809593470238742) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 57729259970569) (lf 3219847) (lf 125351037075514)) (node (node (lf 2214764557) (lf 828755801064947750) (lf 2214764557) (lf 2214764557)) (lf 14564384969) (lf 1117002667811340360) (lf 125351037190228)) (node (node (lf 33538124898341) (lf 972885277557784644) (lf 33538124898341) (lf 33538124898341)) (lf 958549) (lf 900814488306286632) (lf 118759604551688)) (node (lf 4228341815) (lf 3309863) (lf 9150485875051465343020) (lf 828744804740546580))))) (node (node (node (node (node (lf 286725) (lf 6051225691885624573972) (lf 286725) (lf 286725)) (lf 12886466718) (lf 3309867) (lf 94564845715500)) (node (node (lf 1302663) (lf 6051252716781923729434) (lf 1302663) (lf 1302663)) (lf 119310502125765) (lf 3473789) (lf 125351037190202)) (node (node (lf 4228128799) (lf 882806693175001126) (lf 4228128799) (lf 4228128799)) (lf 52232909905947) (lf 1117018061242564708) (lf 125351171489882)) (node (node (lf 95119232770189) (lf 8191264204709729747014) (lf 95119232770189) (lf 95119232770189)) (lf 974951) (lf 100059450884136) (lf 972881979022753800))) (node (node (node (lf 1597603) (lf 7453250299084138692628) (lf 1597603) (lf 1597603)) (lf 13624713411) (lf 3408193) (lf 1116992771199549494)) (node (node (lf 10403094675) (lf 7453340374375221149722) (lf 10403094675) (lf 10403094675)) (lf 6376005711) (lf 117656804573208) (lf 963875879145603136)) (node (node (lf 14966841503) (lf 972868785957175334) (lf 14966841503) (lf 14966841503)) (lf 1876195) (lf 100059450884120) (lf 101165002031112)) (node (lf 12416606373) (lf 136905708208312) (lf 105558217064488) (lf 6979977224))) (node (node (node (lf 581639) (lf 6125012669280108625942) (lf 581639) (lf 581639)) (lf 125357748953220) (lf 3473749) (lf 1116992771199696950)) (node (node (lf 118209782210711) (lf 7969741125347505913888) (lf 118209782210711) (lf 118209782210711)) (lf 12544308436063486623764) (lf 136348770959400) (lf 1117002666804346952)) (node (node (lf 55528357437477) (lf 107764488208452) (lf 55528357437477) (lf 55528357437477)) (lf 57731273498665) (lf 963875879145439256) (lf 101165404733448)) (node (lf 105015777091735) (lf 3227913) (lf 6845726760) (lf 7010456379322219577356))) (node (node (node (lf 1400971) (lf 747680008495218710) (lf 1400971) (lf 1400971)) (lf 48933703852103) (lf 3482023) (lf 1026926274868150330)) (node (node (lf 10330573015638421438472) (lf 8191102056431446442020) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1777753) (lf 963875882433953856) (lf 136347495596108)) (node (node (lf 22542605918217) (lf 7969885257028256448574) (lf 22542605918217) (lf 22542605918217)) (lf 811091) (lf 6040485912) (lf 101166210138120)) (node (lf 11584834534455804051482) (lf 3293463) (lf 864785690750566444) (lf 7231979437793722482700)))) (node (node (node (node (lf 1138821) (lf 7453178241490100633620) (lf 1138821) (lf 1138821)) (lf 175926223028284) (lf 3424567) (lf 9150548925446248644652)) (node (node (lf 2214731789) (lf 7453205266386399789082) (lf 2214731789) (lf 2214731789)) (lf 1663051) (lf 3383707) (lf 1117018059967332410)) (node (node (lf 6375596059) (lf 972878685722574886) (lf 6375596059) (lf 6375596059)) (lf 1826911) (lf 105557411561496) (lf 720652914045222924)) (node (node (lf 4228243499) (lf 972888576092667978) (lf 4228243499) (lf 4228243499)) (lf 7986667575) (lf 100061598367784) (lf 107757508788232))) (node (node (node (lf 2483101701) (lf 7969849205141493235732) (lf 2483101701) (lf 2483101701)) (lf 14161600707) (lf 3547567) (lf 7896071254737473241142)) (node (node (lf 12013756563) (lf 891797393983979546) (lf 12013756563) (lf 12013756563)) (lf 44535523156041) (lf 100064886702120) (lf 1116998268757901376)) (node (node (lf 12953329823) (lf 7453340383171314171946) (lf 12953329823) (lf 12953329823)) (lf 57731139018789) (lf 963870381587218456) (lf 81369229328392)) (node (lf 12349489300) (lf 25636552766) (lf 105559961894952) (lf 6272559594774731063308))) (node (node (node (lf 22541666230281) (lf 8191048005539336503318) (lf 22541666230281) (lf 22541666230281)) (lf 47834057990211) (lf 3539287) (lf 100062403919926)) (node (node (lf 963870386419851398) (lf 972878685319921696) (lf 963870386419851398) (lf 963870386419851398)) (lf 52232775721031) (lf 864791193073483830) (lf 109958008569928)) (node (node (lf 15369281699) (lf 108864000032838) (lf 15369281699) (lf 15369281699)) (lf 66527500738633) (lf 109956800512024) (lf 747685501624123400)) (node (lf 9076653869361651925158) (lf 3293453) (lf 136347495596072) (lf 6272613637970259607564))) (node (node (node (lf 81000834017446539126980612) (lf 7305766419586253045782) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 48933166964745) (lf 3375481) (lf 109956800512058)) (node (node (lf 85232590957989897410068490) (lf 7231979450987862016036) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 66526426882121) (lf 105562445234240) (lf 136347495645260)) (node (node (lf 1400875) (lf 8191264200311683235902) (lf 1400875) (lf 1400875)) (lf 2023603) (lf 1117010363385823256) (lf 999890383049900040)) (node (lf 4362575917) (lf 3375389) (lf 1026915279751823404) (lf 7453376395475658784780)))) (node (node (node (node (lf 1138823) (lf 828750302298767380) (lf 1138823) (lf 1138823)) (lf 106115691389089) (lf 3440955) (lf 1116987273641771052)) (node (node (lf 5436088337) (lf 7010510430214329516058) (lf 5436088337) (lf 5436088337)) (lf 59928551710789) (lf 9060024344) (lf 7896107289032050409536)) (node (node (lf 10805829787) (lf 7453340380972290916390) (lf 10805829787) (lf 10805829787)) (lf 14967038111) (lf 125351036780568) (lf 693631310173929480)) (node (node (lf 1581201) (lf 118754235842640) (lf 1581201) (lf 1581201)) (lf 2039929) (lf 105557411708968) (lf 108857020432392))) (node (node (node (lf 11074117765) (lf 7969885233938512265236) (lf 11074117765) (lf 11074117765)) (lf 55530505183301) (lf 3342663) (lf 9150449851752004452406)) (node (node (lf 5704458261) (lf 8191264180520473935898) (lf 5704458261) (lf 5704458261)) (lf 1513254010118275088) (lf 109960223064104) (lf 1026926275002662976)) (node (node (lf 2886000675) (lf 8191264189316566958122) (lf 2886000675) (lf 2886000675)) (lf 125909316706469) (lf 109955995090968) (lf 101165136265224)) (node (lf 1499191) (lf 3318163) (lf 963880277192015912) (lf 666609716033650700))) (node (node (node (lf 79791760605864921497911300) (lf 7969714098252183502870) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 109964519030918) (lf 3318163) (lf 1026920777444524086)) (node (node (lf 18143619768329) (lf 891800692518862880) (lf 18143619768329) (lf 18143619768329)) (lf 103367511432038939215151126) (lf 100064887095350) (lf 9150548940839411433544)) (node (node (lf 1026915284114751620) (lf 111063023288394) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1859787) (lf 109958008471576) (lf 909815090625380360)) (node (lf 12953526455) (lf 3244303) (lf 125351171489832) (lf 828753600296828940))) (node (node (node (lf 94567463469188) (lf 882787995705966614) (lf 94567463469188) (lf 94567463469188)) (lf 44535120437257) (lf 3506553) (lf 1117002666804314170)) (node (node (lf 2214813717) (lf 7453376408669798318116) (lf 2214813717) (lf 2214813717)) (lf 48933972287513) (lf 109960223211592) (lf 117653784674388)) (node (node (lf 10994520702000933650442) (lf 891820483728162884) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 135255098540210) (lf 1117018059967332376) (lf 108863999754248)) (node (lf 35738356244535) (lf 3211559) (lf 900814488574951468) (lf 5682272796012252938260)))) (node (node (node (node (lf 1335435) (lf 720657311219318804) (lf 1335435) (lf 1335435)) (lf 1597507) (lf 3244351) (lf 963870381587251254)) (node (node (lf 1204243) (lf 7453250302382673575962) (lf 1204243) (lf 1204243)) (lf 59928551661581) (lf 105562176487448) (lf 9150485886046581620800)) (node (node (lf 10671579287) (lf 909818389563260966) (lf 10671579287) (lf 10671579287)) (lf 14967054497) (lf 900814488306286616) (lf 909804095508938760)) (node (lf 1466531) (lf 1693419988130267224) (lf 125351036928040) (lf 972888576092618760))) (node (node (node (lf 13221798021) (lf 8191264177221939052564) (lf 13221798021) (lf 13221798021)) (lf 109964384813188) (lf 3342673) (lf 8412616117599299239990)) (node (node (lf 84022336846697872777953286) (lf 7453223284083444187168) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 14430134467) (lf 117656804573224) (lf 963880277192048712)) (node (node (lf 15235063971) (lf 909831590682116158) (lf 15235063971) (lf 15235063971)) (lf 57731273252903) (lf 136347495383064) (lf 972859988789870600)) (node (lf 11437512784544503578646) (lf 3547567) (lf 1117002666804314152) (lf 675616915288408076))) (node (node (node (lf 221195) (lf 828753600967917590) (lf 221195) (lf 221195)) (lf 44535120453701) (lf 3424613) (lf 105558217064506)) (node (node (lf 48929945329673) (lf 8191264183819008819232) (lf 48929945329673) (lf 48929945329673)) (lf 119311441649815) (lf 125353654517818) (lf 1117002666804559944)) (node (node (lf 100066766635142) (lf 7305793463174249873470) (lf 100066766635142) (lf 100066766635142)) (lf 7315693613) (lf 125351037075480) (lf 909817289648668680)) (node (lf 136352328261814) (lf 3162391) (lf 7379517379178834346028) (lf 882806691430170636))) (node (node (node (lf 1187979) (lf 7969903249436533407766) (lf 1187979) (lf 1187979)) (lf 57730333810761) (lf 3375485) (lf 136347495530554)) (node (node (lf 1279055281669750804) (lf 7010528451209908797478) (lf 1279055281669750804) (lf 1279055281669750804)) (lf 16711885015) (lf 125353654517844) (lf 125351171489876)) (node (node (lf 24741897609229) (lf 107759119499332) (lf 24741897609229) (lf 24741897609229)) (lf 991351) (lf 94563100622888) (lf 12348882952)) (node (lf 4228341791) (lf 3162411) (lf 94563637755948) (lf 7010438369321756573716))))) (node (node (node (node (node (lf 286739) (lf 6125012668180596998164) (lf 286739) (lf 286739)) (lf 105565935550622) (lf 3457325) (lf 1116987273641558060)) (node (node (lf 86871083401350) (lf 6125039693076896153626) (lf 86871083401350) (lf 86871083401350)) (lf 13490503876) (lf 3506557) (lf 6845841466)) (node (node (lf 6375612447) (lf 891813892429758502) (lf 6375612447) (lf 6375612447)) (lf 52232909840411) (lf 136348770959462) (lf 1117018059967332442)) (node (node (lf 11611185293) (lf 972886377069412422) (lf 11611185293) (lf 11611185293)) (lf 974935) (lf 864791188308672552) (lf 104460584468488))) (node (node (node (lf 7158066364012550996100) (lf 909828289731313684) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 14161584323) (lf 3440961) (lf 7379562420672666271798)) (node (node (lf 12013707411) (lf 7969849208440028119066) (lf 12013707411) (lf 12013707411)) (lf 5302214727) (lf 125353654517784) (lf 105559156752448)) (node (node (lf 8191210140627843104918) (lf 999890383721447462) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 15369789635) (lf 864791188308672536) (lf 855765297221763080)) (node (lf 12416606357) (lf 16711876792) (lf 105558753935400) (lf 118754235842568))) (node (node (node (lf 1237127) (lf 828747003898052630) (lf 1237127) (lf 1237127)) (lf 47834058006599) (lf 3490133) (lf 963870381587464246)) (node (node (lf 819742003734659206) (lf 747685506053357600) (lf 819742003734659206) (lf 819742003734659206)) (lf 12544308434414017740820) (lf 819749699509993516) (lf 963880277192114248)) (node (node (lf 10773096719422698307588) (lf 107764488405060) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 66527500755017) (lf 1026926274868150296) (lf 855768595756695560)) (node (lf 101717107859607) (lf 3260681) (lf 6040485928) (lf 7453178237092054122508))) (node (node (node (lf 1663115) (lf 7453250300183650320406) (lf 1663115) (lf 1663115)) (lf 57729796874311) (lf 3391859) (lf 105559961894970)) (node (node (lf 1269787) (lf 7453250307880231714852) (lf 1269787) (lf 1269787)) (lf 48934106603593) (lf 105562445135936) (lf 1117010363385823308)) (node (node (lf 57727112241189) (lf 891817186803892286) (lf 57727112241189) (lf 57727112241189)) (lf 13651122103079349665842) (lf 125351037141016) (lf 855775192826560520)) (node (lf 4362575931) (lf 3424537) (lf 94563100737580) (lf 7453340366678639755276)))) (node (node (node (node (lf 1204357) (lf 6051252713483388846100) (lf 1204357) (lf 1204357)) (lf 1441187619047702560) (lf 3522871) (lf 1026915279752085548)) (node (node (lf 5435957261) (lf 7453223280784909303834) (lf 5435957261) (lf 5435957261)) (lf 13624688778) (lf 3408255) (lf 136347495743546)) (node (node (lf 4228112407) (lf 999900283486847014) (lf 4228112407) (lf 4228112407)) (lf 6376087639) (lf 109955994943512) (lf 101164465954828)) (node (node (lf 4228243495) (lf 999910174259544138) (lf 4228243495) (lf 4228243495)) (lf 16712130775) (lf 1026920777309929512) (lf 972885277557686280))) (node (node (node (lf 4630585349) (lf 7453367392674450538516) (lf 4630585349) (lf 4630585349)) (lf 15235342531) (lf 3162439) (lf 864791190053584950)) (node (node (lf 14161240211) (lf 891797395594592282) (lf 14161240211) (lf 14161240211)) (lf 12396576851988690042896) (lf 9328607272) (lf 963875879414054976)) (node (node (lf 105563922088080) (lf 7453376411968333201450) (lf 105563922088080) (lf 105563922088080)) (lf 107598678076773038304280644) (lf 1026920777309929496) (lf 972858889278226440)) (node (lf 101167016476820) (lf 210014640521278) (lf 1116998268757737512) (lf 7010429357724455305228))) (node (node (node (lf 40134926082057) (lf 828750302432985110) (lf 40134926082057) (lf 40134926082057)) (lf 56630687948871) (lf 3359067) (lf 1116992771199762486)) (node (node (lf 18143619768341) (lf 7453340377673756033056) (lf 18143619768341) (lf 18143619768341)) (lf 52232775720983) (lf 900819990092513334) (lf 1117002666804412488)) (node (node (lf 11611185285) (lf 111063023091786) (lf 11611185285) (lf 11611185285)) (lf 66527500738601) (lf 963880277192015896) (lf 101165807435784)) (node (lf 9076626847213796245654) (lf 3326221) (lf 1117010363385823272) (lf 7010483400919983849484))) (node (node (node (lf 774698310208405636) (lf 7453340372176197894166) (lf 774698310208405636) (lf 774698310208405636)) (lf 57729259986953) (lf 3408249) (lf 963880277192015930)) (node (node (lf 10604470410) (lf 7453340379872779288612) (lf 10604470410) (lf 10604470410)) (lf 48934106505241) (lf 1116998269764829248) (lf 125351171489868)) (node (node (lf 90067113590792198824411146) (lf 909831585313407038) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1859795) (lf 125351037190168) (lf 909820588183601160)) (node (lf 532541) (lf 3490077) (lf 94564845568044) (lf 909804095912099852)))) (node (node (node (node (lf 1204359) (lf 7010483405318030360596) (lf 1204359) (lf 1204359)) (lf 12953575585) (lf 3522875) (lf 900819985864540214)) (node (node (lf 10805715085) (lf 7305658335394219212826) (lf 10805715085) (lf 10805715085)) (lf 42336231399437) (lf 100064886702104) (lf 900825484630753344)) (node (node (lf 10805829783) (lf 7969849215037097885734) (lf 10805829783) (lf 10805829783)) (lf 14967029918) (lf 6845431832) (lf 720652908340805640)) (node (lf 12886311056) (lf 13872496543863466164312) (lf 109955995090984) (lf 972886377069330440))) (node (node (node (lf 13221601413) (lf 891794097059708948) (lf 13221601413) (lf 13221601413)) (lf 55531042054213) (lf 3490125) (lf 900819986133090358)) (node (node (lf 10000416900) (lf 909811794104107034) (lf 10000416900) (lf 10000416900)) (lf 5839167571) (lf 109955994943499) (lf 9150611986836148224064)) (node (node (lf 11208532131) (lf 909820590197129258) (lf 11208532131) (lf 11208532131)) (lf 15369781444) (lf 5100748824) (lf 855766396733407240)) (node (lf 34638307581975) (lf 3350935) (lf 109957203165224) (lf 5682272791614206427148))) (node (node (node (lf 79791760605869320014209030) (lf 720658410730946582) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 117661167575174) (lf 3514795) (lf 9150611981338590085174)) (node (node (lf 48930482233367) (lf 891800694129475616) (lf 48930482233367) (lf 48930482233367)) (lf 119311441748119) (lf 105562444922938) (lf 1117002666804461640)) (node (node (lf 56628540153895) (lf 12348883024) (lf 56628540153895) (lf 56628540153895)) (lf 1859755) (lf 1117002666804314136) (lf 972865486348091400)) (node (lf 16711622839) (lf 3260687) (lf 1117018059967332392) (lf 7453232280287582666764))) (node (node (node (lf 253969) (lf 7969876227838769135638) (lf 253969) (lf 253969)) (lf 57730333745221) (lf 3539321) (lf 5637767226)) (node (node (lf 2214813709) (lf 909817291662245924) (lf 2214813709) (lf 2214813709)) (lf 66526426865689) (lf 109960491647048) (lf 1026938369496236116)) (node (node (lf 94569476931722) (lf 7969885260326791331908) (lf 94569476931722) (lf 94569476931722)) (lf 991349) (lf 136347495743512) (lf 111063023042568)) (node (lf 4362592315) (lf 3227943) (lf 7896107278036934131756) (lf 5903633724897170210836)))) (node (node (node (node (lf 1597579) (lf 7453223277486374420500) (lf 1597579) (lf 1597579)) (lf 4765294659) (lf 3277119) (lf 100061598400566)) (node (node (lf 1543675923) (lf 909828290133966874) (lf 1543675923) (lf 1543675923)) (lf 12249124496039062568972) (lf 109960223064088) (lf 105558754033728)) (node (node (lf 14966579355) (lf 7969903258232626429990) (lf 14966579355) (lf 14966579355)) (lf 1777825) (lf 94563100622872) (lf 76971182751752)) (node (lf 1466515) (lf 136905775325369) (lf 6845579304) (lf 999910174259494920))) (node (node (node (lf 73735) (lf 81370840432660) (lf 73735) (lf 73735)) (lf 1026930679425286276) (lf 3375445) (lf 900819987877920822)) (node (node (lf 84023517438318590189256710) (lf 7969732118148251156512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 14430134419) (lf 125353654517800) (lf 109957203198024)) (node (node (lf 12013854883) (lf 104465953325118) (lf 12013854883) (lf 12013854883)) (lf 56631493189671) (lf 900825483422728216) (lf 82470351585288)) (node (lf 11437512784544503480342) (lf 3383707) (lf 5637767208) (lf 6051225687487578062860))) (node (node (node (lf 352267) (lf 7010510428015306260502) (lf 352267) (lf 352267)) (lf 48933166964805) (lf 3457381) (lf 105558753935418)) (node (node (lf 48930482233353) (lf 909815092638990368) (lf 48930482233353) (lf 48930482233353)) (lf 122609976533143) (lf 9328967738) (lf 6040485964)) (node (node (lf 11208507526) (lf 7969876249829001691198) (lf 11208507526) (lf 11208507526)) (lf 7315497005) (lf 6845726744) (lf 972867685371379720)) (node (lf 34638576050203) (lf 3211543) (lf 819749695282135084) (lf 909828289194442764))) (node (node (node (lf 1187975) (lf 8191264178321450680342) (lf 1187975) (lf 1187975)) (lf 48933703852041) (lf 3391869) (lf 125351037141050)) (node (node (lf 1302559) (lf 7453250308979743342630) (lf 1302559) (lf 1302559)) (lf 136903762043081) (lf 117657073041494) (lf 1117018059967332436)) (node (node (lf 90673421238057828838834188) (lf 972885278631592004) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 8121147495) (lf 94564040146984) (lf 882809985133166600)) (node (lf 96111964126363120197550110) (lf 3195179) (lf 963864884029259820) (lf 7453160227091591118868))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6272586620770541846548) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12819284126) (lf 3359031) (lf 1026915279752036396)) (node (node (lf 1187857) (lf 6272613645666841002010) (lf 1187857) (lf 1187857)) (lf 14497161414) (lf 3539325) (lf 136347495645242)) (node (node (lf 2080595991) (lf 909828290939273254) (lf 2080595991) (lf 2080595991)) (lf 1558297154224275482) (lf 100059182333976) (lf 136347495743578)) (node (node (lf 95119165653132) (lf 108858631127110) (lf 95119165653132) (lf 95119165653132)) (lf 974903) (lf 900819985864507432) (lf 891820483057057800))) (node (node (node (lf 872488965) (lf 972878684514615316) (lf 872488965) (lf 872488965)) (lf 15235326147) (lf 3506497) (lf 864791189114060854)) (node (node (lf 14161191059) (lf 8191210137324945391642) (lf 14161191059) (lf 14161191059)) (lf 6375989323) (lf 9328967704) (lf 1026926274868314176)) (node (node (lf 1318945) (lf 909828291207708714) (lf 1318945) (lf 1318945)) (lf 1859779) (lf 900819985864507416) (lf 891794094777597960)) (node (lf 12416491669) (lf 892989) (lf 105559156588584) (lf 6051198665889813790732))) (node (node (node (lf 1368199) (lf 7010456384819777716246) (lf 1368199) (lf 1368199)) (lf 56630151028807) (lf 3539285) (lf 100061598613558)) (node (node (lf 963857191810515078) (lf 7453250305681208459296) (lf 963857191810515078) (lf 963857191810515078)) (lf 12544308436063486509076) (lf 94567328596012) (lf 109957203263560)) (node (node (lf 10773348921001831055364) (lf 909835988728627270) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 66527500754985) (lf 1116998268757737496) (lf 909811792090447880)) (node (lf 135802102669463) (lf 3293449) (lf 125351037141032) (lf 6051252709085342334988))) (node (node (node (lf 1155085) (lf 909828289865531414) (lf 1155085) (lf 1155085)) (lf 44535120453641) (lf 3424627) (lf 1116998268757737530)) (node (node (lf 3959676955) (lf 909828290805055524) (lf 3959676955) (lf 3959676955)) (lf 66526426882133) (lf 1026926277485690944) (lf 125351037190220)) (node (node (lf 57727112241161) (lf 909831583702794302) (lf 57727112241161) (lf 57727112241161)) (lf 2023651) (lf 136347495596056) (lf 891803990382395400)) (node (lf 4094124077) (lf 3522841) (lf 94563637608492) (lf 7969849200743446724620)))) (node (node (node (node (lf 1335429) (lf 6125039689778361270292) (lf 1335429) (lf 1335429)) (lf 175926223011872) (lf 3359035) (lf 1116987273641672748)) (node (node (lf 2214731785) (lf 6272640667264605274138) (lf 2214731785) (lf 2214731785)) (lf 44535388921925) (lf 3441023) (lf 900825483691229248)) (node (node (lf 6375596055) (lf 101166210678822) (lf 6375596055) (lf 6375596055)) (lf 6376087631) (lf 5100601368) (lf 909831586185822270)) (node (node (lf 1581229) (lf 8191327257303536304202) (lf 1581229) (lf 1581229)) (lf 16712130743) (lf 100062403674152) (lf 107759119400968))) (node (node (node (lf 4630618117) (lf 882786896194338836) (lf 4630618117) (lf 4630618117)) (lf 1613893) (lf 3227975) (lf 8412580088802280210486)) (node (node (lf 7748434236364146507923) (lf 909811792493494298) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1513254010252525584) (lf 105562176487464) (lf 1026926274868363328)) (node (node (lf 2617548835) (lf 909820588586516522) (lf 2617548835) (lf 2617548835)) (lf 107598678076773038304280612) (lf 1116992771199516696) (lf 81370839941128)) (node (lf 11946721428) (lf 3162371) (lf 109956263641128) (lf 7231790286609372577804))) (node (node (node (lf 79790579942186610048679940) (lf 7010483406417541988374) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 98530627489893313900199942) (lf 3391835) (lf 9150548930943806783542)) (node (node (lf 13745439023113) (lf 855771897110446112) (lf 13745439023113) (lf 13745439023113)) (lf 52232641372183) (lf 100064886997046) (lf 8412679177889687191624)) (node (node (lf 15369347237) (lf 972888582535184458) (lf 15369347237) (lf 15369347237)) (lf 57731139051561) (lf 109957203165208) (lf 855771894291628040)) (node (lf 9076653869361651826838) (lf 3162383) (lf 125351037190184) (lf 7453205258689818394636))) (node (node (node (lf 79174300680324) (lf 8191210135125922136086) (lf 79174300680324) (lf 79174300680324)) (lf 48933703852101) (lf 3424633) (lf 109957203165242)) (node (node (lf 10403070090) (lf 7969849213937586257956) (lf 10403070090) (lf 10403070090)) (lf 66526426882073) (lf 109960223162440) (lf 1117018059967332428)) (node (node (lf 10994466657705893576714) (lf 972881980096708670) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 1859763) (lf 6845841432) (lf 104465953177608)) (node (lf 499757) (lf 3195173) (lf 7379562415175108132908) (lf 909804097522712588)))) (node (node (node (node (lf 1597575) (lf 7453205263087864905748) (lf 1597575) (lf 1597575)) (lf 12953526433) (lf 3162431) (lf 100060658876470)) (node (node (lf 1187981) (lf 7453232287984164061210) (lf 1187981) (lf 1187981)) (lf 59928820162629) (lf 9060171800) (lf 8412616123096857378880)) (node (node (lf 12819112095) (lf 8191210143922015158310) (lf 12819112095) (lf 12819112095)) (lf 1827033) (lf 136347495235608) (lf 855760899175186440)) (node (lf 3959873587) (lf 1693419988264583272) (lf 5100748840) (lf 108858631045128))) (node (node (node (lf 11074183301) (lf 909808493958610964) (lf 11074183301) (lf 11074183301)) (lf 55531042086981) (lf 3178833) (lf 900819986669961270)) (node (node (lf 1237015) (lf 972862188887408666) (lf 1237015) (lf 1237015)) (lf 6107603027) (lf 109960491499560) (lf 1116998268758048832)) (node (node (lf 11476967587) (lf 972870984980430890) (lf 11476967587) (lf 11476967587)) (lf 15369781412) (lf 125351036928024) (lf 891795194289242120)) (node (lf 11437260579116744491030) (lf 3449251) (lf 1026930672914726952) (lf 7231799293808627335180))) (node (node (node (lf 1138699) (lf 7453223278585886048278) (lf 1138699) (lf 1138699)) (lf 117661100425350) (lf 3375461) (lf 1116992771199909942)) (node (node (lf 48929945346057) (lf 909815091028377632) (lf 48929945346057) (lf 48929945346057)) (lf 122610110881991) (lf 9328754746) (lf 1026930673049174088)) (node (node (lf 88858040197222780681601030) (lf 118759604682840) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 15168258218) (lf 5637767192) (lf 87967909806088)) (node (lf 136902151184567) (lf 3293455) (lf 136347495743528) (lf 7453250294686092181516))) (node (node (node (lf 385041) (lf 7453376400973216923670) (lf 385041) (lf 385041)) (lf 48933166948361) (lf 3187075) (lf 6040420410)) (node (node (lf 1812111373) (lf 972867686445547556) (lf 1812111373) (lf 1812111373)) (lf 66526426767385) (lf 109960491745352) (lf 1117010363385823316)) (node (node (lf 1417261) (lf 891820485338775620) (lf 1417261) (lf 1417261)) (lf 958565) (lf 94561892663336) (lf 12348686344)) (node (lf 4362592311) (lf 3260711) (lf 8412616112101741101100) (lf 6124994653782087483412)))) (node (node (node (node (lf 1335443) (lf 828753600833699860) (lf 1335443) (lf 1335443)) (lf 5033746499) (lf 3350935) (lf 1026920777309962294)) (node (node (lf 1812127763) (lf 972878684917268506) (lf 1812127763) (lf 1812127763)) (lf 5436465227) (lf 9060319256) (lf 105559156686912)) (node (node (lf 12819095703) (lf 8191264187117543702566) (lf 12819095703) (lf 12819095703)) (lf 14899937440) (lf 1026915279751708696) (lf 693635708220506120)) (node (lf 12282388643) (lf 16712122584) (lf 136347495383080) (lf 111057654333448))) (node (node (node (lf 188423) (lf 972858890352525332) (lf 188423) (lf 188423)) (lf 1026930679425286276) (lf 3391829) (lf 9150485880549023481910)) (node (node (lf 84023517546408279781031942) (lf 828753601639006240) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 117661905731730) (lf 9328967720) (lf 1026930672914759752)) (node (node (lf 15235080355) (lf 104465953521726) (lf 15235080355) (lf 15235080355)) (lf 66527500755045) (lf 105558217064472) (lf 720660604922314760)) (node (lf 101717107957927) (lf 3178761) (lf 6040420392) (lf 6125012663782550487052))) (node (node (node (lf 1155211) (lf 7453232285785140805654) (lf 1155211) (lf 1155211)) (lf 57729259987013) (lf 3506533) (lf 963875879145439290)) (node (node (lf 10330573011789929414664) (lf 828753601907441700) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 9076798002144061571222) (lf 900825487650652224) (lf 125351037141068)) (node (node (lf 100066766635142) (lf 882809987549134910) (lf 100066766635142) (lf 100066766635142)) (lf 974947) (lf 136347495530520) (lf 999889283538255880)) (node (lf 32439015923739) (lf 3227927) (lf 8412535047308448284716) (lf 101164465651724))) (node (node (node (lf 1302673) (lf 909809595080851478) (lf 1302673) (lf 1302673)) (lf 57729796874249) (lf 3416479) (lf 6845792314)) (node (node (lf 2214846491) (lf 8191120071929467584550) (lf 2214846491) (lf 2214846491)) (lf 16711885001) (lf 117657073139798) (lf 136347495743572)) (node (node (lf 11068532865973856010252) (lf 909835981749305414) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 8121147479) (lf 1026915279751708712) (lf 891817184522125320)) (node (lf 105565935550622) (lf 3244331) (lf 94564040409132) (lf 7969669061156398088212))))))
set_option maxRecDepth 524288 in
private def p14278 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x28ce048891a9463061c0ca40a5816a02940d4421d843a010a517c3c7047d28b61918356945703cc4124a29939e1ec2513c3cf077e014c512c27f1269288e0d183729443088411d4a1f8366081a50ec2a305421e743c881230092021250dc1b303860f8439c4a0181e61ca24f0c22104ad274e3ee89d181ee2092496c1170405121e02780270fb9121609983f102af055c23fc1b303fd11f608380d707a220e4151831b107511e6110825288ef0a84468446188c20ffa238c1c30401119e08b812c87c3281c1f089dc88c704c401580bf13a6013a1fbc3a9085208321e3c227044a0dca122c04f13a22772003c04102ae0fdc1d989b1078e0f5c01f82c900a6001c12c824504360944496446193be281a22ec12f13ed10660b984330831073e1c881ca839307241b581ce861f0444187426381222802127c2a30561016602c89e082b306240ac416f84fa098a029c03d00a5013e01e804e80a300f40284055807a01520abc04102ad01ae02c806a817f01740b740438086093a01fc03f017d02f601f80bc858f0de416342c586f20b12161c379058505ce02e8172872f0dd41cb439b86ea0e6a160c379058105c602e817086630ddc198432d86ee0cb2197c377065d11562388466881711c420543e588e20f92215c47f08f90f3e23b83ce875f11dc1d74429885610a220ac42b08290f9e21583e6888b1154222443588aa10d21f6c45507d910ee231845c883f107c21d445188c211421f7c47907dd0ea624383a8890312141d4447d88fa0ea223dc47b07510ec624083a8800f0ec400343af875e001a50cc1dd0212062c0fe4a078082281a4eec09f007e2772039c05f00e5057e023815e82bb011c0ae4161808e05820bac06302e9031602280c481970114065406d80be01b2038c05f00e1032602280c8818f011406340ef80c203ba12ac04904a9285e1148250942b01041fc804f004e069c3e84a138ea6284607a871a941f1ca407b871a941b04544eac04513a927de0d388e49343045402280c5001a0254037c05f00dd0bf617e838d073d267e3ee80f5119111a6050841b883603d407987b088371f3c07b88168177042402081b501750fd60d388ec81d7016c07543f3834e23821f4c05d00be05cc0b8813102ee0fcc470430f861a0c3c4d042578092095a075c0eb02e627dc1f44005831a01040848005133e0fd4234841a9417241c2c2c1b510cd0ff608a808487ab0ff40b9407987aa01e22c1c5830b0928261ba840c940f06244cf4a05812e0212501c2170259280613982ac93ff06d400149e1804e01aa4e9c3c307fd0f4e03c83d30786014a30dc3c308710f3e1e7807888cb099c158436588fe11941b2458383ea160a229c1f70c350fe601e81630056013a002c1dd03f9000e01e89e108a60fe40ab80050006274a4f0c03d078e0f8c4f0441d88c21072201c453080527ae0e189ea93fb011409082d9018d273e05089ce87a30f4403c49fb93e2083a05dc09f017505b602e816c93d30dd44f449f983ca07d4105441188fe10424fbc46108010f3621d841f079927d604b8185032927ce02f8097030a0fca4f8c46f084927be04c812c93db0e5c1d4846d08fe11f21ccc375056e0bd41cc43b9877211124f5c211040127a61bd839693cf01844f3444f88fe113a4e2c3df07fd11be238846e87af0f5c03c443f88fe10fa207c20b138a103a241c33f0905279e05180ee93cb065c0fc81e293b702540ad49cf808a047c4e743fd80f2276c1fe43fb88ee0fea4efc46907e90f0e23483c2934300fc03c89df017d122e245840e89130ea44d0848887e700cc036415980ba0104099815902de0fcc219c47907f90f660208158876b10cc03c83b507b1278e1e98078885f11a42174159826605624f0c04f000202ea1efc46907bd277e1ef846907a5056e02f815a87b711dc1ed49dd820e02ea1f8c47707e110b623b842c93b711e41e849d9822e085410140ed80c203b24ebc07f0329275605080c487c30f8423083f693a702ec02789d187b611dc1df43b387660fe24e7c1c30189084e0e182130401267e099815682b700c40364135808e04d40ad499b83aa0e82239c047026a05721cac37b0756266c1ca40f180c203c2206c37b133d0eee1dd840c827f04f409f837287330b0c222839907730ee423949cd81d203ea1dec46b077a12244e5c37b075927260cc81aa938f0e3c0ea83a2884f109c1064139827200924e2c3bd0841270e1c383ac93831084203c48b080d26fe1ba839888cf119c1b2444188e21102226c44d09160faa4dec09903290ede1db840b037510f621e8449891611224ddc193010926e605c82d2936f0e1c0fb81b8936b0034010823a936708a4146426984d21e84132879484d3098c3d182690f25105e23b841684c709ec131879684a701241294431886226c623083e088b70ddc198813b8752116c2388480827304e409d837284a3012412849af80920e7c1c68256857f045409640a7814e0afa4d6c36706da0b7a4d5c0a1016926a617f83a4851b019414649a785760af41b889a3035126961d4820b08fa11fc21149a382a2052c01249a1891611ea241c375072e0cbc236845988fe1162202c3a9080a118c241499f872e26761d5899b88d626662458488932f0dd41bf82ef073126561ba8381073107860cb81f303ca07821cac3750729) (q (ReplayFast.packedGroup 6 0x13e3ba824b02661e0439c81dd017627140b940038e5203cc3a9400180b200040278147124e07ec44d800301ce1f5c10880f5125a231a073c8230422025c4fa803111ca04bc01583f907820fbc07340039136000c44d8029042205140798865118e091408b847e828f0004493800100b2013c0a381fb82ce24d20a3c89b125604240c689ff10ca051c3eb817981ea231c0acc0990495051e495818d113604244ff8865028b025c4f9824b11ca231c097802b07f203cc1e0882307de00c4073c06d02ee0512033c1990351013e000876c800703dc3eb400180b2019c001800101ce1f143e88027009e0efc44e813303120fec05f81770422275c24240e78002039c0b1888d113a08444fa40e7800222740c4821113ea22341fc80e7077e03f424240e78312017402083f9077e0f3c2428417024622ca000c15902ce254c108800101fe041c0ac8163028e11c43dc83f501cd051e0a389d91191056600080ff01fa05640bc87cf004e013c1df83f1143e281a0bcc15903f6000407e8189042a05e20acc00113b2025c02f815913c507ee000810701fe03f40c48211090a0efc1fc804f004e00a40a38a290f71051e10889f510ae084c45d40018002051c0b3895303f601fc123c211040507ee3f781fb01ea23720fdc21108cd051e00081fb028e267a0fdc001028e062410a811702f312141df8486828f04cc0c48179017e05dc10889eb032a01fc24281ff077e06cc02783e1004e1ee2000c9d9031200041df813307f602fc0bb8147119228ac0adc09702b50566022811f0109051e00083bf031204cc1fd80bf02ee025c108819480030fe40008147042207ea000c3f9009e0154000802902b207ee4f988e682b3096404b818902660174020821113ea065440e8177139e02fc0ac885707fe10cc1ef83d1017a091c164825511e5051e0b389f511e9000e0338059031204cc00188a3028e118c3f283bf07f607ec0b947e58f8a009c3e8804e88c7019c0018059028e228c3e887c5004e06240998179009e05cc05f83bf02f60fc44468a0703e622743f2888b01f2118a3f2c2170a15051e0a3816313e62232231c1a71015051e04b8189026627cc446846307f205dc1e0806d07de00d445488b500560cac0a347d182ce22d2001c06700b2000c04b809913a20aac0c4813303ba05cc0bc8163075d106e13e82bf80a200161e4841f0561000e03380590006059c4b6805900ce000c0b18167000a0afc1d7c41b075e069c4cf43af8fa203d445d42bf80b2062409981dd02e60ffc1ef80bb08021074033800302c6059c00283af12420afc1fac16310ae069c43343af82e2274c125c115140505c63dc80e781ee1ff2002c9f311e9000e0338059031204cc001810901ce1f94013800481cf04241558189026605c44ed88290052001602783bf07f6039c0b9400380b2019c0018189026600140bc817303ba1f94013804f077e0fc450381b301ee20a450688f082f3062402e804107fe10cc1e189df07a2013c02a83d9005a009c12c82470fd211e43f5400580b2019c001824b1276092c1d788cd000a02dc07988290a160fd40c4813308c60fe40bc83bf07e20fec50383d902e60e240ef81bb07d3270410543af80be0fa2002c005075e23b44e8c7e511e303d446648ed831204cc0ee817308360ffc1e1804f004e28543ee43af8312092c46680f3141e20a2125c1890266017402081dd02e60ffc21989f30786277c1e883f9009e01541ec802d04b2091c478847911e500161048217049624ec00281b30fba28344e8424b842e27cc49d8189026607740b988e707fe0f0c1fc4003831204cc001886d03ba05cc1ff83c307f2013c42b80271425000e0c483cb000606d449d809f049623b44f987e501ee069c414424b8312000c0da813300ba010401583f9077e0f6c1e783af017a086c164824b04ae2582509c9f30f71283e0ad817182ee061423188ec80cf016403381710e8d105e15188ae82e305c403f820304221dd20b8c1710e7227ac3ba417182e21c6c4ee841682e3277402f8107031204cc02e804102e205dc05f843307a228743cc4a0194020f423eac7d5032911de23b88d694170c8c19a49e381fe041c4284157831204cc02e804113c6277c0ab49dd822e08540c4813303fe06cc4ee83dd1403065421987d582ee02fa033c067012e0264509874680cf019c3a343fd842e2272033c05907fa019c20bc0f50ea5019e033818902661e0450781dd02e60ffc20083df083a02ec49082bf0e710ff602c81890266017402083fd05561e0438d81dd00be05cc1ff843307be0f4405d8739008a0214090879d05461e621fec059031204cc3c0871b03ba017c0b983ff07be02ec39c83e9808a0ff21e5c109020e21b2155c10901fe23320b8c06d0ea600c4500405987d21f5402c889701ea27644604059912e244c08488fd03ba062c3b483e90faa0224013803d00b603d44608099082e0144505819502ee05c4219840307a20f2c02c82ab1235282e44b87d501ea230410b8906882f03d4460809901ee208448981dd03160efc1fd841702e205dc0ca89218412085c50c81b3141a282a1f4c76907d224844f988e0924305a449043e9912e0fa4460809701e6208451ac03100dd0fa604b889711fa0fa4489821508cd0fa63b489f311c200ac04b818b03ba0fa41ff83c3009e) (ReplayFast.packedGroup 6 0x36406e80d3124e208c4988865009e273c495818d011e226c07f805b0082012c3eb8027125e02844fe89330546289a025c9cf1256063444d80ff00b601044978031012e02844fe8933011e0a8c1e783bf144a014c01588e5030a01b2003c9270eda012c02c8007009f058c4fb400780961db444d804f0fae001c0bc8864800f1db444d804b009e1f5c01382170132016c083809f08ba001c233892a800f0634003404f842e026402d89db08ce0614125892b11ca21941e5818d025e00ac04f8007836a001a025c76d1046033c0ac8864800700040458003009e012c04780910112235c3f6894d00ba21e406b831d131501764578189042602ec4b3404f809e0514001404f8eea1d1c00180870496000c0738753009e000c045877500ea021c10b8739013e119c18d818902661e043ce81dd036a05cc07583ff07be0c3401f404f8006022c000804f0ea61dd403a8087031204cc10b87390f321e6c04f808d0e36276c23381770f0202fc18c81b507fe1e741ef82cd007d013e394873901a21e6a001c08b0002000c08b804f111622bc44e80d91016034c42489cf1146040c06e88b1014227f445981890266010402e82a307ae0f3c1d98403086e05cc0fe81f9140d013e08b8003011600040c4813300820174027807900fe03f408f8123028e034c43383af0209051e02e83d1119204161eb8211048901e602781470312010402e817100f202844e780c712a223244a681bb020a0a8c16d83cf128e10dc133824e80f30624020805d13c601e4069887910ce0ebc43e8211079e055c21b804d049d05c6027814702e202844e789fd0377232406e894e82e3013c03c80d3048e219a03cc2471191013e0a381890266010402e82ab02e207ec05b80a10242013c4b388cd0e1e25ac06e82a312d20f5c1e780790766100c21b845102e6077c0fe8a0707b206cc1c481bb0192102416482db06222584181833d06c907f602682b0809f04cc020804f05ba0f440d980dd019207f416d82d105460aa44bf42d1931a0a844c141fd93160a8c4c741fb828e05c41558189026601040fe812503ba013c185817307fe0f0c0fd80dd01a621ec43c82a110ee0b5c18782d1005a095c1108870861f059c43f42d180a6096412a420f8042095a0fdc133031207740b98401083a0ffc1ef88d710a20a8404f80d7036a03ac01f8a1903da0e1415c82d1041e10a4225417185560624099804100ba05c405080c5018e06cc0fd82dd12ce23344b580dd054625a41e782db086e11944b042dd831204cc02081dd009e05cc200841d143204a41e841fb855627f416e81fb009e233406e896883f711dc06e898b054226020b8c2ab031204cc020805d03fa07740278171075e027c06981b501d60c3c46d4171826607f41558041009e07ec09488d710a20a8406b88d102e223620fec8cd01a621b20fdc189026601040ee804f02e6100420e8a19036a214443c80dd054221ec43b817185ae0c520a3c041026607f40a389eb028e0aac0b8804f078204840fd80d907a3235c15188da8783051c02283c101b203dc3e7805f14090f060a38045102e07ec06e883913fa0064502846883fb209406c88c883f70f0441b4171905203644664147828e214406c87fc828f033c0698816822f022c0a383fd13de026408b81150232228c42488b3082e0624099804100ba043450041478002022c001814713b205c404c81890266010402e89ef01fa045408c81fd12ce07ec4b5424588061f520fec189026601040ee804f02e60ffc1ef89df075e027c0da803f01d6281c1868167132105c60c48133042e091449d414793b205c44e98171127602640fe89f3028d07f6099818903ba05cc200841d021208240fe81b3134216120b8c217125a05c21e0c2a3107505c604c8189026601041e883c1013207740b9843307aa092c0b843d580ba033c23e883687a3085c04c89f5028e0f0641480cf049621b20a3c189026601040ee8109009e05cc1ff89df028e04b408a8119075f21e4151887c828f033c0da881d02c6281a001c08b0002051c3a3875300061d1c3ba8799075e1e041e0809714210f0607f8a1104220624099804100ba017c50e8a00875f03fc0998041009e0a8c150879d0f220ebc39c80a102420b7406343af826606240ee8173080210740da8129143109160ee84191241051e04587750e8e085c3cc8099026601040a3812c83f70a8c500414781fa045c08c8781028e1e72045c001112e1da401e808b1182023c06c80dd01a6241c410891d10be02844e789fd1226247c0fd82a3123508ae116822b06e507ee46080ff009e04c447089f3075d022e3b48a33120e246c3b48001112e00f40458821042e24b410b809912260fcc0848131009e0a8c0968119123d051e151804e8117026406789070496217a027c05d031607741ea40018002013c3b68059812224ba027c001009e02444578001009e0164048808f13b2235a03bc3c704750166000804f0122023c46b8001009e016404380770122022a05dc13303ba26840b981b308c1022e099896703ba05cc1ff83df017621e4125894c809f1d1c000808700b2013c0fd82450e36022c3a98775139e051a122c775042227d43ad824502ca1e7a122c211143608020fdc08700061dd4109814793ba1ce2027c0590002021c03b804f028b1d4c073c0930f31))) (q (ReplayFast.packedGroup 6 0x67c0d080248b2707dc0fc859289670fd425944df86f6137a388c93712de077445b46338cce07e431946f7836206bc0cc81da88a707d4229456b807215ac11d465d8cba07e4314462383ee07d4311456b83320f1a2b0c4af068e13a22a1c19705db05544db42e585da158417982e50a850bb6351869105da15022b0c53d05d21a4a17bc6f70ad60bcc17486d285e30bc417b85608def1bdc2b382ed0d9915ae2aa82e50ad51c3e03f8204816f0e1405b4449861a1122232c30b08c9112615c89b885a708dc16943f186160c7a1e8c38f00e50eb61e883aa85a708d436140b78892266415c830d05a60eb405b83f0847b00ec11e802302a50ef61bd83bc8ba70f3415645bd83ee082a2c2c38f133513e61f2842489df0f0416344df933a26fa15dc2bb1345131e15d8372898b0e0c36844a187ea1272213c50d0aa615541a38394809f0dd402743d587aa0eaa1f6c3ed084d127e1ad842a892300ec11f4075846e01d2245c48b08bd120e190837d0905120621283e501c510d622383e701c501ce17f839e806700cc039417d880a05f214ec069090210d414e406f806601ba247c1f70419122e22282c686a304ec197434586a20d142e9448987ea13e2243c3f509bd12164fd89be88ff0e1c0fb83aa848f0c341234269857a0dca0b7c26902dd0e660598398877b0ef44df447d83ea1a2a23bc113010911c6215846d13d1105e1fa84ee87770cfc1dd43af868e0eba201c1e913990ffe13683fe849f105c2014247856a091a0dfc093049d04f609e81be88d304740784467822a031a232c1f71385001e054800687730ee44cb44638686050c1ad80ea837f06fc0af445d86460cda220c371039903fe0f480fe83f707ec452441581320c7a200c267083909a6200826882df10043d1816f0f49100620a8400881b08dc11a85ae865b0d6419643bb86fa0c841dd839687eb0fd4220826104ce09b4206897a8883103422042c1856e0b02228c26112f5112e08782cf01790fd6225845107e9107620e827304f2261a228c049063a10021fac44b00920fd446a804904fe234a1fac3f50106012400a80f308a203c4455445187ea112c13f845101e60124456445181060054078444b80921e4c225816f0f29112e02483f5008a1cdc22580cd063a1d42225c4a104b2012400b8009093e08ec11887868883012422087870f2609c43cb444188820ffc3c7444184be096c3d1443784e21e4a1ffc26507fd10764b9827f12ed103612c840c88330dfc4df4403880625d41408976880709dc201441784c209b4135897c882b09ac133826d1325103600b800904750ff63cc82950e390fd61fe83f4880709e44c44401880209f413f898888032614140898687eb0fd4024883100921c9c13f883487eb0fd4133826d10790fd61fa872a87ff097c3c543fd802a002405a43fb83ea272a1fcc3f90e421c4407a871e87f30fe438a80f70e7d0fe607c80f30e250fd6024872f04ca1c9a1efc04507bd075e1c781d707410f661c683d887e70ad416043f183e207421f7c8590eba034c45e43eb90c2034c46143e18ef2035439943df87be0f843918045019a1cca1f0c0450e9a0f7e1ef80d301b21fe21efc813019e21321ecc1d907410f5e0fb89c307ab082c1e8c429092106d60da88ce879f06040ca424b808e092a1e5c223051900fe083809f007d0f062208424877711b422c832c876f0e441b9408b866e0cd401d808a875f0554487439b831e0c3a1c5c06500c60d9c1ab436581660aa21b1c33706de06a219ec33d0f760a3c3db433d85220a54439432b8036057a0c2c2fb03090c4605a81aa861f07f4032800b00c6006c516835706de054c0d443098856090e236839a83fb05e40fe8243061109161d4841513c9090e0c781470422006c0af84c5048a08e611c817303ba090a184c1fd031e131a0fec24502ee07f2181c80d01ea1e9a16ec37503f21032168c2d1097a0cfc25f42d1868e0d34280424380be01841218172809f013c1d8423980c608e416880f501ee2042168c23900be018c3d580f30f9507f6032800b00c6006c0fe42ab856e0b0a154c2b505d20b0a125c80f0e42059c40d4247871602e417480b305a610f416142458032002c05a4243848606d43f9884101f21ed2121c05f00c2221440280f90f7d08e602f806300c21f0444380f9100d084e24483aa83fb28b41ab815306de06ba0b9c05f00c205c60b8817283f720ac07b87e682e305c440a80f70f99077e2088408837b0edc247417382e622220ddc3bb08e906de1db8412830b0e341d14179803202040624173901203e43e1417181e603d43d6416d84f205a419585b682af171c2de82330b61051e04c8217032905161c183aa82670264098c119010904be0c08117826e05d2088c03b145d0436148828f0f5d042e1c682fb073d04260db836103790416098817b02d9040e0aa890081ff07b432e40eb86420cba073c37b073102fe1148252817708e400882428117088c11d4079873e0d9c19b4075887e11641968363058101b61c882e080bb1104209405b86f626fa02cc9f10419014e24583ea809f11bc4df404b856e0c2201ac03500dd010602581070081012e0258847021e229a025c10d02120444425404182160424437402f815603c2003c11b0189000e046802f053201aa000c001000623f43b68007118e) (q (ReplayFast.packedGroup 6 0x22430042bb83320aea1a5c38508910bde0f2875285d70bac17b434586960d1209cc0370271027e083809e86d30da422041b9871206e221ac0b3086913ae14489e1050d11c6094872a880b0dd4238413b86ee0d04190835902761e4a1dcc0b30772075a0bfc1ef00d210140bf44db86ee0de436442f1829e1bda175c4db05d60bc226dc4db05de0bd436244db8a960b9c2a641b589ca06d209fc13f039906d626d81d902c215e44eb89d50a3617bc2ed8129137a065438781b489cf22fc42d80d30ec513960ea806689bb076426dc1a906d60e8226cc0e903d204a40f9840300a6078a206c0490b250a963c582910f11055e19e8870803f0a940ab85c0801f003c00f80b482af055c15282310b6d0a962068156831b06340b182a4845708ac12844d594460e82269c4530c5513461ae83590c19003600f800d02a5013e0f4804e82cf238c0b3875e899f1c4c0d7432d846e0cb2264c5fd0e75131609483f68263019409843e18c660f843fc80db0e650f8606b80d10e450ed61f083b4853b07bc1ae829c82fb07bc1ae806902f912de0f5849e83970dbc1b381ca81e3028c0784307860e07dc0fc8530827f04fc0ae433b85460cea047c08f01ba0142258c41f055912b612d821c83c307940f042a581220a92090c121018d0ac621c82b0895706a44e484a5806e02d223ec51f083b0d742ad441b86b21472207c47d0d690f5e1eb862f03f2198a1ebc1f703ea187a15ac40f03ee0ad21dac8cb0e9a035c42642df81ae036c06e87f48187030c1c882de821b0434417439b873620dc14a87b287370a6414787b0871700ec120433b8122106a195c32b11d2243c0b1877a86570cac0b381650eb10cae46f81690ec50c1e2918524836b06d4182c3051172059c3a441b590aa06d4462430582d205943a5430383ee1c9a168c38509890b3e1ac85f2858714f41eb8526856b07d431042a784ce096c3c7425788ba04be0978a2c843f0dd44d241d7856a0b9c1614179856e02cc16140138f4e004a0b9c4a505ea13ea009c2d100260074183810b04ad015e136841c80270cec009830680830c0c401403d8f8e220c07b880c8027161400984ad0026075c1c584ab096202040f981ff007a01040d381728083020403d812c807b075c03d805f00c628c2009c4b703ae004c040807b0656059c1cd820500ca018c030803d111e23f447d830509b213940f984ce807b075c009808100f60cac0b3839b02f201841028041007a019402f80570992225c44a87bf1086224c153826d01120b3c0c583b5043d13260bc81d7010208140b3801300f60cac03284c9122621744888305059e09b427a82fd09f90e6e040820500c6018447f8917099222620ebc1d70735130e0408202860f134426142b985720c1a268c7a70a060d0c282433b8f4e0cea253c0f70f910cee268833b0b0a141219dc4d1094e0cec26983430b0a130a269c0810036140c26d81d70406139c0fa815d0ec9134625384d10676134c1c3808100be0184103839b09d613740fb83ad0e2e03d43a244d18036057c040806300c21d843a082070eca0e6c264c1dd09aa07dc26444bd80ca018c1ab44b78102042c18a44a7894e13fc25e8343068213dc25b44bd8716006c25e815d0ece05540ea84d089ff140c1a184c289ef007400584bf84820a121c5c38b0741129e28284a70a0212fc1a7828709ed129e25f8501010200641a784f705fa031c27f84a70ee61cdc05c839d1336134a3d3c06300ca28b21d6c1f5075a1caa087c09d021e02f2016c091005915a617a85688f3f0e1c0fc81e904251e760f281f304151e6e0f289a48f330b5c50b4795833606a2134c269004906ee0fc8381068e06e40dd89e8837305540dc463181f203cc3df440f8cca07e431841e183c207cc207479384660cb2302c7a9100a03d4407432b865602121f0c3e101ba034c434409f813e02f2300c02700a1078e0cb81e28237048406540a98152046a114c22904ad17f60cc81d3006e06aa1f9c0a101910b1e05982c6821315ec3c985dd0c060d1c1a4834302aa18142f9860100e60bf42fe89a90a3a02e40ec85f106ce0cd411781f70bf6042417483f308111e4e3c985850c091e4e2bd83470c0510d621a82c6891f07b4247479186e20dac16f478183a6272239dc1d300cd0f4e01d873a837b0e1c0de89c2854b00f41e9421f854a087c02141b9832e06e23abc13b0659033606780cd0ead1de6023804506de0d9c0e643f3887e0fca3bac1d30391040606681008e8f0284233410182021d1a016c273005a014224fc377093d1db601c89b501691da622c8330847700e411d475d833a06aa02cc059072d18ce4138779019e21a2127c24f0f1a18cc3d24269833e09a23adc36906d602ba162c2b70589148e0fa852285370a6c3ec44c78722131a3aac8f70f4a058c491473b80ca1cea3a9c1f503c5046e08d80c68ea31174191808b026d1cee11180248e5b1cec40c872d01a61ffa3a3c09d01791cee3a3873b01b2214a3a3c0cd019e1d5239fc1cd0396047c06342bb84d20aea39cc1eb04150c261ba83088e5707940fa820c826f0c8c1ab81370e290ede0cc83b68e53079c4f2463384be1e52311c6230c651c9e0fa86148b27088438945838b26160a38fc6ab03ea1a0238ec26504fe1dca134c39104d11c560ba83568e27066c0ce8024833f) (ReplayFast.packedGroup 6 0x336066873c807b00f40b183a483fb050c0bf41c984ce1d8a0c9c3f100b5045e48580d710b503f64aa894505321f82015c117039207f426e82eb0602066c22e873b0326057c1088255010a01b40b780fd0f4a0adc47b89891326248c4b785b3096a16e4126802a83931374175830108ba1cec1a481b100b60294127801104a1045e1da8217076a063c1328215022e0c0423982550392109a1dac18f076a074c0ec830104aa109e0b7875100b50ed60c78265043207c412a811706020bac1da816f084d045e1d0811706d60d9c1ab808b055d099e48282671211091e12385b4886f25f44bc827f0f1908fe01c823e8833074c02d44178042004405a43f7814a06c2132c3f7033200da02bc05704c900ee01c803b036107f60e981fc87e30fc420b827f04e21dc220bc77b04e625121ffc701061a1c1218bc3170ef62554133894a806f06a40d58037135501760f4805c87e325543bb827912850d261ff81b0808b08cc02242bb82920aea19ec12707e101b60368348831b0dd419e402b80560632200c1990955092e1b6824a87ff00e405243fd83d2122a1fbc3f30eba03221fac1ed03d214c21f0c1ed03d2196a1efc9650f0a09844af43d3807209021dec1e903de15da1dcc1e903de17aa1d7c1e903da198a1d5c12907ed0e963028631094e22121d1c3a30b360cfc2ce43a3869a0d1c344436386c60cfc1a685aa865b07bc0f485ec82470eb410c812305c10abe0d481ab001a12920cdc19b055d015e02b83ff086e1e1a18bc71d0eee09b44a442cf860205ba090c0a10241052e167814b0623053c22e414b859e0c8c22e8a0b02960f2c38a4125862e0c7409242e785ce15a437a42cf86220dec1d182cf074a0d1c359832d0d110e961bd859b0b5207d40f283d487470cfc1a6859d0a2a16ac0fa84df05ea17221cac42904150d8e35983470b510d160f681e903de178a0a9c0230022054a188c18f05df0bbc3c042cf8a260d1c2b8406d868a01b41a282cf0b6d0bbe007873b0992054a0bfc35d02fd0b9e17782e70ac90c2e05081cc856f057c3aa405b809e18fc36c86730d9a1b540f4819706ee0e1c07482b713ca104c22a83210db5013e027805b06220d8c18586c703d20dd412283590d710c2e17a830b03f20e0424683aa861707a4208839513c9016e027805b03f2137a02dc05b08da10fc335853302f219ba027c63b06f61854185804e872b03a42a7404f809e0dfe1ac8634837b02e418681bc848b03a412243638d920bd42a843118cd60bd4299430b8c6e0bd429342f183ca14ca169c3030c4a0c0c0fc8658859f0d1c36b429583da07a432c428f852a0b3c148828f0fb50b3e4a082990fb9005600a83fd051e0a6438d42958fbe253414a8942855f003c0d74071812e01c2004c009055d09a600482688273002409c42bb8012133a098c00902610a9600483d28497002415d419f8012067a099c0090265090e00489ba840b00244d3408580120212012c009004904de0f684c4818f07b40f785ee80fb0d6c167404985ea012202ec0e902f201740f1406d869a0cfc2dc404980ea090a023c6cd05a61b62022c2370d21005e05080c6802b0a9438c400980fa005c0ec8045002e005400482ff07460dac1884045802a00241fa849d008a0c741024045808a005400480b507c101060a78362802f005c244801700920fd402084cd082e0bd44ca846d087e105c1fa817909e5010600b804900fa011c022841700821dd417a807d03e20ef418581d300d9010620b82f507ea13c420c846d087e0102024c4a1002f005c0c7807c802f012422e8017051a04da024c049002e002425f410381661fda041c1d9074901f603e819502060ebc04189ef06fe01240228017002a002405a824b07be1cb4178837f0166105a081c10302520dfa178c2ff050a0bc4120437f89420e5425082ff09520b8c08182f909460dfc4df8475085227e424b40438542010a1d7c4b3075e0be425983af05fe124c25d84c1077212e21efc04505be0f3639880d10e410ebe259839580920a1a1b4c35906421d5a102c0b507bd01b60248047008a0da4036410389d201141e68047020607c40e484cb08020ebc25741038206132c10283cd0ef20114023836908020edc271839505ce1382102c5610801040e0d98083040a0f340238103095d1006243840109d90f361e684e3090e0be422043cd879a121c200c2ff08810f360ed83cd03aa13b21e6c3cd08da10fc24d804109c10f360ea849b132e13b21a4c3cd06921c241a786da86930d241a186d8879b16ec2ea83410bad099613287a308a2261a132c40104ca1e5a0ebc1ef0bb1010605981d6807b00f402042af80c211da01ec03d01f203cc3de406b80d60aba19ec37706f21bf2035c3cd00d509a6263826882af0cf40ab87b9053221e21fbc1f703da0fda22dc35908b512b61ba89ec891707bc2f343e987d2122c29782e70a55122e17482f50c9d0fa6294864505de19321d6c11f022a08644eb432d82520eb2166c23709160cb2165c2cb059a21aa084c35b06b204220f9c1f307d2150a1f6c3ed08050df61be8347072d03060fa80c081870c4c06144498e4a035c3fd40c1841a27c44f440af818202ba220c049050e121a073c0b301cd0a9e40d80cd10a904fe1b7813e815702ac077407586b201d2132c265054d0e2615084ac870b)))) (q (q (ReplayFast.packedGroup 6 0x16c42868587048e16ca01ec417001e029c01581db034a064451a8187008a0b4c01e4045873a0d541b9403d801e066c0af8191146a061c0b58077082e094410383f30056080414a8079007a0b94165804480e315442a58553039a1522022c63903c219b201ec16506320b0c06781630f05003e0078077017500be22480db01a21cd2007c02b00ee136c00785b70a1a161c2d0857906b60eaa007c00f035e04f4038802b13ae26f4017803c801f00ac0ed8077036a00ac26d807d00e20814007815f00fa00ac06382d30402082c0ba817b137a05b409480450d2d007e2d8850d0b0e16cc00f80b905d221d2105c2d30aa208c429342058a1a161c1d585a082db0c14467416582ca25c203cc02b04220804169896f12ba23bc0b6878280ef00ac0ed8a0b00f20e7422e8151034601da03cc02b03b601e40a78750824708040918307056a06ac0d8824901660bcc41941038e5a0b9416f81290799005600a86350b5e1ae436081030d75075e0a58a08835b053c03341a1871e003209fc367027d02be0d080ae82bb10f4155400d833200344e4815d0292019a006c19903ae06b400684730e7d075e007815d82ba0c2c39f41cd86ee0932057c2bd015d0116022868e821307a42f440c186520302001c5d3000503060608109067e0d342e14109821203041028a08821300c408480c10282120c018814106f607342ae83990dc104260c7835b018204242ff838103520e6428e40c186b203040eb833f069a09b40f6836283af03041ac8031028208fc1bd839708da1164198823701fd0306018814101820d341ba818f02fe075a060c0c107020d640188141072e11b422c8331046e120c11f81e90cfd0306018814106f60d6424183970c9611b411b8768806300c422e80c10dbe00c422e80c106f6156c1cc86e680eb0a2c0b583568063082c01880c108ba087c0a5807504dd087e03a845d01820ebc1eb821e8063082c060845d0062052c1d389e9047a11d40fa839480630e4c060807508ba076c1eb820107ee1bdc1a48031053624e2137c3af0809082e03a845d01820dec353854507321aba060c07501820f84060820b029601d41fa804901fd0306137820b00ea052c13a869d0cea0304094855684eb0dec0cc814b04e206bc05889e908d62664236843f06f609d417182f50a6a030419e83fa84eb0aac24281290ab109c634f83990a7d09be105835904d7052c202420b80ea082c1f0820b03da01d410580ff074e08dc1dd81e90cc9082e138826f04d60d3403a89e908ea10a4102820a84e301d4137862704d60d3416e865a84df09ac1ac834d080909ae135826f067e170a137c26b0b120e0403a85a3072e11d4214879d0b2d09ae1ac826b067e01d422e826d86c6163c1ba842b084616f2135c3590809099e0f483ec80eb063c03a423d86f608f211fc23f095901d639d8074848b08dc19841d78afe0cfc2c041698026090a0b3c1a905ea054e23e8153083504fe1b6813e80d70234035407588ba01d2084c35906b6177203ac10900ea0d341a383b90746099c1ba8653048a1c0a03ac10902ce075c0b489e908da0ff40f785e500ea0bd428c41d782ce0dec256835906b617942ee81bb0c05059e1bd83b9095a059c16e85df06ba1902084c3bd03ae0424135833f0746163c1ba837b03f2084a135c3750b361e7c2c642678c220d7437641678cf20d742f541098212059a0ebc37b13d212b42368167093e0d642bd416983ae06ec19641678afe0d742e0416582ce05a40b2876a804b0aec0124265873214b2130c3d3071606ba0ebc1e903ad097e0aa868484bb057c09a8794849b08dc1b4410382aa02e4081419383da07a433340478326011a089c11301d908e624a8239093106260c58189122908fe1af812e847b14dc33e83990d0508ce1ac83a884630ddc1c3821282af01a4385410d89a21b9a06ec35906b617c2067c0cf01ba035439a40cf8e9e035c4274015821a00540678156819b0934066872e84330f7c10c877d04da256a10cc27904be1dfa103c417047d048e10c8207024508664ad877d04d62572103c27704ba1dfa102c20503f207dc32d42058c2e07d431341cd8dd2120c373417b925223ac0bd87e28363134c0fc84530cbd06a60d8835906b617ea03ec07d0d7e0d742fb4193832606a437e41b18c0e0d7436f41ab8cba07d40fb8618835308c411a86ee832708cc11a86e282a70d6c20e412f86ee0d42091c78304c2258a052c4bd04d1022e23c816e80570294045802b0722066439d803708e60732052c18f061e029405fc12b048502960a980a50246022c0d581510056063c18780b500421db410280bf06ce0cd2091c08b031e00ac187820504320dac1b78207024604bc19a4153831e029411e802b011606140c940a58056022c0c7830f036206a41b8836b014a004405fc18f0486094c05f412f8076103205fc3ad024604cc170408b82a602fc1328333011604ba132c153017e0cdc1b78325047606ba0a9ca0b017f02ec0c780bf02a609941298056817f063c1328057017e066c12983270e2909960ec8418849f0c4c121403d807a0fe20b1c3ef02c60faa126c2a701b2034c400421582de2884108c21504220a0413a827b0f1504361cd810d10590856108821504ee09bc3d142158f1e09f44bd4211886e084413882730f4908463d082791325) (q (ReplayFast.packedGroup 6 0xd201cc007103e026c04e8052804f0f2c4818003004e0efc0168762804f0b241e58903000a10b41ed8389120a0b5c013890c806b0c6c4864005800a00d44864005800e207c01c8891000a03cc09888be807300d4486811d01d900d64858007103e1d8c014800306762422013c007103e000c16482db021e216a00cc065000a021200bc27f057d004e003881f0232047400b88be800f001c481801910b60284009401992121d8c00c80a31122009c48280071206000c01a802c8033001c4818013800a242400c87630072004a013c909000e240c15080550ec5001e0038417004e0a1c11d40078ec6242402087d3000e013c01cc003004e242c13e83850792107c04482ad05460a7c486890708d2019444880f5008622fa003c0050026028442d80a311220884001800704b21d8c1c28035877e0f6c04f82c9041d001e050885b01462244083809b004e242c0018007017a26c41e28763008a0e12013c035004e00e44818221047500e64848027006a1d8c02a82a3053e24343cc8906804f1d8c02087d3004e022401a800304b20a0c028890912060f2400c803a806b1d8c4828039121207241508055120602440018005006a08ec3e98223070a241c1e48291096100e6482890904b21d8c150809100720ac202ac003003200b430d8262805f06fc0498003005e10e201cc763000600be1e1838500aa1f4c4f9832a8033001414c8013946a1f4a003c2c904a1000e4848763000600bc45f8005063a242c51a805c8007000c00381170ec5001e017831d117d000e01788bf00061d1c40f87d30152004a001c7d3005e22fc08a800313aa207c003801381ee2242001c003005e22fc08a80050f0204b2001c003120600bc45f890f002600641128227076d006601c89d90031000e00182730ec5000e3e98299005e22fc00189d900cd000e01788bf00860a64046806902ee000a034c02f117e02fc4de406792020184031889111f2077426b405388ce216a021c2a302662432017c763005e049c01b84e6805f066402187d3024e139c003802e8087036440f8041800a28d200bc0f311210016034807b000a005c09988be802f01fc00b403b883e0aca017c0f51121005e07c8040800b24340028905012e1f4c00b8099117d005e3b189090546014c043801708720ab41488299120e0f2c4814017804e049c029890900fe01ec21783c3070a023c27380d9005e242c40f80a1002e0b241c882d50086086c09c8066800b01a44868763013222fc01d89090546014c0438005117e009c029807f070a023c273890b05b6005a034c0970fa5017606d881e809f0a4402740418082207a029c909121e09fc3b1404f9366241a022c281121d010607a80f1112100ee07c881e805f22fc3b184e701b2275440f4019833e073a00ac707002a1adc34689f9084610440fa81e501d20bdc1b083d4802b063c37f80150cae0e1c309868d032e07e42ba80b30e0e017407480190e5203540db401981d2100c0298728802b063c39d81410f02074c378861302b601a4386817e801b07541c783d90019002600a80190012271c01582d3052a00bc34a85a10d32196431280e900de077c0f1402f863e049c0f6802b005e0b4c106402f805610844cc847f0c7a0b4c0a24009802a002400c86d50d9a00ac34d831f024e15540598673005e099a00cc31f0076051c00c8287051208844d781db03320c44130403b882a00641438289032a088401d80410481005600a8259008a022c19c404584b20112004c0310012096400a804582a2085200ac25901760842004c009063e00c400a8415008a00ac0ca8177062205240a680bb009e00ac1c9814b033201ac0ac82eb13de26b4040826880d71f844aa877b12b203f401382a300d5011620a803100e2006618f812b031e085c121801908020c3a004c031063e1054022800900e204ac0b4821712ad01c60ca831105120e2c1108286801300ac0ca831101760c44018802b079e0024027892d052a052c388830912fa264c14b8668808b09640158195029a085201ec5b30da200ac03881f1040201143678343007a28240d086d280e319b42d986d1008a1b3c1a1803d00561a4c0fa893e808b00f401586930b661b4402281ad04ba18e40aa81f704022402022c02b0d2616cc36885f503d6011431c81f30cd90116022802b0d2616cc3688739084a16142378070808b00ac022403d85a200ac349800b03aa1b4c0a5839708d62664368803d028901c61be86d280df07e40dc40458d2600f60fa866c805f07d4339401f8056076a00dc5ad03ea167a00ac09500dd003e0a5823e801700ac007801b02be01ec040812d03fe00640648013001602d40668238801f003c0d381a300ee00ac0ed801f073a0444115802b00f204d401582d3052a080418e802f13e605c405684d506a600f40038014807b01c4286402f80560c7410082d301de27cc0b8401f80ee02ec00781a70056076c03b803d05a60804017801f000e032c03f811500de05c200fc295003e0e7c038875b0226040a017c0c9001e069c0158077008a0b4c14a801f01de0804038802f13e607ea038c5510aa60d0c03840798402086415a81ab03620f5c1248235068225da007c00f008b01dc05d825500ad00f612a8122801f003c01e81af00560674064836b03b60e7c0558201024a0644042403d807a) (ReplayFast.packedGroup 6 0x18a001c1b300060052007c0070412018c094868b081e00ec133400d801e005c00e801300560e4c036802f001a04a42964013805600bc317400d805e0dec31781ed07ae0162005c00f0015001e00380550025001e00680070d62063c00680170e0a1744307814306ee05fc3754007801a018c006800703ea1a1a003c007001a04a41068429002e1c1402f86ea80270034007802b0026174400f8026802700ac0078011002e00d400986510d5e15b437c8129009a0bcc05980e309f2123a009c0350026001c01e85630ab207342b7403d806a00ac0078011002e013401e80230c5a08d417980b3058e111c1f380df01721ab405d82fb0f1900f60088035009a003c01e8647025208d41798434807b04a400381f7041a10a4008803d05e6017c36e403d800e07dc106842507ca004401a804d01c6038405980b902161bca01ac02b001e004400b85cf0b4e17142c58045025208d417980b309de123a009c02b001e004400b8007069e1944357856d0df207dc09482f301660134240820c801b00d40188141001a0dd4003826b080a030401e85cf0afa16fc1918012807b03041a380170e0500d6006801700690036006802908ea10a401e804306b2063c33b869f08e21562021c00d000e09aa01ec3110d06003401484750852063c35784710ad9003618880c10ca21a0c2e781bb0e05001e01e81ed03d2166433080430d0e0034003825f0c39010e0f4803d0d0607b433083a701821cec0a084830d0900f618881ef021100ee05986fc806b0434268835b0bfd00be0d980c1005e198c2d481bb0d6500be0f681f707020f52016c0b30dbd009e0318011001e013431182010edd004601a802f030a00f4016800f0056004434c863d004e1b2a017c03b0069009e09483650782123a008c02f002200ac00780430c4a19640dc84090d1e00ac00b802706ee0d6414a842a8023005c0138209001e0804021802f068600440aa81611231004600780108087003c1694035801e005c02d403385fe020a011c0230d5600d401186ab006618a4014846d08b2005c35386a9067e0c8419783590d3900ce01186ab002e1a9c0d980c08047150400b86a70d5216941a1810b0d46010c352862902c20c340aa80b9124a046c431401d801e0302008c02b0c4a0c0c30a81e5005618941bb837f1349003e00e8141002200ac2c28023029e009c019800f0d361b0c02381ed08b5003e008802d001e1af407386b8801f0044016801d0046053c01380330056050402483590d2207b40074033804600740a7858500d9008e2c2801d02820044016802b0066015c34d8129137a008a02bc0110056031c00e8141002e009c03e800e80471b0c2fc815702fd007627280110056005c013806d00621a6c00a86c30d9a07b40e64011803a004402b401d8eda005c00e81991392071c1e38491035d00760338023003a06640d781d506020e442b54067802205ba011c01d03aa00440118391059d008e0cc802306660dcc011802b00ce130c00e81d50022092c1674067833211cc0e840238332044200ec3170023094c0118199003a0044116826904a9001e0ec800680cb118c00a40638ace0de402780630a8e07d400b85730abe0d643cd4063802a063c00b8573008a0d0c027855f0a42079c0e6856680c30d0c0e6405f86ee08ca020c0410105017607d844d057101461468356807307540398038807f018402f88b70fe200fc07b883e807f255c164803f1102018c49b81c503860624030871100be1fc40d981a7124623dc3aa8461020900fe02f87f100c624dc03088b712ae06cc01f83dd0866014441f805d038225bc388818b020a069c47b405d80c222dc01f83e30766018c49b8923140e069c3aa405180c222dc02f80f70fe1013e02883f5009e0104041804e80a3013c028805585fe014e17e84ea80a300b400b85370a6a04ec29c404f809e005c29b404f8a76013c4f4846d08b214d40188359028203ac29c404f867e14e2016c02d009e154c178804506860c84028812f06b21522028c14100a2155402284e50a4e14cc2a981e503e5014602889e908ea10a44fc853280a30d34022404f805614f2022c511009e005c2898515008a145c19f81cd0a1d011628a801700a2142c00b80450a2501460ec83a106d6063c157404f83d21422022c1ed06ee143c1ac813b08f600bc4cc82ff07a200242328506808707540d0404185fe00aa017c50d0b6200ac2d080b30b6a00bc2c384d90b2900be01789c700561684094802f05f600f41b2844708521cac2ca403b83aa00e6085800a805f16ec0178035828200c2017c5bb005e009c2d78359090616e2017c5bb0b5e0dd41888323002615e2016c017004d00a60a589e8804f19c40158697004e1b64002805a804f00ac34b85b713f2109420580270b0a18ea013c19705da1b5a009c01302fa01d414e400384ba000a00cc40708ad005e12b832307960cd2009c22f1415000e0aa8002800f0974001400583ea075a001c909121e001c40f8763005200144838003053e024400b40059212006445f83cb12060014003881f004e004c16482d705b2241442d82a104b6087421881008027009c0098314804f006445f89090796240c486876304e600ba00cc909004e00641148904803300b442d8115003100b600280270072000c1e589030ec600b41df83db0896))) (q (ReplayFast.packedGroup 5 0x360028009002e003c0018033031e0054010800d0076010c15484430876011200ac003031e005c17740098006005c0c7804b05de00b2002c00303a600240028017001e00b4001818f0052009400a8463003201ba004c009002e003c001803303a60054190801d001a0fa41a182cd006900760c78015002e003c019801f00260074231845f088a001c16282370061007e0198043000e006e174815d06950026001818f0056074c17c804d0011000e00b800f002a0ddc01f800306b2008c030801b0706084a001c007003e00dc01781f50006010c094826680470d641bb8023007a04dc021401f802a007c1a1803f004e0734012404d861e093a025c001000900ce0158033009600dc0028017031e003c0c681fd0051012e01580330005004613f8010809301340084047869e0042001c0b3008500060008002801f0004007404580020192021c00100c5005600080148037000400d403f8002064a01ec0010e3d00ee000864e806f000437140358002190a018c0010dc900be00086a0805b0004326402980021822013c0010cf500960008680804300042f0401f8002167a00ec0010c15004e00085cc801b00042c840058b96000600e818f003a003401881490026066401383110296001400f81a700020be4052836d064e030c07680af004a05cc01f4001802600741888005075e09ac003803108e60664014846d089e10fc23582e7005e00841b38035055600040164035816e1bd2000c2c10526012c07283530001008600e8031001a00bc0a4805106ae00844d982a5050900be0c08030805b00b42ad401f803a001c01884730292004c0cc8027062200a4236843f000a272400f80b1014a105c173824100a20aac0c186df051a0a3a00ec013005211b421f8005002e001c1dc801d04d5007e0e5813f023e080a009c017005e004c1bd8007006a06ec002801e806b00141328648805f0dec00280070df60e642b84027829a00c200fc0270cf9004e0228005002e0dec2e38399000d0016060801f002600141ac802908de0dd407f83b0800b007c0098023000a19d2009c01f0062052c014846d08b20504009837b04e20dec0038005004f0e64027401f831e007c060832905dd007e060814b068a007c06e8404803f0304014846d068a12dc1358359000a179200ec1a902ce05e40a9401386b20912007c013000e175400786b500561a2c03181e901d20be400e865503f2078c209840b00de005200ec1990f02074c4f3889f0e86035c01b884480271a2c00786b50e020ffc00986550f02074c03180b1000e07a407489e711420174090884501a61d0a009c68b032e07e43808007037a) (q (ReplayFast.packedGroup 2 0x1e1c68000800b014c0004003800226a400280070006160c1838049002e0f5c023877a800b0014003c0410001001600182010ede001449e8011127d00164d4800080071614000c0050006063c000802b05f2005c157819d0332013418f879102560312000c005000600cc004800d0086001c000801b0025) (ReplayFast.packedGroup 1 0x8009000a00060008007000500060008002800f001c005400180720002004c2ff0001)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14278 : (runProg 6 (evenMask 217) (s14278,get4 s14278 0) p14278).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h28 h63 h64 h68 h76 h84 h90 h93 h94 h104 h112 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u48 := (R u112 Z2454 112)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u112 Z3304 112) 120) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u119 := (R (R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120) u128 128)
  have u88 := (R (R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120) u128 128)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have u87 := (R u119 (R u88 (R u71 Z1165 71) 88) 119)
  have u24 := (R u88 Z1182 88)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u126 (R u112 (R u110 Z2377 110) 112) 126)
  have u106 := (R u126 (R u112 (R u110 Z2386 110) 112) 126)
  have u102 := (R u126 (R u112 (R u110 Z2388 110) 112) 126)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have good : Claims4 f s14278 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7051 u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1601 u87 87) u93 93) u127 127),Z3522,(R Z5262 u102 102)⟩,⟨⟨(R u71 Z324 71),(R Z7288 u116 116),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1838,Z3876,(R (R Z5549 u93 93) u106 106)⟩,⟨⟨(R u7 Z710 7),(R Z7588 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z2292 u76 76) u106 106),(R Z4676 u115 115),Z5805⟩,⟨⟨(R u88 Z1103 88),Z7819,(R u88 Z1103 88),(R u88 Z1103 88)⟩,(R u57 Z3022 57),(R (R Z5068 u84 84) u115 115),(R Z6850 u68 68)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z7101,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z1689 65),Z3614,(R (R Z5426 u93 93) u115 115)⟩,⟨⟨(R u65 Z415 65),(R Z7359 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1984 7),(R (R Z4010 u76 76) u106 106),(R Z5606 u102 102)⟩,⟨⟨(R u71 Z749 71),(R Z7621 u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u57 Z2509 57),(R Z4782 u76 76),(R Z6733 u68 68)⟩,⟨(R u121 Z1277 121),(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5115 u84 84),(R (R Z6874 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7173,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1763 u102 102) u106 106),Z3710,(R Z5458 u102 102)⟩,⟨⟨Z535,Z7417,Z535,Z535⟩,(R Z2157 u46 46),(R Z4182 u84 84),(R (R Z5658 u102 102) u115 115)⟩,⟨⟨Z864,(R Z7742 u28 28),Z864,Z864⟩,Z2669,(R (R Z4828 u76 76) u106 106),(R Z6766 u68 68)⟩,⟨Z1372,Z3352,(R (R Z5142 u84 84) u102 102),Z6920⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7223,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1822,Z3823,(R (R Z5513 u93 93) u109 109)⟩,⟨⟨(R Z571 u28 28),Z7495,(R Z571 u28 28),(R Z571 u28 28)⟩,Z2241,(R Z4430 u106 106),(R (R (R Z5712 u102 102) u106 106) u115 115)⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u115 115),Z7776,(R (R (R Z968 u84 84) u87 87) u115 115),(R (R (R Z968 u84 84) u87 87) u115 115)⟩,(R u57 Z2941 57),(R (R Z4859 u76 76) u106 106),(R Z6806 u68 68)⟩,⟨(R Z1469 u61 61),Z3427,Z5220,(R (R Z6999 u28 28) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7059,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1606,Z3574,(R Z5275 u106 106)⟩,⟨⟨(R u7 Z335 7),Z7298,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R Z1870 u68 68) u104 104) u116 116),Z3880,(R (R Z5572 u93 93) u115 115)⟩,⟨⟨(R u7 Z719 7),(R (R Z7592 u28 28) u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z2320 u46 46) u61 61),(R (R (R Z4754 u76 76) u84 84) u93 93),(R Z5855 u115 115)⟩,⟨⟨(R u7 Z1141 7),(R Z7828 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z3033 57),(R (R Z5091 u84 84) u102 102),(R Z6857 u68 68)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7139,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z1698 65),Z3619,(R Z5433 u106 106)⟩,⟨⟨(R u65 Z424 65),Z7371,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1995 7),(R Z4042 u76 76),(R (R Z5612 u106 106) u115 115)⟩,⟨⟨(R u14 Z770 14),Z7652,(R u14 Z770 14),(R u14 Z770 14)⟩,Z2560,(R (R Z4803 u76 76) u106 106),(R Z6742 u68 68)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z5121 u84 84),Z6888⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7182,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1773,Z3716,(R Z5467 u106 106)⟩,⟨⟨(R Z543 u76 76),(R Z7447 u28 28),(R Z543 u76 76),(R Z543 u76 76)⟩,Z2189,(R Z4316 u93 93),(R Z5666 u106 106)⟩,⟨⟨(R u90 Z895 90),(R (R Z7749 u28 28) u104 104),(R u90 Z895 90),(R u90 Z895 90)⟩,Z2676,(R (R Z4838 u76 76) u102 102),(R Z6779 u68 68)⟩,⟨Z1388,Z3359,(R (R (R Z5152 u84 84) u106 106) u115 115),Z6933⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z7253 u28 28),(R u14 Z267 14),(R u14 Z267 14)⟩,Z1826,Z3854,(R (R Z5521 u93 93) u102 102)⟩,⟨⟨(R u14 Z609 14),(R (R Z7529 u28 28) u116 116),(R u14 Z609 14),(R u14 Z609 14)⟩,Z2246,(R Z4450 u115 115),(R (R (R Z5727 u102 102) u109 109) u115 115)⟩,⟨⟨Z986,Z7783,Z986,Z986⟩,(R u121 Z2956 121),(R Z4870 u76 76),(R Z6812 u68 68)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z3446,(R (R Z5227 u93 93) u109 109),Z7010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7070,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u88 Z1637 88),Z3591,(R Z5298 u115 115)⟩,⟨⟨(R u7 Z341 7),(R Z7322 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1928,Z3886,(R Z5588 u106 106)⟩,⟨⟨(R u7 Z725 7),Z7598,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z2423 u48 48),(R (R (R Z4758 u76 76) u84 84) u106 106),(R Z6713 u68 68)⟩,⟨⟨(R u120 (R u88 Z1224 88) 120),(R Z7840 u116 116),(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,(R u121 Z3060 121),(R Z5100 u84 84),(R Z6863 u68 68)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7153 u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1723,Z3647,(R Z5438 u115 115)⟩,⟨⟨Z440,Z7384,Z440,Z440⟩,(R (R Z2055 u48 48) u56 56),(R Z4140 u84 84),(R Z5630 u109 109)⟩,⟨⟨(R u1 Z817 1),Z7674,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2586,(R (R Z4813 u76 76) u93 93),(R Z6749 u68 68)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z3325,(R (R Z5128 u84 84) u106 106),Z6895⟩⟩,⟨⟨⟨Z163,Z7196,Z163,Z163⟩,(R Z1813 u103 103),Z3754,(R Z5482 u109 109)⟩,⟨⟨Z550,Z7468,Z550,Z550⟩,Z2210,Z4348,(R Z5675 u115 115)⟩,⟨⟨(R u90 Z910 90),(R Z7756 u28 28),(R u90 Z910 90),(R u90 Z910 90)⟩,Z2686,(R Z4843 u76 76),(R Z6786 u68 68)⟩,⟨Z1393,Z3384,(R (R Z5170 u84 84) u109 109),Z6953⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u102 102),Z7266,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,Z1830,Z3861,(R Z5526 u93 93)⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z7540,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,Z2256,Z4478,(R (R Z5745 u102 102) u115 115)⟩,⟨⟨(R Z1047 u53 53),(R Z7794 u116 116),(R Z1047 u53 53),(R Z1047 u53 53)⟩,(R u121 Z2963 121),(R (R Z4889 u76 76) u115 115),(R (R Z6840 u28 28) u68 68)⟩,⟨Z1553,Z3498,(R Z5236 u102 102),(R Z7032 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z7078,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1655 u94 94) u128 128),Z3608,(R (R Z5421 u93 93) u106 106)⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z7329,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,Z1937,(R (R Z3996 u76 76) u93 93),(R Z5593 u115 115)⟩,⟨⟨(R u71 Z740 71),(R Z7603 u116 116),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u112 (R u110 Z2484 110) 112),(R (R Z4770 u76 76) u93 93),(R Z6723 u68 68)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z3094 u28 28) u64 64),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z6869 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7159,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1759 u102 102) u106 106),Z3691,Z5445⟩,⟨⟨Z503,Z7398,Z503,Z503⟩,(R u57 Z2095 57),(R (R Z4150 u84 84) u106 106),(R (R Z5653 u102 102) u106 106)⟩,⟨⟨(R u65 Z845 65),(R Z7733 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z4821 u76 76) u93 93) u115 115),(R Z6758 u68 68)⟩,⟨(R Z1363 u28 28),Z3337,(R (R Z5133 u84 84) u115 115),Z6911⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7211,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1818,Z3776,(R Z5509 u93 93)⟩,⟨⟨Z557,Z7475,Z557,Z557⟩,Z2222,(R (R Z4392 u93 93) u109 109),Z5696⟩,⟨⟨Z940,(R (R Z7766 u28 28) u116 116),Z940,Z940⟩,(R u62 Z2789 62),(R (R (R Z4851 u76 76) u102 102) u109 109),(R (R Z6796 u28 28) u68 68)⟩,⟨(R u90 Z1433 90),Z3390,(R Z5208 u93 93),(R Z6992 u28 28)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z7278 u104 104),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1834,Z3868,(R (R Z5536 u93 93) u102 102)⟩,⟨⟨(R u14 Z663 14),(R Z7568 u28 28),(R u14 Z663 14),(R u14 Z663 14)⟩,(R u112 Z2273 112),Z4506,(R (R Z5762 u106 106) u109 109)⟩,⟨⟨Z1081,(R Z7808 u104 104),Z1081,Z1081⟩,(R u62 (R u57 Z2971 57) 62),(R Z5061 u84 84),(R (R Z6844 u28 28) u68 68)⟩,⟨(R u63 Z1566 63),Z3505,Z5256,(R Z7043 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7054,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z1603 u87 87) u93 93) u127 127),Z3524,(R (R Z5263 u102 102) u115 115)⟩,⟨⟨(R u71 Z327 71),Z7293,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1846,Z3877,(R (R Z5560 u93 93) u109 109)⟩,⟨⟨(R u7 Z713 7),(R Z7589 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2308,Z4688,(R (R Z5823 u109 109) u115 115)⟩,⟨⟨Z1108,Z7820,Z1108,Z1108⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z5088 u84 84) u93 93),(R Z6852 u68 68)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7112,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z1692 65),Z3615,(R Z5429 u93 93)⟩,⟨⟨(R u65 Z418 65),Z7364,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1986 7),(R Z4014 u76 76),(R Z5608 u106 106)⟩,⟨⟨(R u71 Z751 71),(R Z7628 u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u121 (R u117 Z2538 117) 121),(R (R Z4799 u76 76) u93 93),(R (R Z6738 u28 28) u68 68)⟩,⟨(R u90 Z1316 90),(R (R Z3120 u122 122) u128 128),(R (R Z5116 u84 84) u102 102),(R (R (R Z6876 u68 68) u104 104) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7175,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1764 u102 102) u106 106),Z3712,(R Z5462 u102 102)⟩,⟨⟨Z538,Z7419,Z538,Z538⟩,(R Z2159 u46 46),(R Z4184 u84 84),(R Z5661 u102 102)⟩,⟨⟨Z877,(R (R Z7743 u28 28) u104 104),Z877,Z877⟩,Z2670,(R Z4829 u76 76),(R (R Z6769 u28 28) u68 68)⟩,⟨Z1373,Z3353,(R (R (R Z5143 u84 84) u102 102) u115 115),Z6923⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7225 u116 116),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1823,Z3830,(R Z5515 u93 93)⟩,⟨⟨(R Z572 u28 28),Z7498,(R Z572 u28 28),(R Z572 u28 28)⟩,Z2242,Z4434,(R (R Z5715 u102 102) u106 106)⟩,⟨⟨Z973,Z7778,Z973,Z973⟩,(R u57 Z2945 57),(R (R (R Z4860 u76 76) u106 106) u109 109),(R (R Z6808 u28 28) u68 68)⟩,⟨(R Z1470 u61 61),Z3428,(R Z5222 u93 93),Z7001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z7062,(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R (R Z1628 u24 24) u28 28) u64 64),Z3575,Z5283⟩,⟨⟨(R u7 Z336 7),Z7301,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1871,Z3881,(R Z5575 u93 93)⟩,⟨⟨(R u7 Z720 7),(R Z7593 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2401,(R (R Z4755 u76 76) u84 84),Z6041⟩,⟨⟨(R u7 Z1143 7),(R Z7833 u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 Z3034 57),(R (R Z5094 u84 84) u109 109),(R (R Z6858 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7141,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z1700 65),Z3620,Z5434⟩,⟨⟨(R u65 Z430 65),(R Z7378 u104 104),(R u65 Z430 65),(R u65 Z430 65)⟩,Z2031,(R Z4132 u84 84),(R Z5615 u106 106)⟩,⟨⟨(R u112 Z794 112),Z7654,(R u112 Z794 112),(R u112 Z794 112)⟩,Z2576,(R Z4804 u76 76),(R (R Z6743 u68 68) u104 104)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z5122 u84 84) u115 115),Z6889⟩⟩,⟨⟨⟨Z158,Z7185,Z158,Z158⟩,Z1776,Z3724,(R (R Z5468 u106 106) u115 115)⟩,⟨⟨(R Z544 u76 76),(R Z7449 u28 28),(R Z544 u76 76),(R Z544 u76 76)⟩,Z2194,Z4318,(R (R Z5667 u106 106) u115 115)⟩,⟨⟨(R u90 Z899 90),(R (R Z7752 u28 28) u116 116),(R u90 Z899 90),(R u90 Z899 90)⟩,Z2680,(R (R Z4839 u76 76) u106 106),(R Z6780 u68 68)⟩,⟨Z1389,Z3378,(R (R Z5155 u84 84) u106 106),Z6934⟩⟩,⟨⟨⟨Z270,Z7258,Z270,Z270⟩,Z1827,Z3858,(R (R Z5522 u93 93) u106 106)⟩,⟨⟨Z625,Z7531,Z625,Z625⟩,Z2250,(R Z4452 u115 115),(R (R Z5730 u102 102) u109 109)⟩,⟨⟨Z1023,Z7784,Z1023,Z1023⟩,(R u121 Z2957 121),(R Z4874 u76 76),(R Z6815 u68 68)⟩,⟨(R u62 Z1515 62),Z3451,(R Z5229 u93 93),Z7016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7072 u28 28),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1638,Z3593,(R Z5305 u115 115)⟩,⟨⟨(R u7 Z343 7),Z7323,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1930,(R (R Z3978 u76 76) u84 84),Z5589⟩,⟨⟨(R u71 Z733 71),Z7599,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u112 Z2434 112),(R (R Z4762 u76 76) u84 84),(R Z6715 u68 68)⟩,⟨⟨(R u120 (R u88 Z1228 88) 120),(R (R Z7844 u104 104) u116 116),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,Z3071,(R (R Z5102 u84 84) u93 93),(R (R Z6864 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7154,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1724,Z3651,Z5441⟩,⟨⟨(R u14 Z453 14),Z7385,(R u14 Z453 14),(R u14 Z453 14)⟩,(R (R Z2056 u48 48) u56 56),(R Z4142 u84 84),(R Z5638 u115 115)⟩,⟨⟨(R u1 Z823 1),Z7675,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2596,(R (R Z4814 u76 76) u93 93),(R (R Z6754 u28 28) u68 68)⟩,⟨Z1341,Z3326,(R Z5129 u84 84),(R Z6896 u104 104)⟩⟩,⟨⟨⟨Z164,Z7198,Z164,Z164⟩,(R (R Z1814 u103 103) u115 115),Z3756,(R Z5494 u115 115)⟩,⟨⟨Z551,(R Z7469 u104 104),Z551,Z551⟩,Z2212,(R Z4352 u115 115),Z5678⟩,⟨⟨(R Z913 u84 84),(R (R Z7757 u28 28) u116 116),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u119 (R u117 Z2757 117) 119),(R (R Z4844 u76 76) u115 115),(R Z6787 u68 68)⟩,⟨(R u90 Z1421 90),Z3385,(R (R Z5178 u84 84) u115 115),(R Z6961 u28 28)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),(R Z7267 u104 104),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,Z1831,Z3863,(R Z5530 u93 93)⟩,⟨⟨(R u14 Z653 14),Z7546,(R u14 Z653 14),(R u14 Z653 14)⟩,Z2257,(R Z4482 u109 109),(R (R Z5753 u106 106) u109 109)⟩,⟨⟨(R Z1049 u53 53),(R Z7798 u104 104),(R Z1049 u53 53),(R Z1049 u53 53)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4892 u76 76),(R (R Z6841 u28 28) u68 68)⟩,⟨Z1554,Z3500,(R Z5247 u102 102),Z7037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7080 u116 116),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1659,Z3609,(R Z5422 u93 93)⟩,⟨⟨Z387,Z7337,Z387,Z387⟩,Z1943,(R Z3998 u76 76),Z5596⟩,⟨⟨(R u71 Z742 71),(R Z7618 u104 104),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u112 Z2487 112),(R Z4772 u76 76),(R Z6725 u68 68)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z3097 u28 28) u64 64),(R (R Z5109 u84 84) u93 93),(R Z6870 u68 68)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7160,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1760 u102 102) u106 106),Z3696,Z5448⟩,⟨⟨Z514,Z7405,Z514,Z514⟩,(R u121 Z2123 121),(R Z4154 u84 84),(R Z5654 u102 102)⟩,⟨⟨(R u65 Z847 65),(R Z7735 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2623,(R (R Z4824 u76 76) u93 93),(R Z6760 u68 68)⟩,⟨(R Z1364 u28 28),Z3339,(R Z5136 u84 84),(R Z6912 u104 104)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7217 u28 28),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1819,Z3778,(R (R Z5510 u93 93) u102 102)⟩,⟨⟨Z561,Z7476,Z561,Z561⟩,Z2224,(R Z4400 u93 93),(R Z5700 u115 115)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z7769,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R u62 Z2790 62),(R (R Z4853 u76 76) u102 102),(R Z6800 u68 68)⟩,⟨(R (R Z1445 u76 76) u84 84),Z3422,Z5210,(R Z6993 u28 28)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z7279,(R u71 Z318 71),(R u71 Z318 71)⟩,Z1835,Z3873,(R (R Z5540 u93 93) u102 102)⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z7569,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,(R u112 Z2274 112),(R Z4568 u106 106),(R (R Z5774 u106 106) u115 115)⟩,⟨⟨Z1082,(R (R Z7810 u104 104) u116 116),Z1082,Z1082⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z5062 u84 84) u102 102),(R (R (R Z6846 u28 28) u68 68) u116 116)⟩,⟨(R u63 Z1569 63),Z3517,(R (R Z5258 u102 102) u106 106),Z7044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7055,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1604 u87 87) u127 127),Z3531,(R Z5266 u102 102)⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z7294,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,(R (R (R Z1867 u68 68) u104 104) u116 116),Z3878,(R (R (R Z5561 u93 93) u109 109) u115 115)⟩,⟨⟨(R u7 Z714 7),(R Z7590 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2310,(R Z4704 u115 115),(R Z5826 u109 109)⟩,⟨⟨(R u88 Z1114 88),(R Z7823 u104 104),(R u88 Z1114 88),(R u88 Z1114 88)⟩,(R u63 (R u57 Z3030 57) 63),(R Z5089 u84 84),(R (R Z6854 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7131 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u65 Z1694 65),Z3616,Z5431⟩,⟨⟨(R u65 Z421 65),Z7366,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1990 7),(R Z4028 u76 76),(R (R Z5609 u106 106) u109 109)⟩,⟨⟨Z754,(R Z7630 u116 116),Z754,Z754⟩,(R u121 Z2541 121),(R Z4800 u76 76),(R Z6739 u68 68)⟩,⟨(R u90 Z1317 90),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z5117 u84 84) u106 106),(R (R Z6879 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7178 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1770,Z3713,(R Z5464 u106 106)⟩,⟨⟨(R Z540 u76 76),(R Z7421 u116 116),(R Z540 u76 76),(R Z540 u76 76)⟩,(R Z2161 u46 46),Z4196,(R Z5663 u106 106)⟩,⟨⟨(R Z885 u26 26),(R (R Z7746 u28 28) u116 116),(R Z885 u26 26),(R Z885 u26 26)⟩,Z2674,(R Z4832 u76 76),(R Z6770 u68 68)⟩,⟨Z1375,Z3355,(R (R (R Z5149 u84 84) u106 106) u109 109),Z6926⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7232,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1824,Z3835,(R (R Z5516 u93 93) u115 115)⟩,⟨⟨Z599,Z7506,Z599,Z599⟩,Z2244,(R Z4440 u109 109),(R Z5723 u102 102)⟩,⟨⟨Z974,(R Z7780 u116 116),Z974,Z974⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4862 u76 76) u106 106),(R Z6809 u68 68)⟩,⟨(R u62 Z1504 62),Z3434,(R (R Z5224 u93 93) u102 102),Z7003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7068,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1629 u28 28) u64 64),Z3579,(R Z5286 u109 109)⟩,⟨⟨(R u7 Z338 7),Z7314,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R Z1919 u102 102) u103 103) u109 109),Z3882,(R (R Z5579 u93 93) u115 115)⟩,⟨⟨(R u7 Z722 7),(R Z7594 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u63 Z2413 63),(R (R Z4756 u76 76) u84 84),(R Z6061 u28 28)⟩,⟨⟨(R u7 Z1146 7),(R Z7834 u104 104),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z3047 121),(R Z5096 u84 84),(R Z6859 u68 68)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z7146,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z1701 65),Z3642,(R Z5435 u109 109)⟩,⟨⟨(R u65 Z431 65),(R Z7381 u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z2052 u48 48),(R (R Z4136 u84 84) u93 93),(R Z5617 u109 109)⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z7667,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,Z2581,(R Z4807 u76 76),(R Z6744 u68 68)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5125 u84 84),Z6892⟩⟩,⟨⟨⟨Z161,(R Z7192 u28 28),Z161,Z161⟩,Z1782,Z3733,(R Z5471 u106 106)⟩,⟨⟨Z547,Z7455,Z547,Z547⟩,Z2196,Z4322,(R Z5670 u106 106)⟩,⟨⟨(R u90 Z907 90),(R (R Z7754 u28 28) u104 104),(R u90 Z907 90),(R u90 Z907 90)⟩,Z2681,(R Z4840 u76 76),(R (R Z6783 u28 28) u68 68)⟩,⟨Z1391,Z3380,(R Z5163 u84 84),Z6937⟩⟩,⟨⟨⟨(R Z294 u78 78),Z7259,(R Z294 u78 78),(R Z294 u78 78)⟩,Z1828,Z3859,(R Z5523 u93 93)⟩,⟨⟨(R (R (R Z649 u78 78) u93 93) u109 109),Z7533,(R (R (R Z649 u78 78) u93 93) u109 109),(R (R (R Z649 u78 78) u93 93) u109 109)⟩,Z2251,Z4462,(R (R Z5738 u102 102) u115 115)⟩,⟨⟨Z1044,(R Z7785 u116 116),Z1044,Z1044⟩,(R u121 Z2961 121),(R (R Z4877 u76 76) u109 109),(R Z6823 u68 68)⟩,⟨(R u62 (R u14 Z1516 14) 62),Z3456,(R (R Z5230 u93 93) u115 115),(R Z7022 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7073,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u88 Z1640 88),Z3596,(R Z5419 u93 93)⟩,⟨⟨(R u71 Z362 71),Z7325,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1931,(R Z3992 u76 76),(R Z5590 u109 109)⟩,⟨⟨(R u71 Z736 71),Z7601,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z4763 u76 76) u84 84) u115 115),(R Z6716 u68 68)⟩,⟨(R u88 (R (R Z1229 u84 84) u87 87) 88),(R Z3092 u64 64),(R (R Z5103 u84 84) u93 93),(R Z6865 u68 68)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7156 u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1726,Z3677,(R Z5443 u102 102)⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R Z7386 u116 116),(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,(R u57 Z2086 57),(R Z4143 u84 84),Z5641⟩,⟨⟨(R u65 Z840 65),(R Z7676 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z4815 u76 76) u93 93) u102 102),(R Z6755 u68 68)⟩,⟨Z1358,Z3328,(R (R Z5130 u84 84) u109 109),Z6901⟩⟩,⟨⟨⟨Z166,(R Z7200 u116 116),Z166,Z166⟩,(R (R Z1816 u103 103) u115 115),Z3763,Z5497⟩,⟨⟨Z553,(R Z7472 u116 116),Z553,Z553⟩,Z2219,(R Z4372 u93 93),(R Z5685 u109 109)⟩,⟨⟨Z926,(R (R (R Z7761 u28 28) u104 104) u116 116),Z926,Z926⟩,(R u119 (R u117 Z2758 117) 119),(R Z4847 u76 76),(R Z6789 u68 68)⟩,⟨(R u90 Z1424 90),Z3386,(R Z5181 u84 84),Z6965⟩⟩,⟨⟨⟨(R u7 Z304 7),Z7268,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1832,Z3864,(R (R (R Z5532 u93 93) u102 102) u106 106)⟩,⟨⟨(R u14 Z654 14),(R Z7555 u116 116),(R u14 Z654 14),(R u14 Z654 14)⟩,Z2258,(R Z4484 u109 109),(R Z5755 u106 106)⟩,⟨⟨(R (R Z1070 u87 87) u93 93),Z7799,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4896 u76 76) u115 115),(R (R Z6842 u28 28) u68 68)⟩,⟨(R u63 Z1557 63),Z3501,Z5249,Z7038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7089,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u1 Z1663 1),Z3610,(R (R Z5423 u93 93) u109 109)⟩,⟨⟨(R u1 Z389 1),(R Z7356 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1949 u46 46),(R Z4002 u76 76),(R (R Z5598 u102 102) u106 106)⟩,⟨⟨(R u71 Z746 71),Z7619,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u112 (R u110 Z2493 110) 112),(R (R Z4773 u76 76) u102 102),(R (R Z6726 u68 68) u104 104)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z3107,(R (R (R Z5110 u84 84) u93 93) u115 115),(R Z6871 u68 68)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z7165 u104 104) u116 116),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1761 u102 102),Z3707,(R Z5449 u115 115)⟩,⟨⟨Z515,Z7407,Z515,Z515⟩,(R u121 Z2125 121),(R Z4168 u84 84),(R (R Z5655 u102 102) u109 109)⟩,⟨⟨(R u65 Z851 65),(R (R Z7736 u28 28) u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2629,(R Z4826 u76 76),(R (R Z6762 u68 68) u116 116)⟩,⟨(R Z1366 u28 28),Z3341,(R (R (R Z5138 u84 84) u102 102) u106 106),Z6918⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z7218,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1820,Z3780,(R (R Z5511 u93 93) u106 106)⟩,⟨⟨Z564,(R Z7477 u116 116),Z564,Z564⟩,Z2233,(R (R Z4404 u93 93) u115 115),(R (R (R Z5709 u102 102) u106 106) u109 109)⟩,⟨⟨(R (R (R Z966 u84 84) u87 87) u115 115),Z7772,(R (R (R Z966 u84 84) u87 87) u115 115),(R (R (R Z966 u84 84) u87 87) u115 115)⟩,(R u62 Z2792 62),(R (R (R Z4854 u76 76) u102 102) u115 115),(R Z6802 u68 68)⟩,⟨Z1461,Z3424,(R Z5211 u102 102),(R Z6995 u28 28)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z7280,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1836,Z3874,(R (R Z5545 u93 93) u106 106)⟩,⟨⟨Z705,Z7572,Z705,Z705⟩,Z2276,(R Z4592 u109 109),(R Z5777 u106 106)⟩,⟨⟨Z1101,(R Z7813 u116 116),Z1101,Z1101⟩,(R u57 Z3020 57),(R (R Z5065 u84 84) u109 109),(R Z6848 u68 68)⟩,⟨Z1574,Z3519,(R Z5259 u102 102),Z7047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z7056,(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R Z1605 u87 87) u93 93) u127 127),Z3572,(R Z5271 u106 106)⟩,⟨⟨Z334,Z7295,Z334,Z334⟩,(R (R (R Z1869 u68 68) u104 104) u116 116),Z3879,(R (R Z5564 u93 93) u109 109)⟩,⟨⟨(R u7 Z716 7),(R Z7591 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z2318 u46 46) u61 61),(R (R Z4753 u76 76) u84 84),(R (R Z5830 u109 109) u115 115)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R (R Z7825 u104 104) u116 116),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R u63 (R u57 Z3031 57) 63),(R Z5090 u84 84),(R Z6856 u68 68)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z7133 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z1695 65),Z3618,(R Z5432 u102 102)⟩,⟨⟨(R u65 Z422 65),Z7367,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1992 7),(R (R Z4032 u76 76) u115 115),(R Z5611 u106 106)⟩,⟨⟨Z758,(R Z7646 u28 28),Z758,Z758⟩,(R u121 (R u117 Z2550 117) 121),(R Z4801 u76 76),(R Z6741 u68 68)⟩,⟨(R u90 Z1328 90),(R u62 Z3192 62),(R (R Z5119 u84 84) u109 109),Z6887⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7179,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1771,Z3715,(R (R Z5465 u106 106) u109 109)⟩,⟨⟨(R Z541 u76 76),Z7428,(R Z541 u76 76),(R Z541 u76 76)⟩,(R Z2162 u46 46),(R Z4200 u93 93),(R (R Z5664 u106 106) u109 109)⟩,⟨⟨(R Z888 u26 26),(R Z7748 u28 28),(R Z888 u26 26),(R Z888 u26 26)⟩,Z2675,(R Z4836 u76 76),(R Z6773 u68 68)⟩,⟨Z1377,Z3357,(R (R Z5151 u84 84) u106 106),Z6932⟩⟩,⟨⟨⟨Z247,(R Z7251 u28 28),Z247,Z247⟩,Z1825,Z3837,(R Z5519 u93 93)⟩,⟨⟨(R u14 Z602 14),(R Z7525 u28 28),(R u14 Z602 14),(R u14 Z602 14)⟩,Z2245,Z4448,(R (R Z5726 u102 102) u109 109)⟩,⟨⟨Z980,(R Z7782 u104 104),Z980,Z980⟩,(R u121 Z2955 121),(R (R Z4866 u76 76) u106 106),(R Z6811 u68 68)⟩,⟨(R u62 Z1509 62),Z3439,(R (R Z5225 u93 93) u106 106),Z7005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7069,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1632 u24 24) u28 28) u64 64),Z3589,(R Z5290 u109 109)⟩,⟨⟨(R u7 Z339 7),Z7320,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1925,Z3883,(R Z5587 u102 102)⟩,⟨⟨(R u7 Z723 7),(R (R Z7595 u28 28) u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u63 Z2415 63),(R (R (R Z4757 u76 76) u84 84) u102 102),Z6577⟩,⟨⟨(R u120 (R u88 Z1223 88) 120),Z7837,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,(R u121 Z3048 121),(R (R Z5097 u84 84) u115 115),(R (R Z6861 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7147 u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1712,Z3645,Z5437⟩,⟨⟨Z436,(R Z7383 u104 104),Z436,Z436⟩,(R (R Z2054 u48 48) u56 56),(R Z4138 u84 84),(R Z5626 u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z7673 u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2582,(R Z4811 u76 76),(R (R Z6746 u68 68) u116 116)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z3317,(R (R Z5127 u84 84) u102 102),Z6893⟩⟩,⟨⟨⟨Z162,Z7193,Z162,Z162⟩,Z1787,Z3735,Z5479⟩,⟨⟨Z548,(R Z7459 u116 116),Z548,Z548⟩,Z2207,(R Z4340 u109 109),Z5674⟩,⟨⟨(R u90 Z908 90),(R Z7755 u28 28),(R u90 Z908 90),(R u90 Z908 90)⟩,Z2682,(R (R Z4841 u76 76) u109 109),(R Z6784 u68 68)⟩,⟨Z1392,Z3382,(R (R Z5166 u84 84) u109 109),Z6940⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),Z7262,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,Z1829,Z3860,(R (R Z5524 u93 93) u109 109)⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z7535,(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,Z2252,(R Z4474 u106 106),(R Z5741 u102 102)⟩,⟨⟨(R Z1046 u53 53),(R Z7792 u116 116),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u121 Z2962 121),(R (R (R Z4878 u76 76) u109 109) u115 115),(R (R Z6839 u28 28) u68 68)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z3489,Z5235,(R Z7025 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7076,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u88 Z1649 88),Z3606,(R (R Z5420 u93 93) u102 102)⟩,⟨⟨(R u88 (R u71 Z363 71) 88),Z7326,(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,Z1936,(R (R Z3994 u76 76) u93 93),Z5592⟩,⟨⟨(R u71 Z739 71),Z7602,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u112 (R u110 Z2481 110) 112),(R (R Z4766 u76 76) u84 84),(R Z6722 u68 68)⟩,⟨(R u57 Z1248 57),(R (R Z3093 u28 28) u64 64),(R (R (R Z5104 u84 84) u93 93) u102 102),(R (R Z6867 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7158 u104 104),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1729,Z3689,(R Z5444 u106 106)⟩,⟨⟨Z493,(R Z7393 u116 116),Z493,Z493⟩,(R u57 Z2089 57),(R Z4144 u84 84),(R Z5645 u115 115)⟩,⟨⟨(R u65 Z843 65),(R Z7683 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z4820 u76 76) u93 93),(R Z6757 u68 68)⟩,⟨(R Z1362 u28 28),Z3333,(R Z5132 u84 84),Z6909⟩⟩,⟨⟨⟨Z194,Z7209,Z194,Z194⟩,(R (R Z1817 u103 103) u115 115),Z3775,(R Z5501 u115 115)⟩,⟨⟨Z555,(R Z7474 u104 104),Z555,Z555⟩,Z2220,(R (R Z4380 u93 93) u102 102),(R Z5693 u115 115)⟩,⟨⟨Z938,(R (R Z7764 u28 28) u116 116),Z938,Z938⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R Z4849 u76 76) u102 102) u106 106),(R (R Z6791 u68 68) u116 116)⟩,⟨Z1427,Z3388,(R (R Z5185 u84 84) u115 115),Z6976⟩⟩,⟨⟨⟨(R u7 Z305 7),Z7272,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1833,Z3866,(R (R (R Z5534 u93 93) u102 102) u109 109)⟩,⟨⟨(R u14 Z657 14),(R Z7562 u116 116),(R u14 Z657 14),(R u14 Z657 14)⟩,Z2262,(R Z4496 u115 115),(R Z5759 u106 106)⟩,⟨⟨Z1076,(R Z7801 u116 116),Z1076,Z1076⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z5059 u84 84) u93 93),(R (R (R Z6843 u28 28) u68 68) u104 104)⟩,⟨(R u63 Z1560 63),Z3503,Z5252,Z7040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7097 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z1672 1),Z3613,(R Z5425 u93 93)⟩,⟨⟨(R u1 Z398 1),(R Z7358 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1981 7),(R (R Z4006 u76 76) u102 102),(R (R Z5600 u102 102) u109 109)⟩,⟨⟨(R u71 Z748 71),Z7620,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R u112 (R Z2505 u104 104) 112) u128 128),(R Z4778 u76 76),(R Z6732 u68 68)⟩,⟨(R u121 Z1276 121),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z5113 u84 84) u93 93),(R (R Z6872 u68 68) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7168 u116 116),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1762 u106 106),Z3708,Z5452⟩,⟨⟨Z519,(R Z7413 u28 28),Z519,Z519⟩,(R (R Z2131 u106 106) u109 109),(R (R Z4172 u84 84) u115 115),(R Z5657 u102 102)⟩,⟨⟨(R u65 Z853 65),(R (R Z7739 u28 28) u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2668,(R (R Z4827 u76 76) u102 102),(R Z6764 u68 68)⟩,⟨Z1369,Z3351,(R (R (R Z5140 u84 84) u102 102) u109 109),Z6919⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7221,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1821,Z3782,(R Z5512 u93 93)⟩,⟨⟨(R Z570 u28 28),(R Z7491 u28 28),(R Z570 u28 28),(R Z570 u28 28)⟩,Z2238,Z4422,(R (R Z5711 u102 102) u106 106)⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z7774 u116 116),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R u57 Z2939 57),(R (R Z4857 u76 76) u102 102),(R Z6803 u68 68)⟩,⟨Z1464,Z3425,Z5216,(R (R Z6996 u28 28) u104 104)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7281 u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1837,Z3875,(R (R (R Z5546 u93 93) u106 106) u115 115)⟩,⟨⟨(R u7 Z707 7),Z7575,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u112 Z2285 112),(R Z4604 u115 115),(R (R Z5781 u106 106) u115 115)⟩,⟨⟨(R Z1102 u24 24),(R Z7818 u104 104),(R Z1102 u24 24),(R Z1102 u24 24)⟩,(R u57 Z3021 57),(R Z5067 u84 84),(R Z6849 u68 68)⟩,⟨(R (R Z1600 u87 87) u93 93),Z3521,(R (R Z5260 u102 102) u109 109),Z7049⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14278 ok14278)
