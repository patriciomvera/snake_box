import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s40974 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 1044917583901933590) (lf 57349)) (node (lf 15101075617) (lf 981884780365135883) (lf 15101075617) (lf 15101075617)) (node (lf 106115691405487) (lf 837769592020877366) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701911) (lf 1044923081459761160) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 221195) (lf 3309887) (lf 909828290536620064) (lf 221195)) (node (lf 12416589991) (lf 981901273039798283) (lf 12416589991) (lf 12416589991)) (node (lf 55530505183301) (lf 8486529196882861523002) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778806341) (lf 7010429357724455305228) (lf 6778806341) (lf 6778806341))) (node (node (lf 1543675923) (lf 3342703) (lf 8560289140584953397286) (lf 1543675923)) (node (lf 1450033) (lf 12214255640) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 136353669906516) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438291535) (lf 909804095509413900) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12550660251) (lf 136348770959384) (lf 8191291225207982391364) (lf 12550660251)) (node (lf 100617327796375) (lf 9150449846254446313516) (lf 100617327796375) (lf 100617327796375)) (node (lf 981901281160872082) (lf 675616911396012040) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 9445854497302812360888) (lf 7674728321559367811092) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1204357) (lf 3195163) (lf 6494019610548032061466) (lf 1204357)) (node (lf 12013887651) (lf 918836583665713163) (lf 12013887651) (lf 12013887651)) (node (lf 9371810785588751548574) (lf 9150449851752004452406) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 140202833862815) (lf 882798990016725000) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 112711552835717) (lf 3342663) (lf 7674755349754201849888) (lf 112711552835717)) (node (lf 10994520702000933650442) (lf 136348502523990) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 954875284410613892) (lf 119859653066816) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 7453160222693544607756) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 3187075) (lf 882806693846089776) (lf 14161240211)) (node (lf 3691421747) (lf 1026932871938015256) (lf 3691421747) (lf 3691421747)) (node (lf 1695823) (lf 8486529214475047567450) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 7010438369321756573716) (lf 811059) (lf 811059))) (node (node (lf 10805747853) (lf 981879282806915083) (lf 10805747853) (lf 10805747853)) (node (lf 12953526453) (lf 8412697176895033917484) (lf 12953526453) (lf 12953526453)) (node (lf 65427317907527) (lf 720657306387382280) (lf 65427317907527) (lf 65427317907527)) (node (lf 140204310388927) (lf 7674539171474529533974) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 999900282681540634) (lf 1409359877)) (node (lf 125905692565667) (lf 954868679756480523) (lf 125905692565667) (lf 125905692565667)) (node (lf 141300197744817) (lf 8486511180285328752694) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321437) (lf 114361557975048) (lf 15101321437) (lf 15101321437))) (node (node (lf 1302673) (lf 3473749) (lf 882806693040783396) (lf 1302673)) (node (lf 3288703013) (lf 1117015860944044043) (lf 3288703013) (lf 3288703013)) (node (lf 40136939708425) (lf 704584) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407143526567) (lf 6272631652368769122316) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 954862087049461892) (lf 9060401163) (lf 999903583229689918) (lf 954862087049461892)) (node (lf 29140480991253) (lf 1035951066443415576) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040845519) (lf 139653412798566) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 8191075026037589147668) (lf 2007253) (lf 2007253))) (node (node (lf 6375612447) (lf 837768496066019380) (lf 6375612447) (lf 6375612447)) (node (lf 105015911211163) (lf 9371765743541136310324) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905947) (lf 738672804676943880) (lf 52232909905947) (lf 52232909905947)) (node (lf 3187075) (lf 738672806958759958) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3473717) (lf 7674584212968361459744) (lf 1105927)) (node (lf 10846928735012479320070) (lf 589831) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 4765294659) (lf 8486367067296275890234) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 127550328717320) (lf 6913040483) (lf 6913040483))) (node (node (lf 3288473613) (lf 3408225) (lf 882806693175001126) (lf 3288473613)) (node (lf 3154468903) (lf 16644137080) (lf 3154468903) (lf 3154468903)) (node (lf 120410416455883) (lf 1008918473160179788) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016103) (lf 7453250294686092181516) (lf 16712016103) (lf 16712016103))) (node (node (lf 100066162565254) (lf 116557292929048) (lf 1044949475108126800) (lf 100066162565254)) (node (lf 65424633159703) (lf 819749695953223724) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329751184) (lf 1103509462121775126) (lf 123159329751184) (lf 123159329751184)) (node (lf 17114783975) (lf 7453250299084138692628) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966841503) (lf 12080021515) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244535) (lf 116560312827956) (lf 35738356244535) (lf 35738356244535)) (node (lf 990912328639266970) (lf 882790193923571720) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211529) (lf 101165136658454) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 548869) (lf 3277077) (lf 8560226081394077073430) (lf 548869)) (node (lf 2617548835) (lf 1026920779927552054) (lf 2617548835) (lf 2617548835)) (node (lf 106115691372703) (lf 8486340043499488362550) (lf 106115691372703) (lf 106115691372703)) (node (lf 52232909938767) (lf 90164651393032) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1269899) (lf 3408193) (lf 1071957877122252832) (lf 1269899)) (node (lf 15637815461) (lf 14227767307) (lf 15637815461) (lf 15637815461)) (node (lf 97926090784102505085681668) (lf 9371981919621785370682) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 7674512144379207122956) (lf 7047258149) (lf 7047258149))) (node (node (lf 1812127763) (lf 3424627) (lf 792726997603581994) (lf 1812127763)) (node (lf 1369129474381430828) (lf 12482723864) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 114912724082829) (lf 14630469718) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584176538181550126) (lf 1071933684510670860) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14698373275) (lf 810742500255236140) (lf 999913472794427462) (lf 14698373275)) (node (lf 7010591510958326464662) (lf 8043699245025388494892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531270608053633044) (lf 747674506507681800) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1810621) (lf 999880487445512212) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1204359) (lf 3326235) (lf 7453250302382673575962) (lf 1204359)) (node (lf 29140078338083) (lf 102260353220619) (lf 29140078338083) (lf 29140078338083)) (node (lf 1581121) (lf 8412634131997808754742) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 999892582073188360) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 139271) (lf 3162443) (lf 6272640672762163413028) (lf 139271)) (node (lf 12550774955) (lf 1008926169741606923) (lf 12550774955) (lf 12550774955)) (node (lf 47833655337027) (lf 125357211287616) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029808365639) (lf 6272586616372495335436) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 46732801122323) (lf 3383707) (lf 999900284157935664) (lf 46732801122323)) (node (lf 3691405347) (lf 14227767320) (lf 3691405347) (lf 3691405347)) (node (lf 7449747535) (lf 136354072559706) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 8191029990041315360788) (lf 2007267) (lf 2007267))) (node (node (lf 14832377997) (lf 1008900883859898412) (lf 14832377997) (lf 14832377997)) (node (lf 1531963) (lf 123156845821996) (lf 1531963) (lf 1531963)) (node (lf 12618104422856248672326) (lf 792714901499052040) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153061708850118846) (lf 6493974572352735019030) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 8560145018799807512602) (lf 2483134469)) (node (lf 15369347237) (lf 1026926274868150283) (lf 15369347237) (lf 15369347237)) (node (lf 106115557105825) (lf 9150611981338590085174) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321377) (lf 104458302767112) (lf 15101321377) (lf 15101321377))) (node (node (lf 1433739) (lf 3408215) (lf 1044936279626416164) (lf 1433739)) (node (lf 95119232770189) (lf 15301640199) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874309) (lf 14630469704) (lf 57729796874309) (lf 57729796874309)) (node (lf 1071984270166999206) (lf 8781388846397831544844) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 30238650343447) (lf 94567060045848) (lf 936856486981271620) (lf 30238650343447)) (node (lf 169328347742228) (lf 1144039658134208536) (lf 169328347742228) (lf 169328347742228)) (node (lf 53331750395977) (lf 134700240912392) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 6493992585651732906004) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112407) (lf 98960878764043) (lf 4228112407) (lf 4228112407)) (node (lf 846779546229620890) (lf 102266661453876) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1558297154224209946) (lf 101165136265224) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3252619) (lf 7231871356900223533078) (lf 3252619) (lf 3252619)))) (node (node (node (lf 581639) (lf 3408183) (lf 7674593220167616217120) (lf 581639)) (node (lf 88859811120685952352403462) (lf 136348502523976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5570617411) (lf 1144016568389795898) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 999913472794427400) (lf 15504023779) (lf 15504023779))) (node (node (lf 5435957257) (lf 3539297) (lf 999900283486847014) (lf 5435957257)) (node (lf 7449468967) (lf 918828887084204056) (lf 7449468967) (lf 7449468967)) (node (lf 14698520779) (lf 125358016593996) (lf 14698520779) (lf 14698520779)) (node (lf 16040878251) (lf 828759097855049740) (lf 16040878251) (lf 16040878251))) (node (node (lf 18143619768329) (lf 119852807421959) (lf 936853181466984510) (lf 18143619768329)) (node (lf 11437512780695877238806) (lf 9150404810258172526636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107603027) (lf 134702523793446) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 7674638249566820237332) (lf 2039929) (lf 2039929))) (node (node (lf 35736342700049) (lf 1144013270459334708) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356211759) (lf 12080300084) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853197) (lf 999883785980035080) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 1071957876451164182) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286731) (lf 3227927) (lf 7453205266386399789082) (lf 286731)) (node (lf 6644097059) (lf 12214951990) (lf 6644097059) (lf 6644097059)) (node (lf 105015911309487) (lf 864791188845625398) (lf 105015911309487) (lf 105015911309487)) (node (lf 105784551419033653416149022) (lf 101166210138120) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 9887652990688889487364) (lf 3547567) (lf 882793492593016864) (lf 9887652990688889487364)) (node (lf 1044936280432230564) (lf 123154362794070) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 117111747289283) (lf 12885491776) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425541) (lf 5903633720499123699724) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 10134659219) (lf 3252619) (lf 101166478835754) (lf 10134659219)) (node (lf 106114751783085) (lf 1035933474257109016) (lf 106114751783085) (lf 106114751783085)) (node (lf 114912724033677) (lf 1144039658134208598) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 8781559983183671934988) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805797013) (lf 837764098019508268) (lf 8560226109981379395658) (lf 10805797013)) (node (lf 9076653869361651826838) (lf 9371864818334892130348) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 882782497342062600) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563640414) (lf 8191291198819703324692) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1335435) (lf 3277089) (lf 8781415875692177211418) (lf 1335435)) (node (lf 55528894275589) (lf 1026922976333217803) (lf 55528894275589) (lf 55528894275589)) (node (lf 1441187619047604256) (lf 116560447045686) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1144036915530023070) (lf 96761721257992) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 253963) (lf 3342667) (lf 828755800930730020) (lf 253963)) (node (lf 6862972516324592599178) (lf 14630871130) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 56630687899719) (lf 136352327729216) (lf 56630687899719) (lf 56630687899719)) (node (lf 65427854647335) (lf 7453178237092054122508) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 10182981044251920580612) (lf 3539327) (lf 8191237171017337569328) (lf 10182981044251920580612)) (node (lf 12148170899) (lf 126450683002904) (lf 12148170899) (lf 12148170899)) (node (lf 6375989319) (lf 9371972933313251541088) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 8559982885914686996500) (lf 2023635) (lf 2023635))) (node (node (lf 990895282853200020) (lf 11543085067) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1414164371814563866) (lf 9371972904725949218860) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16711950549) (lf 81368558239752) (lf 16711950549) (lf 16711950549)) (node (lf 17249067257) (lf 720658408449245206) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 936833390257684506) (lf 4630814725)) (node (lf 99517413499013) (lf 1144019867797536832) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197630113) (lf 136351656640566) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101304993) (lf 107756837699592) (lf 15101304993) (lf 15101304993))) (node (node (lf 1695879) (lf 3359067) (lf 999889283538534436) (lf 1695879)) (node (lf 846773498580123788) (lf 1117018061242564708) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12101532530700077023300) (lf 1035953265466703944) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1908841) (lf 7453232280287582666764) (lf 1908841) (lf 1908841))) (node (node (lf 47832447049751) (lf 100064618266648) (lf 111063023042630) (lf 47832447049751)) (node (lf 101716973625493) (lf 17046683672) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632502292496) (lf 16442245128) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8523800663) (lf 6494001592850987663380) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805829783) (lf 98965106901044) (lf 10805829783) (lf 10805829783)) (node (lf 1548475) (lf 8412580087702768582708) (lf 1548475) (lf 1548475)) (node (lf 121510733373595) (lf 909809593067159560) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 6494019608349008805910) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40133852274697) (lf 3359035) (lf 828759099197227040) (lf 40133852274697)) (node (lf 12282355879) (lf 981896874993221643) (lf 12282355879) (lf 12282355879)) (node (lf 15235326147) (lf 116560715481146) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 5534689831825006821388) (lf 1892579) (lf 1892579))) (node (node (lf 10805715085) (lf 3457383) (lf 7674728331454972461094) (lf 10805715085)) (node (lf 12819243183) (lf 11543085080) (lf 12819243183) (lf 12819243183)) (node (lf 8043708269824413548682) (lf 136353133035596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15973761194) (lf 101164465569804) (lf 15973761194) (lf 15973761194))) (node (node (lf 1269787) (lf 123151744958475) (lf 8191291221909447508030) (lf 1269787)) (node (lf 105015777091751) (lf 837764094462738476) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839151123) (lf 134705745166440) (lf 5839151123) (lf 5839151123)) (node (lf 25233924200) (lf 101165002440724) (lf 25233924200) (lf 25233924200))) (node (node (lf 10625756950164884619280) (lf 864791193073483830) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823216705591) (lf 8486529193584326639668) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843421) (lf 792721498568917000) (lf 1843421) (lf 1843421)) (node (lf 3260685) (lf 8560145016600784257046) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548899) (lf 3408153) (lf 7453223280784909303834) (lf 548899)) (node (lf 15235063971) (lf 864793392096739386) (lf 15235063971) (lf 15235063971)) (node (lf 140200551833775) (lf 8265006136212335362102) (lf 140200551833775) (lf 140200551833775)) (node (lf 123710025195727) (lf 999890383049900040) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 13758505101) (lf 3211591) (lf 909815090625691680) (lf 13758505101)) (node (lf 127555698294948) (lf 125353654517846) (lf 127555698294948) (lf 127555698294948)) (node (lf 117111747289221) (lf 116561118134336) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099005867797004452) (lf 828744804203675660) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 10403111059) (lf 3449251) (lf 1044936280029069354) (lf 10403111059)) (node (lf 106114751766673) (lf 116553870278680) (lf 106114751766673) (lf 106114751766673)) (node (lf 936861435992506508) (lf 17046683734) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 6051207677487115059220) (lf 974947) (lf 974947))) (node (node (lf 10403094669) (lf 918828891312324652) (lf 10403094669) (lf 10403094669)) (node (lf 136901614297269) (lf 981879282807259180) (lf 136901614297269) (lf 136901614297269)) (node (lf 9003002017000365523092) (lf 999876089398525960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304358887647) (lf 6272586621870053474326) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597603) (lf 3309861) (lf 882806692369694746) (lf 1597603)) (node (lf 11611185315) (lf 1116994971498381370) (lf 11611185315) (lf 11611185315)) (node (lf 106115691421857) (lf 1144014369366655030) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457250336) (lf 104465953177608) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 647215) (lf 3342673) (lf 8560054952304818077732) (lf 647215)) (node (lf 3288703019) (lf 1026943867054456843) (lf 3288703019) (lf 3288703019)) (node (lf 98531217821735768226848774) (lf 13690830920) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407277777123) (lf 720652910891106316) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 12147925125) (lf 100064618266635) (lf 8191291214212866113584) (lf 12147925125)) (node (lf 12550824099) (lf 1026940568519524376) (lf 12550824099) (lf 12550824099)) (node (lf 14966989007) (lf 126459138850916) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 828750302298767380) (lf 1728691) (lf 1728691))) (node (node (lf 1302559) (lf 819754097288069172) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 6863008549512073887796) (lf 105016045559963) (lf 105016045559963)) (node (lf 2031828) (lf 1044916484389896200) (lf 2031828) (lf 2031828)) (node (lf 17249018049) (lf 8781370837496880168982) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074183301) (lf 3309873) (lf 8560199061995336056858) (lf 11074183301)) (node (lf 1368103) (lf 119855827861576) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595480224) (lf 7527136375461634375738) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17248821409) (lf 1044942872669356040) (lf 17248821409) (lf 17248821409))) (node (node (lf 7600842271574581133446) (lf 3539291) (lf 828755801064947750) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 15436177510) (lf 3288719403) (lf 3288719403)) (node (lf 1663051) (lf 16643981384) (lf 1663051) (lf 1663051)) (node (lf 66527500738633) (lf 6494019602851450667020) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 84023517546408279781031942) (lf 105562176487448) (lf 130854232637510) (lf 84023517546408279781031942)) (node (lf 9002857885867424645268) (lf 98967589650476) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329751244) (lf 1103463281961631756) (lf 123159329751244) (lf 123159329751244)) (node (lf 7986667575) (lf 8560036929110215540756) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819095707) (lf 981883684142137396) (lf 12819095707) (lf 12819095707)) (node (lf 12685058221) (lf 12080185396) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 1071939182068416520) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 792716002487304214) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205143286557491204) (lf 3522875) (lf 8191147090228696973344) (lf 9740205143286557491204)) (node (lf 8486322024707295297670) (lf 13691314252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 1144016568389910586) (lf 1613893) (lf 1613893)) (node (lf 1859747) (lf 6124985642184786214924) (lf 1859747) (lf 1859747))) (node (node (lf 14027071633) (lf 3244399) (lf 999890383050162214) (lf 14027071633)) (node (lf 16040452267) (lf 864791188308672536) (lf 16040452267) (lf 16040452267)) (node (lf 44535388921869) (lf 119860995244116) (lf 44535388921869) (lf 44535388921869)) (node (lf 827469) (lf 1044936278015803404) (lf 827469) (lf 827469))) (node (node (lf 10404368998033136959498) (lf 1105944) (lf 999906875724578884) (lf 10404368998033136959498)) (node (lf 135802102669479) (lf 9150422824656682041388) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916739) (lf 134704133701702) (lf 14295916739) (lf 14295916739)) (node (lf 16712130745) (lf 855765297758978068) (lf 16712130745) (lf 16712130745))) (node (node (lf 15100813471) (lf 918834384642424843) (lf 15100813471) (lf 15100813471)) (node (lf 69823216672799) (lf 136351522422836) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826911) (lf 87965628104712) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 8560172038198548529174) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 90117) (lf 3178773) (lf 1071939182068809750) (lf 90117)) (node (lf 123708011454609) (lf 1008906381149601846) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691405471) (lf 8043618185729653817398) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690001951) (lf 765702099425329160) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 352267) (lf 3326271) (lf 936849888300892192) (lf 352267)) (node (lf 15637815463) (lf 1026937269984591883) (lf 15637815463) (lf 15637815463)) (node (lf 55531042054213) (lf 125356808634426) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806309) (lf 7231790286609372577804) (lf 6778806309) (lf 6778806309))) (node (node (lf 1812111379) (lf 3482023) (lf 8781650069469870669862) (lf 1812111379)) (node (lf 35737416622125) (lf 1144014369366392856) (lf 35737416622125) (lf 35737416622125)) (node (lf 5436448781) (lf 139652204838996) (lf 5436448781) (lf 5436448781)) (node (lf 69826438291503) (lf 936825693676290060) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14698143899) (lf 139647037456408) (lf 8560226106682844512324) (lf 14698143899)) (node (lf 105015642742935) (lf 9371810775139363586092) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 693631310173929480) (lf 1744981) (lf 1744981)) (node (lf 2105565) (lf 8191237155624174780436) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1335429) (lf 3244315) (lf 828755800259641370) (lf 1335429)) (node (lf 15235113123) (lf 954865381221548043) (lf 15235113123) (lf 15235113123)) (node (lf 9371810785588751483038) (lf 1026920777310076982) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202699612367) (lf 93463186325512) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 13758734477) (lf 3424585) (lf 8191291205416773091360) (lf 13758734477)) (node (lf 11745468587) (lf 139647037456470) (lf 11745468587) (lf 11745468587)) (node (lf 1026932878448541828) (lf 9371927879724791709760) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61029942616135) (lf 7674521151578461880332) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 101166881488944) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 13690830872) (lf 3959857203) (lf 3959857203)) (node (lf 5436465227) (lf 125358956118106) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 7231799298206673846292) (lf 679987) (lf 679987))) (node (node (lf 12684894357) (lf 981879286095626284) (lf 12684894357) (lf 12684894357)) (node (lf 16711622837) (lf 119858310889516) (lf 16711622837) (lf 16711622837)) (node (lf 52232641372183) (lf 738671705165299720) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310257855) (lf 8191048005539336503318) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 1044936278955327514) (lf 2483101701)) (node (lf 125906229436579) (lf 105562176667712) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744801) (lf 123157516910646) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025212113) (lf 122058139484168) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1433745) (lf 3490133) (lf 101166076182564) (lf 1433745)) (node (lf 97318390292645) (lf 1144037459110920203) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729796874311) (lf 139646433149000) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726941351) (lf 828752500785184780) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1237015) (lf 126452897726475) (lf 1044939579503476798) (lf 1237015)) (node (lf 169328347856932) (lf 15033171992) (lf 169328347856932) (lf 169328347856932)) (node (lf 1712209) (lf 9372063008604333998182) (lf 1712209) (lf 1712209)) (node (lf 2007221) (lf 8560009907512451268628) (lf 2007221) (lf 2007221))) (node (node (lf 2080595991) (lf 864790093561856052) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221098) (lf 7084387492795500675124) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 52232909840411) (lf 747680004065902600) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 7674584207470803320854) (lf 3195139) (lf 3195139)))) (node (node (node (lf 73735) (lf 3506485) (lf 828753601639006240) (lf 73735)) (node (lf 10847144907794593103878) (lf 1105992) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5033730115) (lf 105565599039546) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 130849266253832) (lf 6778806339) (lf 6778806339))) (node (node (lf 5435957261) (lf 3440993) (lf 101166210400294) (lf 5435957261)) (node (lf 4228243499) (lf 17046757502) (lf 4228243499) (lf 4228243499)) (node (lf 13893214411) (lf 13690912844) (lf 13893214411) (lf 13893214411)) (node (lf 16712016101) (lf 8191120057635816423436) (lf 16712016101) (lf 16712016101))) (node (node (lf 819742003734659206) (lf 116553869885451) (lf 1071978769453793374) (lf 819742003734659206)) (node (lf 11437260579116744491030) (lf 8043600165833586163756) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123159329734800) (lf 134700912394272) (lf 123159329734800) (lf 123159329734800)) (node (lf 17114783927) (lf 828759098391920660) (lf 17114783927) (lf 17114783927))) (node (node (lf 1318945) (lf 12080734260) (lf 1318945) (lf 1318945)) (node (lf 35738356244527) (lf 981883680853770292) (lf 35738356244527) (lf 35738356244527)) (node (lf 999919527894007962) (lf 84667093172232) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227913) (lf 936849887629803542) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 286727) (lf 3293461) (lf 8560289131788860375062) (lf 286727)) (node (lf 2885984291) (lf 1035927978913873974) (lf 2885984291) (lf 2885984291)) (node (lf 140200686117047) (lf 102266795671606) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825364451415) (lf 999889283538255880) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1400971) (lf 3440961) (lf 855771894828744736) (lf 1400971)) (node (lf 15637880997) (lf 1117009265149542484) (lf 15637880997) (lf 15637880997)) (node (lf 97926681079912863791333380) (lf 136351925076026) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 8191020978444014092300) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3422740499) (lf 3473779) (lf 7453277332776530870314) (lf 3422740499)) (node (lf 1369121227842879504) (lf 1144016568389681176) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121509793849541) (lf 1026943867054456918) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114718439) (lf 7674755338759085572108) (lf 17114718439) (lf 17114718439))) (node (node (lf 120409073901723) (lf 819749693805658123) (lf 1044949469739221062) (lf 120409073901723)) (node (lf 9076653869361651925158) (lf 8265060173910305767468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 186922681532436) (lf 765688905285599240) (lf 186922681532436) (lf 186922681532436)) (node (lf 140753864720572) (lf 1044916484390305812) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1335431) (lf 3178785) (lf 7674611231267590848538) (lf 1335431)) (node (lf 55528894275619) (lf 981886982408585274) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356162593) (lf 112162400469046) (lf 35738356162593) (lf 35738356162593)) (node (lf 1144037465621479582) (lf 1044928579017981960) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 253969) (lf 3195211) (lf 828753601907441700) (lf 253969)) (node (lf 11745452195) (lf 1026940568519524363) (lf 11745452195) (lf 11745452195)) (node (lf 56629748359235) (lf 9371972915721065496640) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808365607) (lf 6493947545257412608012) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 29138736029701) (lf 3408255) (lf 1044936280431722544) (lf 29138736029701)) (node (lf 12282405043) (lf 119852807929880) (lf 12282405043) (lf 12282405043)) (node (lf 5302214727) (lf 139652607492186) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 8559964871516177481748) (lf 2007251) (lf 2007251))) (node (node (lf 12684796045) (lf 1026915279751708683) (lf 12684796045) (lf 12684796045)) (node (lf 34638576050203) (lf 8486529189186280128556) (lf 34638576050203) (lf 34638576050203)) (node (lf 12618104422856248672278) (lf 101165002031112) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153061708849987774) (lf 828750302432985110) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 7674728324857902694426) (lf 4630618117)) (node (lf 12148056197) (lf 12886007872) (lf 12148056197) (lf 12148056197)) (node (lf 106115288670369) (lf 9371972910223507357750) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490641) (lf 936853181466918920) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1695883) (lf 3424599) (lf 855774093852000292) (lf 1695883)) (node (lf 103915460059277) (lf 15301640203) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535120437257) (lf 1144034160575987784) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108013067185963174) (lf 6272640659568023879692) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 47830836387863) (lf 94560952975371) (lf 999906881764573252) (lf 47830836387863)) (node (lf 101716973740197) (lf 15435874328) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750363153) (lf 134701314785288) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147479) (lf 828752501322055700) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375596055) (lf 918833285130780683) (lf 6375596055) (lf 6375596055)) (node (lf 12953559227) (lf 9371783757939645825076) (lf 12953559227) (lf 12953559227)) (node (lf 1558295504352788506) (lf 855766396733407240) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260675) (lf 747680006213517334) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1237127) (lf 3424567) (lf 8191102054232423186464) (lf 1237127)) (node (lf 11745419427) (lf 139647037456456) (lf 11745419427) (lf 11745419427)) (node (lf 6644359235) (lf 8412634134196832010298) (lf 6644359235) (lf 6644359235)) (node (lf 1876195) (lf 1044949469739221000) (lf 1876195) (lf 1876195))) (node (node (lf 3288604689) (lf 3375461) (lf 1044936279760633894) (lf 3288604689)) (node (lf 7449600047) (lf 981879282806915096) (lf 7449600047) (lf 7449600047)) (node (lf 13893198019) (lf 9150611993433217990732) (lf 13893198019) (lf 13893198019)) (node (lf 16040681643) (lf 7010555458514021908492) (lf 16040681643) (lf 16040681643))) (node (node (lf 18143619751945) (lf 119855827861528) (lf 999903577189695550) (lf 18143619751945)) (node (lf 11437512784544503480342) (lf 9371765739143089799212) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5704933443) (lf 134701315047462) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161192) (lf 8560081965106489327636) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 53330676293657) (lf 1144013269854748683) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356211743) (lf 1144013269855027252) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810651) (lf 1044919782924828680) (lf 1810651) (lf 1810651)) (node (lf 3178765) (lf 855766397270605846) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548875) (lf 3277079) (lf 6272631660065350516762) (lf 548875)) (node (lf 11208532131) (lf 1116992772206690358) (lf 11208532131) (lf 11208532131)) (node (lf 105015911309471) (lf 7527136373262611120182) (lf 105015911309471) (lf 105015911309471)) (node (lf 105785658228184424664121374) (lf 882796790993436680) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 9887797105876965343236) (lf 3195205) (lf 7674728328156437577760) (lf 9887797105876965343236)) (node (lf 127555161342116) (lf 123151745466379) (lf 127555161342116) (lf 127555161342116)) (node (lf 125907840311491) (lf 1144019866924679232) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 6051207673089068548108) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10403094675) (lf 3375481) (lf 909828291207708714) (lf 10403094675)) (node (lf 12953460911) (lf 12885426200) (lf 12953460911) (lf 12953460911)) (node (lf 121510062301325) (lf 15435874390) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718383) (lf 8781650055176219508748) (lf 17114718383) (lf 17114718383))) (node (node (lf 10805797005) (lf 864785690750451723) (lf 8560289163674697580624) (lf 10805797005)) (node (lf 9076653868811560468630) (lf 8043735273822407524396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804037) (lf 76970511663112) (lf 14832804037) (lf 14832804037)) (node (lf 1720444884563640382) (lf 8560226080294565445652) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597579) (lf 3178789) (lf 792718201510559770) (lf 1597579)) (node (lf 10773132750418740527108) (lf 12482723851) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 175926222913568) (lf 9150539923744552026166) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 936845484885409800) (lf 1843297) (lf 1843297))) (node (node (lf 385035) (lf 3178833) (lf 7010528450110397169700) (lf 385035)) (node (lf 1417261) (lf 1117012563415990362) (lf 1417261) (lf 1417261)) (node (lf 56630687883331) (lf 139650862661696) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798918) (lf 8191048000041778364428) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12147925139) (lf 9059893259) (lf 936845484885590064) (lf 12147925139)) (node (lf 12550856883) (lf 704536) (lf 12550856883) (lf 12550856883)) (node (lf 7449731143) (lf 126458870415456) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 6051252713483388846100) (lf 2023603) (lf 2023603))) (node (node (lf 990895282853200012) (lf 11543863340) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1414162721943142426) (lf 126455380754476) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 16644833492) (lf 909808493555515400) (lf 16644833492) (lf 16644833492)) (node (lf 17249067233) (lf 7674566193072293806102) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10000375941) (lf 3178801) (lf 1044919782925189146) (lf 10000375941)) (node (lf 125905692565637) (lf 112159246352456) (lf 125905692565637) (lf 125905692565637)) (node (lf 7121298999747529801888) (lf 139650191573046) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 123709890896033) (lf 909834881834975240) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433759) (lf 3391835) (lf 1044925280483328036) (lf 1433759)) (node (lf 846771849111306380) (lf 1144039659006836836) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12101532526851584983048) (lf 15301640264) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 66527500755045) (lf 8191102043237306908684) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84022336846697872777953286) (lf 100059182202891) (lf 114361557975110) (lf 84022336846697872777953286)) (node (lf 9002857885867424759972) (lf 7527082324569524437036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12396644407632502259728) (lf 134704133701640) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800631) (lf 828753600833699860) (lf 8523800631) (lf 8523800631))) (node (node (lf 12819112095) (lf 98961818288139) (lf 12819112095) (lf 12819112095)) (node (lf 12953559221) (lf 105565196386356) (lf 12953559221) (lf 12953559221)) (node (lf 122610245066955) (lf 936831191234035720) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326211) (lf 828755799991205910) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9739988966106397196292) (lf 3391803) (lf 7231916398394055458848) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 1026932874287022156) (lf 15503581351) (lf 15503581351)) (node (lf 14161633475) (lf 9371900854828492554298) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 5682263784414951669772) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879456909) (lf 3539303) (lf 8191237165519779430438) (lf 11879456909)) (node (lf 16040468655) (lf 1026919677798285336) (lf 16040468655) (lf 16040468655)) (node (lf 1679437) (lf 139651667968076) (lf 1679437) (lf 1679437)) (node (lf 15973564586) (lf 909828289194442764) (lf 15973564586) (lf 15973564586))) (node (node (lf 50031738740763) (lf 125353386082328) (lf 8560226103384309628990) (lf 50031738740763)) (node (lf 105015777091735) (lf 8412553061706957799468) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586627) (lf 134703328313412) (lf 6107586627) (lf 6107586627)) (node (lf 141303956300009) (lf 936849887495585812) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10625756967207516225552) (lf 864791193341919286) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 69823216705583) (lf 125356405981236) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832804045) (lf 101165807435784) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 882787995034877974) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 6272640667264605274138) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 864793392365174842) (lf 11476983971) (lf 11476983971)) (node (lf 140200551833759) (lf 8412580088802280210486) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202833862875) (lf 1044926379994693640) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 112711552868493) (lf 3227975) (lf 936836688792567840) (lf 112711552868493)) (node (lf 1400875) (lf 126452897726550) (lf 1400875) (lf 1400875)) (node (lf 125907840311429) (lf 1026926274868330560) (lf 125907840311429) (lf 125907840311429)) (node (lf 9003056068993060733092) (lf 7010438364923710062604) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 12013723795) (lf 3473785) (lf 936842186350706730) (lf 12013723795)) (node (lf 12953460881) (lf 125351037042712) (lf 12953460881) (lf 12953460881)) (node (lf 990906280989769868) (lf 1144050653250650198) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974931) (lf 6124994653782087483412) (lf 974931) (lf 974931))) (node (node (lf 12684845205) (lf 954857684640038923) (lf 12684845205) (lf 12684845205)) (node (lf 12953526455) (lf 1026915279752052780) (lf 12953526455) (lf 12953526455)) (node (lf 52232641470535) (lf 1044912086343319560) (lf 52232641470535) (lf 52232641470535)) (node (lf 141304358887615) (lf 828747003898052630) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 101165405093914) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 1144016568389681163) (lf 12148056227) (lf 12148056227)) (node (lf 106115691389105) (lf 8412697182392592056374) (lf 106115691389105) (lf 106115691389105)) (node (lf 193520556818464) (lf 107764488110088) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 81605370723245044590002182) (lf 3375445) (lf 828759099465662500) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 1026943869671735392) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217821735768159698950) (lf 14227767368) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608643239) (lf 7453205258689818394636) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14295408773) (lf 102263641554955) (lf 882809992917844030) (lf 14295408773)) (node (lf 12550824083) (lf 1035947767908483096) (lf 12550824083) (lf 12550824083)) (node (lf 16040730831) (lf 136354743648356) (lf 16040730831) (lf 16040730831)) (node (lf 1108019663920054450) (lf 7231844334202947633172) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214846491) (lf 819754091852234763) (lf 2214846491) (lf 2214846491)) (node (lf 103916399583387) (lf 7084369478396991160372) (lf 103916399583387) (lf 103916399583387)) (node (lf 2031840) (lf 1071938082556772360) (lf 2031840) (lf 2031840)) (node (lf 17248821441) (lf 6272631657866327261206) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 8560226083593100328986) (lf 13221666949)) (node (lf 30239724199971) (lf 123154362794056) (lf 30239724199971) (lf 30239724199971)) (node (lf 9445602264933327044768) (lf 864793388808405050) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345375905) (lf 111055641034760) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1187857) (lf 3277151) (lf 828759099599880230) (lf 1187857)) (node (lf 3288719399) (lf 1117019160485757030) (lf 3288719399) (lf 3288719399)) (node (lf 99739700883462732043010058) (lf 17046683720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1621353597059760200) (lf 828755799320117260) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 100615985488019) (lf 9060286488) (lf 936859785516154954) (lf 100615985488019)) (node (lf 1499191) (lf 6863008545114027376684) (lf 1499191) (lf 1499191)) (node (lf 1008921229322190992) (lf 134700107087892) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114800375) (lf 6494019607249497178132) (lf 17114800375) (lf 17114800375))) (node (node (lf 14966579355) (lf 1026919677798285323) (lf 14966579355) (lf 14966579355)) (node (lf 1548469) (lf 918833285802065972) (lf 1548469) (lf 1548469)) (node (lf 999920078253867210) (lf 720660604922314760) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3547567) (lf 7674638250666331865110) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143287027277830) (lf 3211583) (lf 855785095008075808) (lf 9740205143287027277830)) (node (lf 11879637157) (lf 13690830859) (lf 11879637157) (lf 11879637157)) (node (lf 42336097181763) (lf 119859250413626) (lf 42336097181763) (lf 42336097181763)) (node (lf 1876069) (lf 6272559594774731063308) (lf 1876069) (lf 1876069))) (node (node (lf 14027202705) (lf 3260783) (lf 1044926379994955814) (lf 14027202705)) (node (lf 12819226791) (lf 100061329932312) (lf 12819226791) (lf 12819226791)) (node (lf 42336231399437) (lf 123159530176596) (lf 42336231399437) (lf 42336231399437)) (node (lf 827437) (lf 855760899712466956) (lf 827437) (lf 827437))) (node (node (lf 10404369013426501148682) (lf 196619) (lf 1044942872669372484) (lf 10404369013426501148682)) (node (lf 135802102669463) (lf 9371783753541599313964) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916691) (lf 134705073340486) (lf 14295916691) (lf 14295916691)) (node (lf 17249018089) (lf 7674701299961603538964) (lf 17249018089) (lf 17249018089))) (node (node (lf 123708011454623) (lf 954863182198259723) (lf 123708011454623) (lf 123708011454623)) (node (lf 96114251527134608588390430) (lf 139650057355316) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690034775) (lf 909815090625380360) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 909809593067552790) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 7674755344256643710998) (lf 155653)) (node (lf 1008911880453079184) (lf 1008906378532012043) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 140200686117051) (lf 8264979114614571089974) (lf 140200686117051) (lf 140200686117051)) (node (lf 69825498701903) (lf 792723697592205320) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 614411) (lf 3350935) (lf 999900283084193824) (lf 614411)) (node (lf 15637880999) (lf 1035944471588290644) (lf 15637880999) (lf 15637880999)) (node (lf 46734143692805) (lf 9371972912422530613306) (lf 46734143692805) (lf 46734143692805)) (node (lf 55531981545509) (lf 666609715362562060) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 3422724115) (lf 3359091) (lf 828759099868315690) (lf 3422724115)) (node (lf 35737416605713) (lf 864793387331960856) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912724082885) (lf 9372062998708729348180) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648378493358686254) (lf 999876089399001100) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 12550627475) (lf 139646432641035) (lf 8560289157077627813956) (lf 12550627475)) (node (lf 135802505322663) (lf 11543314476) (lf 135802505322663) (lf 135802505322663)) (node (lf 186922681647172) (lf 720652908340805640) (lf 186922681647172) (lf 186922681647172)) (node (lf 2105533) (lf 909808493555925012) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1597573) (lf 3277083) (lf 7010528444612839030810) (lf 1597573)) (node (lf 8338730055520019054755) (lf 954865384912748602) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9371810785588483047582) (lf 12214403126) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202699612319) (lf 909820588183601160) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 7527046280383705464964) (lf 3457353) (lf 8560226086891635212320) (lf 7527046280383705464964)) (node (lf 102815948431523) (lf 139646433148939) (lf 102815948431523) (lf 102815948431523)) (node (lf 1026937276495052932) (lf 123158187999296) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616103) (lf 8781325796003048243212) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1220629) (lf 3416479) (lf 909828291610361904) (lf 1220629)) (node (lf 3557187603) (lf 981901273039798296) (lf 3557187603) (lf 3557187603)) (node (lf 5436465223) (lf 9371972930014716657754) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 675621312663830548) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14832378005) (lf 1008900883591462956) (lf 14832378005) (lf 14832378005)) (node (lf 16711688377) (lf 9371927868729675431980) (lf 16711688377) (lf 16711688377)) (node (lf 65427317907479) (lf 747678904554258440) (lf 65427317907479) (lf 65427317907479)) (node (lf 140203773386943) (lf 6051252714582900473878) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 7453340374375221149722) (lf 4630585349)) (node (lf 12148121765) (lf 105558888153099) (lf 12148121765) (lf 12148121765)) (node (lf 106115557171377) (lf 9371954895824997842998) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321425) (lf 127555697704968) (lf 15101321425) (lf 15101321425))) (node (node (lf 1695889) (lf 3539285) (lf 936849888569327652) (lf 1695889)) (node (lf 97318390292621) (lf 1035953267681312868) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535120453641) (lf 1008926169741606984) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365787996386) (lf 7010501415318493364236) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 30238247673875) (lf 1105931) (lf 107764488126532) (lf 30238247673875)) (node (lf 169328347856916) (lf 1144037459110920216) (lf 169328347856916) (lf 169328347856916)) (node (lf 44535523156041) (lf 139654620758136) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023543) (lf 6125057704176870785044) (lf 2023543) (lf 2023543))) (node (node (lf 4228112411) (lf 864790088797028363) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844221082) (lf 7527109350565335220276) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558297154224275530) (lf 765694402843820040) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3219847) (lf 8191093041535610290198) (lf 3219847) (lf 3219847)))) (node (node (node (lf 188423) (lf 3522869) (lf 7231871362397781671968) (lf 188423)) (node (lf 10847144912192639614982) (lf 589835) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5570601027) (lf 9150449853951027707962) (lf 5570601027) (lf 5570601027)) (node (lf 6913024067) (lf 936859778536783880) (lf 6913024067) (lf 6913024067))) (node (node (lf 2214731785) (lf 3490145) (lf 909828290939273254) (lf 2214731785)) (node (lf 7449468971) (lf 17046683659) (lf 7449468971) (lf 7449468971)) (node (lf 120410282221763) (lf 119860458373196) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093924) (lf 8560054939110678544396) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 18143619768341) (lf 9060401176) (lf 1071984267011932264) (lf 18143619768341)) (node (lf 11437512784544503578662) (lf 8412535047308448284716) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728595) (lf 1103509462792863776) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 792714902975676436) (lf 16577781943) (lf 16577781943))) (node (node (lf 35736342749209) (lf 1116991672695062580) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356244511) (lf 1026919677798563892) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305051) (lf 909811792090447880) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 999900282413105174) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548871) (lf 3162391) (lf 6272613645666841002010) (lf 548871)) (node (lf 2886000675) (lf 12214919222) (lf 2886000675) (lf 2886000675)) (node (lf 140200686117039) (lf 9150422830154240180278) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825364418639) (lf 1044925280483049480) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1663115) (lf 3506497) (lf 8191210140623480274976) (lf 1663115)) (node (lf 15637881009) (lf 119855827861590) (lf 15637881009) (lf 15637881009)) (node (lf 97926681115941660810297348) (lf 139650460008506) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 8559955859918876213260) (lf 6778560549) (lf 6778560549))) (node (node (lf 5570224147) (lf 3506547) (lf 8560081977201117233194) (lf 5570224147)) (node (lf 1369129474381430800) (lf 1008911876090232856) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 112713566560397) (lf 15033172054) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 8191264172823892541452) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073868947) (lf 819749699509993516) (lf 1044957166320730182) (lf 120409073868947)) (node (lf 9076653869361651925142) (lf 112161729380396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916741) (lf 792710503452475400) (lf 14295916741) (lf 14295916741)) (node (lf 2089087) (lf 7674755343157132083220) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597575) (lf 3211553) (lf 8191120065332397817882) (lf 1597575)) (node (lf 29140078338053) (lf 981886979388424203) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926223028272) (lf 9371864823832450269238) (lf 175926223028272) (lf 175926223028272)) (node (lf 9371954918371161129118) (lf 101166881308680) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 385041) (lf 3244363) (lf 747687702794911780) (lf 385041)) (node (lf 12550791339) (lf 1026940571136852058) (lf 12550791339) (lf 12550791339)) (node (lf 47834058006599) (lf 126456722931776) (lf 47834058006599) (lf 47834058006599)) (node (lf 56631493189671) (lf 828747003226963980) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 46732801155093) (lf 3441023) (lf 855780690921766960) (lf 46732801155093)) (node (lf 12550840499) (lf 123151745466392) (lf 12550840499) (lf 12550840499)) (node (lf 6375989323) (lf 8486529217773582450784) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 693635711173345300) (lf 2007219) (lf 2007219))) (node (node (lf 846764701211852940) (lf 1026915282369413164) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1414164371814629418) (lf 125355869110316) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12618104419007622332438) (lf 855765297221763080) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153061708313116862) (lf 7010483406417541988374) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 8560172040397571784730) (lf 2483200005)) (node (lf 15369412773) (lf 12885426187) (lf 15369412773) (lf 15369412773)) (node (lf 141300197695665) (lf 126456051843126) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025113761) (lf 999903577189629960) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1302663) (lf 3490135) (lf 7674728330355460833316) (lf 1302663)) (node (lf 103915728511117) (lf 15301959780) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259970569) (lf 15033172040) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365787996326) (lf 828753600296828940) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 47832447000599) (lf 94567328481304) (lf 1044942878038360132) (lf 47832447000599)) (node (lf 101716973740181) (lf 1144040757645852696) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553310987325458780586000) (lf 134701985955848) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147447) (lf 738671707447132180) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375858207) (lf 918833289358835764) (lf 6375858207) (lf 6375858207)) (node (lf 12685107381) (lf 7527136372163099492404) (lf 12685107381) (lf 12685107381)) (node (lf 12765570287405265141786) (lf 882787994900283400) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3285391) (lf 7674593214670058078230) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 3473719) (lf 828755800662294560) (lf 1368199)) (node (lf 12282290339) (lf 954875276826345483) (lf 12282290339) (lf 12282290339)) (node (lf 13624713411) (lf 112162668904506) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 1044957166320730120) (lf 15369789635) (lf 15369789635))) (node (node (lf 5436088337) (lf 3391845) (lf 1071957877524906022) (lf 5436088337)) (node (lf 11879702699) (lf 1008900880973791256) (lf 11879702699) (lf 11879702699)) (node (lf 14698537163) (lf 9371972922318135263308) (lf 14698537163) (lf 14698537163)) (node (lf 15235375275) (lf 855785093665898508) (lf 15235375275) (lf 15235375275))) (node (node (lf 1261025489527685140) (lf 119852807421963) (lf 1044939574134489150) (lf 1261025489527685140)) (node (lf 105015777091763) (lf 7084387488397454164012) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107619411) (lf 16443179078) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161192) (lf 855785094202769428) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 53330676293649) (lf 837769590141796363) (lf 53330676293649) (lf 53330676293649)) (node (lf 69823350956087) (lf 119858847760436) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 738678302235164680) (lf 15101305045) (lf 15101305045)) (node (lf 3195149) (lf 7674701301061115166742) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3293463) (lf 6493992588950267789338) (lf 286739)) (node (lf 11476967587) (lf 1116992772475125814) (lf 11476967587) (lf 11476967587)) (node (lf 140200551866551) (lf 864791189785149494) (lf 140200551866551) (lf 140200551866551)) (node (lf 105785658228184424395685918) (lf 91264163037192) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 81000834017446539126980612) (lf 3342661) (lf 8191237162221244547104) (lf 81000834017446539126980612)) (node (lf 127555698213028) (lf 125353386082390) (lf 127555698213028) (lf 127555698213028)) (node (lf 125908377182403) (lf 112163071557696) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474179749) (lf 6272568601973985820684) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12013707411) (lf 3408249) (lf 936849888971980842) (lf 12013707411)) (node (lf 12953460909) (lf 1144019866924613656) (lf 12953460909) (lf 12953460909)) (node (lf 121509793800333) (lf 1144040757645852758) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452495) (lf 8781695091172493295628) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12684894363) (lf 918828891043889196) (lf 8781695136252470034526) (lf 12684894363)) (node (lf 106115288719541) (lf 116559775957036) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832803989) (lf 909804095508938760) (lf 14832803989) (lf 14832803989)) (node (lf 1720444884563509310) (lf 8781587009179482718228) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1335443) (lf 3195173) (lf 7453277323980437848090) (lf 1335443)) (node (lf 10773348923200854310916) (lf 12483387450) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115691421881) (lf 981884780365398070) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332689952801) (lf 999895880608120840) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385055) (lf 3211601) (lf 765702101304426532) (lf 385055)) (node (lf 26941055131685) (lf 1117012563684425818) (lf 26941055131685) (lf 26941055131685)) (node (lf 98530627489893313900199942) (lf 9372062987713613070400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 8781343810401557757964) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14295408787) (lf 94567060045835) (lf 999895880608301104) (lf 14295408787)) (node (lf 12282388643) (lf 139646433148952) (lf 12282388643) (lf 12282388643)) (node (lf 7449862223) (lf 136354475212896) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 6125039689778361270292) (lf 1859795) (lf 1859795))) (node (node (lf 990895282450497676) (lf 1116987274648551468) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 11584834533905444192282) (lf 136350985551916) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1835220) (lf 936830091722391560) (lf 1835220) (lf 1835220)) (node (lf 17249067201) (lf 8191075027137100775446) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11074117765) (lf 3211569) (lf 7674755346455666966554) (lf 11074117765)) (node (lf 125906229436549) (lf 116557292929096) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545776) (lf 9372062982216054931510) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821457) (lf 936856480001851400) (lf 17248821457) (lf 17248821457))) (node (node (lf 1695903) (lf 3440987) (lf 8191291207615796346916) (lf 1695903)) (node (lf 846773498580074636) (lf 15436144742) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12101532530700077023240) (lf 1117018059967332424) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 57731273498697) (lf 8560036924712169029644) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 84023517438318590189256710) (lf 102263641554968) (lf 122058139484230) (lf 84023517438318590189256710)) (node (lf 9002857885867424759956) (lf 810742496698466348) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085573325) (lf 134705073340424) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986798679) (lf 747678906701889556) (lf 7986798679) (lf 7986798679))) (node (node (lf 14966595743) (lf 981883683873701940) (lf 14966595743) (lf 14966595743)) (node (lf 12953559213) (lf 9371810779537410097204) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066907) (lf 999881586956746760) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 765694404723032086) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760533807327459983364) (lf 3440955) (lf 792721500045443104) (lf 79791760533807327459983364)) (node (lf 15503646887) (lf 1026932871938015243) (lf 15503646887) (lf 15503646887)) (node (lf 15235375299) (lf 1026922976333447226) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 5903624713299868942348) (lf 15504007331) (lf 15504007331))) (node (node (lf 14026940557) (lf 3228009) (lf 909818389160575014) (lf 14026940557)) (node (lf 11745452199) (lf 12080021528) (lf 11745452199) (lf 11745452199)) (node (lf 44535388921925) (lf 1035944469373567060) (lf 44535388921925) (lf 44535388921925)) (node (lf 15168258218) (lf 936849886958714892) (lf 15168258218) (lf 15168258218))) (node (node (lf 50031738707987) (lf 125353654517784) (lf 8560289153779092930622) (lf 50031738707987)) (node (lf 135802505339063) (lf 8486340038001930223660) (lf 135802505339063) (lf 135802505339063)) (node (lf 6107586579) (lf 1103503967650562116) (lf 6107586579) (lf 6107586579)) (node (lf 141303956299961) (lf 999900282278887444) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 87046201075363972919787536) (lf 100064618414134) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 69823216705567) (lf 9371972909123995729972) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810645) (lf 855771894291628040) (lf 1810645) (lf 1810645)) (node (lf 3326221) (lf 7674728322658879438870) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 828753601236353050) (lf 1106053)) (node (lf 12013854883) (lf 102263641669690) (lf 12013854883) (lf 12013854883)) (node (lf 7084410014100092207262) (lf 8486367065097252634678) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025195679) (lf 792726996127137800) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 11610988677) (lf 3260743) (lf 999887084515278880) (lf 11610988677)) (node (lf 90067113590792198824411146) (lf 1106006) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125908377182341) (lf 12885606464) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099004218327990436) (lf 7231799293808627335180) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14161207443) (lf 3506553) (lf 1044928579018211370) (lf 14161207443)) (node (lf 864788446912544912) (lf 589848) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990904631520952460) (lf 8412724223781565628506) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974899) (lf 6493929535256949604372) (lf 974899) (lf 974899))) (node (node (lf 12684845197) (lf 954857688331354156) (lf 12684845197) (lf 12684845197)) (node (lf 136902151184567) (lf 11543429164) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232641470487) (lf 675621309442588680) (lf 52232641470487) (lf 52232641470487)) (node (lf 141304358756543) (lf 7231817313704694988822) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1089541) (lf 3211559) (lf 909828290133966874) (lf 1089541)) (node (lf 15369281699) (lf 105562176553024) (lf 15369281699) (lf 15369281699)) (node (lf 106115691389089) (lf 119858981978166) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401457250336) (lf 12348604424) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1187979) (lf 3391829) (lf 7010555471708161441828) (lf 1187979)) (node (lf 3020251173) (lf 15033491552) (lf 3020251173) (lf 3020251173)) (node (lf 44535120453701) (lf 119852807929928) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726957799) (lf 7674566187574735667212) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14295670933) (lf 105562176487435) (lf 104465953243198) (lf 14295670933)) (node (lf 6863008549520194945170) (lf 14630469656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966972619) (lf 139653278580836) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 720657308937617428) (lf 2040053) (lf 2040053))) (node (node (lf 2214846487) (lf 837768495797583924) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276715) (lf 100067638165556) (lf 105015911276715) (lf 105015911276715)) (node (lf 16644833492) (lf 693636807732150280) (lf 16644833492) (lf 16644833492)) (node (lf 1157564758855778496) (lf 6493992586751244533782) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 828752502127362080) (lf 13221798021)) (node (lf 56628540137507) (lf 125353386082376) (lf 56628540137507) (lf 56628540137507)) (node (lf 9445602263833815416992) (lf 8265006138411358617658) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397716005126304) (lf 114354578571272) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1140957193) (lf 3318163) (lf 792724798580326438) (lf 1140957193)) (node (lf 4228259887) (lf 16644104312) (lf 4228259887) (lf 4228259887)) (node (lf 12175202411205714526218) (lf 116561923440716) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835916005) (lf 7010528436916257636364) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 86871553228934) (lf 112159246352408) (lf 1044946176573243466) (lf 86871553228934)) (node (lf 30239992635415) (lf 7084369473998944649260) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912791199888) (lf 1103489670912180246) (lf 114912791199888) (lf 114912791199888)) (node (lf 16712130791) (lf 828755799856988180) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819095703) (lf 1035926879402246196) (lf 12819095703) (lf 12819095703)) (node (lf 1548461) (lf 8043699249423435006004) (lf 1548461) (lf 1548461)) (node (lf 999920078253867162) (lf 765696601867108360) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3383707) (lf 855785094336987158) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1138699) (lf 3244351) (lf 882806692772347936) (lf 1138699)) (node (lf 12416508069) (lf 13691347020) (lf 12416508069) (lf 12416508069)) (node (lf 46734143692867) (lf 123157785346106) (lf 46734143692867) (lf 46734143692867)) (node (lf 7047258211) (lf 6493920523659648335884) (lf 7047258211) (lf 7047258211))) (node (node (lf 936845490254913676) (lf 3285391) (lf 8191291208715307974694) (lf 936845490254913676)) (node (lf 16040452263) (lf 1008906378532012056) (lf 16040452263) (lf 16040452263)) (node (lf 5167996941) (lf 125358553464916) (lf 5167996941) (lf 5167996941)) (node (lf 630829) (lf 7453340366678639755276) (lf 630829) (lf 630829))) (node (node (lf 85232590957989897410068490) (lf 1138712) (lf 7674755369545411149892) (lf 85232590957989897410068490)) (node (lf 105015642841255) (lf 7527136367765052981292) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569923) (lf 134705744511046) (lf 14698569923) (lf 14698569923)) (node (lf 17249018041) (lf 8560145015501272629268) (lf 17249018041) (lf 17249018041))) (node (node (lf 12953329809) (lf 100064618528822) (lf 12953329809) (lf 12953329809)) (node (lf 96114251522628260181950494) (lf 837769591081353270) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690034767) (lf 936836688792256520) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 936831191234428950) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 8191291199919214952470) (lf 286725)) (node (lf 1335331) (lf 1026920777309929483) (lf 1335331) (lf 1335331)) (node (lf 106115691372719) (lf 8412553067204515938358) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701855) (lf 101166075904008) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1155211) (lf 3375425) (lf 1044936279357980704) (lf 1155211)) (node (lf 12416589989) (lf 14227767303) (lf 12416589989) (lf 12416589989)) (node (lf 55531042086981) (lf 126456320278586) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 7453151215494289850380) (lf 7047258181) (lf 7047258181))) (node (node (lf 5570207763) (lf 3391859) (lf 7010555475006696325162) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 102260353220632) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510062301387) (lf 1026940568519524438) (lf 121510062301387) (lf 121510062301387)) (node (lf 1648386740299874350) (lf 1044912086343794700) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 14698111123) (lf 810742494416699403) (lf 1044946171204288582) (lf 14698111123)) (node (lf 135802505322647) (lf 918828887755554860) (lf 135802505322647) (lf 135802505322647)) (node (lf 186922681647124) (lf 738667307118723080) (lf 186922681647124) (lf 186922681647124)) (node (lf 2007229) (lf 936830091722801172) (lf 2007229) (lf 2007229)))) (node (node (node (lf 1138823) (lf 3293467) (lf 765696603746287642) (lf 1138823)) (node (lf 1351717) (lf 102263641784378) (lf 1351717) (lf 1351717)) (node (lf 9371806279240076607646) (lf 1144014369366540342) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1144037465621479630) (lf 936842186350477320) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 139275) (lf 3490121) (lf 8560289137286418513952) (lf 139275)) (node (lf 11611234467) (lf 1008926169741606919) (lf 11611234467) (lf 11611234467)) (node (lf 1026937276964839556) (lf 9371954901322555981888) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 57731273252903) (lf 6051225687487578062860) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 29138736029715) (lf 3359103) (lf 936849889374634032) (lf 29138736029715)) (node (lf 3959873587) (lf 1026937269984591896) (lf 3959873587) (lf 3959873587)) (node (lf 6376005711) (lf 126458467762266) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 7674521155976508391444) (lf 2023669) (lf 2023669))) (node (node (lf 12684894349) (lf 1008900880973791243) (lf 12684894349) (lf 12684894349)) (node (lf 1116998273120780468) (lf 8412724198492798189612) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 65426780905495) (lf 765693303332175880) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153061708850118878) (lf 6125039690877872898070) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 7674701303260138422298) (lf 1409392645)) (node (lf 11611185285) (lf 1008911876090232843) (lf 11611185285) (lf 11611185285)) (node (lf 106115557171361) (lf 125356540198966) (lf 106115557171361) (lf 106115557171361)) (node (lf 17248821471) (lf 130854232637448) (lf 17248821471) (lf 17248821471))) (node (node (lf 1302667) (lf 3359063) (lf 999900283352629284) (lf 1302667)) (node (lf 103915460059301) (lf 1035953267949748324) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729259986953) (lf 1026940568519524424) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266394278) (lf 7453223273088327909388) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 47830433718291) (lf 136348502523915) (lf 909834889216999492) (lf 47830433718291)) (node (lf 1387137825643986964) (lf 15301640216) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53331750412361) (lf 134700106678280) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523817079) (lf 6272631656766815633428) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375596059) (lf 98965106786356) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844155546) (lf 8412553066105004310580) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558297154224275482) (lf 792716001010696200) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227907) (lf 828753600967917590) (lf 3227907) (lf 3227907)))) (node (node (node (lf 319495) (lf 3359031) (lf 747685503771656224) (lf 319495)) (node (lf 10847144912193109417990) (lf 1138760) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5033746499) (lf 12482838586) (lf 5033746499) (lf 5033746499)) (node (lf 6913024035) (lf 1044946171204288520) (lf 6913024035) (lf 6913024035))) (node (node (lf 3288473609) (lf 3514795) (lf 936849888703545382) (lf 3288473609)) (node (lf 4228243495) (lf 819749693805658136) (lf 4228243495) (lf 4228243495)) (node (lf 13758980291) (lf 123158993305676) (lf 13758980291) (lf 13758980291)) (node (lf 16040878283) (lf 8781415867995595816972) (lf 16040878283) (lf 16040878283))) (node (node (lf 13745439023113) (lf 5771558923) (lf 8191237178713918963774) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 100067101294636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5839167571) (lf 1103509463061299236) (lf 5839167571) (lf 5839167571)) (node (lf 1144050661371723958) (lf 7453277320681902964756) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 53330676293663) (lf 1116991672963498036) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823350956091) (lf 1035926877187522612) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853205) (lf 936833390257324040) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 1044936278686892054) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3211543) (lf 720660607472500762) (lf 155659)) (node (lf 3422871587) (lf 12214255627) (lf 3422871587) (lf 3422871587)) (node (lf 140200686117023) (lf 9371783759039157452854) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364418591) (lf 792724797103849480) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1155085) (lf 3522881) (lf 8560145022098342395936) (lf 1155085)) (node (lf 101166882275492) (lf 119852807929867) (lf 101166882275492) (lf 101166882275492)) (node (lf 97926681115943859833552900) (lf 9372062984415078187066) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13134550210374361710628) (lf 8781316788803793485836) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 3422773267) (lf 3539315) (lf 882806693443436586) (lf 3422773267)) (node (lf 11879702701) (lf 1026926274868150296) (lf 11879702701) (lf 11879702701)) (node (lf 121509793849485) (lf 15301640278) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911023) (lf 8560199054298754662412) (lf 16040911023) (lf 16040911023))) (node (node (lf 8043618172539877081226) (lf 837764092583575563) (lf 1071978764487606342) (lf 8043618172539877081226)) (node (lf 9076626847213796245654) (lf 9150503889449974857772) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14295916693) (lf 101164465094664) (lf 14295916693) (lf 14295916693)) (node (lf 69826438225983) (lf 8560199058696801173524) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1204363) (lf 3244321) (lf 8560054946807259938842) (lf 1204363)) (node (lf 55528894341157) (lf 981886982677020730) (lf 55528894341157) (lf 55528894341157)) (node (lf 175926223028256) (lf 8043735279319965663286) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144037465621381278) (lf 882802288551657480) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 647185) (lf 3260747) (lf 6494019616045590200356) (lf 647185)) (node (lf 12550758563) (lf 14630469643) (lf 12550758563) (lf 12550758563)) (node (lf 56630151028807) (lf 9371981922920320254016) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808136231) (lf 7010456379322219577356) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10182836929063844724740) (lf 3506559) (lf 7674728336952530599984) (lf 10182836929063844724740)) (node (lf 12148170915) (lf 125351037157400) (lf 12148170915) (lf 12148170915)) (node (lf 7449731147) (lf 125359358771296) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 7453178241490100633620) (lf 2023651) (lf 2023651))) (node (node (lf 990879889287708812) (lf 11543085063) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1414164371814629402) (lf 9150611975841031946284) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12618104422856248573974) (lf 882786895388639240) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1148553160883421374) (lf 7231844335302459260950) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 909811792090808346) (lf 4630683653)) (node (lf 15369281669) (lf 1116998269764829248) (lf 15369281669) (lf 15369281669)) (node (lf 141300197695649) (lf 9371981917422762115126) (lf 141300197695649) (lf 141300197695649)) (node (lf 15101305041) (lf 1044939574134423560) (lf 15101305041) (lf 15101305041))) (node (node (lf 1433735) (lf 3539287) (lf 936838887815823396) (lf 1433735)) (node (lf 846773498580123812) (lf 1117018060974129252) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 57729796874249) (lf 1144037459110920264) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720846502) (lf 747674508655378444) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 47832446984211) (lf 98965106622488) (lf 1071964475802632260) (lf 47832446984211)) (node (lf 103916265447573) (lf 16643981336) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396576851988690042896) (lf 16443179016) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800679) (lf 7674584206371291693076) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805829787) (lf 954862082686615563) (lf 10805829787) (lf 10805829787)) (node (lf 12685107373) (lf 864790090273521716) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350219) (lf 82468069883912) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293443) (lf 8191102048734865047574) (lf 3293443) (lf 3293443)))) (node (node (node (lf 40133852209157) (lf 3522871) (lf 765699902281170976) (lf 40133852209157)) (node (lf 15503515811) (lf 112159246434380) (lf 15503515811) (lf 15503515811)) (node (lf 14161584323) (lf 9371864826031473524794) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 1071984262045827080) (lf 15369789603) (lf 15369789603))) (node (node (lf 5436219409) (lf 3359079) (lf 855775193363628070) (lf 5436219409)) (node (lf 11879702695) (lf 1026915279751708696) (lf 11879702695) (lf 11879702695)) (node (lf 14698504387) (lf 126457528238156) (lf 14698504387) (lf 14698504387)) (node (lf 15973761226) (lf 882806691430170636) (lf 15973761226) (lf 15973761226))) (node (node (lf 1261025489527685128) (lf 123154362794008) (lf 8560199081786545356862) (lf 1261025489527685128)) (node (lf 101717107957927) (lf 7527109346167288709164) (lf 101717107957927) (lf 101717107957927)) (node (lf 5839151171) (lf 134704134553680) (lf 5839151171) (lf 5839151171)) (node (lf 25233924214) (lf 882806691967041556) (lf 25233924214) (lf 25233924214))) (node (node (lf 10625612834976808763408) (lf 837769595577647158) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 34638576148527) (lf 123157382692916) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 747685501624123400) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 8191210135125922136086) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548883) (lf 3326231) (lf 828752501724708890) (lf 548883)) (node (lf 12013838499) (lf 1144014370239397942) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866527) (lf 8043645207327418089526) (lf 140200551866527) (lf 140200551866527)) (node (lf 105785658223678075989245982) (lf 936839987327189000) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 11611021453) (lf 3162439) (lf 8560172043696106668064) (lf 11611021453)) (node (lf 127555698294950) (lf 125351037157387) (lf 127555698294950) (lf 127555698294950)) (node (lf 125908377247941) (lf 9371864829330008408128) (lf 125908377247941) (lf 125908377247941)) (node (lf 1099005867797004484) (lf 6493929530858903093260) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 14161191059) (lf 3424633) (lf 999900283755282474) (lf 14161191059)) (node (lf 11879686289) (lf 112155286896664) (lf 11879686289) (lf 11879686289)) (node (lf 990906280989769924) (lf 16643981398) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1144045712428351662) (lf 5903633724897170210836) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14832378011) (lf 918828887084204043) (lf 14832378011) (lf 14832378011)) (node (lf 12416639157) (lf 9371900847131911159852) (lf 12416639157) (lf 12416639157)) (node (lf 14295802005) (lf 936825693675814920) (lf 14295802005) (lf 14295802005)) (node (lf 1720444884026638398) (lf 8560289130689348747284) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1597587) (lf 3227941) (lf 855785094605422618) (lf 1597587)) (node (lf 10773348927598900822020) (lf 1116994971229945914) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 106115691421873) (lf 12214517814) (lf 106115691421873) (lf 106115691421873)) (node (lf 193520556818512) (lf 1044931877552914440) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 647199) (lf 3244369) (lf 7453250307880231714852) (lf 647199)) (node (lf 26941055131661) (lf 1144034160575987723) (lf 26941055131661) (lf 26941055131661)) (node (lf 98531217785703672605851654) (lf 1026932871938015304) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214755541699262988326) (lf 828750301761896460) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 117110136283283) (lf 98965106622475) (lf 1044931877553094704) (lf 117110136283283)) (node (lf 12282388627) (lf 1008926169741606936) (lf 12282388627) (lf 12282388627)) (node (lf 14027448523) (lf 139653010145376) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 6493974571253223391252) (lf 1859763) (lf 1859763))) (node (node (lf 990895282853150860) (lf 1116987274916986924) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 105016045559979) (lf 139649520484396) (lf 105016045559979) (lf 105016045559979)) (node (lf 16644833492) (lf 999880487445102600) (lf 16644833492) (lf 16644833492)) (node (lf 17249018081) (lf 8560009908611962896406) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221601413) (lf 3244337) (lf 8191264180520473935898) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 9060401224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933595545760) (lf 864793387868880954) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101206689) (lf 999906875724562440) (lf 15101206689) (lf 15101206689))) (node (node (lf 1695919) (lf 3490139) (lf 6494019617145101828134) (lf 1695919)) (node (lf 1433647) (lf 15435874315) (lf 1433647) (lf 1433647)) (node (lf 12101532530700077006856) (lf 15435874376) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 66527500755017) (lf 8781397853597086302220) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84023517546408279848181766) (lf 102263909990424) (lf 127555697705030) (lf 84023517546408279848181766)) (node (lf 9002857884217955877012) (lf 8486313016404165951532) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556881) (lf 134705744510984) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 7674593213570546450452) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579287) (lf 981883680853491723) (lf 10671579287) (lf 10671579287)) (node (lf 1581245) (lf 1026919677798449204) (lf 1581245) (lf 1581245)) (node (lf 122610245001371) (lf 1044917583901540360) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 7231916392896497319958) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205138888510980100) (lf 3506491) (lf 7674638256163890004000) (lf 9740205138888510980100)) (node (lf 127005875298467) (lf 1026932874555457612) (lf 127005875298467) (lf 127005875298467)) (node (lf 1017928978064244931) (lf 12482953274) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1859779) (lf 6051198665889813790732) (lf 1859779) (lf 1859779))) (node (node (lf 11879587985) (lf 3162479) (lf 936839987327451174) (lf 11879587985)) (node (lf 12819226795) (lf 837769590141796376) (lf 12819226795) (lf 12819226795)) (node (lf 5436448843) (lf 14227783764) (lf 5436448843) (lf 5436448843)) (node (lf 130857051963562) (lf 999900281742016524) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10404224882845061103626) (lf 126452897726488) (lf 936856480001867844) (lf 10404224882845061103626)) (node (lf 101717107859607) (lf 102266124582956) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698586323) (lf 1103509465208782916) (lf 14698586323) (lf 14698586323)) (node (lf 16712130793) (lf 1044936278552674324) (lf 16712130793) (lf 16712130793))) (node (node (lf 12953329823) (lf 100060390408203) (lf 12953329823) (lf 12953329823)) (node (lf 69823216672815) (lf 126455917625396) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810637) (lf 882793492458504200) (lf 1810637) (lf 1810637)) (node (lf 3162383) (lf 8191237156723686408214) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3162395) (lf 7453232287984164061210) (lf 1138821)) (node (lf 15235080355) (lf 102259413696523) (lf 15235080355) (lf 15235080355)) (node (lf 9371810785588751548590) (lf 105565330604086) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 140202833862863) (lf 101166478606344) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 13758472325) (lf 3293511) (lf 1044923081460072480) (lf 13758472325)) (node (lf 10994466657705893576714) (lf 704523) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1026937276964839618) (lf 1144019866924793920) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1099005867796758692) (lf 675616914617319436) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 12013756563) (lf 3539321) (lf 855785096081817648) (lf 12013756563)) (node (lf 1466419) (lf 954875276826345496) (lf 1466419) (lf 1466419)) (node (lf 990906280989720716) (lf 123159932829786) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 811091) (lf 828744804740546580) (lf 811091) (lf 811091))) (node (node (lf 14832328845) (lf 94567060389932) (lf 14832328845) (lf 14832328845)) (node (lf 16711622839) (lf 8265123224305089069100) (lf 16711622839) (lf 16711622839)) (node (lf 47834326425623) (lf 693635708220506120) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310388959) (lf 693636810684973078) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 872488965) (lf 3227943) (lf 936849887898239002) (lf 872488965)) (node (lf 99517413499043) (lf 918839882200645643) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691323553) (lf 8412724203990356328502) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556703776) (lf 111063023042568) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1187975) (lf 3424597) (lf 855785095276511268) (lf 1187975)) (node (lf 26941055082509) (lf 15033171979) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259987013) (lf 123151745466440) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 8191075021639542636556) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 117110136283269) (lf 112159246352395) (lf 909831590682116158) (lf 117110136283269)) (node (lf 1482805) (lf 1144034160575987736) (lf 1482805) (lf 1482805)) (node (lf 16040714443) (lf 136354877866086) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 7674566191972782178324) (lf 2007269) (lf 2007269))) (node (node (lf 4228128799) (lf 837768490630152203) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276699) (lf 9150404814656219037748) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 720658405899026440) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 828752501456273430) (lf 3162371) (lf 3162371)))) (node (node (node (lf 882795696851353733) (lf 3424565) (lf 738678304516898848) (lf 882795696851353733)) (node (lf 56628540203047) (lf 126452897726536) (lf 56628540203047) (lf 56628540203047)) (node (lf 1597507) (lf 8412580091001303466042) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 122052099489800) (lf 1859683) (lf 1859683))) (node (node (lf 2214731789) (lf 3342687) (lf 855785095410728998) (lf 2214731789)) (node (lf 7449485359) (lf 16643981323) (lf 7449485359) (lf 7449485359)) (node (lf 12175256455500754599946) (lf 981896874993303628) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638257893) (lf 765688907164893196) (lf 15638257893) (lf 15638257893))) (node (node (lf 100065692762246) (lf 112155286503435) (lf 999913478834339920) (lf 100065692762246)) (node (lf 34638307581975) (lf 7527091331768779194412) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322190992) (lf 134700241305622) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130743) (lf 765693305211404308) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966579351) (lf 12080021511) (lf 14966579351) (lf 14966579351)) (node (lf 1564735) (lf 112162266251316) (lf 1564735) (lf 1564735)) (node (lf 999920078253801626) (lf 101165404733448) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178761) (lf 882806692101259286) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106507) (lf 3277119) (lf 101165807747104) (lf 106507)) (node (lf 15637733541) (lf 116554004594699) (lf 15637733541) (lf 15637733541)) (node (lf 46734412161093) (lf 9371954898024021098554) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139264549) (lf 828743704692031500) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1204243) (lf 3309935) (lf 8560226090190170095654) (lf 1204243)) (node (lf 16040583343) (lf 1026920777309929496) (lf 16040583343) (lf 16040583343)) (node (lf 5436448837) (lf 126458065109076) (lf 5436448837) (lf 5436448837)) (node (lf 1957999) (lf 8191210129628363997196) (lf 1957999) (lf 1957999))) (node (node (lf 10671579283) (lf 136348502523928) (lf 8560199085085080240196) (lf 10671579283)) (node (lf 105015642841239) (lf 105564659515436) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 666609712007053320) (lf 14698569875) (lf 14698569875)) (node (lf 16712016057) (lf 882786895523250196) (lf 16712016057) (lf 16712016057))) (node (node (lf 15100813457) (lf 981884783385329718) (lf 15100813457) (lf 15100813457)) (node (lf 106115691405495) (lf 7527109351664846848054) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701915) (lf 999887084514967560) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 999881586957139990) (lf 3293455) (lf 3293455)))))))
set_option maxRecDepth 524288 in
private def p40974 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c7e01f8094a63b039c2959306a633148c031846726314c6e0319319898a12da98bc0e70a621a9c98353159166153a95ac2e125694c4e06a80c12605200640080baa6231e3c1fe530f81761fdc49087df00ed4c362cb85bca617018c0b48154a6134ac445b5307898e1f2603187c8a5af05a496b53058fee02ea651c78f0856170c6514925a4c2098a43fc87f0175241e49289070e491fce04887f310854c0e32b8560a5fb018c97e5301a562215a97fc0e500f7018c03d52fd808601ca97dc16901ca0b6c93652f98c6a2a4a97bc06324b14bd6215830ca51718d42a9526d80c64a2c46e884304c20054003926ca517018c3f3881525154a06940826698070f9c601487f8ffa23f443f52f39022208a3e2c01b01761f143e152f181ae1582977c06b03be0572976c21505a1228644288a0907720ec05d47f98ff202ea3e6c3ab01761f340bb52eb8082018c0728075100a04ba974d2d308654b9e95981eea5cb4ac43f752e38ada17ec2e352e18bf634c296fc1d925bb0bc4211429d81060a7296dc3e708594b664958873924a21ca96bc06301ca06f40f7815325ab2044417484d91fa2132427c84f0fe723743f952d3922e222a3e8c7d111711f3e46e87cea4a715a492947d98fb2230a968c7470ed9488649588d3924a234a438d22110e1245e48c89168fff1ffc05d52cf919a239c49748bd924a22f2966c16506894b2e1918344a59310b4916d22d10e149069208342a58f1d443008794a58b0c8c1a152c383b2109a960c8651122247c8d152bf90ca224448f876ea57b0c9c1f883ae924f24a44939244900b201449187e0a57714ec06c52b98a8218b2955c3232555212605d87c51091211e4908846a56f08343578268a56b02ec940925e907f244441f52b3905e4ac648887e2a547019c95152af82d207ba956c06501764a0c0ac52ab8686486c1d752a9925221c2953c343254b49043b648559092215418552a3808201ca921d2430ed91fb649187eca4b7496c18552918106019c1069291053e4a8641e929f92462122940d281107d4a76100845ca537019c948527d837602ec049883b8fee24843f547d591421f4605d87d510011f0641d88430f821f443ef889f24f94a663fd80ba8f9302ec3fb87fb0f821f243ef889b24fb49f403b52979222226a94ac84311ba227a949c53d0c614a461068262a51f119c2d184baa51b03e432b8204a51701cc0028152a513024418387ed10ab248c42a5287811a4a1629b80d8a4ff49fc05d481192222042941c811250324443fd527f8ffa47740a948598fa2216293ec009096d2036490880ca4f7019402180e502d2496603980bb24b21f7a93cc8fd104949a6934883aa4ef070c0a948af924220ea410c9231041225e49088968f9b20843e2c9230ff100360bc8821104a1f143e687f9115e02ec00684daa4eb10fc2115273904a23f44575271905607c2937c42705e21172409c81311fa2102936c15300e649ae406926992421f7a933c82d24cb248c40252638fa2210a930c84301761f443ff418f8112063a92fc20d04c1063e08c818ea4bb0c1c92dc0bb10a6496649087f6a4af46a43b551ad8112063a210c7472359107e21080d3083d21be06a84228fb71f6c437521ba43621c292ac21d043e1cea900c3d70bee4802929c58724a3230c3b787d98fb22472927c7dd244949363a392450fbb1f74493524b8132147a924c7490dae1daa923c8c306461f644318344a48b1d1c3ca520fa41e21c2921c3452483245442ec92510b948fe48a876e8faf245c3eb888b08591f763ee89130edd48f6180842ca477159c2c352398eaa12c42d4523783c2108c06b862ea46b04941a252338e460d12918c7470edd48be8eb803aa45b1f74443522b8c76159c4719229917e161a913c8e50fb2223421752258ea61e52911c1eb085d48863ee8887085d487e44388679252219a42fc85f085e1f5c445521d924e486e494885aa4330c841a25217829a0d9a484c9090e4922fe48c88bea42b1d6c3d4481d8fb22072909c8d711ce21da908c8bb11a324a4468520f9252244a906c7d710d60d9a905c72511aa246448452098b52481e45d88c79252231a902c91910bd480e2fb809903fe06ca900c1fd013206ca8ffc75923fb05342d551bb8e5246ea8fdc3d70f1547e617b82b0a3ef17cc24b8516a3eb17a42748516a3e71dac8f8c6370ac7245c48c88e28ab3156406285628d2f1cfc34b51ef8f621e028f6c75307da0d928f5c5670b0947a601080370941085e10b82150791479e10a82c7056147961e783c8a3c71ed48f0c3d50f15477e44e91dd91fa204a8edc3cd065a0d4a8ecc0cb01a200ea8ebc21704321cea8eac75b0c4d474e3bf85bca3a3150406c51cf822e16028e6c5ef0a35472e29c91c983aa18a28e3c5ef0a3d471632691c38a72158232dc0f70639194e17987168c97196c329878a8c87192c321878a8c57023423691c28c4f18ac06a8626a387141429b84f0a38317dc8dfc3dd0f1546f639591bb87ae46e62fb878aa36f086c15848ed924a23b28dac5ef0f1546ce39c873103ae07641c651b1822e04840d851af8e8e1b2c36786d10dfe46b63b691ab8f2646a648991a79252249a8d2c74b0edd468e3a6876ea34315e42bd803aa33f1dbc38e8342a33b0c9c1f083aca337086c17a8278a33317ec8cbc56d0b89) (q (ReplayFast.packedGroup 6 0x1bba9fcc5f1036d4fde02284c1096e4fd69998074a7e73c443578f00a7e31a8c382539781224e5c0f852e7885606fc97353ef83920d7c0a94855856a082c42a53ed8fbe01da9f5c1a527d3068c9b053e78f9e098a9f2c1d1087e08129f1c1d304094f860d3878aa7bf14e49b753498cf24d229eec7430f154f6e0d481a726c14f662fa878aa7af4a6c1d593d5a79a20f29e9c2f106394f4604182e30f994f3e1ed83528ffb020c17183ab0ff94f3694f82a0a797195c2ac444988a211243c553c9828217d40d953c78ad217129e2c20925fa4f0e9348260a7831cbc3c053bf86560d4a9dec7df0a4e239a9ddc06b03ba0362222c4450f154ee601f84cb0a0201d49dbd2e501254ed6179831ca76710ec20e53b185660c72938c80d24e14ebe3358696a75b0b3418e53a3884610941e893a2a73720fc9cd484980d621229d5c0dd007e01ca9d4c2e525314e9e2f9878aa74b0eac0e28176a7470ccc1e44403880603629d0c2f103c24cfa8e8c1e123a14c6e105829f263608d29cfc6710de94e7623084b4a69b0774035934ca7370d6c993539983e2024c9cbc7ed10594e5623087c2a7274ca425253898a824e229c8c38706fe1cea8e8c2ff23a14e3e33586f4a71b201c3f7538b8ce21b2a959d2b303e14e263d29372a65f0aec997538786460eb29c2c35b08394e0e78086a71e1d213e15b884ea7030d0c42e888908591f2e0aa91dd0f954bee07892faa6ff21dc46b85c4a6fb00e4251537b801212d29bcc73d0f154dde2d18158a6eb239c938531591ce4c529b9c2ff0e2d4dc6099823b00754dbe3228560a6db1e743c552f382aa4bcc0bc535fa6be10729b5c1dd02c14da637a866b0cf2095a9b3c2b301494d961d4841ca6c7475c12b53618cb21e2a9afc2ff0f4d4d7606b841c90ab0b6442a829ea6b70bfc3cd8422a6b31e9417f8424a6af1a5425248cd919a242a9aac80d24ed4d4e1d4842908394d469588072a6871f6c392533b81ea1444052532f8092082c427c091109e0a7a994c47108de1cea991c07324d649da98fc2ff0f36109298ec86710b54c6e41b884aa62f239431b528981c2012415f9288a61703e42ad530582d249da97dc64b0ac14bd69a38204872320fc130438987121ccc1c8400d810a0032944c07f25111fce03f87f2a5d701fc99d492580ce2492940c067250149f606f927ca56f021498e529185b64c5a3e0c0690f8149ee0de927a904b0b8c412528f81d24ca2945c527251524a616e92f492470214997492185ce4c8a48cc069256d2446296928e921f040c975490d837a4d0a484c1bd2615240e0de92fa9203149498d48ff80fe4c7a47ec2e1252101de031807680e7018c039407980c601e203ac06300e905de040817684c3019c130409580fe025214fc083053d05e6040817882fb02040be44b780d212da048c07f0121137604284dc896b01a425a44bb80d212ea25cc069097105ee040817a84cb019c132426980ce09a2133c06704cd0566032815882ab01940aa415780ca055a0a9c06502a5136e04284da812701fc04942a181060a8226fc08509bd23de48c89089197246446548a39232228a435c91910d5206e48c881a8f8f24443e348f5922223d241bc911106d201e488880691cf248498247bf92421efa454c92111ed224649088a8911f22444474879912221e2432c89110c9239647388e491af239c46b48cd91ce2332461c8e71185229e47388a691e3240c47848a5920622923e9c9290fa523be49488ee910b221448048df910a237a45cc88511712256442889491bb237447f483991ba20e246dc8fd11b520c647e88308f87248c3e148939246224a41ac92310691c96487872492172434392490592161c923e9c9050e49006e3e9801a8f971f2c00d47c78f8e006a3e1c7c300351efe3df801aa5cf039403192e6a64f019c99352778212019493b534b83764d2a8fcc08b23f147be39e91eea3cf022c8f351c581f24712278c08d09e1029604380a48d331cfc34c43578e860d5a13cc06d04f10ac604582b0a36f022c8db416180d605820b1c06b02c5057e035815e82bb01ac0ae469f8e7e1a7a34dc73f0d351a7639f869c8b331d042cc43558e860d521acc74306b10d4e3a183528f031cf43c051db8e86476a8cdc06d23354d3e3d9878aa69b0bfc95d52e7a5ce01ca9a5c081020605da9a4c67700754a8e288855c8fc71f8c4888857061906be07392a2835b06bc3c481aca68f113c3c5534585ba03ac2158306904b020c0e283ab104a05da8e5c64d2395497e34a84a290ff182c304887f07f9213607c8560904b0a844268824910303e42ae445b91ba2202229c45b0f0a114a458c8851161207e490881e8fe70b6c070925f056e1fca421c07f01c20afc02480908f9f006c3e78842a68704040b28152a68302240ed933e9093074406c47fd90920a82131c06704c502ee3fe80baa67f03ec99ec53901b14cee41d8094a6730c4c06c480991fa202299bc42b03dd4cd604192aca667225c3ef53319042226296ad2d503e94cbe23384dea5034a0405d532785c2497a44dc0fb11354a0e44c88ab924622aa44dc08b05da03623fdc0bb250605523fbc0bb0fee1fec49089110fbe226c99384b4a65b0e0c213532b80da0bbc06c532989961532991c1c501024c8a993c00900ed4c961af926ca6470424990c35f2559) (ReplayFast.packedGroup 6 0x146a4c6c6fd14ed253650b894c93030234045938e929b26344a6899d064e1d344c049998bca485a4c0c08d01161dbc48a89ad13322604483865f0de9260604680890aca15a4a0389a2929b26344a6808701120f5c0da8125027a468c4c48957922a2174965494d8be60e864d68998868f0e944c08957068e29444c683a1141217d44c4894d064e26740968a2494130e844c4894d064e1d34504899d025a2702504c3a10e820f5c9a393c893df129428e49ad811a022c4d649c1a57e0d124d6c6f9271e26b21a3c95713220e944c089ef2a02089c504812506a2270419092c1068d28261ea8087011602240d6844b05a1255e1d289811412255c4f74ab587ae021c04490a892af0e844ab4a25a5820d124abc9c10642255c043808907ae468c48a885d068a049409681b50bea2892504d4ed010e022c04483a107ae4f24225843d1d56282480983a107ae4f24225843d1d5603240468087011600c455a8eeb1db2405415f8e9506be3b2a80acfd106be435a76cc2851db209e2775c0870116441c15f8edc9db31a840e283ef1dd63b8476c8ee51b164adc76f4eeb8d420afc0248e1d221a442c06e940522112ad61d083d72792112c21e8eab0192023404580311dd642cc55a90b7215e07141f7828504f242e43508e03256e42d2775c2b3011a007c04580312a093aae159808d010e007c04580311d560eac77595052179404e7548f99204240941af82bf203609f48094eab8566023400f808b00623aaca829014aa230fc42104eeb85760ad4775550f922a21749624eab810e022415d82b51d5542f676282b72179485e04680890c36177a854c5f1040206ca53bc08d01161bec53b4ab5a1663eec1af90a8951715a42c34a39811a02242f39502942b1d6490b49819472285419383d7010e00bc00f8089074226044f393c9089e2a2c0da81410e821e2a545c5f50bd62a2c55a950d8ad204b4a85c5872a130d14a83c86511894f26043802f003e02249e481aca02b021c04580891d4e404c15b9014aa0b4e3c12b55038aee1782a80c3d729ff021c04582d2a9fb1ed43d546b98d721ceaa7cc3d929f129461ea8087011653ea50bc08d01164e3c37d8acc93e7294450b83e713e529461f083f114a15016295940494ef4e3c53b54fb862a0b42a7cc24505a553de3a694f6a41b483449654f5a9ea0d9aa7bc3670ede53d63ed891ea8a31d0ca284a09811a022c37d8a08a9e7158428d54f18bfe171a504d38f141153be37f86f2a9db00bc0638162a9d723dc496547587aa51d23eac7d5096953a693581528e3f015c05247198e321c7c2d454e78442088c39d54e591a6238431d54e387ba51a2941c52b08ce12ec94184dea9c3192431754df80ce08243df452f8a5e119c35784baa9bb04243fd54db810a14b447354d985ce073494c54d781c203ac6c24233841208caa6ac05329a703cc16280a4a9a31d3c3c954cf81ee53360e980d8a99703dca64c1d501b10b0e17682c3298f085415854c5a0fe448c89e94c383a60bc421f841ca983112c21e912ca97f04240e180650ff24a6495687c3107e12cc13454bd9df2011c7bb4917885e2224445885d122e467aa5dc6d919ad52e65db86fb1a7929ce36b86d319a5249e493891294bb527c06c80890791294e52e8a53090629ca52ec48708fe2972a5bd429234552d61e8878aa7eb4fd425a54b3a442171aa58c0f901e23a22801d00120061a947e5436b8a4a1314a0084b886c70d8c38e836aa95f00fc27c8092a95b170c26d4851910a2142a55c059028152a63db878aa94f070c0848176a94b4c242a754a3a6a21fbaa50d2e50121527e04582f701b1527608081091ce5526e08f91aca9331f0c3f047fb80ca1feaa4bc05d007552563d987a6a9271d9439d549186320f5404d82d0a91f0b6410582b5053d523629986a3096d522e0eb811902c5522619583db06a9521e0ec83c105ee1072a42c3c123f1520e902888aa903115c0d2878aa49f0fc4927547f8bee028c0db547d83c618eaa3dc601258e51e631d88e5125d51de45f892ca8eb0c5422e5473848a0d4aa38c5ed0f1551be17b8424a8db0be48f3546b81ea157a253c0a305a9127e24f8025094d51a607a80a4a8cf17fc31d54658c161732a31c56728c322f42c2545f8aee1662a2ec3e70761516e32c81b0a8b30cb41ab54558bd21d1c33584e90bb651543775457892e1662a2ac6ff0bf21e42a29c32107da0d9aa28c3d30f15513e24b869ca89b21d490292caa8970aa48f254498bf21772a23c66b0ddd51161008456a8870f7c1e254418bd213a42ed543f8bd606242ee543d8cde00ea2e4c5ff0b9150ee0408085282215a4914d22911a950e617b8422a86f04ec2cc54358cde19b401d54338b0e16140928479036e147c0f185430c7d50c62bb85daa85f1cc42ed542d8e7e1e2aa15c3cf0f1550a6969842ea84f07fc0fc80d8a84b04f41ab54238e7e46faa10c3df085d507e15486f0a83b19ac34c541b85520f0aa0cc3230765505e18a8454a82b4b8c46a9413922e1dbaa08c5690b954b0e17b83c12585503e033889f252e498ca06d2990022098aa05c0850a5e239aa04c08701e20362a03c5e90bc1241635a88f112090ff61d583fca80b119c2639403896e50069998076a67b075407c933ca7ff01942d1891123be05629fec04501ce133403b53fb8ce2))) (q (ReplayFast.packedGroup 6 0x47bc7dc8262a3df006400394029f730ba41738fb90f4a3eb28cad569019a2aec05f820500d64654ab68dbea32b55a44bc9593019a2aec05f820501a201b4abb8dff1c0237bc6fc91950c5e1a9c8f7839f2ade282aabbd569157655b2ab4c0cd157602fc4bc8205029e0344acb91950c5e47bcad395a52ad256a40a6839f2aed56a60358dd70986373aad3c06b099e13148008169213d569670084c31bf1568e3ad91eeaabb0f44aae55a189963fcaacfd5551c755676ace84c509963dfaacecdb1097a36baac5c06b2b15566e3dc873d07ae4f620a2c149028a1f12accc4c509964512857c75f073a42baacbd595231a133c72f5595898a130c7365593829a295aac8d2fd0fbe097c473538186424e029fbc46127ed563e1ef8392a32b0344066875b0c5d053e06880cd029e18bc8ca558bab0e562c6d5806b2b1b05946e4558b80d6561c6f95589805200741ed8140ab0f561c0b4816b1e3d561e79c81671f555616134881302b12776ab289dcaaff374c0b28db4aaa3059c7f15195819a02fcaa8957912f24654aa895850efa1dfc39e957f2aea16543c555858efe55ecabf8e5f1cda37fcaba85971cae12fc1eb956caaff56141d2957eab0b05a4853909d098e295c0a69583873e27d2ac0c169210955ee06680bf07ae08128cad55112f21cf406880bf005200743bf877d2af656047349575232a156aac0c3a500520074abf91032af955fe035900b1ffe3ed4263956caafb059c0b48f40aaeb01ac6ea95751bfd55ee06680bf2af30e94102557582ca36daa3fce431fca059c7ba5195aaca0502881c3a3028144068c7910121f21a8c881518fa32a4634352918ea32b1a9c3579194a62f1e5498b892e9523033c066806d00d60e243af838f215e0ccc211496187da4894474c42d0c73223c498414f819a02fc3ad87b10c721dfc1d19217073e08140a7896f12b225444a789610bea23a431b4a4b87ba51fa474c32101a2033403688e111d221744478345068604941138293060210b41ef83e10f56255431483d1152125864a7832100da00a400e814112c218dc47088e910ba223c1a1822705260c0421683e112aa0f44525896b2abb17ac548c1890361292e11388bd0ad2161434684792ab9053eaba814f0c720e7c3ad877f242e55dc52581eb01a202fc0358a91029a15846e94a4b8c721d6c3bf9217149555de50181eb13e155d60a780cd017e1d6c31c877f242e081406895738ac237f2ab8c85d068955be38586ccaadb296c4ad81eb1479053e0a785b4aad705a40b58f26829f02fc3ad86390efe485c1cf80d10ac2053aab4ca9103d6290a0a7c0cd017e08140359569029e296c4ad8a3d13ea295c0f5814d1f6555a6036806b232643fc8c59009214a05a44a88a5306be1b343d29172829f160c06680bf040a01ac26384cd1ffa426c8bb80e502d2165c4a889651f0e053c0208805826220140395567aab225caab2c3db2371558e20283cb08b1558643188e50c79557e2f5878aaabb1a7c4b9554d80da01ac20a8333072518e631c875b23de034406680bf00d61b842b08fe322a63904529955b02ce3dcc2cb9149040a1304aa68a57029a27d252fc06b1fc238f40b4907e94a725dc4ad84b112c918e63ad91ef01a2033405f802d003a1b843718561094a25e4aad81e3040a553406880bf0ac201b40358fe322a6439c720914914a6130452a8a5b13ea297c52c86390eae0d74356856911ee238aaadc06b1fc639040b49082aab301b4aabc6690d95555637184a494a739048a991490982295437191f514a5554e3aa88cd247155468af954f81a202fc2b0554d80da01ac2058388aa97159caa4920723fd5526096923aaa8f1f9444e84c5096a002403a55458dd61bb43625543a4d6055aaa0c2db124954fe3e08262aa7b487c217553b823e04540d8553986660f3c1e2553785d2098a37bc6710ded54d606a80c5040954ce38686710d894cb617d932caa631434a97c46d09e154b63b187a8aa570b7c0709298aa5317548d65527814a54961e891b8aa47170c0be5311839a0bac9885521838604240ac551f80ca072c3ff551d88ea1ceaa8dc2e104d14bce0e1810902ca4bcaa8cc49d00b21a72a8bd4290ee133be67786fd1765545610185570cb9542e1ee81b327f2044c8d6537f8f661d243a587451a264dfc684861b2a294dfe3a4874b1a261d3461b950b07be105463b95170bf21e94338871d0e364dfaa8bc7b30e8a545638587a6aa27509c9bc537fa7f61bc426c829b26fe0eb2a85c74b0e8a1d2468987b30e161ea2a82c06b02ba00bc06c54fd87961e2aa79c7610f4d53b63a4876aa8db1eec8f0539f8e361c74a8553798be219729a3c763081653f2960c1d3293d485e1d290aea25719ac9c7946d0ddd4436274851ca2171e0c271851aa2130cc409b8356a20f17fc2e250d787ba028c16850bd87da10ba85cc08d01164e7a85ace1121c2130487150b38eba42be3dc8780a15309141ac5017a2323be415b912a929b28d455a894ca02b023404391cc929b253455d8ae0a0270afc76d4a7794ee1462775c7b926f13b6604680890bd6177a755c2e111cd2aee1eb87b90b6a1cf49ec4a77819602f42b04a25819602f4046808729e5285e75682bb202d27be046808b271e021c019801f13dd242e48588c30b09282637d8aba935b1ed43c5499d8bee) (q (ReplayFast.packedGroup 6 0x35d40358dcf00da385471e95ad1cbe19246fc81bd01da39843bf861b1af616fc06780cd028e05344f48a1315c6293c146828b1c62382416d842b041239241308423107a0ea40c4882102fa378a571c39b1c7927a66ba806b1b9e01b470a86b11c7a56b472f86491bf206f40768e610efe186c6bd85b90b2e39443a5876b122a244c42e91a7118e57042d4856f1cc201b470a8e3d13d20b6c1468e3093d301ac6e78e5f2b5a186c3588ae30f2a04f496689e895c701ac6e781471cbe56b430d86b12bd22b8c72f957d01da1e4429490a2aafb02140408e5b0bae378a851c06b1b9e06f40368e151c7a01844739299017620ac93c90a306a2382402882090f8d428e2df806b1b9e06f40bc81f31bc60f9c0c48345137935ee030893312fe25944c1874b25a2244c8d388c70f2a1e442d482e706be14a42b8927e9aeb56b435895e900da01ac6ba84cb099a13046bd87410b6217b4851918921ee3ff4324909b01ca05a40de897f12ca1d2c3b58913234e231c2d4856d12d6186c4c195dd0f29428e03586450cae19548aa8fff213a05a44bf95bd12c935ee26084cb08f2428c322864f0caa35ecaed50a380d600a400e95cd23123ff4324814121360d440728169037a428c8674f9181ca01ac26284cf1fc2455c0de93572146430a6bad5ad2bd21ac46ba86470c8a00b400e8f9126de56648a44f918d6256b4af48d750c8e19047c8957d0e8216c44b2897f0e961e2c1a7894f07a2255495fd2bf259555f6014801d2b124f740a050d1a106131483f4f95a12213148494d75805a00746ba90d1098a3e548bc936f8b2e55f28bcd1810cae42527cac6590caa3e52868c02d003a45e484e859709421964af24d759f2201ac014801d01ca35d48bc91551ffe165c0de814106a2428c8684d7581ca3e44036806b098a131c9b7864f0caa35d42d8859712ca24cc4bf91851fee452c87984b1095a1d2c2cf876b122636b46dd82db22630a348984d75ab7635d4aedd5890f1556ee016801d2afb5794250536f81ca01ac8c090072326165c0de935721aa428e95992fc9f2301ac0168029003a3e442cb84a50942050439f95650cb219543238f9502d23ffc26290069f2b428c262909c9f2301ac7c884c522f23fcc32495ba9f233e448c08ff50c9205a48494f918c8a195c7fb816921293e268a4864522953e0e1a7878a9ef719ac34e4d5b87ba2692501c91510ba4862358cf7b0d6236c45018f87099e3e2c7b8877f2b3a356c0358f252bd2033405f85bd12de164c0b48f3d2af64bd27bdc6b11b623e240358f250c9236de79e8a9182d225e2501c6b11f121914aa746b181a202fc35884c5098e280c7c9936f1f2d280e35895e91522553c26280cd017e01b40358f271ee63d5c4b781691e7e081421e839b1ef60d7c5014a918d62130426384c500d62a443228f730efe192479f80e52ad601b47ab806b1e4e2594499897f0962167c2d384ad0ed6244c6d68dbb05d20b9c7ca8f7b0842576a548c06b1f223ca47c186571e8255f45488d9f81a202fc2ae4a9181ca13cc28895c71d1523ae93589088d6336dcad6806d1b4a01ac6ce8dab01a219246d081bd0c8a36d4ace8a910a4a130c25e80ed0efe1ac4258859f0b4e23ac5678dbb00fe02140408d7f1b66367c2eb9530959f01b46d282db051a36a2475cdab0efe01b46d28209042236b46d188eb12261a54347876b159d36ee0de89249b5b084410787d28d6301b46d2806b1b3a01844a08aa12bde36b4173835f25324ab494b80170216043425d86b10d5a57b26d6cdad1b7557be35782e925324a5c25d801708d611a4956836106ba57b63b587d3122536b66d684210f4a2a8aaf5c5611b6957a631995acaacf12fc72a524992fe1dbc92487710e8a25dc36886d92acd579e3348698958b1b5c36c8ac4abcb00a400e81412bc71d0cab248a7914e2472af0c2db00c21fe43ff95410f86498c35886ad0216043413087d3028a244c3b5897ea06701ac03090331d3e3f643f98fd4a06703940b48903264640caaefc8ab107957761739324abb71e944c155d98ac23e4a366c85d06911b26366872f0d913d3e1458f4eabaf033405f8204abab0a347b455d39fbe05a483e55d1aba213342609156aba34514263914cab9f553cae6d1532b9713048a45357805a00749ab55c9802612eaae3c03f2b8b528c04955c38ee21f663ec91eaab831c8c38e85a8ab7f20340a955bd8e961dc43c5891512260d3c42e88c7129e0d1439185a8ab7705a484855b980d63ec40b38f3ca8af17cca2b55b78e8e1e42adac4e90ddd56ce0368e1505d20b9c73187a51c9156c6051851eab5f10f410255ad8f8216eaad5c2092a81569e1f39244ab3f119c26d54dd83865372acbc0cd005254948d65593819e033421a8424aaef0d3c1eb83a6aadf21741a1495792ae1dc2ab4c0cd017e0814ac5538d81264e34098555580fe021449f8d8f0a1a38faa01c9330ff51f0606680bf029e2aec3e0877f14c6500c1029555098a12f471d85972b1625e2aaac77f14be25e2a01c02d003a500c71e95552b31500e016801d098a12f4acf5195ab3238f27dcce3d09863912548cdb9098636c23e0c9792ad21f047dc814d13ea0e7cad18a909f7355a452b47c1a32a55a40668abb017e08140a7956d01d20344066806d00d63ed47db8fb11f4e18bc29286a70f82) (ReplayFast.packedGroup 6 0x13cc0358d9d1e4e131c28886571e5639c478b81c11c4e0a3478e4e2780d6367406e803f098e3cac0368f1b00c212bc1458f18889b388411b810b00d611342d1954f1e4d1136710810b046e14c40ab806d00d6389c2638e290efe553c7938f5703961134744850d1f1a119c1468f69010a38ce16d80e7098e01846a9929900de4a5caf084bb002a0974956444daa9e13cc71795d4888b11342224e2f81ba00fc0368f5700c212bc7a74e2981a202fcaec4e2781a202fcaf547d18fa21542710c237098a3666085806b1b3a35e62d18a9c846f055c1b0810b019a02fc6bc8d991f0e36c42678f8b046e18cc31a8f3d040a474cabd844f1b6f164c3c542379b62133c7c58e270efe01ac79281cb0a4e03a40368f5500c236dc7109299106e20fc11b86e50d420a2c13182091e9908de33d86951e9a010c104823724f6098419f8f3d06b60d7c1d3843d1ef136de6d8806b1e4a36dc2df8db1099e3e2c713877f00d63c940e5852701d20d842fc80611c524a64400883f11be18442dc85bb0bda163432c85dd1c5e06548da4e2f9b62133c7c5806b1e4a01b47aa802d003a25e492f814d1e9a08241304e2980fe020474281931e59389e0368f5505b60a347b24e2181a201fc0428e852a623e126ccc157005a00742cb84a1028b05143be85b89af3055c085954f0caa35e42cb95ba9af3193c1b086550f16195c319806b005a00747928f3d039635e425085b11b6201ac792816901ca01b47aa80cf00560f441ee83d707b607c415883a7105e4e6c7af4d7b819a00a41e891ac9af336c40358f2502d203940e5863309e61444742803f2731055e06880bf005a00740ab8d7b094213cc2888d791de236642b04dbb918a21941a44d999c7a037432b8a5f2b8d35e66bc81571af6553c32a95ba9af3055c08580d1017e01ac6bc4d7b82ae042c06880bf00d6165c7b88d799e3e168c6bc93031e7135e60358f1f1b5605a44b2415782ae165c6bacdab1ee213147b94157821601b403580611af214c46ba8f731c823f8c87384c70396168c8b093571b324314aad90830086039403987df112e20340ab8909001e005cac884ba9aeb042c6bc8d750bf213147dc8dab1b3235ec32e877b0b7135ee6bd95ba9af3042c7b88e3d22a6133c8ab8d9920fe18d46bc4d99805a007425081450cb235ee3bd85bc9af338f452f8f9120fd35d6016801d0b2617dc2504d55819e03343dd87b30849354e07382db11ce1fec3ef800500e535366bc84cb1ae52b8e106892495670b8494d4aa381ce01b48568ecf00860afca5188fe94570724992493d85b606f4030835f0856098449e9260924f249c96849fd8bde1282257c2db04120afc9758095095e1fbc41f82628d63033c01582b305621ac46c382b51b1527a63a692a524311ac615b82bf1c05190615d8e1c86c300b400e87410e7e1292085d5ad0d6200b400e8d750216191432786551c86397c1b08e6d097e4dbc72b436186c20a3471a43619aaa47ec06880bf0aba1dfc0368e191aaa033c030802b028a395c3c5834f074e0f740d583d106b63664158804b0fe638a20a2c5972bc9042e6ba95ad0d62042c0a283611cd2390c73684bd0efe395c2cb85b886c31ac4ad68d750216051432486410c8e0d8425e802d003a27f44f4936f1c7527f6036802d003a4dbc70949e98a4a00b400e89e90006001c9b789ff00d6018472c8dcd1bee1e2c3bf81bd01da289c170957725320d6c1c849e993fe27a43c5877f13fa289a4ffc029003a1d0c4ff4a27819e00acac4859707ba0f441588e2093d3355c4f48e5893fb289c14689fc944f14940778a270e863e0a513c20d05c2020c0358029003a05043a085970f1637340cd95771bc20d6ca5f49ff8e8205024fece2f1a9a27a62cb95da86c356b432386410d6235d40858145019e01b4030802b1aa6385c7208e6b0efe0d842cb8e550f160f741e8957703560ac41ad8d971c4e012c14687f31c6527560c4833307890d866a986470c82576a0a2c02d003a130c25f8e551cd2165c25086472bc9042e6ba95ad0d6200b400e8e5d1cbe191c08584c926de3942085c145021635d471e8e610efe56b472f86491bf203b432386b100da38540358dcf01a203342dc86312b6604f41b0894712fe2acc4f2814d0ada284c3b1954d146e4b2c191885b2552231c91c8adb13aa1bfc29487a91b760f7c10683ac93ab1c2c73143618e961dac48a891310ba231c2d4856d12d627540a692cb13fe28ac1aec7632a9905166ba8e3d1cc21dfc550810b1aea38f4730877f2b5a397c3248df901da1ac40368e1500d6373c06880cd00c227a41ad836106ba0d7c3b58e49122a246c42e88a509a618c44a089652b661e943d18e630a5227f44838465144e0d44704805104120512513c9d1074e4b2c2028a2693fb01b432f86ab0d9e2a6a4f4c6491bf203b40358dcf037a034406689e91c9218c40358dcf019a00a4ad987a50f4625044fe8e632a9a14a48d692ad0212378a4f4c6491bf203b4323806d1c2a01ac6e780cd00520f7c4f489fd2a5a1d8caa68a27235a378c49083ab0a46388c3758e5a93d303440668630821735d471e8e610efe56b472f86491bf203b40358dcf037a01b470a80610c3655f44f48aa115461d1c96889151226469c3ca879105ce0d7c29492ad25320054085810d107e241c355826893d3)))) (q (q (ReplayFast.packedGroup 6 0x1e1c9f48dfc928701fc16d80e1100124f61a7844d028a38f471d8df3097a195c720434f928618cc2268145021607041a78d4f1b5638f471d84bd08c23904327893d14f2363c0d58d4694f31fd406880bf01be012c2ae84f3012524f671e806b1b92168c29880d1019e228446f84bb0c2a1a84357878d0e2e391a1a7c943089a051408580cf00c200ac32085f1069e39446d88acf1cc21dfc49e8d93009629e41ee828d07a255dc71882b106b61fcc7114a79927a351c6c98e511cba140428f8a78927b01ac6e781e30bf2033c06681ab1a8e197472e87bb0f66149c076828b051a3824718820905b624f47248d5508460d6c1d48261107a20840cc94a71bc5351e32a878a959f132472e8655159e364c0d5878a959f132472e865500d6373c0678061005601fc06f804b0f1656241ee85b107a2066cabb82b11bc60d6c711810905c20834130883d0fda1f0c23d8092869f17c40858145089a250c1a786410f1619546bc8a2780d6373425e8dd293a3130cab34787ab3a36d2320c029003a1d0c3a081411a8d0d3e29881c1019e01ac030802b069e19046e68d9d1bae1dfc14583dd07a206acabb8dc1051a0ac46c0835b00a2371c3f98dc4869f1a9c25f8daf069e562451381ab07ae16c404182e11b220e9c06f8d988c83168c067802b0c821e1c1458d9b050e0f741e88e370562267c15b8e2a8f0f06ac1458db88c83168c2fc81e30f121e1432e8531003a2744320828d29c614243c381ab038201845678da91b6603ac042925a8f0f1e1c3c280cf017e007401582b30356549c6d18da905620ad46d349d19b72383434f834f07ba267c4e8822f152919064ff828d019e00ac7028d8d07ba0f444cf82b10c8127fe4ff83dd133d27fe1e886b0928711340a2810b00da01ac70a8e111b86369470985a3097a12fc70b8e1b0c9e19544a183dd051606ac14683d1133e1ac4707494380da352c3c5444d80da01ac2268943099613344ff90e31eaa3f2c87b8d6b21f61dfcaa78e9d0cae195483381690f1601b41ee828b03560a344a490ad1d9e0afc86e49ff92860114266844d02163c9c79986330c9e195c32a8f35038227fc0358fe11e4b039479149ff81ca18cc03589ff1e4640024ffc0e50caa193c319806b13fe3c8c79249ff8efe033c01589ff0f160f740d5828d07a2066cabb82b106b640ca79ac0cf00c200ac79e907f213e358c3bf878b07ba06ac14683d12aee3ae483a82b106b61fcc8374f33aa9e3c9e4a184cd099611340a2810b0bf201ac8a98f871ffa35348c581cb0efe0a348998e9d1e4e16ea796c35f12053c9e16d80e700d63ff406780cd27d2426c32e816912061eec3d9932506b610948b44f2382d23c6695980729d3b16542f885bc9c671f7c0394a91857e02524a1c44d028a45147bf8d73128638cc54893eb21212a460358a911fe538ce8bb84cf22f625de3bf85ba9287034405f8561028a11348a28f7f00d63fcc014801d0cae42440b4894312e625fc2d8910292e71b4436b86d912ee25cc334869692870514226806b1fe6195c84881690a8645148bd84d10efe22944bf891b0ee111360a2806b0982131478c8f27089a57347198fde889b3c6403884c7098a13040858531028a01b4035844d1fea43c48c181cb0b461dfc4a0828b051a250a226cf271e3213040a2806b0cae113479181691e75113679386550cae11342f78f1900de131c2608145021635e4279853100d63fe47d7806b00da3f244ff80610f1606ac146819b1d3a3f5c7ce807f05b649f2793cf19098a13040a2806b2b9e3c9c79681692a9e3fd2796c9ff019a02fcaa790930346069497a4f27aa9e3e0278cc14509821314263810b089a3c6478dc5a312c93c6606880bf00d63f7c6ae8ff51e463fe43bf897f0ac21dc42f78655122a217478c894f259652d44aa4f199aba3e0a226c4c50982051408580d1017e01ac22689650b463c62226c1450982131406880bf00d6113478cc55d1fe936661ad9280889b01c42268d990efe1314260810b0a62051403681cb0b462504145828d1b3e43c44a1d0cd225e08244a14e3382d238a632b907c9b3313140a280d1017e1574ae649439c6612acaa0444d898e1314260814501a202fc2ae9182846f556433483d70eca1a6412683a6828b00b400e81450942165c085823701a202fc035844d098a15746bc8f26889b007401681450942165c6cc823682af0b6c3578943124905160ab81450899389e3bf85b89c4301ac0e081cb1b7d05162cb8144889b042c11b853102ae0d8406780bf00da0184710844d0bde389c0e585a31c523c642638f931eb2141432b8f8f1e8602140b48d531ed61114525831c9e3313cc298806d00c236d46d28db90a0a1a9c6d9891108ce2264731c8ab09b938a6085823702ae38842268e270b4611e4368877f1c52135c452891b1c5f1dc45504e2982ae1dfc08582371c42113471385a3039614c4036828d1c5238bc288850d1eae3da47c6808508ce38ca717c06d00c23a2473c8e7d0a0a195c7438e75010a05a46a94e298a6213cc71381cb051a168c036806100fe037471485050cae0a2c7318f511e6e3d24717816925fa5644aa14e6381ba00fc03f806d00c2398c0b48d5300e63d143f082bf0fda0252731c06d00c23cd42578f329c5f018479b8f671e9205a4488933325f938a67178f689c4f) (q (ReplayFast.packedGroup 6 0x245e035806d1f9610f46b995d706b619240a981cb21f11ace074897f0da2078c020812505b606bc3ef87e10fce2034457883510b20a2c48b835b0e9a1dac48d891f11e2223c6b98d910d6610bc18646b3915e0b6c1048263126601ac030835f1b5e1acc332866129be08d408182bf1f3e064c74f4daf861a14a41f588e69b2301ac7e090cb02024fba6b9c0cf019a10f420e83a714570f44a2c491780d625449e2826107360e5c7e0801512b2253c9f7891692d7042c0a282cd1a9a1544304877f12fe1b4423c847b00da43dc89984d105b6039c452891b05161dac867874d2789182623d80cf019a01b40308d7302ce04044998a2b087a575c3248d91099e43dc899918905b6039c0d781cb0fbe49b4406881f11ce0d6c0aa8609083a05e44b5818920a136460b3806d00c243ec8c59137231a0b6c07481af03964ef2515cd7300da364487d918b226e45b416d80e91455364603684cf21ee44cc8b482db01ce28aa6b9c06b1ffa133c8004d4d859a05146a685511ac535363bf85bb028a042c16685511ae6059c6a686510cb21e2c223847d07ba471c4a486fd12b935ce03595a11ff9154606880bf260511ee2a8828d08f5358e6b184cb099a462a6b1d177099e45ea49fc2870d311546146844b2bae19442a8844b019e01ac01595d70cae19643c583d107ba0ac41438d63099e3ff48678f03127e446a6b1c06b2002434c88e8f07127f059c15d89488aa3112c146847b08fb4f6caeb447b86c235f42668d72859b0514085855120fe11f483a847b1b5e0b3449f8d911ac6034405f84cf2136351c2ad4daf817e0074052893f927e3646146909e88f701ac7d8810100da419c09295b900820184016801d1d7201fc06e8d910fde024c279828720be4bf410487e10f86499423d81312122160c2504d919d72037409295b91b21364e0e495dc88fb042c2a8907f08fa051249fc4cf099a426c2889090927b1ec43c5447d80d63ec408081252b7201b483381af0fbe20349f7908b0fc220d493287ed01ce01040988583127a426c6c99091099a11fc23e909f01263ae4145905f29be021449f85092131364e016801d094213cc28880931d7124f6036906701ce033c016801d0056150c26584cf1f2a427c9ab84a1094a417c279867b0412024c11a8eb905660ad428a906f056252141e881b08aa3042c0a2804100da01ac072816b127a364c6d780b5016e06f40df8fe11f963ff47ec84cb099e368c0d78ff320021f7c3f087e90efe22bc93288b90aa2160c0988015020a0984a7b897e8aa300b400e84a109e615426d7c145021605ac072804100da01ac70490f71ffa44cc0808daf035d38260a2810b02d603940208da31e3136ce2c181309b270514072810b008201ac6d98da31c12364c7f04e099b66368c0a284cf021603940208d931c11368e3198da29c1301ac14690009b6724f40a2810b00d63ff40de810102d6039402080731b5f3c8c3f0863324ca04c42c185b49b4f164c2504da58bd2146a6c9c1bd1e45357e0de8f24927b034406780cd017e01ac49e81bd037606fc0e08fe11f3e3fac7ff8d5f1af610d41dc84230c3615826afc93d037a01ac0e08fff1abe190caa7493d81a202fc49e85609b2301049a84d6ba5ca06ba49ec145021605ac07280411aa224f26a3c64f1a8d35469a8882e927b18cc0a2810b02d603940f841458216033c05f8d511c7a35ac49e8df9028a369472e864f1b22037c0758d931c62351c22293ac9b23193c319806b1b9e05946a88d911a8d3696319806b1b9e06f4080816502aa204441780ed03e1368e31a95ac952b037c049493d80d6373c0808d5101a202fc49e95d72af6113c54a8e5d2372156a54ad5d700d6373c21e8e49039201b470a844b1c620b6c1af80ef152a4ab4490807f1bc6064c6c94a958a8e2af249ec06b1b9e040431982010cae192472e8e5f039624f44a08aa11b4638c41468e610db21b5c54a8a9b050e579a6d1c06b1b9e072c293806d1c2a033c066806105b603bc956880106b60d7c46f8e490c2a1e342124da1832a1e2a6cec131100e208a4fec02d003a17b44fe4d6b9ad639740a2810b00d6373c6a88979029a05940a58df90ca219643248e5f0a4e1e2c0368e15019e018401581a707a20f746c982b100fe038c95a8e22927b39743248e5f0a4e1964328806d1c2a35440678061005a0074015877f0b6224f4250878b09e6069c1e883dd1b260ac403f804701c6024c7118d979d561faa6c8c06b1b9e06f4080806d1c2a033c066806103e220bc4168811104224349f7835b1c9210d420e83a907724d2c6f14d6b828a01ac6e7810b0cae37e46aac16512f1352e02380df27192b3e34b88a78e6a16620a2c10b028a38f2320c76b114e134a0a2c06b1b9e033405f85bb0f82553c72e81452af237e20a2c1650c6a25ba085c0d1017e042c2b08144889b1a9c16d80eb281e12ec00980192a81051622681450c8238f471d84bd1c8119060a2844d0c8224f24ffcdf71bfa12f46fc493d8f0e394472e84c91cc11e1e4e88e59097a39aa320c10b12ed0d3e6cb84bd1b21042e226814502160d3c49e86410be21e1c6fc93e91b611e1e2f886410f0e36bc9f48df68f0f12fc3c386571c0227fc53cc28d1be127fe03587870cae36fc2d18da1097e380432a85f10c821e2c14581ab13fd1e1e25e85f10c82) (ReplayFast.packedGroup 6 0x514035825b1b9213142a8955084b7042c092814f2b16051406680bf02ce10c412d85a31c8619242a2c205157616ea218c10b024a053cac581451c7612f42a88e4084b718240a7810b02ce353c092958b028a154472085250862381c12d956913fa19643248e430396151427995550f1601b470880cf00c200ac0d383dd07a2363c15880e30126365c70f45458c9219644fe8d4f01a2033c016801d005612842c68a6f0f16069c0ca83dd07a2363c2ee899f056213e427882bb1c49096e016801d122e1514250859304b5245e0a7810b024a0804ac545458bee096a218c14f0216059c2a28d8f00fe18240368e11024a562c0f1814500c200b400e852509863ee4071869526ae128c27989172ad219242d88e4314862a8404981cb0ee21fac48f88e7111e0b6c1738430922f053c08581671f721a549ab8593029e042c0b38d4f024a562c12d801d00561964a36945104ad096e036814f0216059c7088d4f024a562c035957b04b61e2a2a2c06d029e042c0b38e111a9e0494ac580cd017e01ac2a2460980da053c08581671c22353c092958b019a02fc0358047009e363c71d854582ee069c3c58659040a096e22183891c720d7c506414f828a042c035814f1b9204042a28e410a4a3ee448b81cb0b4635bc7168d4d1ae613cc304814f021601ac6e481010a8a39040a28525097a38ec48b81cb0b4635bc7168d6d101e49943f6825b1f7201b47088d4f019e02fc0308d9126ae381c10487c308ce38fc285850d0892363c07193b1012936460358dc9020236ca6b9c14f021601ac6e481010a8a39040a284bd1c7635b440792651f7200b400e84a10946160c34a8e07009a04c2304cd6d101e49940a781450a8a390425e8e3b021601ac6e481010006555427986089adf01ac6e4806d1c220b6c0779402922f096c0a789169adb096c0a78145021601ac6e4810112d6245e72186492b59096e0a785451c823ee40a28525021601ac6e4810100c237cc49981bd01da368c48b8811121a05542549375126601ac6e4810100da384403082db04b638b43e38d4d809a0a24703491780d637240de880b905e07c22a2c0d1017e1584035814f1b9205144b285a30c8a390a23dc0d1017e4a8a0a7c14501a202fc26284c7029e0374072847b2ba2458477c90870a22145632b855a88f7053c07280e701ba051426284c10a2a449c8908ee908f641c228ac14f01ca03740a284c101a202fc28a855d0ac215142888e288a8b195c75b4515828a1314ae6814f01ba3bd40bb810b00d63f8c08080e521a201b48738d6f0082033c05f8289218a0824166844901460c72166c0bf005a007425180a50c1219ec159880b107208d20bbc02d003a14546d3414f821601040398145098e131406880bf0fbe22440bb95d122c2053c32b855b09e614148ae852b08ce13720bbc7e102ee0b3448b810b028a13140358fe3020249943f68041005a00742a284f30a1a024c77a491782160514262806b1fc6040403690e70fc249943ef804122b6021423394df218a36cc9ab42cd82ee15440a7c14f021601ac49987df101a1f840a284c5008201b403090831fc6439c48681bd0202055425484ad059a1f0a0a7c10b00d61f843f68145098a010406880bf1a9a156c4b784f30a2235b448b85f9029e47c49244d6d9f562a5474c4d4d8fca20c403586330c8a245c7d58fe5154707040f84917821624cc3ef880d028a040448b908512d7072c49cc5a302a9245e08581010fbe20343f08041028a01b40308909121a06f425485a3095a1f0c87482cd84b6239a0bbc7df101a051426284c1021601ac8a48fdf020205dc32b8f8920fa168c4844177828a1304262954f2291051606880bf028a0b340bb89172b3224e248bc14502ee0b3406880bf122e455c2678939a606454a48bc10b00d605dc7f0814502ce0b34020855122a603a47198177028a042c0358fe102ce0404166855122a603a449c864922aa072c293891707be19643288d6d03c620340a9835b12d652d4a62496b80da438c030802b06020b6c473808300fe02048888ef120760a3c1649484927305dc0a2810b00d63f840b3810100820b342a8915301d224e42c18804927300b400e84a50dc616ca48bc06b1fc201b48718061071244f4173835f127249fa413c5f92b591826016801d0a8b36cc250447b86c2034400e92fb0a22538a0bbcd4d02160514166847b0082049403585510c121dfc145854502ce01c47ec8fc1122e3fac4138e9f02ee064c0818f9e904f01ac03681671f960104119c2bf04120b6c94486b308521fbc41b883f0466098419f835b074d05de035806d1f960b6c1b085511ffa02fc030801d032605dc7cf882724f202040e288590176148c1858ffb05661434052417780d601b47e582db01a2033c030802b03263e7c04081c5274a05e40bb8fd50b7e0ea4a9882b11ff60acc291925d085211f248bc06b00da3f2c1458fc104120b6c3bf8361087a35cc1ad8261107a1fb4359847d1d3d1ace15f80908a8b051408582cd08f635342a8860905161dfc020812500d625ac07480730fbe20342a286b31fb204049f794c1225a575c6b9864906b644d40e581528a8b1544304828b0efe11ec020812500da01ac7e590dd020201ac0368fcb01d224cc03080730fbe203448b90ef05ba072447385450a462574551850d21e9))) (q (ReplayFast.packedGroup 6 0x16ec26bc77f0f0e150c2a887dd097e37da12dc14504b60b32218c5f50b310b3635885ba84b708dc0a7814504b625fc3bf878712ca19142d18e57097e39b212dc237028a042c092806d0ed225cc4b28a530b72168c2d385ed0b321dac398873512261b3c8d386ff0f221c2c4c142378a16053c11b877f0216051412d8943126a1b4423c82cd09ae229448d9248859b042c0a2814f04b608dc4a1893500da0b3423d828d086225943228d9f0b4613cc83590791d7e039c6a64431821605140a7825b046e250c49a877f0861250e0a782370efe096c0a2810b0aa20a2c4a181670862059c4998041020201b432489650952168c87e90d529be1f7c0d7828d2271250e0a782370aa21dfc368825b08f2051426b88a51236250c3248e690b4638ba4a1c3610efe16f4227957b1b6d25062b48584926b0d84080812501a202fc036806102ce37bc6fe847b051a36146f8804729ae20e42ad84f3154120e60368def05b601fc03086331a8e1914aba81cb0a62168c4a192ad11be0d6c1af86151bea1e34ac9423784b6053c0a2810b024a034405f806d0a1625e40b387dd126a20e411b89411bde37f43538adb158a125c2ad86451536168caba494180da154470b86a715a908de0b3823701a202fc4a0844f2ae508de0b389351072164c1b0802d003a1e2c4ae8237094525761b08167126a164c3c5883902020494036938b0d420d843b087650b76564c4ae84472aca0e9a4aec06d1bde37f46fa85050c8a07241af8dfb27fe55d249ac361005a007425284a112ba24d4aac87790b7125763be85bd1283195432c8dfc926b01b43ee89350d4e385c2a88dee926b2a1409689dc907316c46bc87c08fbb39ac2a88e00886325bc924843112391ac678d87c08a17355408544af8ad251821c8c7dd0f21096e0858d55028a13140a7825b072225dcad2439186c200b400e957b089e0e446db84a087230d848dc425b84b6051426184c506c2053c08589fd0722196428584af1b35142e1b0828b0efe1494036878b051a111c23e83dd07b60f440ca8d891b0e36341d386b11b06013410480ef05b60d6c49a94be895f080423e439193fa14942628361017e01b4016801d1bde56946c2828d1be203bc16d83910946029433d869505660f746f6878b009a082432382351bfe20e42d189412a3d0e4626295a5072201346d34391898a36142868dfb08ce01b46f795a50efe150c080839123ee38321c8c08500da37bc1468df105b601b46f780610dca1a841458e091bd9096e0a284c50a86042c080814f011e011c071850b04b612bc4d295a51bf613e48e6806d1bde0184016801d0946257434a8ded072229e24d2c02d003a19244d284a31b421b7c54e84b115a9368626184c51cce565427c85a314dd26960478543239912be2c98361095e55ec4cac44f0f1512be2c984c5005a00744d284a3095e26524d2c08f0a86146a12dc10b028a053c2858593008e13141b0825b134a13cc6d0957b2b4a0a346f48df09b43038c262878b089e5694146828b1be201b46f7808f00c237b416a8da09bd31314ad2806d1bde038c030897915430e446d349a584b600b40858145029e142c2c98047098a0d84080801d094612bc3c58995089f113caeb4995803a00b4251808f2b4a1a541468ded05aa37c415f89a50a922652257c67b00fe1314036957b1bde569434a828d1bda37c410482db057e08d441988af29be12ac131425b821605140a7850b01c6011c03f84c30a4a13141b0810101a201b4030802d0c6616c412d95a51c361924aca81cb0b462a84af78e6f1bd213c42df86eb0c2238ac46d82e10175096e0858145029e142c2d8858d0b26038c02384c506c20404036806104b60a2c32c8649095e13cc8da8de9051a168c71a8e191c160f746d0c2bf07222522257c02d01a20d842788da10bb9096e0858145029e142c01680d10b26131412d84f11c26042c0478543024a19742eb81ac84b713142858593011e150c1b08e130cba096c2eb95968723082416d8a91095e1fbc0a483909c27191c6bc8dfe8a17011c713850a9bd313cc32c8649236a111c0ca956501260e9c3f7835b102254840ac81cb1bd1142e1b084c5005a023c709801d0942142c70a84f301c601fc2618525019e01b4030802b2b4a386c32c8649236a56540e583dd07a2024c15887eb1d5638aa70ac5bd0efe1df4ad2957b0f15384e016801d0942150c2fb802d003a146c2504e0f8fae1dc2706c02d003a12842798525020201846fd95a5010a119c9ab8ded009a082400d88b109b9382610493e69b6719146d7c5bf0c5124fe146893e9b4f0a2c6f64d97876e479a6c8c1bd01d61fea6b9c08100fe020c067802b1ae6360c6c583bb07ba0ac26b9c081010a00740ce94e30a1237926b7c35b290d35b639f946c9a9f37dc25f828d1c0135360d787e10fda01040494a43837a0404938896b22624612506c1bd01ca04040d782db0fbe4ac440688af121212c4256940c859b130426284c70082040403680611f2a41a485282cd1d7a01fc06e828b20c2082450692fd09525262166c2cd05164182166c06d20d201040308209059a143414690a120ee02142339499035d2836104807f01ba4bf43ef880d115e537c0aa84ab016a098a48bc1bd01ca010479146098b021cea218c8e50c7d096e09281ac829f042c092814f2b16) (q (ReplayFast.packedGroup 6 0x29ce2fb95b093df17bc4f74a6f83a20572529c1dd2659290e1f69224944f07849ac490d80ca243247fc0dd11fd250e3da8942926b0cb449a444f83b6113a506c2f71b2d27fe3d8921493fb0bd48db49dd80aa095a4dac979146126963578550933f06242ef49958312260e2ee8739079125e60408083283125de2a082f901b125ce100937892df062422249458dc625124b2c3330715257637095a292931d443c84945874a568a4a1c40b2a5924d61e683c2926747bc13248398e6e1b2a3eec1692bb91e7607385508f0f1ce41c7472582d6010497346b3856a4d122a8d1ef2a7d144e106951a8a171ecc3d544d78eaa1d2c3a88d42895313146b1447d8eca19a4362447b99aa29cc6684233807e08ca227c1212a51113610482e704c111162bb85dc86c319d401d434f8e8e495c3c8425b88c613d426d4237884e10941e583c884670374a508072842304842ec91ac83e714f42eb862c835f19dc27386ee82ef084c13c415785520b3a0a7c661028b1b4caf6410b8d5e54da068c06b046e053c0a2815703e6042c0688d491b7e1544227825b1ba656a46db91d281a301ac06880bf005a007426084c5046605dc2ad825b1f6612842278db682ef034405f8561098213142fb823300d626547d9410b83e6055c0358237029e0514085806d0422010426284c702d60d3c27981772a9e3f348048ea3051a2a546b58fda82ef0d3c0d781770a26096a0d7c0d1017e158427984c1046605ac07284c7098a01ac06880cd00da018412d8fcd20121434146878b200a3f6c042852b08ce0b6c0d787df1122239c26d81bf038216fc7f690070f3a18b21a7c16b01ca131c262804100d6034405f806d005a00742ad825b1f9a4024251867b0d2a0a347e18fdb04124bf43f087ed106a1acc11a93671d450b362fb81b6842308dc03581572a9e374c6d18abc83e7055c11b814501a202fc0f984790982158451341f3829e055cabd806b046e051408580d1017e07cc6df8dcd0422374c2ad847b09e614146c08dd1008e14ac2338a950fd60b2e44884dc842308dc035806d1b86053c0a2810b0a4a56a4076828b1b820134104828d1b8e0b6c1088d8107ba12a2108cda3057e356a0f9d57b00d6049402084c5098e553c804828b1f863eccab580e525fa1f7c3f087ed08fa22bc035806d1f9a082416d826309561acc751819d1f42020408194de82af08dc0a781450216055c0f984c10422351c119c06b06c23572108c4c7098201043228657019e0334036806b042202d4055823302d606ec0df81c120163e8c7f78fcf05160ee421a841d1f8a0d6c9e24233815601ac0368faf1f4e3edc23d877f051a0a2c7488fa904663e92108c4c709820104322865700d601b403082111f5e3e9c7db8fb508f60a342988e911f5201fc06e82db0ff21fb414586b31f4908460b580e5008218cc78c41f382ae191432b806b046e05140858d491baa38846a382111ae607cc6c042118a6201ac00e847b29c606746e684f30a1236f42308dd10206170c26d927302f107ce035823702ae35240a2814f1a8e195c3228dd51c4214c46df864f0c66042c02380df0596375c1ee823700d601b46e181450d4e14c46a4814f019e02fc0f98dc12b56371c222831c83e708dc035806d1b8605143538531029e01841438dc7089a0b6caa085a10b3602ec940832904221c9441887db03e610ac1b342cb80d601b46e18061051a371c16d87f90fda1acc1458dc082af01ac11b82cd1ba6053c0a2825b06c227f4ad4828d1b8e01b46e1828b1b8208240ab878b07ba08dc166814504b60d844fe806b1ba6130c0a795a90efe042c1468dc700da370c1458dc10412055c3c582cb009a03bc16d852500c212a46c082bf136a25241a7899e89530b2c05f806b00c200740ce80a51b7a14340d381031ba236fc23381bb0f890b2e067806b0056020c03f80811b8a36046de82cb07760ac20abc0ef0a4a01ac0368dc30cb21ecc3238dd51c42055c35089452a81055e035806d1b860344067871702ae37621a7c2db096212a43a5954104c61dac41e8913123a1f0c463881d020e05bc0e085aa859b051411b825b00d6053c08581250082131426390090efe0b347d9956b01ca08dc0a284c700d61314804814f12fe0d3c23ec28d1fb50d3e499823700d60514262806d1f9a131c804810b0082053c03082db035e1f7c14588af1f8608249e282630e9a12ac356876b0f7e24540838105120d0b363bf806b13fa0d8414586591f860a347ed80e700d601b47e6878b088e11f41198ea284b701ac51384c1098a3fd211bc145046e096c26084c5069e0b342858f950c92135c8bc42cd828a096c085816705990d3e2a880d1017e0d3c2b046b18be616621a7c10b04b6059c4998145098e130411b814f00da01843198645069e039426b90f3141a290a26bc10b04b6059c78d8144869f01b4030909520ca425c0e585310b460a346a9907284b708dc0858101029e0514092825b02ca1ac426b85b90e8217b42cc85770f0e27fc3248839097a395c2d187dd151a12f4068802d14de13c472984f90b860d3c0c98de090731924068802d1cd239542d18a8d0fba29bc2788e650b8613ec6f38193069d1f7632c878b238e111c23e478781a200b432b86550c8a37fc6a785a31be22a343c58d7b1bb6170c6fd84f10a123614a6b88388d63) (ReplayFast.packedGroup 6 0x19cc1b052578cea495a0a1c8c7234e15b430585ab0f2a050cac753f183120f129f7c60b200d4fa63a8814d14864b3e96785aaa00f245448988d3234e401c2e353e78476092c01d53e586421d4c47b52358bfe48d49109224a7b722443f54fdb8e9a3f6a849c759029a424a9e8c487090632e2849d0930b8d23261a288c90b55184605d88db0c214f263a8856d0c1652cc3ca4a958c162a549108a4299c3182c670538d8f62360c9c68628a77b027c16653b9864204b41a24d27a166349a9d8c17103614eb6a3c8794a1670e9485953a5a9ca46629cfc5ff0c0234229cdd2e30bf607aca725399948648747c84b2b8bfe18045955397a446520c1a2538d8f6227fc2a08d82a703008c01a8140a6e304f40db5093a12616aa9b7c53d0c514d9e2fa81892a054d660c49136a6af17ec31d5351825a54229a2c1b103664cb60298140a64b04b46c252fb825a3f5a97ac0c50c5d46ae8d5876ea5d31d2ca0a52e58f6a18a43d652b5823a057a959c7610f51157e06a855ea547424c8cc4a6381a2298a94dc5f907be3c92945d2412513015c0da51ff8ada17ec8ff527d879251bc1e252738dc6485a7d1c12d1f4549c618283030175499e23f91eaa4c3246c47886b4a19705c4865525f825a2a2a92bc26f0d9549462fc87aaa49f0c841b3524b83d610ca924c74d24a225028f8d1f10edd49060d881b501e2029291fc0230072128291ec73f0cd2524a91ac56929e148ce249869ca457096490dc3210e9a0d9290ac6af2a81484629e862e92b703444ad40278112009c89951efa25a0f0a8e9c6012a9546de0ae8388a2f319bc11e869ca2bb14f429f8f9c97c718042ff8be2a273115c1438458a26f0f4487d83c5226b074c0d85133878a0f1c045912ca263022404583c6a25f02f40638205279144b619c833b0075447604480870369446e3378224a21b1d343a58c14a20708140d950fd880a115a87dc1b1036a03c410250f98a3a03d42b050f78dd21cea87ac13124ce07c2879c7b5080a1eaa4e0c747138143c62a48cc8a1df07f422c50d38aca1c8c86948e991d21e4a4a4c60b1291437630595b6a1ab1cfca9250d3a46a1662867c1710b953d3e2b68f4ea19b1b843c050b38dc242ca865c1e3036142b619984150789428e1998415078537d62b48df4a1430b047c850998dc6568a464c85d1191424e46588d49f3b1ec47ce4f3b8bfe3cea845c3ed258d41e62f9809f0932147a83bc5490c6d342e3058d0aa0eb1cdc1e1507380b6128a834c66f047a1a62832c4b120c305347f0505f81d656aa828c5e70aee40ce02e900b80b21662803d24502e2510a802c73d06661d7c39d47d78fae1db27fdd1f125a13fe61f693809f430c047d04ff58bee492a7aacf550ed53fce09685869fd701742524fdb8642241c91f4f8184ea3e027ecc12d1af13f5ea84858a9fab18043c84fcf8ebe0e741c548ef91de244a7e6c1e328413f2e19087570fa53f2634f8699093650f27e2c3df24793f0e7c882c108593f061998fb98eca0e3a70bc5671c2e48627d7c22f1eaf3d5c8d14f8987a206247c44fa3aa1255227d0c1e308653e7e1cf87809f3b1d6c3d34f95845e3e461908342932b17ac1e889949f1b11cca8e4f898bba3e16395878a9f070f2c19983ff07893e063b289649ef30c041674f6b8da653b26bcd39f1af13da611383429ecf15fc0c685dc9ecb10543b187aa9ebf18049154f59890e47aa6cdc46d1b35296e0688a5a9eaf0c849204f55922a234c8cc4dc387aa370a7a8c13500753d3e30585c49e9b1b645ec4f4581aa10922b1c63b0ac61daa79dc6011a0d3ce62f98499286d3cd643a874728253cce1ea8eea9e4f0f84a5b4f258f62360a791c0d114d529a60688a689e37034451e4f1987da52da781c2c9058a0a3a75fccdb1a821b5469e4ebd85ee3aae0ec84229d4705c4a0c4e9f806e00940a04e9d806a46b2748c7230b9539be39e94a89c6f4ba43b74e35825a494a718c723068538be3a983ed0f2538ae2fb8915123a22f447294329c531ed43d34e27a4364e1a712c3e725a2483c9c34e238ec21b3a710c223042a1a6270dc31f0715386690e87929c2b19a470a4d798ede245442e88bd1af1385ea8385869c2b1b7c3624e13844e383692087709c171dfc6f94e098eba1b126fdd12720e218d489445858ad21614a084df5a20e161690885849bdf17fc4934deda90610ca6f4c0ef2629376e393878a9bb30c6416a4dcd81a608126e2d41924364b126e1c31505a9370636f86989b6f017428f4a039406468a6d3c8c510ca48626d1c49b1b43094c34e4d9f839e03626cdc2490d39365e439919c938f03444e34d8984921a626c2cdbb0b15360e3ad87aa9b030c5c16a4d7b87e24af496c87929af348cc2c34d738be2542a6b5c753249d357602e925e9ab7037c9cb4d5584964dc2427c0e1109d353e0e293d08ffb07143fe47f380ce1fca6a6c0e92a8d352603f952a9a87019ca6c436b81d20daa56dc1cb27fd0ff617183fc95ab14cc9f844a98a8612a2548c0f727c901260248a9093a3131c4e84ac5838e548a55ec5e922192a8636994ba953b0bc4a674a9b83aa538254ac56d28c92a3607193b8950b03b4945492981d624a2491c52b124524661728918922301a4488490f82d6243a4cfc5eb133d25be2f3896e84b7148c12d41f383b607ca53cc0471529))))) (q (q (q (ReplayFast.packedGroup 6 0x33405f806b040a293caba81eb1e82059c7da4a6b94b629acad6564f8ea24834963564d86660e3ab25c6392aa1592648f888f123a23940f6863d2c8f03bc2194571820215c42d555819fca5604721564583d642129acc5eb26b1590e1e883c4ac8313643774a6994d258fe3b485baac7b0f7c926563b90e658c2b1cc7690b6d58de2749406ac6b17ac8fd4587821a04042c356338e4e557ab18c323075d295e0688a56ac5f159c2d4562d8bd63baab15c4c1230529ae0688a6a94d3296c0688a690f821d6c535ca570c0229aab14c165085d589e0b381651c01589639b872f071d588e19187d2ac4338443578e3ca7db010ca6f93ecac3f179c3c55499a93201dab0ec5a31a99586e19383e106c95866036806b0eca575c39b8392a8370f3ca0d5617a83e0aa483a47cf84121f3c22643fd838a0ff2b09c1652c2543f63da90fcac2b028ca5454618bd651824b9c7bb12e5055e1e78156809303840244d838f62360a5e1c5eb178555e61e69578ab230444537548180ce564293fc06524fd4a561eb9480a3cf1abc297929504cd0b1e16391e704ae0be4a235613837a55ca9fac4cb008a01d2420c8410fca01cc00382629a9b05a46a684c523ba242400b800527e937b66f692caac230c6418880d8ac031ecc2f29600a6a3552419193509b071d6c3d382ff1b05583e1ee93fea8e70f64a39560d87b21e2ab05c05b0941582607c92baac0f080cb015429a8521db2a38c7b328e1581617994caac07103c20680d8ac03186c32e50fd879643f2affc5ff2449376604b8dd8abfb1bc44fe86cea20702240439102abf7021c046851cabf30e3413e83929b37022404380bd018e366aafbc7310e66048aafac4970d2d009e1e880890116031c06493a3004d57ce33495f18eca09d436555ef8cda125434b4dc782d605946e355ed8cde08f41368335044957ae39b872f071957a61368224abcb20843f055e18d861ceaaedc3d704024fe257bc3e715ed57660f08422abaf1d94365554ba25a552aa8dc49d2a3557562bb857b23595746a1c81d303b206caaa5c5f52a9600eaae7c0c31b9957360e791acab8f06dc0d981132955570602d8140ab7b0cdc8d64c8f991e32d2addc1d3035956e601d818522652eee04491ad019a00ea26bc4d7177538661f38e1925890dee1bd873aab1b432477c82bb2231561eac38df32b1a36aaad9c2b5085956c624a85790b3156a615a9386ab4b022404583c8ab431e140db5013a20a404c8584e9d9d3a0ac2881c0bd018e440a441c08d1105567631681f32b2f07841e24b5b87da0f9c5ad55938bbe563e29c862e97830f845e0558b8e621b2a5e1c1871785562631785deaafb0bb417986f08abf03042af50bf83ae0572776d11f1dda0afc85f557b80ba1a5aabcc32d06a955de0ec91ac910711b401d47078e0e2214441557382020552ab4c47309e1559e1c7838b2acb07740ae4add8cd62b72887d10f1c3e1304888485f90be0d0aa06c0c12819556e43989070b820ebaaacd2110bc155560bf81b103a2048aa29c75328a553762d194dc991f323c1f08c54aaa30f9c217554f89de511a868d0d11be54c767c8931d28a555360c185dcaa9704d40c29136a9eb1d1ca7a923098431d94a91873a981b30346104bfd87ce2ff2aa3c04100e9550e1c79541823a1ceaa9fc0c30182108aa9bc4c3099e38f2a95c133007554a619783310075546e1ed84952a35548e19a9522a677015c99d4add95ba1bc2a91c3370075547629c855aa3571d1c8d543918e8e0e426a9c0671aa5546e09e950a98cb43a472191291fca240c8424c2198ca0fc461052d987ce1e5496c83b0aa1744241ab832f0075542609e8358aa0704b43a49252a9e315b43059238a9db17e41a754e581462672a70c739071530061f383ed180153661f383aca9af0f845854b2b96562cdc3058b2c967f2cfca67c5fb166930361f683e7181953160c185e0a983336c2a48cf2a97f21ac49654bb8ebe52d208ac115022e1cea7afc12d1ebd52d619b838aa967075431754a98bee1472a51d1ad035952862f585da9c4f4b141f38e26a8f30c8c1908c049b3708140d64d73aa1e4b4256ec66b0dea14fc1248adc8ffb08343fe4d15a84e036404b8d72978715fc2ee4bbb8e92345256ec3dd0d320b3c36f865293072eec1f88bc2805b0f7433582a90de200b456e81890bd6260c1e382ff0f4a07849d14add95ba366a91acbdf0a922f62791c3ed24692b7615483dd01460924169402d8cd60aa437886f50a7e02341ee9479005a1ccca5081890bd6260c1e38f3323a23c8c56e54a19b361cfca4982a90cd61bd4378853f28f200b4399808d07ba028c2fb8da321ae139c16991e3225a194caac86950ac2147a791d4790dfe0f7439f81890bd6260c1e391e30bf247449c495590da20d3c7914d9b855219ac37a86f10a7e366c27844038802100aa49c5f128d900b604683dd23ca0f0c0c081890802036401684f121aa110486b547987ba025c18c82d0a82b00bca0a546f8e8e1d2c68c54658e8e1d34629546183121782a2cc0c301821092a21c5f107a24d3aa1ec6d51a7d050e3a88142a3fb182c8fe54378f765142a19c2f1084950861f6842ca3fb15b48fe5415803e050488e4d278daa349a849c56d212550360628630a8070f449ffc5f11cdd2e462ab855501b119ce37c8b9086c3) (q (ReplayFast.packedGroup 6 0x59f631785e50bc159ee85c80c901961c5c046808b0de559e641488b109bd59de046808b0de959d62cb84a4a6631d9499854fb810e022cb39894d07aa53eab39c08b01123872a0bc3d5282d4cc613a86cb0e6e0e2a1a3c08b01120e6c1a38e1d87960f1a701c91126622b126c5cd8b1c060afc70e55ad8ec219c4ad64ad9a1722b6453386d5159959c601c80370679229e2f98497114e513ab37c3cf058a0bc41e481d901b1138624884e50a390c461889611172213848e6566d8cd600dc154833b283e4e3c8f2853f031a13c26d0c49d1b4159ae3378241289d59a61ec8245059d599e17f86f0accb14fc9b9566389c61bbab30c73d0e8216e2b2fc53f0bb555be476956f0e421a3ab2ec5d72391083e104820f068509961048264a54b1d349528f90a01f142407a900e99cf34bc37c8ce6acb719847e5565981ee0b529fac0e927e9595e10a8954acab1d34a144b3f81e606da595cb2b167e2d12b29c6710de159469a39583128559268758fe706be450ab22c3a5282d58b6338870b0de13de61f0919d085a0a6c7bc53d98e820f749ec561f88360572b02c7b507aa102ca0b55b7880a1152ad6c70b0d894df6011937cab2f039c97e55838a8258127cfc75f1f3d55d6274899eaae30e9c148556d83b6565aa75c7610e161b1aa70c06300ca01a46e7402b807200c4015802307a247ba183c30725f952663a0961ea8d73e749d089fea7db17fcadb51f38e9617ec8f952cf8ea24b3c3ca53e1808e037c04886fd14f143d608081bd21e948268f5856724114f061f8832707594e5608981170bb94e2e1cb93bea05f022c17c9608995f1cc4a704c61810602048174c1d995e31841f88c1c934b14cc4d2537781ba01da98ec1bf01da2002964d19d07c24b22987c7b52c061eaa980c86b11960d9c85ec7230b592b4631c90bc93cf4e2c38b49b795a226dc11789e6a5ab010c03a41558066128a084c10902a94a161eb93fea4eb0f5c0d95251a9ce0ac2906c53d0bae54ba85fcfa702b9425629e952ea0df119c2e184dea0d71a544fa5067a9ce47e2183d301060d403e29b855c9aa335440fa4fb5807e01d27d3c0c101aa157278dc0211e353e9619383ae9b8f2d649658b769b53077c0b044b38966371c6d44f3d80ba00ec24a89f49e53020c0408ea89e3b1a4c4fa4f1b806e128a75cc039006e0cf4994422384461bca71bc1bd1bfe4b540a94dff82ca39fa6e0c5050ab91fd644a87f49b7f19a436e86989b5b43ec0e881b094d7046485f4a69a81e12dc52fc01314b700644924a598a6a14a431b47098a6a1c2252bc06500ce0da252ac8110f8e15bcab94a4f8bca186c2ee4a3d8222057a51bc12d2ae1287617e81769433089c7ab4a138a46153a4fac05d04ad0d4e1d1824d13ea0d4c3c293c10d3127d639b869893e30f341ab49e5827a52224e3d4eb0f29270e29e84f0937b183405d49b98ac2138c28e49ad862a055a4bfc66b1b81256e27785da92b3466c148495580ba220a4a8c50928d51f663ec9230929f1d4c98e49478d5e1a948ab479d85b61e7249dc753241a489249bc1cf011203e4942490d83524f82413c0ef0a9d206e0e992748f83018c987463d82f2579403a460381160bd406c45a78a56119c25a45a5820606ec0bc42238562088c37745a1888610e43c5459f83964dda259c16b02d23c72235c66b0de11116b1d888886bb179c22243258f6a051e1eb80cd8e824f6200eca57003a29ac2dd89c712b605343d88a690f8217e43d583df14b617ec3ac80d106420d9c434886b10e622f4445954914aa29642f385770bba05c4b188a1d21e6488c51e40b387ae58b2053c3df24a101860738076803b209c0688a6b003a4d1c4fa401d81a255b478d8325017e0334102859f14b629ac4ad89c70bf6180c0688029003a01842d285a3028e37e452f81671e7a05042cb9091008a560c1d3835d014e039c71b8ded146d029e6fc80cf005601dc3ef87e1103e22bc3f68179264e403c837819905623ae4159809080c30c9405f80cd040a01ac7d8859b0b4236fc7d58a5b12b6271c2cf80d100c2169c911888b110e206c6d6816d0256049c05380770fbe22bc1308265016612cca4c40a780d636b46df8fb100c202b405380e704c23ea441e82870f863e9423583410fa5169e53583df1e4a16ea2cfc06d00d63e9c2d1906687cb1d2c95f432581a229ac52d80cd017e01ac3e0832512fe253c4a8874b234a4d1c1ae8915122608144ac895510ba231cb2492bf258a15c402685b70b0604c44018809101a1f9403a8dff121a3752192c7c101a229ac52d80cd017e01b403580610b6e0f941928a13128e4d1c1ae8a4f040a56b451b81eb024a165c6f68fb51bfe41ac84e90952596039c2cf81470b4e0114230885b1b5a5262192c3e50e8246943a583250bea18f41eb89ac8c7b1f0452d80cd017e0e9c4f882052c890c9648a885d14b6034406680bf00da4d1c1ae82051e5204942cb92bf143224ec0f59649068a0d246ff906b213a4254192846127d90f9652d87c1019a02fc036806b00c2279449b89b9234a1d2c9a3835d1226247448f89c3040a26f4472888f03d63ca471b842f1f6a18f46ff906b213a165c16e80e707ca167c0a38525212a1fe46d6804527294c6e15e868326353d06338941e9e5301acaba96511e8205a4794565182ce05ac7da55ad94b6) (ReplayFast.packedGroup 6 0xd7c3ee8e8d0372577422680e7127339dc1448e7c8fbb1f7407293131ce91f763ee86b31cf206e474286a7098e29a41738e812e0e24e4935807aae0f074c0ee8e7502d239c23eec0af0fba5c0674596f78a623a123eec6b31cf206e40ef81e103aa39c43ee8e80addf1bac74347dd8fba39d2359c1b90d6639d40e781d503a635fc7398e8b1d02020473f8285050209f47468e7d1cee039c16e96ee8d6735fc35981b902d203947388e7f03ba075c0ef828504fa0a047408e731d163a3473b8e7d05ba0204b77c0431d0a131c29887c0add3158474456bd8a0a157a359d6f50d66536e0738d7e8d675c240dc8e7f04fa35fc73b80632dee5c043f38e8b10b25c2c74082dd29b63a1cb748e7103a239d421586b32e0e5af473d56e9ae165c047459709101a5bbc73a81cf293a5ba2b85d709101a3a1449cc1b903ba07640f08e71293a24e474557098fbe5bdc6bf570785be0c32b7bd6f71d1a0a0c13f8e7d2b2e39dab7bd6f501ce5bdc03d570583a2073c73892771ce55c0eb5c8e80ae0307840ea96ef1ce95bfe3578e84adfb14cc74256fb8b4612e2b7cc1691afd5bde2638e84adeb5bac73e56f3ad5e3a32b78cd7f1d0210ac16e80e52d6239dc0218307056a39ec8cd8e850d421baca028e86addf35fc0728e812dd639f449488572d624ac4b76d2fd1ced5bae1408e7eadd325ac74252d581d21f0200bc2e51d1e0b6473e801725a905de26380b9015a0b5c0368ad908ce5ba4350919b04f205dc73d80351cee0b640218e7d00ee1f7c44b84b502c639c42d192d523a23a2a0b1c1dd02c55ba6056940500865b52b73c2dd05d639f474780fb0a764caa499c4c70d4e24cab72c0f710915b8e291846309b956161468e7e84d30724032835f2b0a4a64956883f002a09a2ac2c00f00225612b70c2fb2d6639e2b6fc26910265482b65d35303e90dae73883831d01005e6bf8e850d7e3a3406d8043098e01dc3ef8847002e523c73e401781f63a24b6580f71cea03ec74480db018a0304406889700861a840418d591d0a13141b589010aa6005c3f288312dbe02d417182e51d023a3c36086c32dc239c40b485a302a63a2c1ad87a5144e18bc214863303e95b861c181632a83046caa056df80c649ec4738e71037606fc7398e810706522a934d26900ed4b5607d8e892d963a1407b8e751afe05a40de808300c603ec74480db098a35342d192d51d161f7c95888e72d9a0b9474093891d1d5b7621d8a26a6a705a4b60429d85b20ad4183935305395b6e2d196c0adb3225cb5c919b1d0a1a8435f84b9098e3a32b6bc1e10f4a1bacb3e8630a7674ecc73f56d59cfe09f473b56d38d421c5ab68c4c50c8a3a22b67c1bf05ba239ab66c08305c64a62b65c5251d09226e16d82e11cfa226c73d56c98a761e94322862ea92f4ca4a4b43779cfe0ddc73856ab8396071cb558e70ad8f0ad473d56c5a96235fcb5f80430aa55b0e0219404ad83058c738545f8bea517a2a9c0e900ed03be0778552ad7f13146bf56bd8dd63a3ab5dc3771cfd2146172829f10a21c12b5cc3711cfd5ade0338801124a22c400c84de95c7020c57156b59cf6521c73956a980ba35640dc81c1037e06f40dd8e8b1d0239c473985390c8a01ac04481190c5e18a4a4587a30baa0dfc8eb96a8ad6735fc47ec0ef05d213144d248f9856a23f247ac7a5153522a60dc8d5927123a040e281c91ce639c42eb8119235a07fca92879903e51b6e16f86a30a4a1b6c47c87048db70b7c07788a906161a8c26188f50df61b6a454c2df1152214a56ace7d05be03bc26289a51cf22b54b58c27d1cfd2b5673e96b11d1a131416f80ef1cee010c03b87df115322a456a56b185be03bc26289a51cf25abe1428e7ead5b06e40b056aba91639cab54d32900755a9e0858e84ad371abc23085330975535ea2696308d7b0edc1ee91f88d731af435c4cab87ba025c0db4c5f8c6a41b260ecc1d15de1bf459046738df619ca60ec6fb18131be45744b6d96b62db437d8b7a9707307464483e1189d2dee6258cab07c232125b6c6fb16d72dac60d83f118bd2dae1f683e7180d2d7660e83ed07ce30225adcb5b16ba2db41f88b8296b72d6c5b583e116f5323e57b94d716292c0e0bb829895ef2bdc5814c0d981a323a957d1a31895317660c83f118b93ef607292ae9d2f0f3cb4d4e939d260aec15a8e969d273a4c15b8fbc971f1be45c7554d8bd65532b52c5f70a2d5a8eae98e3aad4303ac42a569f85c24f12509c4f514255a7600b84b4ad3747940ec83c295ef2bdc57c5589844e055a914c56924521712602c3e707da3012316c62d2b120362b4cc64501f2111c0ea820497fb0fb45fe4c9f98f230e41f08c9ea8ef51dc4a05697898a12f472c4d9d9b3a05e2b4ac02300721292b49ce69098e4622b48c13d07b617d488e568f849a25fa907d1a3241e4672a7cc087011653e2b46c5f3092e57eab45c5f1269d5a2621e834695a32b4452155898196031c04680892b115a1e3c1878522055a16043808b0f0a0b4a7a4c2bb056e3d22ad2c3cb2b494cce01f933326ed1bde046808b0ded5a0e39987370d8938160b38f6c9ac71b442638d629473032c0638a390b6218a26c6c08b01120ccc8f24d8b9b16361e7028d87056a3632702c2b70576381256cc98115b15a062028315129959fe06480c7129a107241cc7331071))) (q (ReplayFast.packedGroup 6 0x39cc38482fb1d020bd473d94db01fe14cc6a74d99adfa536c6cc81191ce6020418c82891d0a1abc940835b02c1366638480d7018604647398319005200bc05581c7037607147458e751d02474454e82fb1d1e35fc73e8e791d0a269447e96d12dd11c26742906f1d1e00bc01482891b32036406d87091d025aec73c81191ce60c6435785332cf239d40dd961cacf3036ca5893d7ad7e26946bf506fa7ae366438b8d590512046408d811d0e123a048378e870d4259e4742506f8dce1bac837873aacf300bc01482891b32036406d87091d025aec73c81191ce60c64295961d037639d4a5896bf0aa235fab0ec08125020d6c9b553d7805e00a41448d9901b2036c3848e812d7639e403381191ce6020408e811b063235643d087a50e763a2c0e386e71d0e14b42e19679100141be3d08387046d36666cc87091d020a243598e891afe039c0728e7d1cea10fc9464d998e123a046cc8e7f06e65ab26ccc1191ce6020418c85212d7639e4033880111621ff4747852101020c6403387ff11ba3a1435787048ffb14842a0853f1d0a3a2c8378e868e135aec73c8067023239cc0408319038a1c2447d87fd0a42150429f88011d0a3a2c74388b120dd1ff638488fb023239cc0e296bb1cf2020408e811b06320a246ac87fd0d423a149eb8e7b1b321bac7458e870a62170cb5b53d7863208349eb4d998dd21bac385873b2cfa5c023fec70911f6046473996bb1cf2047408d8d990ffa5bfc74347fd8e12587474288fb023239cc0408319038a5aec73c8067023604746cc88011162119c03382891ab2137c2df97010e761ba43fe57018f3e18c2b0ec70911f60464739808106320714b5d8e7900ce046c08e8d99100222c474597011d0e170cb0e57019ce65bfe03386eb0ffb1ff473d4d99ae0235647428d990a563a1a6ccc7170dce1e7c39d48fb805200bc14480db0d66036429d8e888e13046473981c52d7639e418c80ff005200bc1448e8f1b32036c35980d91d1214e47428e8b0d5e1e3cb7f88fb0e115bfe3598e890a723a2c29b8e870b8649e40bc4d999b323a3a52dca5b0975366608c8e7301020c640e296bb1cf2019cb7e87ff11ba366474596ff0f1e0c643844d99adfa3a146d496bb1cf21abc08c8e7301020c640e28d98ad775aec25c47c98a6635fc56a84c505061f243518e8cae0722ac26f56c384fe39da8efd4cb15a912e61448160863300d46ac82d70632477c74796c304f212e4738811b023a1b0225cc02f05ae00a414491df1d1e00d418c96c304f21c3406c86bf1d1a1c2c3508e85017202d407f97032e1235fc263970b029a05a425c8e7f1cea228413e87e92d8a39dab85c28912d63a2c31786490c8a5bac07e57098512167c0a98e8b0c5e1924b7c8e74ae0700bc16b80290512477c747803506325b0c13c870d01b21afc74686a11d0a02e4056881723ba22843f296ed098612dc00480771afd5bb6a588e751afe05a4263807aad870c64b758e7d05ba5c0aaf0ce8504f209ec35082831cee35fcb618e8ca3bf0c6416f96f4958b2b147434e3782b2477c2d346c18d82578218cce7905c239ec1738e8106320f0471b82e91d1e0a24b768e8b2daf1e94b6b857f0c615bb673c82e11cf60ba474786eb1d0e0b9c7408319078239cc1d480b901fe170c56288292cf322c4b0ec4df08ce3a1218cce7905b639f4144802f05ae38dc6bf82e71d0200a454e8e7501b2226c74482e11cf60ba474780b9015a00d46ac91f906321074a1c83370f4a43dc745811d1ce258747424e37805239e444d8e8905c239ec16d8e7d05ce3a041748e8f015a0b5c07f82891ab2150474596ed2cf2109c40d842306b60cdc73a842908761ba431a9543070e38dc738567985d23a3c29f8e871d0a119c2a08e8b05c239ec1738e81017203fc1d483c11ce6170cb3c8ac4addb0ba43888e8e91370ba474782890a76226a87bc7a121ed5b9e3d3872f0ddd5b7e17485a30d5e5b7a43ec78d1cea06f41ad80db017a39f4144816901fa39fc1b88e812dce10ac1fd887d256209f4b7657078392019435987df001e239c17382dd2dea39e2b82c6a112023a12a4ec043262709ec73b437b866e04741bd52bb85e64aea6a6ce7b010629a615a925a8fbb498c28946b381d235fa144c2891d09184e04180852dde39ea144c6b31cf21f7473881dd1d020b9c1448e8903a239d40768d7f098a14942a886af1d1e0a2474487dd1ce2074473a80ed0a4a075c739808103721acc73c806703ba3a0417388e71166077c74586351afe13142a684f30176236c06a80d30d421c5c3c686130b7e170c74387c12a5e01147414939897a4e723eec2891d1214943598e7903721f7473a80ed1272168c74581e103b63a04739949d05ce0d7c04096f924fd24e61448e890fba39d40768525125335346bf47dd85123a2429286b31cf2073c0ea81d31afe39cc7458e8101d2168c49042899afe3a144948e8103b239cc04081d31cea03940f08e8b03ba39c4a4e97070fba3a343598e79037214c42d1896b1aa6477473e87e525fa0a22494c9391ce2074473a80e503ae39cc04081df1d161acc73c82e70fba3a3403381b91cfe3a1429888e710a60a344948e7c92730354060893902d24c0c73a49398d6639e41af82e70fba3a3453497051cea039479693c512710a261448e7694d3205493186b31cf2) (q (ReplayFast.packedGroup 6 0x10d635782368543536c25c8e7103963a142d18319046e1abc3538e8f1d1a184c25c8e710632072c73f8e850b4605f4739811f01fe0a243fd92ad02d20d6c1af8e750efe3a0421e83a705fe107414589f0846f503c52f84ba82fb3a1425c8e7100ca0c6404081c3260a39e421a8e7d046e536c350817d1d16168c29888011142296a0bec4df1d0200bc21a8e7d104600a414494db0542036441e8e8f260a39e425c81711d0a39c401b80210f4a05f429585251d0e52c46bf8e7512060d6c48c417d907a3a3c26f8e810f4a00bc21a8e7d104600a414494db0542036425c8e7103860204032831901fe1fe4410861706b6109c1d4817d0b7e503230bc081260a39e425c8e71038610d473e94db046e1a8418c928089bf10d473e93051cf212e4738835f09bd10d641e8e8f260a39e425c8e7103860204742831901fe00a4017828905e623ec15080d901ee03ec6bf8e751d1205a42928e7f29ba49fc745835b06be5b7474042a1907a3a3c25c8e710386020474280650632148429f85410a7620047438e8b1d1222841504237907a3a3c25c8e71038602047428065063239f4a6d89211002228411b853f0a8214ec7438e8b1d120a8623385a32d7e12d211bce7d29b612e473881c30632020403289211002237c3fc929f260a39e43fe8e7f06be3a041ad8823107a3a3c0b88037004200a401782891b663a2c5628e7b046e4c1473c820d1d0a12e473885a3107a3a3c0e18319006e0a246ac878d0f36185c30a85bf0b863a1c27882a10752107421e84351cea1e2c31a85071d112b1674284b91ce20a240b8883d1d1e39f441187fd06b64c1473c835f1d0239fc6d98e8b0b46536c0e1831901020194490880111be1fe441080ff158a1e3430b85c32ddd2b1614484270dd60ea45624db3805e00a401b80210f4a289c2138435225a5b5c1e44921897239c49828e790ffa0d7c740835b1cfa208c41e8e8f02e23a1401b8021005200bc14485310a563a2c74387a512331bac11bc427225a08da3fece7d10464c1473c8e85097239c4014802f05121ff4290852501b252c46bf89031ce91ff673e84df1d02536c41e8e8f097239c40e180811d0a0c6407f92ad0b461f369c48e8a89bf208ca6d883d1d1e4c1473c84b91ce2070c0408e8500ca0c64014802f051224643fc87ff12421f34455845b0b4639ec74587fd01b21bac743846709be16fca0686290f1a19241fd842b1ce9246674284b91ce200a401782890a42149406c94b11afe3cb473a4823a9b620f474793051cf212e473881c31d0a0c6407f828905fe0be47408e7b0756208c3e6817d0a6214942df8e8b1d121c4c32292b8907b4c1473c84b91ce2070c74283190d5e14cc701883d1cfa536cafb835f2c3a3a0241ece0301ae3a149828e79097239c40e180ff05120bb41788e7b1d0208341d5835f2dbe2464afb8e8b107a1acc4108e891b6605f2701ce85260a39e435784b91ce203fc014802f05124c1cb3c80db0d66536c56d80d91d1239f41af85390a6e3a0473f8e8b1d0e10ec9b28e02acf33a1429993051cf21abc25c8e710386020403283190ffe200493188a12bee042c6bf8019000e12ec0a69258abef3a1429984b91ce2070c18c8081260a39e43579280a60f3a1429993051cf21abc25c8e710386020418c835b25022b6e74284b91ce203fc014802f0512036c35980d91d1214e429b8e8b15b63a1a982ce85097239c407f8029005e00d41449305260e036c35994db1d1239f4177932b25764cfc13c85371d1e3a2c1ad82831d0e3a343518adaa60f05c49829679097239c40e180811d0a0c64afb8e8f1cfe0a147468d7f0d464c1ab3ec5390c8a18a2afbc081097239c40e1831900ca05c49829679017647743ff845b2bee3a1407f803505120bf413c835b066e167c0918e8b0afe1504b8486290f1a1e943248e81071a39d41fd8281085639f2b3cce85097239c4014802f006a0a2429085330a6214947478e8b1d120bf4b04933f04f2036419b81231afe15fc43e940ca60b05c425c93052d5e59e2982d6a71d1205c498282fb2cfa12e473881c301023a14032831901fe00a401782890d7e14ecb048e8d01b239d4b7687df1afe203447381690a625c2c3d28e8aad4f09d4b758e7d02e24c1417d967d0d4212e473881c301023a1403283190a4a1f243ff88011d1e216445086bf1d1a130cb7d830d1d1610a4513567d8972536c47d8e7d050659e2982d3052de51f3625c8e710102070c07f831900ca1f32982c1711d0a12e47388029005e0a24368967905fa23ecb3e85210a4a036474494b12dda03ec73a87df1cfa35fc406930502d20d6cb78567d897205c4368967905fa23ec35084b91ce2070c0408e8506324c1c6bf5679abee5a0c36287350245587617882f71cfa39eca6d8ae2a74312e47388029005e0a249d080fb1d024cac1af8e78a7ab0f0473d53cd8632466c73d80830f8136666cc8076a0df01846ccc00704c1204e40985129a9f5bac73c4823904620fc106870986be098225cc7091a9e3a3c17e8e791b320be473d932706b612e26ccc7091a9e3a3c17e8e79023239cc17f8e8105f239ec1d5820d06324f526a7cd99107a1c246a78e7d05de39e41768e7b041a5a9a6ccc1191ce61c246a78e7d05e23a041768e7b07560bbc73c820d06324f326a7ce851b3239e46bf80630232) (ReplayFast.packedGroup 6 0x169c74385d7115213c2134c15905423a2c014817d1ce609a473e93411d123a140fa8e79070a0c649eb42699d0a07d473c86af05423a2c0ac838504ce12e47388319005200bc11b81bd1cea4cf46bf88fd1d11056613381f51cf23a1425c8e7106320fec0ac845b1d1e1abc1348e8105e20bdc73e8e7b2dc22acc7448845114214bcb4d8e870c563a0a0acc0d704ce07d473c82a11d163a1425c8e7101fe02ac35994db1d1239f49d082f305da05647478e7b102a1abc3ee445b84ce07d473c84b91ce20c6407f82ff05f23a0473d81c906be4cd21fdc26703ea39e41508e8b02fa39cc25c8e71063203fc2eb8e87010a0fec22d8e8f05fe3a040e4932088b705f473982a11d16175c74385bf04ce07d473c8e850d5e4a0a1fdc0d704ce0a8474584b91ce203fc05586b329b63a2473e93a102b2203c455861684cf07d473c82a11d163a1414482670d66536c1c28e891cfa035c32293a105e60bb43148e8f1cf61abc28995df0c2d099e74284b91ce207d473c82a11d1605f47398029005e099c0de81c91cea3a0432487fd1afe3a3c1fd933d1d1223f473e94cb087e54d21fdc64901ae061c8e4426783ea39e474286bb1d02099c17882f705fe39f473d8e8f0106083490a426784ce184c1fd8e8e84cf12e47388267029a0d6c35d8e811d0a019418c92992562116c0fa8e7902fa39cc25c8e7100ca0c6401a8ae3124a39ec10483c1290a521c73b82c3056610a492e8e7c88b712c403d8d7e84cf1aec74082a11d16099c22d8e8f0c2615043d296d309751aee74284b91ce207d473c806506320d7c22d8e8f0c264a64958883f097612c426fcd991afd12ee18c81f5250239e222dc26703ea39e474283190d5e4a041fdce8503ea39e435786ff05423a2c0be8e73005200bc1448083010a2b5c73d8e870a7a175c06c940d0dda388a133c1f51cf20a84745817d1ce63a1414480d704ce020c0428e7b1d0e0be42eb8e8f0c621bb43578e2315ad099e0fa8e79097239c40328319253220fc1338e8f05f24c9c73d42679d0a0c64357826683eb0a8474584bb05ea39ec041831905de39f4a6d84b91ce2019417d8e8103922004458861711ce20ac3ff845b2532204406b80ff0512137c73a842b03ea24246bf41f5839218a431886330f1a07d40a683fa8c2f05f47398e850b7e175c4918e8689bf12ec06b82a11d1605f473982890c92061c31444bb85423a2c0be8e730242047c25c8e71063203fc014802f006a0a246ac838509be12ec74786c10c26150413c80d906b64ab40de81c91cea3a043d2940d0c5e06341018422897712ec6bf8e852dd62b5226fc4bb05423a2c1c2817d1ce63a1425c8e710632137c0a586171d1e35fc0b48e750c921e6c74380850f91185e25c8e7109be052c0a684bb0a860a84745838502fa39cc090811f1d0a019418c80ff005200bc01a82891ab21b04309854104f2239c05d80d90fbe4774b8487a50ec657e41c68e7705025b1407e44df9afe3a1425c8e7109760a84745838502fa39cc18c80ff006a185c26f81bd039239d474086490f363a1c3fe8e8f1026031435d8627031a206c56a46bb85423a2c324817d1ce6048408f8035051235643d1873b0d7609e44a182048d773a3c74284bb05423a2c1c280350d763a34b5c86db2bc239f2409ce850ffa3a3c014802f23bd1ff62a088f48f3714f4b2e46179d0a13141508e8b02fa39cc01b8289010a000c74380750a7a175c27887e90c5213cc45c86330a99137e032927f10024bdc1ad88a1001209e4350890089770a84745838502fa39cc74284b91ce2019418c8037005200bc1448e89267a14e473a80d9037a35fc0b486450c5216fc2eb8e87010a119c3fc88e725ee22ac3ef80450086136cb768e831cee13cc6ae8e8c870b00a4017828901b61acc06c85391d110a861508e79070a536cb7a438582fa39cc2fc8617070a0d6c01a82a11cf20bec13c8d590242047c36084bb1cf6020c74786a1097239c40e58e850b46019418c80ff00521fec40087c911423a24b7d891109be3a1c6ff89371ce912eea4392c30f6a53ca1c2c2a11cf2185c17d84b91ce2072c74285a302fa39cc090811f063203fc01a8d590b3e205c450879b255a020c04280131cf63a1c25d86a104f21bb41c2873a8f373a14a6d88fb15b639f43fe8e8e8c2f0a8473c8e85005200bc14486170f36036c35994db1d1239f495d82ef1d1e2b6c3fec6a305063a323cdce810f363a1407f84b91ce2185c2cf8817114220441508e790396168c0be8e73023e019418c8035255a5b340098e7b09760bd4350861304f23a3c1c687630f1e2a923cdc6171d0a03fc25c8e710b3e205c45082a11cf2072c2d183190502137c73e84b529b6004c9564617854239e425c8e7103963a142d1831906b65bac73e8e7f29b609f426f8d7f1cee010c03b87e9279a1f0445086a12b91137e1428e8d098e35fa150c2a11cfa3a1426f8e8f0d5e1ff425c8e7105121e6c30b8adb06b60d7c9d98e808ffb3a1425c8e7101fe0bb41788e7b1d020d7c409859e8f3705f40c28e728c2f3a1426f8e8f0d5e12e473881cb0b460c6411b44df854239f425c8e7103963a142d1817d1ce60c6407f828905e623ec30992ad09be0d6c1af8e751d0210fc0c2841c89bf0a8473e82f311f612e473881cb1d0a168c18c80ff2df21fea150c2a11afd)))) (q (q (ReplayFast.packedGroup 6 0x1b473c806b1d1209946bf801905b60a84a6d855109823a0c0ac8289278a39dcb548e7502ba39c40e591c51d150a860ac8289039b05740e642658d5e1a9c18c8e8e839b01ac744801900da39e416d8d7f29b639c473f81cd0d42099474783190c264adc2988e871d1602bc0358e890c9a472c3cd85cf2d3206d2132c01900da39e4738806b1d120b6ca6d8533086a168c9ef8e8a839b39c400c806d1cf20b6c6bf94db00c6073474786af0a6610d456b89252502239c003814d1c650736738806b1d1200640368e7905b635fc18c853b0d4e131c56b879d256e4a447438e8b015e19343758e7b156622bc3ef93fd1d0614142ad406b803201b473c82db1afe536c14488fd097613142928e8f0aa21a840e68e7b01160be406c806b1ce2099422d826780c6239c94c87c10fee1f7c41f800700f6053413042658392099c74041cd80da39e46bf801905b61494a6d84c50aa21a8447e8e8f097605640e68e8105fe09941338e712776022473981c709bd099e0e587cc84cb01b473c820d010614946bf84c500320b6ca6d806302b20a2447392990fee1f7c41f807b04c205341fd41cd80da39e410680830a4a35fc00c82db29b6018c0ac8289039a4a6441f851304c107360ac828903920fea0bec1c91ce20d6cb56410b95aa3a12036c06d05ea39ec00c94db2d62215473b406d80da0a240be8e89250e3a1c742817d1d1201b4144810b1d1614e406c8ad906323a3c7468539003235fc2b096d1070a5b0a085c17d1d1200646bf8159051209942638e8d06323a3c0e684670a560b7ca6d80851afe018c40088b128161f7c0ac828904fe39dc97e82671cea042c9a942678cae156427984dc84cb14ac042817d1d1201b400c94db1afe099474683191d1e0b7c1b587c100865b0a0e6c1cd03965b02132c0191afe0a2456c80d90a763a3c35182df09724ada0bec06d003235fc14496af1d1a2b6426780d902fa3a1436d8e8f0896150429f82791d163a1c1ad81cd06ee168c71b85a7000a22843f480ce82fb3a3474280190db61c347474019803239f2067c4c50aa5006600c8306803b4d4c73a40199a9e00643538e84803335fc150806b00da39c41338e791d0a131c00e80cf14160d7c7408e7f050e39dc104804300ee1f7c44b88af0032098c74780b92dba5bec74540cf854235fc74284c700da39e4133835b019e39dc1438e7e803b35fc1508e85098e01b473c806b04ce1b4441c801d06b61d941c782871cee033e132804324d1007673f82a102fa01b436888390d9235fc74284c700d639c4067815905125b7421d8e8b083a109429896fb2db6072c3c6889d063a236c14383cf0c2a0d5c319801c82fb35fc0368e791d0a01ac1338e710da205641448e812c320b9c0e486132bba14949a98e7f1d1205f473a42a19a9e180c7478d7f05d20a8474285330c27131c2a8460395b235fc14480d105e63a2406c86b3099e148429f85411d0a3a1c7459319010a227c94b88a124c61fa4a0280431cee09ec73c87111afe05641448d43126601ec740835b26a6109421f8e748a5f0b7c94c451386b60d7cb6044dfa5de3a2a25dce851cf20b6c03486b30a42056414496b31d1e14fc2a08e871d16021423396bf09721ffc473929924c61f7c94b84b52db60d6c26f44b9839609a4738444b9d1e14fc74385411d16021403486b30a42084c10d8e771cf60b64534836bad5607360e581cd06d5042e0b48376803322bc44b810b003252321c2c04305be536c4d280771cf21f7c036884705120b7ca4789a51cf6180c73c43199d1a0c1c73e8e7f050a39e41458d7f1cee010c16d83191cea536c0ac8289070a3a1422580770fbe211c0ae948f1ce239ec93d845b8dd60214743444b85b6536c0ac8289089612c40ae8e7102d249ec97e800f11d5112e10482db29b605641448263115e1f7c97e816907f70574738438582b25bdc74580af25de39c218cc0f90a764c0a183d5851d190a861338d7e84d30564144815c84cf039473a94db1cfa1acc74482891cfe05f6225928c81a303ec95d40af9cea35fc0b480af016e02e40be806d01a239e473e8e7f04ce3a04b6e835b24d9099e05780b700da07d6aee8e7882fb07d4144817d05e64cfa0fac08d1d0e14ac74240d182d202bc05b8159051201b473c89031e5a03441ad8e8100f6289c3f2842910625b2c31981f482fb39d46bf8e7d02fa148414480d904ce39e413482a110fa191429082890c5d0a86740842b1afe05a405780b92de25ac47468e770d7e0c1c8cd96c684d3191414481f484cf05a405780b70172056414489031e5a0d6c7408a27085207d431996cb271220c4350884083eb1e94290862e82fb0bf417f8e791e5a3a020accd591d0a05f4739811f0242056429985310a5614947478e8b1d0e3a24373873b0f3e19140f9415982fa39cc25c8e71063203fc014802f05120a84745826702b209a474786130a8203640fa8e8929624d0473a8e7d1afe05a46c841f582b20a84745838504ce3a1425c8e7103ea24a473a41f582b209a4747861305423a2c1c2826703ea39e474284b91ce2019418c8029005e560cb5f8d7f1cfa1fdc1fd889f1142498c3f4906f029201ea1fdce8503ea39e4b5f802f005209a474782a11d16560c73e8d7f0f3a1a8425c8e71063201941338159070a184c3fb82890a8203640be8e73006e) (q (ReplayFast.packedGroup 6 0x1fa445c828d1d1a133c00796dd150a3a2a007c00305b639f41468e8d04d239c46bf80051cea05a400c80db000e39dc97e87df115e02e41ad89331d09001e00182db050e39f2002c003003203dc73e82dd1d020b6473d82df1d1e0b6c73c80b904d239c46bf8e85000a1f7cb6c85a30ffa3a2a002c01901ee39f4742800305b639e4b6296d48007000c74282691ce2006429285330a623a24a588e8f015e3a2a001c0071cf2004c1348e710032036c0618d7f00c60a2400181691cfe39d41b8827d087a03dc73b9459083a39f400780051d1628ac1d38f9d1d0a5b142d187df2db23532002c013000e39e4001801904d239c46bf81691cea03dc73f8371087a0014a58400f9afe09a47388e7f06e200640b48e75087a03dca5881cb1d160016513810b1d1d000e1348e71000a01ac00282691ce2072c7458013000e39e400180ef1d0a0064a588d7f15aa1ff474740058026001c73c800301de39f41348e710032036c6bf806324b200f40028045008649fc7418e7706b605f2001c2691ce2006406d80c31afe05641448d590106021404080b10006003c73d8e871ce601cc10d83c10fbe52148d6880d0ba2054c65585a12709001e00982691ce235fc00e87e5106239fc0038429087a39d40de8fbc800f35fc14480071cee082400c80db0186004c00e87df115e09841ad8011108e072473e829d1cf6098c1348e71039a521ca4081c31ce500461348e71000e39dc104801d0fbe22bc1308e7f0026006406d8d7f00c605a40a48e7511ce10f4008401d800e39dc6bf804304d239c400c80db00e605a473a80612961001e1348e71003202fc6bf8159003a05a473a94b103ea1f7c0368e83000e211441f88a1016e020c0428e7b2cae3a1a05bcd7f003209a473881691cea52c406d80632532052c74284c526f6033a003c01904d239c46bf801d02d239d4a5881f50fbe001c1308149029a02dc74240079afe001c03041f5802635fc1348e71003a39fc0b48e75087a006406d80631ab222bc00888e70292070c0e593271ce63a2c73d8a0d0782065c9b6953e8023020c04080111cf639cc6b78260803b006406d81c91cfa08dc21487e30032036c6bf8073003a000c0fa4237839239f400982691ce200640618d7f051207340fa81c3039606f47398e8b1cea52c400e87df115e3a1447e8e8f144e1e941ad8423264e4f5200ec01904d239c40de8e752962036c00e8d7e83eb072473e82691ce2006406d8d7f00c6239c94c92591aa61f7c41f800700f6098c2588e84839b09a4738801901b635fc0418081016239ec7398d6f24d9072600982691ce2006406d8d7f01ee39d40de926d1cfe0d6c21d80ef01060204b5a40ef84d239c400c80f71cea06f407d8e8901b635fc03188e70fbe007603d84c51d09004e1348e710032036c6bf8e810392004c73e80f71cea05a40fa96f50027006406d8d7f00c609a47388e810392004c94c883f11ce20ac3ef801d1cf20d7caee906f046e01bc030c0cf1d09007603082691ce23a040e48d7f00c6006406d801311ce1f7c00e8e8301de00f40218e7702fb084c00c80c3017e35fc0ac82790d42220c743827f1d0a4adc74640ef80c209a47388e81039235fc031801901b6004c47387df02b20a2492c93531cea39fc13e82671ced00766bf80450039004e0308e8104d239c400c80bf02b2020c0428003002239ec74380131cee08544aa8e83003a1f7c45787092d6239e200ec01901b635fc0ac828900da01cca58801c802709a47388e81003203bc73a80131cf20d7c22688af0fbe0732009c0191d0201840778e75296235fc0418e7b0026000c06d919b1cfe0a1474684cf00ee1f7c44b970481df35fc00182691ce205a4973406184d239c474081c90032036c05f8d7f02b20d6c0308e7902fa020c042800f1cf63a1c10d80ef1d06255473b82a1296239d40b48264854305640418e7b043602147438019017e255473b80811ce6003c1ad82691ce2150cb7580fd04ce1f7c4068e850b3e3a2c324879a84cf073400c426582a649ac97e40ef82fa003c001835b04d239c40e4801901b635fc0778e7d01f603dc7448e75099605a4a74807481df05f40428e87010639ec007835b04d239c400c8d7f01de52c473a842b25ad03be00c80db018a35fc6ac84cb1cfe0dbc1bc82650fce1fa442c88b901de0c342a7830b0c6610a427982b313fa4d6437695690e7509960368d7e82fb09a473881c90032036c6bf806311ce1f7c415823702fa01b4741423784d239c40e480191afe3a24a5880fb1cea39f42158fbc82fb09a473881c91afe018c00c80db11ce1f7c05f80bd02b235642a196eb01fa39fc1b7837902fa39dc0e6d6c51d0905f6109949680c309a47388e810392006406d8d7f2bba0d6c1348e711d02072400c80db1afe05a473a94b101ee39f474284c504ce000c00893c300c102de00c80db1afe018c11b82651d1213143fb8003019d006600c8e8480db0114265855280d706f473a401982b20a2400c80b7039900660ac828905ea0d6cb6082a105ea05f47408d7f003201b473c82db00d63a2413294db0aa20a240e581bd1d1639d473f96d12b5d05261ad815905120524b6042f5854201ac7448d7f0032536c0368e7905b6099430983191d1e15442608e8305ea052c8f38e87060f14dc6e0414b82b20a240a583fa85eb) (ReplayFast.packedGroup 6 0x21c61f088711d153e661f093969f1304b45e54c6997fa31a20aac01f02a93d46a8787709e870f9c74e48e191c222240f59223014e18ea222c445085d0836170820d053d3cd61f08327234652dca7b8915123e05940e081012c2621cc4478811233a3e94216882f01060b6497980eb1b2217f40f84f2d8a7e13c2794c1d30ba13c7617f84229d3b10bc96992d09d2731b437c8c829d1f1c3c9fd4e8d8472091c01d4bcba48e2a2a5dcc3ed07ce2ee25e0cbc11795364e0728d929d170f847d24e899e9a2fe26eecf432c4e3eda481d021201a406c7cc89031bb93a1e79a8e7e9d0b19ac3718d8885cf1bb439d42e385ce0b8c86c4e83a33609e417e846a96f70db420f4b6b96d62dea740c171289139fe1f3963082c7046c0b145a98ada182c2d44c158376305273ec1eb158939ee0f096c89cf31d447ea4e77ad0253ea73ac4c32d2d13862f384e09ce70f5c8774e7187aa5912413c529104d37661eb8dd89c6f1cd4ac54e338a56567a711c4f52dc523ae07d88ea889b17bc22649398a4a24e2701c0fb276937fe0e8928c9b830e6cb024db38ce253aa10cc2191e39369606e8fb49b3300fc9bb481b85e2206a4a8c53712a1009e019802689af1da426b4cc58bde3312384c7b30e1135fe2f394309adf01fc794418f83ae063a1a9c6e306a5356629e959c9aa70f44adc4d4f866e550a0a7c749029d0b1e10a82c69a9b1d448fe4d4381ce5012427c2d9109d009e00f802689af1d1c26b4ccb8bd63e22662c7bb2a2932f665e8ccb0c023312649cb03052d09a62eb8268991f01649174c1581be07c2084c1c302112c16088956495ef015c236850d09452b8e1e080c1018655dc74e8113195511060ec949e886f10dc220878a8f0f1cc43c34adba32a454a1b0c13b026a0d8256ac3a7051d2b16aa892d324612ace31b85c50a861364b524aa18ace38aa542c19d1b4929a61f0892094bf125caf786970e6a19bc2188f391ea1296e4358364941b0f7c50a4a0b87361ffa4f8c3d7063607f422e47ff8f6a1ffa4d2c5ff262d24ce3ae95e704fa555a494d1c30a720304317492384ee0892490c327142918e63a883e725b618e43ca49198bde4d3a488c5691516171c480c125276123f639f91b491f7584422c48f5a1123fa40b48e4691d714ec2b048df89d21e0c37a86f30e6a1e642ed48db91b60364312930e91b7188c3888e28915f1c2c9fd48a98ec60e2cb0f838e913f0f442f581892481226e37a86ef05f21c5a35dc5970d7521f602d96748d671acc7498e9490b303dc102429184b20c041484855829a0da2422c2af0449210602d859723d2050241ed2ef1e4920ae37190ae9053418c7e381691c21208e147881585f609e21ccc399277d204e3bd878a8fff11543d547fda43e0d923fbc40508aa43ca3fac7b5079656da3f3c327120d1f8e292854e8fbb012c24487f501251f3605f87352c6d1f2611787c1aa1e48c23d1c0b10d8d1b0e1f392c68d8309d436186c124aa0cf23ced3d11976120466e479b8636117238ac1bd03e1151e2a386051ff51c263b0861f0e2a1e9a369c6d30e924a9a22ac7b508ae1154ac187a88db70f6c9ff46bb80b63a7c25246b3811e3a4c7dd82bf1fa1193604782b72025187602d93928c2f1b847cf461580ae4e4a309c7bb29f9180e3b087aa8ba34d7c3d5459f87c20fc464945518a6e13c2297c52d2959144e0d980530361137e02c8055036912ee6008c14897343c4672447b8dea0b4c29f95308027004c23d86d90dae34e223dd43d1a75116e30e954c889b1c9ca36444b80720ac417c81ae886b0f0422743fb85520f3c169438587360e321bbcf91243a38ba1b7c4990d610dae1ee81b086bf450c88c83ab20850c661ec824527150c36046853d29910bd67f18f7302ce3902150cce50df2348a14ec5fb1a310a2668f939f1a550a1e1e5845684d3076c9b7426783b646b2131c3332b7909863988739071908de3dd83d72889082653585bb0ebe0e320fac7b9215e3f3c1418454839b1d0cb0641c98666042a0bec6ff08d505de2b693ee82b30f6ca12414b89de1bba085c3d1021505261f88327029a53d2085d43f28c255b490840ef85521bd2067c03b0cf20abc05fc4e90de902e62488430816f17d404f84990a3902d61e880cc81631cdc397838a815f09244bf407b85fe5332035c0eb0a5d018657b8c8f07da0fc4582401d87ae1162004c52701c613e42e18179105249e445887f109b6002404940198f06568200bc1d92b75004e23d8aa119b1004602b8882801f1c5c29f86f4800f138c9fd40058a1a1c7a001c003000e39e40028e8105ba5bd2002c0071cf25bac007835b000e39e46bf80050006006473e80fd05be0b647478e7b1d0a0c648cd81770da21b0caa28e86801f001c73c82691ce235fc0028e7502d2000c00c80db02b20a240088e7d01fa0b7c16c82dd1d1e39ec7408e850632086c263807b001e1f7c9aa8e728023001c73c800304d239c400c80111cf6005c989401180223a040038e7904d239c46bf80051cea05a400c80db02b20a2410d800f1ce652749914011803203ec74480071cf209a47388d7f000a39d40b48003017202d406d949d00e61f7cb8395be801f0f04a4291ad0bd632aa003ce7f00060b9c74082e91d1e006405f889b1d120b6c73e82691ce235fc0028e7502d2036c0038e7725fa))) (q (ReplayFast.packedGroup 6 0x298ca354f3d94c63cf2817ca63205d47be53191eea863298cb08542f94c6580aa13ca632c0d50965319608926f298c49b541394c6560a6a9ca631aa5503e531954a9107298c441440394c6100aa06ca632a51502e531951a9723298c5c8540994c6542a9abca632a4534565318d14a25b298c896513394c644ca7e4ca631f914b0653192c0a683298ca4f4a5d94c6297254eca63153947465319408a343298ca1350cf94c6474265bca632681036653180d88077298c01d4b1794c646820a2c5b90f621cf40a295251c361cf40a287b12a4a32da243c487162d3e268568e2b94d60e32611d349283d238e9ab8c2311c5386e37c8cb898471d2ca0948fb8c3651023f3d42f276505169f38c2302891f3627485de8d0f0dcc9b546818f62578a33eca6301aa3e9ca894145828a33622b1ca630146292c5399615126e06d20a2ccd318ce051465d87cd0f6a38ac2fc861b0c4618946668cc10ace1d2c3408c250ec6102c2b180130cfa0e6c13a8e1a8ac7298c53385630df6078c5c283d511f51a063a58567064e1a0433ec67d0d0e242a340c74b0ace1dac48a88bd0fce1a048f54e2b8f9a4f9c66981450bd21bec5c291e30e5651023e6ccbb27ce334c63381450f9a186c66085670e963e2461290cf199a1dac37d8b8507ba028c71550cf8da24ff400947cd828a319c9f387cd0b653e2664891a307c2245448f88730df6223c8ce93ef17091f3653187b31922299c3e68c250ec64ecc28583df05fe106c5c8960103c6545c9d080128f9b468c48a88731d1646740b8829b0f99282e3b18a0a996f4f5c65b4e0d87ba028cb0a81b509b2433a66ac6712bf933461eb85f71dd5331e14d86f0828b05149f38c2387a62f5e3d8873d23810f4e66983958df62e120a2ccbb028a4f9c1ca8c6719a6383474483d31991282e531840b14150e5666c814517ae319c1ca8cc917b20f4e7c48b1c872b319c1e98cc914ce0e54612874d0ad21dac48a88bd0fce1a044a04bd7828a4f9c6638cd51c1a2f5ca058c2312861c2c66895031635502e5eb874d1c6a2c6a706c7b52bc505160a28cba895f028c16941459992334c6338cd91922051436880130d0e36cc13a92491849051666c86fb170a15a40a28c2506322f6419187711c1a245434684ae828b05143a68cd70eda1c2cb2989151b2f0a6c6cb54058da24ff613a8db2a7df10b414d830121ad05163a48661064e05121caca630ec60e528c2c9c30ddd45fe3888f9ca09b46148bf85c320994f9e65c93d78df2334a969c3cf25a54f562488499019d289e39b8333144e1bc283ac2a920ea03ba9e8c49d2a3216629e6d57d01e60c729c4d389078258da9e2c5410c5d4e2627480bf0de619c49c453c38bd6298c1e68189278650fc09c92e692b7298c948895b00754f0e515832d079a0624aba84df289649020c6c5e50c361cd439785db0dce4eca067ca63094658dc0c680cea77f1cec9a4ca6326914eee126941ca767186ca4a53b1812e487a0bec29b02f94e9e879872707965a2a9d0c70b29e5489e913863ea727298c4ca943f054a4a429c2d5cd036d09960738264a6f7298c09c952aa6ef298c90f82a901de1bcc39b8e9701a14db6088815ca6cb55040ae535f827a55e29acc5f528a14d562308488a6a717bca1b529d8f760f5c94e4159827a056439c8430a67f37cc72186351c814cf63a094709193053419088c8a66b04f421849d587a22752990c5bf09e14c661908fa2a62f0f84ad9919ca62706c4a7181aca60f1ec49ec44a787ba129a055c0ab00e94ace3d992b2a60b5a2c2db5303865a4fc297ec13d07b610c439c8354a4c3198493052f3ab6a1cd4a2052e78e724a4496bc2af07914a2602d9288a5a70aa4a2583c70e5a1cdc19981e10f164c7ca0f47f78796101489887f6a5772eb437e8ce88e33232c38c52b9ac061ffa254c4a91cd658ac8c54e758dde1bd417c9250895312a473a8e60a56f319c2a48c6c9c5336a49b58f24959f125c2f98ace8b5f4a6c2d74d558cde084c34c4029806e00a46758d552715367e0448d9e856b0ad47614427883a38a42134eb180fe021475852ada342166243dc3f118c50ff60e283fd075621ec410817aa5034a0431452a78e764a462bf9290a53f17c41b552918afa00ea941cc5119620f8464552818c621ecc3d440f781ee10fc18e527f8cd649ee747889aa4db1b8c7cf526b81de14fca0f526986025622931c0d509e1496692c8c90a4bb320c65495a71a79496666c8cdb17b2389463345a58b4a57940395247a69e16ea917c679054e1bc2702ce051c71487e1e782a905a142a61ec90a892ef022c4bb521d81ce018c16f853324b1485606080d50ac1342e6858d30998717fc2fd8cc2a427543c3b552118e824e9a8d4c40507960f0a8b2d1a3235238ba4a3d165128e43aa8efc4ed23bd37a62948de89e933d2400151fd883e44b493e51e78e6a1bba8efc5e50c32177a8cac7a92b061eaa877c1ad036e17acabb4073808203940b58072a15f020c16c9298a11303ec2b04edf810601fc76f44558f6a558a1cad34708160e5422a506f855211aa675c39729112ebe39c85790af64f9c0ac4b8f971e33ac37e8bae971f1bec5c74fe9854e19e4af44fd58ec6186c2854fd184923dea7e7c17108893ef62b685fb2aa53eee33c82248ffb1ff42174fb7aa0e2a2a7dad2130b91) (q (ReplayFast.packedGroup 6 0x41a4610849719dd1a7e2fa86d1159e1a7c09a8a60aa571bf45ef47d9aa561f6467f86d719751f66a9e86d70fb2336aaa0cc950dfa2dfa3ecc0290da24ebc23c87d9198154f6a9580290da24ebc23c8d410fb2344aa95c0290da257caa94c2752aad47ee2f887bb23f54e2e126938aaa470c5494e4e35961231c471a8c7aaa3754644aa944908de0ccc73a5519849e08f401d469ba956570434d466f8cda19bc09b4c218cd212746104a618da257bc39f8ad90d2e1cd43978a60aa2f04d42185483a6f633aaa38c58d0e753c760ec8f1c9f93124c34b4cf58d3e124c7e44b3199ea2f9c7ec8b30a8df1d8c20d86210f551f06918891f111e245443983e70f8256a496d4ced97621bf46764fcd824a3f32a31c5672c453f367e689d4a7e317943c54d1d80420292685cd0b1a394bd628980a524e94afe2788039056147c606092f49d131d042bb873a98431d0458b8c209d0f518c4954e7d88320362613c4110826036209fc32b06e605740888354826f04fc09b4c118c5e076c2f046159fc605a472045178a2e185428d4a658e8e17fc8f84a61991e166242bc05d05251f262bb93f08617215c185467f83c20362014c0291cf911761c5838f03ba19c49b241278c16569a014c45d0ed2049c0148e88824f049cb1f8c110736117436c929d184e319c18a87c91709049e22e81270db233022b7d37f28dd049e22e876900523a2413a876508ba1b6436880cd184e29945308c91163a48c44899471024e319c19995190822050c74394611991049e56281e5234a247c4478913234e245442e874b257e4b14ad383e725b619fc0958127045618343c9806b0ade1f1a7e6cfcd2ab919fe962867f2c4550169a385411285497637d8bb2826f04dc01d4e878d9214fc4f34e8184060e6c18d84529c6f4b14a4192da88bb1da4009940508b91e8e0b8963a88bb34f4687874b0f462b64368827500522fcc71b83d7073630443dd820108ae117464183df080e102418d832301b2545c691856d0c16271c32f95f09c6f00a45f982751a7a343c3b287a30be21b448d28913234e3a1c6918e371d0250fc4ea85f92c793a1e8d38d3d0c16050c199925c9d0332a469e8c8324ba3a04743551986660e4cb2155178be238dca8ac61909da176a3d1c7a31a5d0e4e5358392aa2710544ea427784ee575a014c76507b60cac56c8029072e09d4ab3550b8ce230823d1c7a31cfb1da400947a384ea2b643688e7d07ae0e6c5058d3d0f46343a73ec6d119522d1c73e93fd1a7939f60f58e7d2462320c48e891f11ca223ca3392231a460f7c4ea47a38eca18041c8924d0dfe0f7c3d154ef826a00ea9f8c74120a24d8a981c13525593e061f391aa98230ffc1cd8f8094bb353cab349ad9b6627f4b164935879e585a200d4db26060f2c2008ad900264f9c1e9831527e11e6e101879a88030f4c61280cd184e304448a885d2606536c9f38401135a2f62200c2a929220f2c19689351d2e0f7c2008a5d0842138ca7754dd824a10c29f8c2a902ae3d0433886f52922091c38684e7080647ba4d6c3210686089c4d645638bee158a981cc25019a536c6138cd32606542c7448c9129ba4fc466454dd87da0c84a6e8cc0aa17309c61280cd29b6544ca858c90a7e34fc49185513a5a24fc4648550f85520f1a9f8c913234e06242f5802707a2290c2fc943f0e724fc493e81d32787144c53150f582ca43d2981d4db019a009c1e8832d26064f0aa85ccc925a2244c8d38a432a0f182c66053c3a9b60cb461383d1199248c40bb8cc0a6070624981927d03c24f0a65fccbd0bfe182c65f4bafad222ebaa81c3dd29f7028c2fb81b2a9b7536c66c54dd8ea6182c2b694dc9f4b0fc48d392a91f4a4892a74c14d2c9d3e962fc94e91f4953ce4478fa0a9d70534305893aa9d305c41ae54e38bda51b2a6ec9c70cfe4e62a6dcc2518ce033466d8b1d02923302a66c31529971eec100801c9c1b17bc0e64c698bee3832613c0cd19b530463b692d10e9a309a5fec70d0e1e03622cfcbfd0b3e304262bc0431abd167e5fe859f18ad2ff663483e117fa309aa64cf1b255918963128f2503b20d72a5bc1eb1e4d52c6091836f007552b6187831701b1527e3d9865d1f4e1742a4ec1d102c1525e1be828e9fa70604a184fbf9d323efc15d8fd2a32b1ed421f9194a92b102cb3f942ea91b55dc8d686210a154e169c281b4a91346b493a546b881a34529b3c7b1016905162749366819b334c06687b128d60512464c759119124861f081eb2a7a24827ccc3231f313e865258fa1094d521618084a6895f0f7425754818032174400b87aa9b5b29ac6d640cd819a16eaa38c7352be151ae9ec8394819b334c06683dd072903363d980cd02895146a2891a101b203d49fc513583b244d29d3d67326730c6c99c52e78c364e9a531ca6325cd4ab653192ac92ef298c4bb4d9f94c6367a95cca6325714a9e53192a6a523298c94847f794c61fda647ca63191d2ebe5318baea32b298c8ca4e8d94c63a328feca6323f90d8653183608883298c22048db94c6236a3ffca630ffd297e5318a5e861b298c186545194c6544a943ca63250d00465318010a893298ca4b495594c62552068ca6301a101ee531807aa88b298cb37431194c60c42610ca63184150d653194348c5b298c316533994c64ce2a1eca632ca14c3e531930ea86f) (ReplayFast.packedGroup 6 0x1bba704c6e11c1153e6a7c83a0993f09347bd4353ad260d4c2fb86db0e861e2cafd95af193e11c601c803708e25adc12295bd11d6129aafdc5f72bf65854b43d56518ff19dc225c44b2cdd311663f8ca707c2311264fd6872ac90d4e2dd83532d265aaca398245193e542424f56abad5616eab60c0c3018a1c5a64fc7390e6e11dcb3b9564897712ec64f47978f2e0e446065693811a5594600c46d25fa16d252dc7530f26296c49644bb89760fc46008c5aab2b5a4c26795951cbd5afe2778476ad77393c8b984c522d91afe35f8298ad731be467855558532555414a51d9811603248ec498d849a2e3a1d0c98d07415ade37a91230ddd3d9e2f28f66ad6b196432881ccad674b0457856b18e6a59dc58b53dd8f7a4f72b54d6a9169d5abe59186f9168d5ab62f78e6ead570d4c95d56a98db22d1ab53c6f918555a6e6a38adaad334b8495d5697898241fa970c32d281a112c970568181a6030418e567f81724aeab3cc7110f5956663889598a5c31cdcb37940c9a4b4b846925675839641028ecc6771986476438b566f89ce1bd2b35d5fb2691587e0d0851caab355642ee4e8f8ce23a3cb0f565d99e21be469d5657849a4aeab28ce45210e05a47f352bba576593e37c86fb171959165da86fb1a7558f6158800ea5831bec5a351e588023362128d2c1047e09448f24e059c0a3f7253bc087011a29da986ca2526913cae372829c869b4c342de834d06ad399e2e18e669bbb37740b581691e5558eea97889aac5b00dc2525359803243bc22c46dbac5a1b6cb1687b926b216d2b16c74323f616eab15c0990ac1589e2fa85f7093d375eb138dd68293320c69e8b47188e0524687561fa98e1bd209bd5af011a11b409b561d8586333a35fc6bf051d58663998e74ac2358445a155cbab963842b0bc1671fc104dea068136ac231524591560d8be61472b04d6090d4a1a9c8ac5609a1c61a8c87656059ef6220c9c755cba1c61314873400f801e1bc2accc4eb0ddd448e17c82b0999f330c329800f0cee4762661c6f10de602349a44cbf80b6129265ed1232242130471649d1997e32f46618cce895327442544e3bac0a566426784c91c75566672284cb229954de68b8d290c1635123cdc7bb0f350a76a9b829c95b72b6cacc95cb1c81581e24b8558853b39148b084c522ad0a2614e8288826f04dc1aa539f8a9233c2144cd0d1a6e182c144429da73e0a741445599ab3212f471d5605a2c239042669148a19b1d741d190cc9c17382c700542d8bd650b2b01c7850bea516aa8bd68d092e545a477c8ef0ed957f68d08512abf31d8c9d955f785fa1ea2afac5e5269d57c645384972cd6094c95655ef95162fb2af4ca8b128231a60928c689f9715a47e555e7a90e1eb2adfcd532b7e00ea1f5c56d1f9505461f5815106cd4a4e2eb81db25255796a8c897eabc30a6c9e055df82be561aaeec8a7289e572609d8135286956fe0c2913523f956f6539888329c956ee5de8b011fb230c2adccf19259a514aad3c4c11c8955561778278a66b2ebc99a4b618df62d8233ec0d30cf905661268158a92b05ac7c5546f82be058408d95548cdf513cb46866f114d4e4e2029494a4cf3b649c945a98ea216a20acd2672d22056283ac3cf20e903de17880f69ce31ee47384fc98f6651ba758c66d1f9129560408eb082c70dfc0b140b98af202e223dc10d14a90e7623d86f083eb0e740fa47cf80ce1f3a6f4c2df1bd151160439444a6031d6498049338dba24ca326c3010c9947be07596ce8013071c0044a5fad1a297a898d13123dd358e36f8d62a8173e9c0b05267ad22502a6c0c47f24ce2504683409b813636021a6c739069a569aadbd1a103612c7e2418481163d164639d93290b22582aad9c09f00bd54261ed9508ab5f092c02d8358ab531ce4ad3c0b9065e04dc1b7940ca17b053485e8a149e533ca428555a1840217c4aed811324e931a623c8c6884ab0f440db42438f0a0b3a0acc13d02b210c412a8242ab3f06d4a9a8d9eab3b0f5c2f8873f269d562e0a69452ab1314e429d8426ab0b0c84605558395ea2fa45e4814917793cee0ec931e9a173cec685556d83020ab406c5037a06e44fc71c914120f63db45c1c5c30b49062e0c58b830bbe1ce4ab64b83831617825aecb5d1705545e39a9517286931be64b83e118dd5596960824b04764792960c3db279e0d6409c940ca3cb0f6c9bd940d06a9110e1ee81851aa606d48f281b1012e1964221953525811a7e24b869e88031da4200424384862c5aab1c6fd15e1555e9bf94649ac719a4afa49d19ac6274472884c91cb954dea9b8e41098e454aaa9c73f1231546ea4681830c3617429feceb9094138d64a08bec9897216c43391ec9663059478c47d99406312a014cad90da200a439f87d90ec62cc433593af2bde12749ab873b20d22c5a6c4c11125dd1a4e39f869328e12cc63ec876300521cfc56c86d10cd64ff4a0e93af1b1241a4113824d049e546c19b873b254e0474afc8415166238d2a8dc66b0e7e546a71acacf0ede245442e92c51c69552e3b485b896631d2c3a48b30aa87187c06c553d88d64e3c38884f09f03015402c81b6984312546104cef97922fec7c08bd2959f2f6436b8bf694c31b449d747d980521b443358d89275e1f6424b8a610dae2e1437e8cb894c300a4368866b1b122b649d787d92bde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3464f44e58bee4a442729407294253140cc958f133904e636d85f707b6440c122809b0146129c09c84ae82b30ebc09b81592d2204f45d7836f07b602e49ee94088cdf0934337498da2ae569c8a6435589361a721a9c3af2c8904de5c78137065a476cabc935f026626341aa8353188b08ec2da4355971e04dc9af83db0e860d524c6c3af171e263409b4355ad1616d2125cf2b019904de12581370b69092e1ed8b8f188a0d4c18c938b257508ee3af87b70f0209fcab3413787b62e3c3a19509027a4bf45d781590bea08ec122824b06aa04dc9e79618931b0cb4a39898d23b5527eb1e80d72c75520e13682712c7933b6676803aa79f1cd433b84a30b314eee37a86ef0e26531a99ad53d08da4e3a8fcd1f9293d46be30d8bc30e721ccc8d74ff7aad655fa5c7cb8f048a3fdc1d183af283a5972931c279102a57da923c79f1afd47e632491f8971f0e8c1d78b8f1fee4eea8fcc5d103a61eaa8d7c7b32a36293a7fbc3a307b646bc1cb814907463fda8f2cc8b169e32c46288d17124234d23d7c2b123f2034c06b87130f5d46be0ac86e48f5f4a043d75185aaee46b40ed87ac8697009401187130e220ac41a5511d9b521eaa884c7890f0a579c2ee4471a3f20bdc20e803924c50f6637e8cf082730c3c15383d902724dec0d784e708e258521ecc5f72b3e0b321d7c3af063205243a183d92d1658fa7d4c94119b937c62598f371be2059c7d450958b26491a7fbc74326092796b088b1c875f27943b483ae9edb1c4c3d64f479e923d1a6eed5631645182699486089b671e7c8c24d4389e24254b3c4ceda5225afa339c67319d931561388b6c88974d24225803a96db3aacaec85dc8297330c0459349029600ea4f2cc5516da2794aa54d1b8eca04fe13a8fb90716077409f4c9786564f3c11d8ceb027204cc60789ef1a86112ca414c5d8a82226a62ac1492c7e31163a183db2d15303e1ed86db0bee440cb434c0d99061bec5bb435980ae0d62601c7610e1633525b6c3970292300c5b64c05864e0f84a7b4c03a5761eccaf14b6d8db60e5c3b48b6d18065acc1ab8c831a5e52dc6234c038db60e5c3b48b6d2d660d5cab286fb03d62ddc7938b6696db1d0c0a483cd0b76246495d4b19851609f46d9435786ae2dfa585c6f9192d1e5e6228c0518b91b1e37c86fb16f90ed60f59226844b19ac1129604829305241a983a3075f05642dc43578df632a21a5c4f10de90cc622d80d8865f19c437889fd0d8d09ce07d91d8839b0f0c21283c303b20f220a4cb190be20f6c1a983a302921b6c3a195af23ca44746ee827304760914125834b039a56fc3b3932884e747941ed80130dca1d0c51581cd1a8e107c2f883db2d760184b5a8dd7291606c20e6c41f00261b945b696bb2676195c9fc414984e609141ed83af06ae0cc419786db06a60e8c51594db163217c488e8743039a0ed4b5a8d470c8e057c9fc95332b2a02740a4895b2a6d0ed658c85f104e609141ed83af06ae0734198832f0e6e1ccc18f86db06a60e8c515911d1bba0a3414284a72cd20b5424f829b013a580c60b864702e21bfc4ad965d28ca1dbc48a891310e6469c43383b509761e5c1d98c8c8f2f437460183f118f50ed68d783b518f22c2c50a8c0e875f09cc6ee8b1907b61d0c09e8139026632fc24f80391a8e56f2139c35316320f6c2f895af223a56a46ee95fb04e609f4364870f0e1a46849fc8af71d1d09ce36d8353074657eca6d8ff716320f6c2f895af223a56a46ee835722120c7c399832f266a3db40af928b02e209cc4ad96830bf2191432486ff2a665aa40a48c0d19160ebc43a887910d624c43cb8d1b142a3152a99c41f2d76375c03042738ce217c488e80570d964fe41399533234157ee36d8ff716320f6c2f895af223a28ac11d824b2cfe56faad7c353074656baad4cddd163217c41ed835307460a2cad7911d14560d5cafd95a9257557ee2f8849f266b0cc4197873707b64474b5b84e91ed937761a993351bb91ace35981671b154f76122964482931b640a44ff786a637761d185b8982f19c43674c039806305a6eacff71baa13047ff4b1986a60e8c36d8b190bea0f6c9ee4dd79bba375c6dc4f6d87b63db402b938496330d4c1d185bc890f2c642438b1aab6f34bcab2c6fb17514b8633c8d42a3b355f418e511f8ece1cea62cd48b1b520d725ffcbff07e20fb462c4bff97fe0f9c60950a9ad6216626a1d1d926910d4e1ed835286b3350c9c2435386a64ffc1ac4df39be65a5c83e435986b24d7c2dc435986a64ffc8548355027a51cc1ac8353223e55944f783a0a23f1d9c9e7824d28e61d0c9948f8d2bf64aea854c7372cee559401290a9048a4b84b2b50a986a64ffca8485b89edb0cc49c292e12482350e05280c123590d661ac935f1a850d661ac96ab06a9350eb4c835286b30d6485c956486b35aac1ac90a92d260d4c36d883904f620e4b4182fd004a00cc198815f083e1a842f886330e1a4b848d095b727f2561c0528061018246b427796c31c723db489e911f227e01046a156c39c9e423c7f889171ef95aae1a9813d2d3316e43db90ccad271b84b4995652d2216e2b49c6df2d2642a401280332d315a4e37095af827a16e2a7cc1890bd615f427785e09e8b035c7a2435386a64d7c2da43538db60d4cab291030bee53e2600d53515350d4e1a986771802) (q (ReplayFast.packedGroup 6 0x135e044808d0bbd0f963308fca855725fc09f422587a2428a09fc769027e16ea0bec597035904fe09f873f0ed226047bd866b02fa1d8c6a185b882fb3dec4c085f1109e04fc0998a2b2a96127424a84d70eda2454439817d044a508c56e8baf053600ec2cb86590c8e0dac5e18171055650645e9945d17f50aae26b8c8d0eda244c4638c77190e319ca788c7a844b552c09f817d109e08940f18c9f07322b14aa04225827e552c3358f7b02fa089401a8135293e58f40c380c30e3e06b2112c66b1ef6552c09f817d0b2e0894b1d80c501aa1c7ca514225aa963dec5158133027e213c3b4866b02fa520c4c08495093a4d5c112829b00760aac2cb868109ae11e42f88b6d08b605748db893f0ece32cc6a08c8d0eda24544398b511a32336c5fd8df107ca12c49c3842b0c82059c7d847678266213c09f954b0ed219ac7bd817d1456160c26b94831302125424e9357044a0a6c01d82ab0b2e16fc340845b02ba17c45b691b7127e1db448a887310ba43341cc92131c4a1d9c6f882c116fd05f64c08f7b092a12749ab866b07a200b468d817c9b3b1bfcb204d43893a12549ab94709a3b1bf45c24d1b84da211264bc56d2c4521be06b886e981f1cd4ae48430971f17d4010813b27092b5668e888294c708042f883d725e9248e19a892292af52d49778388910708042f895a12911213e3b484430b751ffe0ef835c88871cfc8fd439d88161d8c3ff413f873a04fc39f87691ef60e5c1ee9095145604fc2218c2b1886314c61285491ff6180461b476792ae4b14a0c9387009a040c0e28d9c88870e7409f84430f664f641cb44438e7e1da41ce8f7b093a125433589810bea110c1ee93d9175e00ec32c80af2a76303a221c133027e0e7439f91fb0bea213c1d1cbbd16ce302c62987c1183d0e76099813f2b750d2e89685f50076165c221413f8ed204fc2dd417d8bea127424a803b0b2e05260c2928a827f05f409f873f07ba5a2c51585f10ed23dec335802d073a47eca11829b029225fcb1d80d513d2049432c85f106d646b4a4d8c0f23d105f609f83dd0e7e5a2c5c7802d15ba0a6c0a48f7b285a5a145d78a2b0e9a1dac48a885d02661da490c812512fe19641ee85f106d64fe40c3809d0ece3ae401d414982662f4c9078bc8827f17c4099873f0ed226047bd866b23f604fc0be87b32d164cd41e889fd069612541d38149288e1c4438991a11a363e9c068828e82fb1cfc8fd8a2b0be204cc1d1884f0e9a1dac48f888f1226219c48a887310ba4334899817d1f21213e7bd849d092a26041e8912d109e165cadf484f8cd621144bf8d42874704fc7bd847914561d343b58915117a0e8a09fc73f23f619ac7bd898114561d343b5891310ce245442e85f10c6604cc3b48a6322120c8490c8f91009a2b543d9968b235e186c5e191f90e62447c64b93d108b6293c09f8583074e220c0ce81950dd60f3410396012236036c07d825906d243d475b906d109e41c288fc73f23f626047bd8a6315aa186c3d9847914561d343b58915117a21cc2f8911f23f21cc452781711d16550288fcc7123d631da56aca2b0e9a1dac48a885d0e7e47ec4c08f7b14c6442448f888f122621cc56a8f9110ce44cc7d2911ea2670c846318c8d2b722c2256ac76902661cfc4c08f7b14c647ec335897f1a8648fcb1e957d15a905f60be911f99664c5c5db417daa2205f49e0510982664332531d1fb0be20f440c494f92bea4a248998a6308b647f27d4cfa919c9440e15182ce9c6b38d45f050cdaa562d62384c7090e161d8445793b32a5d3836af78be09a8719ac8cd8e8304d6003a68dc65d0b1a36cc9284ceb879e0aa41ce459f8976167c66ec4b116b90e8e1d1894112b9327e67986fd176d257667286fd17450d2e7bd866b247e47a44ae871306960ac4b024c97a48e511a622c2af0776048c01d4c0f8b1a447a5d7c2a715b92e3e3dd93f096bf1be437d8b5e96331bf46144a2b8da250724aec46b288e0ac406b952e87330e645bb491993020f323a1c64517221064285420da64e4a8410646818e6a1a742c685b88cdf14ec29c87ac88e30f34379445d89be49021e6c7130e2203621d7c0f303590e8e66e86fd17290e6637e8c6c872f2d9c37e8c2a86b314f4457435389d217a4b1b85df0e6a1e64ada43198df23372126c5ed2b6105262388d42827f4424235413787b22ed2099c133026e0f34196813f072e346a09fc133029204fc1d1895c827f1d0c09b8149027e04f41e69304827f04dc51581492af22c640994139a70a0d649454137826604dc1d190cd0eba1e143d88149065604fa09bc5bb027204cc3b2832b026e09d43a1845c827304e409981490f6638341d7968f2c8904e609983af027204cc601814884774d0c5344139815e597209bc6db075e0e5c8f283af026e09349ee4137875e04e41cb81490f66383409b964482730ebcb2e813792fe04ce09c83a3026e0cb48ed957906a64d7c0998c44826f04e41d1813707b60d4c18c832b19d60e64099823b181d0d4e09b81390d020522122c5b1094905665c891cc827304e41e6815927160c641a94159827204dc0ac824501460fea1a6c0990a3905661d79645029204e41e681370cde554c2de4139827205241cb831902b2325c09b4139826e0f6c1d78743123204e4b2281370e860f6c48c8139181e1b6c2fb9103049a) (ReplayFast.packedGroup 6 0x476e2bb91bd288258dc39b91f114d6470c1c691db246d49d637082750ce2575a937c4e72c293a1e79c940e9cf33a1c73c52518666506a8facabd198e58ac8fa49658ec625928ddc5e72375490669a939f19b14736199841528353fa611c8fe8a37b5104ada80bf2c6e47c40ed8976a37715dcaac511f8e820dbc4ad4fb9893256ca7d7d44109d23172740c5f7036905de19981769287102ca028fc91d02250c06c4f8984ea3ee202cc05904ad3cae27182229dab1d8c19983d1082a3e22747c0f3279a4f4c0584d1b8666346a73bc295053209c459fc31d0cb62cfa6dbc2a71ac91d0e7e487630e8535c604e8b8e99bb594c37a870d2ad1259620a896499ab00d419a826d2acd2d861e8907923f2263624884e72d49240642e8873120124462fb809f1b6d1afe05183dd0bee292c48881b288070a9c25743a38746028c1ee81332c7e19ecaa5874127b2351c32c91ba8747359c3b4963f0cf6100436c898d0ce242e409983a70bee3b543a083a307a202d499e8d470cb241e48dd93cd15b61aec2488af72b7e4534137828e874758fc76a8d670ed219ec20086d9131a19c485c8133074e300c1d186bf03f207fc5fe91d919a90e8e6b387692c7e19ec20086d9131a42e476a8c030ce204cc1d385550aae19148ec840307461bfc66a43a38cf6100436c8b610ed6244c463891510ba359c1d18cef1f2a49047d74cd58ce204cc3788cd513fa1cc41478f39223d1afe09985f70d7e473428f91bb09c613a435d8785035a19740ed86308d7f19c49e68adb15ee3a3c35f93fa931b04cc1d3867b0dca16e44c686570539263609983a70dca35c44c68cdd07a2351c14e4cdd883e455c8a18cdd097526363728133074e421c2c186331e5639dc77c80df131a06b47bb94bd291643d47f3498d8d76263273bc133074e021c04f8509229a39da8ddc5f70a3e1aec9fc514d84ae08549b44de9810237a289cd1cd0dde1bd404c8976824719e439b8735013e06740d581230895447e10a8256a2072bdc62e4fa98e6a4d240c3963698bb31743774f9b89ce00ea76ac1331da93e166f8843a9dab19ec37d91072d663f645ca443b87a2113439a843a8f3f1d042bb814509d23ce4b1b9441030e4d24ada879f1ce939de37282992aaa0a54795968101f619e476a932a9be317dc1e88df11f0a11326f8c18906a5359e09981589acb17ac5e184d691f7028c6e185f707ae23ecae34159a29a05626b0c7312a29331e06b84e304463316271853b2d492e96937845682b30564b1f8b978e8247ea5b6c13b27792b1658b93be93df27bcb3a8f9a93df070c0e38fe49223044cae048fb83fa07dc05183151b86435c15180d909c65854a729425035e3faa46dcac5243d1cb60d786f1055e00ea226c4e928c105660ac9638887717dc27495b52aea062c9e2440389d256d41888bfd11350c462fb84e90306177a0acc8db0bee0804188843b0146113493a840303b605644f78882887708043dd85f707ae1e2c8de872711f6100c30f86211cee532c9c984550132220a201cab512e633142aa930e8623236c2fb843b0805056610085f7014649d40ed8ab50622175c86b94cb05ee056221dc0a304020f5cae38dc2880708043dd88db0bee0f5c3c591bd0e5a1dc448a88bd11a61bec66384030bf22db41ef8df1124e2e5c4888ba488072ad44b98cc50aaa100c11b94cb2c86060421d4cc78df61eec8dd867b181a447c6638bb696db1eec1eb85f70f16080411b94cb051a2db489c8d6696db1eec1eb85f70f1608dca65828d1aae08046b286331b52315c6b048db96da0c945b6964f062a1d9c37c96a70ee2245445e92a5044e1a347d483d72206236a480d2cb120258c25b6cc9f25a224541eb964f062a21cc33d96a70ece4a94113815716da0b3a923c1890bd64f0ca1f524195e22d9c5d18d4d173947e68fc8d52a47f076c33e4f078aee0cc256aca6315aa46b276ac3cd2cc5350e23c868e8e1f3b543578f0681430f3c15480a10e1e3a5c19d8e8c81430f3c154815707f63a5c04380a1225a44c47a28d42a4270fec7e280a1225947f615481cca3f30abc89851e58bf24bca8edc57727aa47d28a6c6d90cf610025b0c74b0e9a2d824f7c5ef13de51b439687292299441e37d8b589b3b4fb46ce9106a35f13a407790750e6a37c28a6c2a9283649aca488402a26715b45ce511f8df62d9a884c5772b6a510437f94ec998f4b4448a88732a224f0437f8cc696db0a6c5b6470f85523d0438781cca17b0c8cac25095a6fa27d2422c33910893fee1998fc49fa71ecc73ecfc90ec60f343d3952d0c3e39f27e2d41b1f8a055a7e5c86910ba1a247c84faf976e3ebc6294b2782662c7e3b38bf296372c84593847f1635121e58f848692871c4c4a14b6d96da327a73bc31b062639dc06c48458cf221122b1c3dd0ac5248e33a89229f6319dcacc4e978cee59ba749c759217910ee21d93a69c3b02e4a5846c182661b02513c1332ae111ee032847a92b704cc9b143bd877a289a26bc4d712b537c69c495749bb3035c93f41c9aa2607226a1c0f32889236e2f58dd923c6294439388da9a831c2c9594c9f8df233ca198cab50be254541984c8d81de49ac2784baf8e82538a5b6d6a727823a4a562c2a920ea387449a853f1fa524fe154941f1d2e2ff400747678df22f7a340ce070982430a320c2ff08b1))) (q (ReplayFast.packedGroup 6 0x17d413093d9171d09862ac835b051e2164877958707ba1af44f2831d1c82431488a80db2d3d08ce2fa90fb07ba2e3c147831d01ee0eba104c5f5039249fc3b186cf17ae02e41b78b8f26ae0a3c1c78e8f01ee29ac0d641c98ec6255c79240fd8b7649d436780190b761d7c66a85b5039203f409d81352ace1cdc19993d90ef60a5c9af8294839317d43af8cd524fe1cf421881c907ba36b41c49625071e44d48028d4f21f648dc96e82631afe255414741c98bea2e3c1479681236e21649e992dd01e6095207ec75f19aa01641479681236e4db4b2692dc803316ec39e80fd00321ec406685b50392156456d8593237d07262dd8bd7003316ec11985b50ebe00642ac82b30e7a09b436781c90d76163c09d81351c7633b42ac862714a627449df8e432296457c1c0804501d201dcac087e103421fb40488ef6839309d42dd85b50ebe1e043c287830ab209b46d682090aee517c0e4829d1e361ffc1308299254246cc74642618b6a1e0c3c28dad041215dc130958716390986a9a885915365532119c5bb0b6a0f7439e85f5102508263138a53051251fa0dcc16b210900662dd875f04e209b436781b90f0216d43c185bb0ebe1cf400c813b026a1aec01d95bd242a4a342724019814616d43c28783003206d42b180b90466073c1318499281e0822119c5bb0ebe476a0dcc28304fe129a07ec0fd03724aea07ec5bb2b4603f42da41b9837216ec2da827104da1b3c11980590d760a6418e80fb1fe908ce3af87810f0a1e0c13a82711cee1f2488f8333226e38ac39a83c1001d06e60dc85b481fb1d0413a827104da1b3c141827f0dca06e406680fd0ab22b6c78d858d0d76164c6ba826104ca54d476a82b105c218948e8823305ea1acc5c68549175108ce2ac89e51c82449c77a864d04650b8676a82610ebe4724ae68f9d1e4a4a2c03d837d034e036c9df803d07fe0b845748b8717122e2c2fd947e84cb15646ba835b21a2561c4f28e41224e43147f18101037a0992130c383107903f61308ed5162e03f4358813508950eeeae9816909823f820adc6812181048e29d8f9c81fb3b541588261162e17cc27987b10ebe1d042c1835b09221aec01d935701fe1cec3cf921102b6048c70e838d03b20654ac380fd2cfa3e741e680db0776285c0e08a5d1a963b0c74c8ee904ca363a52ec35b1b563d2c7b182651e3d285e838905d20da3adc392c2d9265d0eee7ba8ef71a96421207ec51b01fa4f720adc38302b64e320dcc1b90e49098609d8fb883734aec1368b1704ea1b941418271142e126427985770c4e1d043af87350ef6003c90883b7077609849b280d50372485438b8adb13a2390c894915f22c641040318de8942f09d439a828304e24bf2392c725142e4aea529c6270ab22794595915e942f09d4372900504da1b3c33b8e86904b14ec38b4725a5761b3c13a86e504da1dec79c827105621d7c13f828323b64844a41844b0c4e197c39b80ff026a082470e83830e4a274488b90412282431c10588248e4b189c09a8431142e0264002933b034e40dc6ba90d12b6e4cfc3928dfa942f04d40d681e3181a56dc1ab8a17220e2fd41f38be2942f0c8c50b8a531dda0f9c69e4a5397562e6c7de8ba0942f1bec92e8ba31f7a2e72104ceab041120fe3b1840b12ae4d1a367c043105616e4021882b0e7e0e6c2dd87bb0bda35b49d883d723723c1a290c8a7027d10262f59558873b1cc452e404387360e7402143ff86b6362c8098fbf0d664c8c50b42e18df22eb2021c043280a09d4a0484090eca0b8418d86ce85c30e6c94e4043a812501455d943f00860ffc204839b06b6294c99c86e50026148487582951c8a421c03382c301ca4464041932705c220fc94c81bd03763f9c535904294a71b9414b404387fe0e6c3dd947513fa294c1368633288a10a4141827b0026421c7228fe72ca243240728043037a3542a22c6e500260a64b2889dd202e2bc2a1fd409087250143dd8651285b59843c55425806a008412b5409a80a0e6c11b5407a1c614c48745405957616ea9d6c02908412aee3b4839b15764eb4982c7b926094feea1c92dd05a11b7636e8780a7bb457406c44e587ba028cb0a84e50366098c7c653d58bd23cca9e8c1cf10b1026e539809b13714f163af87b70f014f0e3db926ca77b1d0cb0053b18e7e184a9d6cf5b2c894e9e3358f7b09d24eea9cfc479275d481e9038a8a873b0f5c1ce538b8dbe57ca9c4cc7f007654649c2c49b1ef54da633595b4a0171a446074af397a207ac5794c558ebe1b74a9447ff8e6a1ffcaf58c552c4938ae1998e2b07892e3e3af8cd524fe095c4fa900a8f931d7c3e48cd504ae27745c753638926126c9ab535faafa5872667d57d199d4d0e0cc82d0a36713bc62e8d6497cf46ccaea4be397c64eb43a7875117cd26e64dc85589eb7334495d4f49826a06da15fc0031e920afc7ad46cf8ce22ff4367493f8666506c8e6944b08224cac49f831727614cd69b68daca65719dc0c293491d1a02741fd5305a8ea194479952fd801e520ca63828ea5eb353c01d41f586660ffc1e581f49fd30cd47f452f38bea04ec9448430a36f52ec8db52b394d655627ddc33504da475ca738fbaa543414414c4f078f764a7411b89f1062610247838ad4a4ff1d7c39e8a5d8e6a1ce452e47ff94d61ffc8dd4ceda8be04ec09a934919d9) (q (ReplayFast.packedGroup 6 0xafc7a34b1d82662fca533c0832751275672386a30d5e39141418e108f7731440ac8c468f3b16fc313478982662604367470782662ad436746dd8f761e2421c865c8da70cccad281330d9d162e175853526221e3c383456383fa036220acc5d0bb5100609d8b1687e30f5c39f87b523710a461138290872b07849a04287850e029c0998bd90da233640148401283a089c7ab8c24850f029c66c813317b20fc463383231c260fc463380a7050e336c099839519222f640668cd914ce0aac7a884152bba32ec6bc8771024a53cc48f4415970a029c66c828719b60334155813317b20fc46338323072a32444bf8cd70e921db49218915123e0494439888f114e158ca0c8171082a078c1608432882b029c0998bd919b20fc463383230e92490c0928415184a17dc0d881ad0f0a02642d9828719b6299c73e4563857a2e1220ac3f118ce029c099839519222f6466c874d254a0f844f4876d2caa049448a891f03c621cc4478a4b262e2e121f8c28719b603340538cd914ce0f441f882ab2aa61054612866b1ef63e14a2784791992492465d441587a2105485690a3030a1b4a1f8c3d1050e336c066873f2d160a1c66d80a702662f6466c8227254a3094a898cc907a242b40b88ccd25d233021cac28719b60334053884f19b10a1e0538cd9050e324436d83950ac610021cac3f119720a1c64886db17b2029c66c92d1122a21741ca8227258a319c0168d1c87e30a1c64886db17b2029c66c92d1122a21741ca8227258a319c39f85f70c26333448a885d258a319c0538cd90cd63e146648e3112ad0e560538cd9050e32449688915117a19ac0538cd905561b6c5ec944f0d3a32ec23c858b025a2c72143c0a719b24b4448991a7122a234c14383f107291b4e9c282af286a48cc6a943f187be0f9c63383ed184a0cccb21817113aa33240538cd9198215b486e83d38dfe1e3ca2384d90b990e561438429014e33643c68a670842249c74e86ff0bf2078c2358133053649641e892472a0e3322143c0a719b210040998562814f0a1c6668b1d07a632441ca80a71b9a336a1e9ccd107e10a1e143960f07a50fc614393e6872b0a1c1e980a719b60e5461283ed1a950e561ef83f118ce0a1c669925107290fc61438cd3014e336c68583e7199a324436d8bd906462c741f88cbb025a543437d8fd719922e149ea879c850f0a1c58e46c38eba1b72143c6d3014e336c3618c67050e333469281f5192235d41ef8dcda446221c8d392c7198135d63618c671a4a35d43af926d0f0a38aa692c287199a029c66d8c251a4a37341f6959b1921373619080a719b653a46604d25984a029c66d8287199a32ec8e98cc0946f1d4c1b294bf2449206619083ed272d0a1e3618c670f6e16c465d8d751982029c66d828724da3092143c12d0642053451b881910d205b450a945303c60f7c1438c908d87342c191873d199a1b0c64887b907e232eca86963519910fc619180a719b634946128cc107e253a2361c0a70d86336a6c5c1eb1ebd35d61cf8cc1014e336c612813317b22c740a686e3074a32444a78d51844e50726a5c3df1ce23242053c6d31aa232ec6a58c2506421d6c3d88b1d277204b442d8867198228542b380a7119135466a8936718cd35b609688e1182f217445e8c169aa3342c666875b0f62033493686e3184a485c58e8c9112423302692cd2519b6352e5f180cc9a4b34946858ccd0d8632444158f5a9a4b342c6668d25260e336c93687b91a9534966858ccd019a336c6928d4b99221b0e0f586c3198134962fa8f328d87592c3614d0b9982342c2d88cba9a1704cc5ec935116391b4e0998bd88ac7033466d8cd30e8e00a43b689150da6335c2b18e1a8da703340148cdb0e8e1db448a8cd317b21bec5c28a670ce24f5c65c80a31a16089c6b986cd18ce0494928926b243e2a74525456399a619840668cdb17b21bec5c2802911da342c1138d730da61b343478c67063e049423c941b0822158a685c0a3019a1da425783fb0536370c92c4c17868a1c8c7f94be38f6249b25dfc36d074d2e86129824100752e3e300863897171cec8eb811f12a92e2603480850a564a62574c36108612aee3a08f392a15297671f8e430b86377a3e4c7c91a1634421ffc3ff097e13346fc4a53842a04cc12b46439be213a4b0a93a6889b512c39b80ee83170f442f584e9089a55d40c5872b0e6a190c89c4a17a71e3764a6349d1845e274247ec7bb11f927460998bbe92cb030c060841c92af245448988d3234e3672070c0e1215d10ee274843b2c2a47d241ec7630c61204e29184f5251d0efe1df833c8fc712f43f147ff877e526a298c80d112e168c298969d12d51f266858d248a0f141c3c5479f83a607547924681aa6a5b046e687168c4b0a8c16944e58e16305a1ffd091098e37da1d7c4cf098639221c1d53526150e060db93d103690b86010962c852b3e342784289aa6a2132132c2f113fd098e79f8dfd02ce3eca130cef11b1e1304777420980c601a471e41c98a6a14cc8aa40fd9ee236ac2608f6e803303f410485bb0ec6335400c927f039216d435d841b027604d49b6803b2c4a11dc8ae80cd15b615648448bd700b20a3a119c8eb286d082607e80190b7649fc2da84310bea072420c841b0f621cf43b18cd5019a259436782091e3605741198261033a1e2a130c5592b96) (ReplayFast.packedGroup 6 0x69c0d480908097133c143400980123f1c03b906300960754874854321c6572c2d18cc0809701b40048fc700ee418c6b48e1102ce3d4c02593eb10b1012e036807720c611440048fc71ad2012c87080e31c22059c7a9929505e210fca61842528862162071cfc71ad2589409980e30ec6353c0e68de91c21038e1c4807720c610fc40d83d110b217c4048cd6926c10026036804b21c23b34071854300ee418c0248d6903a256440b0815d14d63d4c1ad8035005e03fc80e8047021e438c03495cb19820adc12285b90b7617b4324865921d200240e390e5066a0e2c1c390df02f60bb405a8090871752d43d3881b07a206d2122c1d102ba00dc01081610eee46dc6a78a910d22091215bc06d1c22150cae5807720c63b340e8815d005e012487582b721ca0cd4b0486c919ad0ade27c82b6866b0bcc29f8848865704440e6406d8096438414b828f0d2a0174708806d1d9a0adc27984f91bb2128a15bc03f0aa61f843f680e3012501b62a195ca809702547668501009611e42a182b7065601b404690e50a32118c24481330b0600bc00f89cd028204b47a9406d9c221404071807720c6043ca52806c86573844766889507f90ade70890db1d9a14bc28087ef115a22dc47f8827056e43b486c86eb2dc64392135ca6f1f8d043e294852721da504c87440779c220cac0f18d4902d63d4c414833508be04cc0ee96430222073487090b502be22a41ad8caf071655343a2875f0b72438c230804503ba437c06a80d3203a501c87481c101ca018c0f185830b2a01dc76681b30faa09ac3ee83dd02f6439427992be80ef160c0ee90df01a6438c0e080e500c60eac2cd817b1bda118402281dd21be035404081c101ca018c25a84b7021e1f8403b410f842a42ac103803908c2437c04081e311261f0c9aa848d021e13cc342868b09e2535448290e521b6114c65144b591324a5c449929926aa0b7427994d521b50eae871804501ca0eaa22fc1e31b990eaea00939c86ff09ac872433583c629ac414432b83c635240b58f53105204446b487330e6e0eac76684b506b60dfc199833506560734870887f21c6501c41d8531007e43a40e080e504d6117c872483b81a64d9222fc08d02e2437c01f90e900c6117c048817ba1b20b8c0bd409180fe0ac437582b321da0244175883a90ff04440e690b4896b078c0b58f53147a20a222fd01d21d21f54870805b0b2e0504a06845f08da12d487288990b865c0a3eac461266612d21fec7e91b310eae0f18d4902d63d4c41480e500c6377c51e81d7203a02040ee90df01a6014c04390e9038204441ad8333066a0cac9ab814108be165c6f690d905c605ec8719407216a1f520bdc3ab010221fc1d5808102f60ff493c89bc9bdb3c0c1584de982ce3d4a6efc829023605726ecc46d21c9058e0df81bd21be058c7e34d89a03a48348724d49a0c63624708404980920a1a299c6eb21d914c6535901c8a5f4ac46cc40e19122388a04ac4cb1c210126ae580f51d9a38446ec93ab0a6643b407c906301ea3b3407d90db01b61f8495887ed0a62377c6f48f5300923844031803f21c642d4a0384c70b2e016c07090eb21b23524297869509e6294c15980948093384401f864521c642d4263805b21d615642798049012a42ac15982b70d2a294c86c45318a6643b407c906301ea3b346ef8de90a623d4a6f4c7e10fda4f826efc1c1037e43a473d90de8a63438c3f288311bb214cc8768e1100c603e483180f51d9a03ec86d80db018214c4a038e7b266e437a298c7df00fe47bc86f8e7b21d214c49b68fc69bb3384407c9063018237326c4c82902d636247a94dcd905205ac6e64dc3878243626a4c843215514ce871853301f6436c16f8e1100c603d4766803f00fe03e483180db0182370c6a492b125ee01cc4148dcda6da3d4a6e1c0f920c636de0dd81bd203a29ac7e34da38e7a1ec4a924a8589d256d47d78c5d11361cac2ef853b150a1e2a6bcc4e9142d32de39f91b88e53028c55e8cf509d256d491786f30e6a1cdc394872f054658dc65b944905a935d60da829b1d4532460c482a91921352e965885b25520c8c1ee84af094e0a6c18083b31bda05c40f194fa9a4b0f846334d1d84920aaa685c029124d33d60c3857f2c6d08e611c8d6499b70f7416a82cf013a36da66cc2272909334e758951919e933363ae85b899770924a0e866b197533269a08977250132ee124944f0dc61cfc2de83dd236932de2fb94e5196e176a201c3dd197653ec5258113080532ee65d8ccd080604d4664440399a619ac6d189811742100c01d4cd3892649ba666c5f7130257c465d8cc99d0a16da65dc9810bee1cfc1ee878b01465a2c3258add22160a8c8d04cb9a6923eba655c5f325593246969899498d31e0c1ee80972cb232aa633cc67024a4b2c42d885d255222249f7938698cf17dc05183dd149606d40f18fce984b57842354b85a8ee57fa593cdc31d3e3a324e1c5050ab216c424f46b381ca4dd233fd0b917f914be34a849e89f715a48d28915117a234c91d8c6923d50a062eb89c284d7118c27d852f27b6024a10ec5390cfd07362cb95c0827f09ac10e81cc814f04fc0998bf902661acc5f980a70daa2fda13ec58d094904fe13e8281027e2c9a58ec74924c23daa140c133050a09f4140941d163a129c88346b384fa0a14a0e42bf8d66)))) (q (q (ReplayFast.packedGroup 6 0x76c0f0901d21be0fbc9a54091a1d2023c0738ecd00ae021c8738cc121c60054872852b08ce00240068f531c22010407280750fbe225c25b87550fd222e49588069010a01246b481df00d606ec0b181bf203a437c08c948b219e0e1c87693290d5200ec10387bf020a041c466857080d7021c00a90e50a5601a4042804911ce0b5c03580d921b615048768a6721b20b742a7408f802a439487184670a56438404a84b7011e037c04880e501d6436c47589d48123037c29c801521ca438c295846721c2023c048882d101e00347a98069010a00240248db70ff20b5c0d18fc70202054c0e28087043a437c1f481ee838b012406f8539002a023ca54855a8347077ca8240df802a4394871852b08ce43840478091116a439c0768a12811f438400a90e5001218cc32290e7011e384204ac01521ca438c233852b11324a5c45b80910c66191487380ed09ea1532048c893115600347a9804f002a4394024809521ce14e42ad84f30122136a04ac893115613d412d8091891616fc33d80cd0c4d018e16587de807f30443134015802a3b34031906301ce14dc06f81a2802b438c031906303e240740dd8081012a00fc048850921ce13cc00a90e1011a012413582d701b207840e290de84d712f4292806901da4c520f8c0950122143c6b4819d0f16191c134409581221424873806303e2418a01fc0910a12439c031906301da002401f409180c6418c00481a321ce03b4048803f8a7a00fa048d0e31c22068c8738525002a43842308069012a09ac2fc806320c603b40068f53009e136400493f527ee1f7c44b881f12721d54048863304d2407404081030376243c0bc934b0f7e465c2b683230cce482a048c0090346439c00a90e127ea1f94418852500d209ac031906301da0234024809101b20b5c15b901d04d2175c14086470c6200dc0128475079a4614a0f80a4856f02040dd86b284d7018c83181a321ce07c60768009007f43a40e0863503e2002400a803f21c1025600a809521c1018e02482b71d9a018c29b85090a290716175853305c5018e87390e3001200548708e1127ea1fa445c92b101d2018c15b8ecd009209ac7e38a6f056607440b08021203a020417681c7038a43a486f853d061a106454d42ed8a4a0054870808d00924a6416b80d90a7e43b453382df21b21f8c86d82dd89e6534a135c52501fe002400a90e11c224fd43ef880d256203a4031804912d643a43248269061a407416b808103864a6207fc00d1ea603fc080826a856f039c29b82b6834b25ac2d1881711424e7200ac0151d9a069407342b3823229ba00ac0570092143438f846d09424f6400a90e70a6e19542ad40158092143438f805708da128457b867b0b0600347a98e110082438c159808d0012131407480750fc2499441a813101fe00545d0823521550ade32b884c81bb0374ae240e79c22439c0068f53008e0024ae580e6848b152414340e78a06039a0d2c505034505ee0068f532c26203c3f684fd14f1037e024850902f63b343f880df106206842b041a38a6e01242ae41a1801218cc32281f1038243a20bdc00d1ea613cc284810f94f23b32049c5bf0c55024600481df03aa3f1c38a9062811f4fd49848812807f20bc95893f51c21003601f8ecd03560034047803f1d9a06848318199203a06ec00686330012439c07681f1105e4ac470895cb25fd00fe0068633021e4384708817b20c600fc87395cb01ba00246d280910fca43a44188aa2807f00fc80e819b001a023e6b48d46807f05ec8318e11007e037408790e1011e00342f88633001205c460a81b3105a0f6c3f6809309e621020bdc00d032207e4100901d02f656447e3417b8cae384406e806300fe439c0bd81110a4a438a0bdce1100121f7cae58da48223070c004880d103e239c93b94a705ae0fbc1ad83a9083a437a087c10f01ba3842087c00d02223f1c23c86330012384454690e70cae418c0878714822311e400686330012044497790e91c222a34873865720c607040f8810f905e4ac485a8da481cf369406e93b6812303b4004803f1b4a1f843f287ed1062024ca578c1509e63622035c04900d60b7487690cf21bd01b61908c4b243100362da800d21ce024400690e70b2e438404a858300123844022806d27e902462cb84ff21c10036006855880ef00243138b2b21d10036279800d20c6160c2cb8e1121c242d40728045001201d4036c7e111264d54871400d8be6165c42685372c3d002603b90630012439c32b806d0322068c0d2901d012243840068ecd1c2200fc06e800921ce01248e1856121d214dc1bf40918cae165c2de8eeb051101b603b90631c223d4c0b38fc70012439c00680491ad237fc1eb86570b7601b42ac81191d0101b632b82892386158490a855907ae1ee429b85f7036a54948d68d7f0b690036708800921ce024428490e509e601b403b9063032640740d08f53020606a46b481671f8e37fc0bd810f0b42112487490df21b614b42e182dd01ce0032048c06d001215648734009a1c61494004854300ee418c02481a1032606a47a9901d1c22572c0b380411f8e0744048820502f6038a087c1d125de36a408e883f021d05ee03b90630092074410281c7038a43a486f92ef1b52102c08e810fa566189a071ce11010235a42d0844921be436c16e92d481230024036c07720c6) (q (ReplayFast.packedGroup 6 0x2f848d28915117a3d645ef91eb09d211e4b0a9106821f2fcc5f480e317c2469448a88bd1eb22f7c5f686fb09f62d6207fc56912ad03b612490cc81c7038c86680ed17e6038c68e40e181c6278c07f8bed028a0384014810f17f6054c0ac811906ba17e41a786ff0d9e2f4c1f38bc920de43320acc57713c648f41998bc907ce1b3c5e9411982a6043c5fd80e3028a0aac07f8bed17be056437f81190482433208cc0ff17da043c0a285ed0aee19ac20a84ef17f60e442fc80e3055641444f1803b1ece04646774159a88e41444f185d709de11ac10a803b1ece2f2437e83e716b22ebc5e9415381c2043c5fd9231122a21cc07f8bed01c60514155905113c64eb468586ff0bf235fc1ae817109de11ac14d821500763d9c1d88bc881c3038c0a282ab01fe2fb45de955702a62fec3d9818d0c36038462c8be917b22bd40a6876b1226219c463815907be2854749831f09623a243b08bf682b3180c5fb84b11fc20a2c800415381fe2fb40718145055641442f6874102a6184cac14153977a278c5e9916507da19ac37f924d0de2553c2fc829b042a00ec9078f67179105160718b1e81ff038c58f810f17f648c42218bd315ea03fc5f44119975e4332070c0e30da20384567410f8bda1ecc07180ed17e6508c86640ed8ece038e071809527b203b406f40e381da2fcc4f18bfb01c62fbc08783d702b21b4c01492d10222244c48e8bed234e239453293ed28ce1bec2a186ff03c62d644c6907929f648bc52581131775043e5fd80e301da2fcc3b487bd27b2441a071c9e30ed21d048fd80e302222fb49688913118e469c0768bf3021e0e8a088c57719ea442479c9348821f2fa45ec8bd30e8e049ca788bc917ee0ccc13a876517d200a4272876b17f6050c48940ed821e2fbc24b8a6113c61dc448991a701da2fec0888bed0aee5152088c49714c21dc448991a7122a234c607944f0806367453285ff27da15942a189270dfe1ac41ef86f1026a2d8410a938881db125c0878bef0c862fb40768be8821f043c5fd849714c215bc3b58913234e245446989e3181e513c2018be90be6110c5e9811107a205145f6856d0c16437449386ff07be0f4c0d791f902e2137a088cbfb179235e40938bec821f125c0828a610ade1dac489886715ea278c5f4809507e202d45e98bc914d239f45de41058aae3fd207fc913118e469c0938d4d17922ef41e8817681db1d2c24b8a6123e63d542a184d923ed038638493ae812b038404a891501cf1dc48d18029177902565f080e717da15a43d98bef117a234c71a809508f22d6437d8bf3275e1b443b8891d11ca2acc2fd8be881cf1ed45e980e7177a468c6f888df122a365c5e440e78f662f845f7878513c600a43b884e906a62fa40c18aa10132027c1e68fa90ddd03863d98bef01c22fa2071cbf91e9a1a7c5f940e18f6a2f4c07081eb15e903864f188e317da15dc79c94410f323ea4ada40dfa20e2fca056c05d094502ae7e987431fe902562b495e8812317dc1ee80a31aea12ba047c74911de1ad203cc09d05a101deb108e4680eb17ac648406ba342012630d93b305fe142a00ac3d702824d62004c06b20c6018c0e8801521ca00347a980091c22010453780ff056604740b0901d0092192432b90e921ce572c0e385c301d218f2024c06b20c60124102883f081201da031cfc721c60054872800d1ea60024708804100c601d404a85a680eb00347a980911f8e040400a90e521c6119c29580092b96023c874896b1cc6203a031c0791c2202447e390e300d6418c2d190e900c64714ae54063801a3d4c020801521ca438c233852b001202ac87380e900c601d2055d0e300d6418c00a90e50012472c05585bf0a2238cc76688ad2562369203cc00d1ea6384402080911f8e040400a90e521c614ac03590630012438485a81a521d202b487391cb0b7e38cc45692b100f102b600a90e500124fd407087de815701ac83186490092547204ac89d114247743f480ab2ae502467e3809121ce13cc03593cb20c50246279801521ca01ac831804909f213d476690e10e3e064c0d4901d012203a47084091838600347a9810121c601ac831801521ca0244407881110422e240bc82d70b8643a40ea91d10a8243b416f82e521b60b1486c40918386150c0068f530202005487290e30a5601a40359063010a00244b590e903aa3844ae5804100ea038c08887de80d701ac04895cb2562024487380ed001a3d4c00495471c2101ae048806b21ce18d407681c10012202a048c091216a0a1a048c0911f8e00347a9806b012a584c408882f0012037c05687150c660054872817b1d9a14442ac40df80d602447e38095001a3d4c080801521ca14b40e0808500121fec0728e10812b168c8714091802a4394035852d038202140068f530012384402080e5012240740eb80950b7e063c97b808900920b5c06c853b21da0bac1728dc321bd02568718e1101ca00347a9801521ca01cc3ef87e5112220c471981a109e61562048ce11001a3d4c00a90e5170601ae03595cb21d2023e02493de80d743a40068f53001201240478e110082039403a87e10fda01ac29c86450ab613cc288810e80d700240068f5321d2384402080e500ea1fa445c87df103e2034958808f002a4394871852b00d2021487380e71d9a015c0488fc7020206f40a988e700d6) (ReplayFast.packedGroup 6 0x2cfa02fc657051101266a283e7196100563d9861b27420052023cde1097e378a00ac61b03a63c9403585e50eb6580400a87b303ae07bc023804907720e7c2e8404981da074a023c1d30bca1cf43d9878b00d6074c2f2861b002a580402485b11332070c0c68f2503ae360c5c880d903de07c4ad1849f01ea1cf43ad93650f660ee42e88cd5008e0e3c953827f00bd011e024806b2c0226640e1861b03a6360c2f28f2503ae036400a85b1031a03e40688b9103de07c4066849f0eb61ecc1dc85d101fa03d413080471be601fc65e8cd506b61cf49b2958702662bd40b894e101b60f7c319837d0d7a0a3c0318c65044e0b6c3f981c125564dd488884ad160d07c63ad8f250f6639bc1dc93c30ba107be2f281d30c3601acb0081c3009226646c18f2503ae036407a81ac83af07643e68fa683a704cc07c806b2c02012400a89990c36074c7e487631faa03440c685b90e8215dc1ae8d7f28be3a245c58bbf292d074e00a813301f2012403596011332186c1d381d303de0bf40eb80d1160507be0e980f905fa09e410f8a1d026600541d3806b00921b942dc81a918b2561c5a741d3826600541d380f9009201acb0089990c36074c37285b903ae09346bf945f01a214146ae828e83a701acb0080490c36074c0ebc0c10b7235fc183945e83a704cc00a83a701f201acb00899901a20a5a0e3c70f1e29070e30d85e50a6e14ec3f340f98c3600540c687b32bf24ecc3d68731149e521c37840498f6617940248731149e066c6ed404980d658042f2861b1332012407c85db149e116c0cd8b9109de5a2c737933d0e7e004c372960b019a355c6be84c11aed03e63d9872b01f2066caaf40f98e721ecc39585770e6a01acb0093b30c361eac2f29395002a18cc2ef86eb199613a4b4583db07ba06ac70180f9018225942c89365028252ac2dc803d1ef603341cf89ef1be632f4130815b0c9a210c6ad87eb0776211ca478e1e81f3012403596010bca186c2ef9287276601acb00853b0c360c442ae40e79b761622035c0e70ec657e44cc871100d503b62f28e6e81cf03b4073861b0f661eb42858731149e073c4cc83cc81cf03b430d8f250266039c00a80f9074e092a076c1ff03a600544cc861b01da01ec17f853f133e1072076d3b30e62293c0ca87b32c664eca073c73f002a186c3d985e501ce177c2ed81cf0e621eac2e883b927e1039e30d80e7002a1ecc3d693b30e62293ca43846a81cf266429f8713234100564cc861b0f6603b400a81fb284e080c7b680d8802b580430d87b3002a532c28587ad05e603ec073401587ae1ecc2f280151bb64eca00ac7a1002a0c942dc40158bca0f5cb0081c301da4e4c07a81b3038e176436d861b031a03ec5e1934725ce1cf42d880150e76008c1df41c7ac02070c07693930c3603ec94e8d7f074a16e2076c1c30c364d1c97387b301ae031406a82012c021554337853b01d9071684f9097098238020e1c61b133225cc0e28183038610341ea87b325ce4d1c0e3945103321b6c5e194930e822c9a0e3c5e51ac256220e2c7b30bca293c39591e083871ecca65866f286106fe1e68c2282b305645b441bba54647fa0d4d44f0555069675c907283472af42bb945f033258da0d0c6d31acd05ee3ad85b882f337e40b28dce82ef131c7bf4175aaf61a6204ac41f198212ec04a41738e9e23a20b7c66d0d39058eb04894682b32744624412fa6d6447208cca3d256a51ba087c133177903fe5fe8f4081db109c56a80e78e620cc204ad6bb075e45a42638e4a809f277c4f080e317c203b45f68569012a2f2408c8bd301fe2fbc0738915123a247c45e88d3103a23944478e351c1a05640878177009e17f42e285230c6d013e0ba8173009e4a644738801100e204445988b1025e058c0f591990c7e3c9ca9084ff0a9e132c0b7417783da591c31f410f821e03b4071811901ce245445e8e3508f23dec530809517a62f241f18e0f060609245ac41638b86388c31b415981da03fc5f78bed25d22fa207fcaf501fe4dfc04a811917a6043c3358bc901c62f840768bed0ad21cfc4f192530ede2454489968b117a234c43383dd1c6a433423c8f7b020a4eec7e984d9177a17145348f348233043c08c80ff07e2433208cc0ff021e0fc408c40ff812a2fec5e4810f01fe05641f3844317a505665fd80ed17da05645de8d0b0c162fa20accbfb021e02545e492312356245437f88731849054e2018d1c812b0254016810e812b043c1e88153012a32dc8664095812a43320a9c3d1021e1cfc5fd80ff0be21e2c33580e317c203b45f689e32462245486688bd11a638d47068479024a3dec082865907a23e040d88171030a0604a08872d0cfe1364662889a81ff043c33580ed17da038c5f08bef01fe48c20a2c66b01de0904129966d09de00ea076c10f017e03b415541199a3a043a05fc10f0e7e038c5f085e90cd613a408c80bf012a478c32194fd17d24eec0a240bf81c602fc5f7810f26d21bfc5f08bfb087611e473c8be8823302fc08793690dfe04647c28cee8233038c0878be117d2469448a88bd23d611e432140bf821e4da433580bf05f2278c0a98bd302322ef40ac93bd0e2246820acc153021e4da437f818b19dd054e221810e828b11e451595c28233043c33580bf05364da437f9165241e2fec6f88bc8821f043c5f98be901c6))) (q (ReplayFast.packedGroup 6 0x3c341029335010a01fc75085a31e0108165228aa507ce28a20a5c0110306021403f808302961cd42ea85d91dc23c3437782a31e0219fc4128f0b14d608147508ebb0b464be20a5c187030603fc2f5801107ba01f49598205036e090ca558f8103aa08fc26b814b09de0b8a121c07d010a01fc31280d91d0a13b47508ebb1b2a05a4b5741d5a9560d4412840ff8bd600441ee807d0aee03fc0d98183030e0754a5084ef09da0b14102937104850b162bb81d529421cf42f591bf07ba06cc0c380c3058a10c41c08c6908322552162c577294213bc2f583dd0e7a04ec26b81f1054e0b4c007875d191d090e1ee820501b206dc09d83e903e255f20eac3dd0366061c0c185770bd647c4134803f0a82081491781b70276052a0d9c5eb03660d740ea91ba81ff1cf449e401187ba1cf407f87b12abe004407f87b10266028c12193d905920b1437c8a70858b020404282c528210b2637c8a6c858b0b1437c89ca858b236443c89790df22882121c01101fe1ec40998081010a3a145188aab13b625e443b93d911ae5044541401181fe004404b809d07ba01f411cd44b05520cec1e38417037d03fe00880ff0102021455f8a4d15ca2abc0f985c90bfe235c4978a43141e0ccca2540ff8022028c55f8a4d14f62b94143854901fe0f7c1f683e7141e54e451940ff814617ac07f8097013a0204042808320aa40ac82382c9058a0bdc11c92670a7a07843164239abb2336a07fc9510abe564a008c4670f62004407f8183030e025c04e81f10dde1bd415389771ac903fe23387b101fe2afc0f9c081010a020c5268ae514662abc7da945c81ff004423387b1013a06140f880ee8023090c23387b103e6027411c83fd08ce1ec412182c915ba06640cf809d01460044572808101fe29245188aab152e0f9c9e440ff882a0b2439e807d01fe2b5c3ae867119ba2e2c95685b481ff1d3c0408083153e1be43008a3f25b22882008c0a3082a06640cf8097013a01f40c0818501fe308c0089665255a49442378a490df228fa237cae508de11ce37c8a7a88df02045038a831e462aaa1fec4670f62090c1648add0146339a121c4670f6201f41218157812e0274051807503020614154815701fe10540f88cce8487119c237809d048600dc33b84ef09d611cc8d683fd058a1bac704848d0ee61d7c245448d826600dc03e84730e7a4efcb38839f00310ff606987b10e7a330c007875d0d821b844f3424380fa119c2378af70f6206640cf809d091a090c1fe90a90b690ff604b80a307fa48bc0c184ed0cfe194a246c193033e02741ee873d054e0b14376803b2362047c39d87730ebe1d74245c77512b111be3bd941c88cf067c39e91be8377583c0dd44639da63c4c3578f04837702cc09981ba83eb3a2c4dd41bb8f6e16c49ff83d103ea06ec4e741f593c225ec0968489146506ee04080831482258c53f899b144625e46e28875045e21ac5418a6924da27ea059c0b3250a2b7a059c46701662b7c099808108de06ec4b382870ada17ec97188d5119648e423141bb891627840428081037646642e485b5064a2a920ddc7b911aa2364465887912f242cc56b848d010a15b42fd81bb247227dc0fa8a1e891b29fc05a8a288917122c2468cd11395123604280810b0a11fc4e4448b810a0204a0888d5117e497c4bd446f88de2a3a244d44d12f111be4eb896d08de566c540446faa924d444628a2d10ca07d49dc8a0088cf02cc5608aa9152615b404080850266172c5f788d910f225e463e81f508de28143ad90f30bf2119a237cac303ea28142378a9288eb04b4a1d446f8102182c233d09312e102ce0598ade88c742cc56b41c795ae01fc04181c708ce3b2c76786eb0d463b5a0e3cad708c601fc0418ee50dd6071a233c07f0d4a1a9c78486eb1dbd118e042807f27063b42230c46115ee25541fd4461855241d42268f3b0de50b2e39a857b0aee15e420a8c8d059600ea22fcbc516a601d45ee445b829a3012229d22f08a30f742f58cdb1f023592224c67b08770e8c95d410b87a215dca7c818902164bcc896442781ae3caa1c8c39117dd109605189b914e5098e7fb826285ab0e0416a43e9827604d40cc83e908334bb416a441580720ff633c83fc8813022c1f743fd854e0fba1f8c08d1f350fbe3788f2d0de90fa6897803a86a70d4c5f743e38f6a0c6c73943db81864bc21eac4a500ae0b521e9c6f9188d0efe41286ee87771bec69c43af9a2231d41f38c9a87571b5414343a7826609aa1c8d2cb18f90e2e0998bee870f3dec14593ae84cb0bcc132437f8f3e4a321a9d2c518f90d3e5b28d6716d10cd60c28e972a4a4d248988f3b0de10cc609983a6861b1c7417ec0290ed90bc61cf82ed82660062175c5f1284507161ff81c485c7150401f42dd9f6e486216bc74d249d01e61ee807884fb11bc13e42cb87ba35c215bc6791a35081e06a820685670054a4642778cea09da0c5c18b1f0909ae0278bf884b707643ff40078e1a001a126d12d1889092e33593ce843f1cbc6d9421d818e19f2103c0d72b1107c633892e082a31d640a841efa9d21c8c9f441758dc641a41cf875f0e7e19ac4c08e85283a4ebc0ba8c552906285c23692f483af00a43b841d3844e04944bf8520838700a4968418d87ce319a07ec167201103e61e791fc81db0c7c39d406b81ae13c2031c7850f06) (q (ReplayFast.packedGroup 6 0x2b7c05981bb00b629340bf813303061d6c3d880111552275c05a8a811ada25b2008c05b0306368c0998011013e016c0c187b10022293402a8da3016a05fc07f87b1016a11d403d418380aa04cc0bf8a4d03060664526817f026601540c98183955228044eb8ab703060c844b694e9151d064e5078ae507da064a0ccc081010a2b0c5028a951525064e04080850b924884aff419193161bf44fc418394020fb455b414b825a206207fc99b0dfa29b204fc9870dfa272a03dc94b00f6368c37e895e80f702044a9896d12e2258c791898480ab03fc39e805b06661d7c02a808500fe06cc03d805b02960f0404f82ad149a00441e8873d010a067c0c9878b00c60e7c89f9081085644920a5c081010a052c07f873d00b60ccc3af80559f1a01540bf807b0dda160480240ff813e016c03d82ad06661d7c0bf801107a21cf403e8021006e06148fc90ad0826189c0c2807d0102021489b87830bee03fc14a80d91e5e295482b80f1165637940b5901081ff061401080c52a6a549c0d6405580b601ec15783330ebe1cf403e8055281e00dc562405581fe01f402b80551ef60bc207fc05b0bea027c03d875f07a206d41e0839f1c55027e04f839f0102021403f903d03323bca04fc05b00f60abc199875f02fe1cf403e8f8d0dda401408a84010b0101ee02d801102fe04cc1cf833307a20f240c282250ebe1cf4042807f0106444c76d8f8d1ab2064c88b807b2162060c04f80570aa23dec07f8ab9134e08bc5f7418381061cf4199875f010a444c7c6807d056e00ea03dc083010a444c03f8edb00aa01ec07f8ac31552182c549417f80b600440c589b10dfa29ea0a5c39f2079016e5268abf00b628cc1f3808101060ec443988892aa207ac4bd40ff98be445202dc05b15c901ee284946880b701f4040808300b6457407f814b1e4a3e746c186eb205a05fc4b2807b201a35bc040808312a240ac31a8abe82ff106c03e80d906b602040418d6f20464744079837306e2240a0a5c0ff00b600443d8873d029605fc4ff8083010240946b786e7121a4f348069021085629320bfc05b002203fc0a587a50106020481886f10102020c3388ad7204e1abc351901b18c20a14811414ba2ba1d6c39e86eb13fe078483385d30c5103fe02d875b00221cf407f86eb1f3a27fc21a906681ff016c0a5826900fe020c7928d8303b210741cf8eda80b71ec4008873d00b603fc0bf801101020214041902905ee088c0428081010640a400889fd203e1c2c81e8ad7010202143bf904f0d4e41620bfc01100b61ec4099873d0102021404189ff02fe40a482291230dd2085448693cd2032404481a842b132627141178a490dc638820bfc01100b6052e3d8873d01ff06740cf878a80b71d6c39e808500fe020c7708a5500b63c944ff844f0dd239d202dc07f010a020c7708a550366521a008c73d010a01fc041801101fe060c11f805b1dc229540a58f251f3a55dc12d812121ed052e0bf801100b6295403f808501063b840c1814b1dfa54fc220414b810a016c03f801102963c4407f8183047e090c786414b802201fc042805b0306295478e8efd01fe063c750823f02963c320bfc0ff0306004402d823f22fe01fc04280d714aa063c7508f0d1d563bf40a5c1911e01016e11f818301fe004439e807f00b6035c06a915d0a7e108c0bf814b031e526c10886ed0e761d7c3ae82a315ae466c162846280b708fc0c180ff00221cf402d8d6f02fe073c3ad8bd71e4a096c14a41cf9ade01fc0418f1d1dba020c03f8d6f031e3a547718edf0323168c102417f802235bc11f818307ba3e740bf92df05a105fe03f801101063b9c11f8f9d1dc6060c07f82431db9016e11f818301fe004403f86eb1f3a016c3af875d083e2b5c8cd814b08c6063c0f9405b847e060c07f86eb1f3a1cf402d94390296526c10882e6829708fc7ce818301fe0044040807f1d663ad41218eae80b708fc0c186eb1f3a00441ee807d010201fc917814b0bee06bcae8805b1d663ad40da8eaf0f1e04949bd819080b717dc1ee81af245e0304008807d039e05fc166803b00b610920f9c2c50545052e11f8f9d030603fc008873d09e20a5401b8251031e55dc15181f30296291a162c20500fe090c78485a31d490a8e03f8eff1df63a6c2d18a93154a17fc5474251847e3e740c180ff0022020403f8eb31d6a090c7578b7b1d59090e3c78205158617ec55b423f81fe0044040807f010608fc0ed81e114aa3aa437589ff0c4d08fe07f818300224dbc8ea873d14aa526c227873b0c5201fc04285410ce23c447808ad727e61a8c7688f0f050a3bca0eac381094d06ce1cf8ef2830700440c1807d055249ac9958d6e830701f490f82a91ade0604a5640ff80ea17ac00883dd00fa03fc5eb818309c215dc0d98f39030e00ec20c83010702049409e8191146612245f789c5171e274a0c8ca3b091227aa0c1c13301fe00440c8818307ba01f4042807f010613a455e8729133a3b8481786be832313a452a40ff87ba1cf407f87b12abd03fe2f5801107ba020403f8083149a03fc75495d11d5e2b941f38a3282972b0c1f38c7c81ff052c8f885eb030e03fc008807d047e528427781d5054e090c0c8831708a1090e277807d0bd61cf48df8e8d18d107561ee82d305a207541c0423f87ba00440c193fb0bd6021403f85d91dfa) (ReplayFast.packedGroup 6 0x468c4f6405d800621cc00882fd0e96274c4bc8a2880b7234c008871b0e9a067a02ac0030022016c099807d00aa1bf404f8a890316017203ec011044e01f451580030ee101f602d809f0df2073a02eca2b0ee1016e099805b00ba26c44f0822f1595017602d80550df62b2a02dc00310ba004433581a9044e04cc8cf89e080ab000c42e8011130e3e441a1830d1315000e001813313c1000e001887312f228ca001c05511a621740408085017e000c02e805b044e0d241a181250e46517c03e86fd0b9629c203ec081010a023a02dc05d000602fc008805511a6217415585f521a601f403f805a80fb0f4403e945f031253e409d8135225a4b5c01d405d800602fc008805500ba0aac041807f8df61be44cb405d88f20cfc42e807d044e086402e834906863e44092831f0172020c24a819100fe029407885f507a2227c94591f915c60fba03fc01100521a54042807f03263c3c77c847d038e0de434940b9802221741a187211f2223b437d868f0052262a041c9ab0dfa29d2001c0bf00220cfc02a885d00fe020c00182271f2202e424c8497229a294c0bf8af700523b941458eda8173015442e8003044e0d2409280b906861c8c03e85f3017e1664a2f857b2a32033a029c4e3198a1bba001c0550be602fc42e800309323dec869805309d2033e4698081010a033a029c5f310ba126486988d301020214b06805328be033e02d86fb011f172c4d0400380aa000c2bc84e70cee124423b400380fa015400885f310e625e446988ed0102021403f80ed0e421c8c190808f055e2c5c07f88a7255a05fc23c8029019e051400183410d1e3b1c7538aab0dd60f042e68ec90b163b120a2c5f300fa023c15792ad010202140a2850d1e5e0d0480c40ff80fa023c15794ee811f0c84390801100fa03fc0d981991ade044c9a4803b0352023c0bf41b380fa0204042808320521bd40899348833301f42868f7b02fe023ca77417f8332004207fc3210e4217cc008807d114e03fc0bf850d255a023c0ccc3a3140d05fe0428083216e0d047b040ff80fe020c76083410005023e008802900fa00d4422867912461cb412c8ad70dfe023a076c05510ba01f41a28125114e03b458b82b700220e8c56540ed80aa21740c18011068a0494453807d0be61d042148769010202142cc80ff055e00ec076850d02fe051419880292a161b9482c417f810202140c2903c81db01f4157803b010201fc07681851d5903b603e82af007621740c18011068a0494076874108521da40a28e1d14aa1bb41bd8330828b01f41578185007503fe02a85f310ba060c1a281250b3201f40768741085201fc04180ff1db635bc1e88185066a47e41ba93be81ff01f404080850106143481486f5030a4d22076c739063e0d1409280b906de44b205fc183123e223c42e807d055202fc74b92130306089c1a48343024a0c7ca0d83df085e078c52540bf830610a403a818300aa247c447885d017e089c7e28739063e1cdc1a28ceb29b902fe42e802d11a60d0c391847300b7020404285cb1555015643980ed028a0154536805b144646bc05f802d1505016e4bc805a817f01540768a6d028a247c4478a8100b6234c42e8081010a06ec1138e91068501560768145123e223c46980110102021403f80832822015407f81b3017e2aac099817f05520e8c01480a321ae3b941468eda817f089c0cc8133017d06668d784e910e621744768011067e0d0c0cc83a30e4258540148d428367021404088d3282221cc0c18429036503fe042808111a650444398183085203fc0d9ca7100ea28844bc8133139503fe042808111a650440d98aab037604cc07f41bb8022060c19f817f1ff60e8a0d9c8730022021403f84e9235e04cc0cc83a30146129c0148f0f051a3bca05fc0bf002101560a28873080604cc33d89cb12f201520a2c09f028a2a240c5ca7b047a093c042808111a65044335807d155e13a494894612d6d027e56581b315961bec4cb809f010a02044699411134221cc4bc818b131d05165448f7b08f222f48f58a9e81db247c447801109e61be40dd80ed028a0aac0e7c6fd13550516042808111a65044439885d0306089c37e89a10266261c7c889790692262c7e6898e81db021404088d3037650442798873028a089c0764145830610a400882ab155601d4099819881db13cc439885d01da04cc0a28f9112f2281c01689ec828b234c439818300fa020c4ed89bb01fe46740a289be81db073c09988d310e6060c03e80810106276c07f873f0cd6094c120802d252226fca2e89eb07661d8c07641cf8376021404088d3282221cc0c18429067e25e40e78aab00ea06620e7c02d146506ee4398a830dfa266c09989cf12f200b451141b38df6266a0cfc081010a172c50041838022067c507874d03061dba0cfc0110306075a0c9c08500fe020c78786eb1dc9060e526891510e6060c0c94199936a276a0bfc8d310e6020404280ff033225e40bf419991a621cc511897901fd064e0088769159606845198979074d060e0998183122a22f442e8789079600444f08a0f243204947c8822712fe3dec155852108f223f454489411f0a2aba0c1ca33026624544398979009e00420bfd411145903fe0408085139e50444eb40b3871e0bec1c6409f8266261a03dd22d25b5016e09989ce80ab28840168a748023))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac382888511ba070c0f9806706c505ce3c68b6b0ed209ac64190bd02e61da4654826b04171f046414173988e2b24654820b051a05cc21686a504f50a363a386d10ed20c0414682d90546296c3fe8a370a6a0ad607581c103310a8e36882590d4a289c1138e18851b1da49c38e2710ea089c435922b144d082e3a38d390ce2082c907829b0de21bfc70c88f914b5082e3a388e91c6e4b244b085350416214213dc88b10d6486a127c4c5050d08e62638286843f1334143421389820a1a048c125012105461f68869111224ac8f68a1502a210b45218e2f05d203ac3068284840f167410241d3a54a074c4f442038bee513c24b824f047a4c0ca8c41fd83ae245442e804f258a30320fdc24f058906fe2fb83cd0dd60d3204ec33925ad025e15483d1012e0b4c90f8317048e0274226808d0471027615483d1012e0b4c123921f062e02240df409787a2021c04b809d047206fe0c28181037d07564888256832f2e5437d8cfc82b3028c0ea41559fb25aba0a3d3c7232e33da0a2c85d05450336463886706420fac0a683690d5a16b203fc7b3197501f62f891be80bb04cc0274043828a12a2018c0310ec21ed438587a9087a10e40fe87610f6a1c2c37b93a106b24ae2018c031074a0e6c00e8c5100620e9400e81e3040210f43da81fd2d1207dc1e687a90e4e1eb42fc83a7088e010c2f5862300fa0d1c9208d351a762ed4ab08f94808700c4100843d03fa5a240fb83cd00b900c6018807f00861d6c3fb82030e0e4c14324894d22fe4c3a021c75b0f6a00c4066873d026615642da8adb26fa05542c98043232a47849319095051d01fe00e965c80bb1ed402e403180621b8c10085ba8063568c00e80310f1241a47418d3f052e0c6c0b1891903f616ea018c7b50062370418a9417081a324a018c01d2b4604cc0a380310fea0a6414b821313fa277480b8bb48063051cad1801d0f6a04cc18d8313087e00c486489b7287a46540ac87310e66065c8cd82792352008c01a807f014a0d7cac68b78832f5274b244031826609ec0cb8031003e095a0cbc31b003a568c69f816303ee0f320a3d5a3002501fe6cf95cd032e01fa047d013011e0ad477440fd81fa39aa06ac13327f9007600e959d2c7d02fe3d585410f5101763d487ad25ca3ec410f401d803a1da43da81470b6d00761eb83550f6a2ad4100801d01aa01744b9861f28621154a35845880bb0a3400e80d504022ad41aa87b50c8a017405f82f30f56081c98742f38f6a17c41eb8dda81ab103ca66401d8be22ad41eb87b5003a030406a86211bb64c3a00ed2bb04020d543da82f306e21eb430f801c86e32ad420684051722220c4b980992a850bce3da820107ae0bcc55a8b9112e6187c3d283e301b10a360eb891d11ca4d1c2fc840b07ae1ed46e0839b1416115c11b947d05190dbe7f583d485e70bcc32041dfa672077c1c24355802a58fa1a3c7b514a2376c1e6942f0f5100761eb801d08ae0d1c99c435187a630a2151c2a321990d0672f8fff02d2427219ac1cd2bbd0c363aa9462860f031c065862e85fb0e7c2d88018842338bc521853507da0c8444788650fb610b42178f9123da03ac0e0821085f70f448fc42e78eb2053443388c7142a4a6c2d542e386424864464885b0bf2219c506850a85a34c5c7c842cd892a05ba164c4c7097e395a162c35505550a8e9628398851b28244d4400380061f2a142c00326e909a6001921c84b7000c82f425380064bda128c0030c21090e001931c8483000c23d423f80061f3a112c0030f89085600192708423000cad54205800636420fac0030fa107ce001951e83b3000ca6f41cf80061fea00dc0030035071e00187be8387000c40040bb800602ea0ddc00311cd06ce00192988353000c3e3419f800624920ccc00324b5064e95b8c7c83235b04412853b060e49ea0c5c61f1991060e43d8cb282ff07640ed8f24828b1dfc56d40ff918e219c3ac814d0b5e3a4a068c0d1286d03b6695875b01da03fc9398b3881ff0a1c695875b01da1ec407f8aad1a0e0e9485989431a4230ec097906481e303c40a28c3d167a04cc5f685b11a124c6467c414581e230f46958133167a2fb40768d230f621d6c68f8145194235b44708cf910ba48647c88125044e4f64453895c828b03b469180ff928a34aa078cd2b01da2f8c69140ed9a5604cc5f6828701da33e424180f1167a4c9497d822f06462e8c8e68c7a81e304cc5f68c3d06420a1c0768cf909064bec59e40ed8cf62ac42d882f11a562cf468485b11a3e0a1c61e8e29029a03fc6508d2701da03c42ac84b90efe3f8a07fcd2b1a3e19ec4908c7b1b460a82078cd09167a30f40a68d2b1c5216c468f80ed0ab212e480440ed9a3e368c63d892119a23282067cf5717d903165d186fb1a4502fe06180c51a290246048922d1f4102e69cf8d511b0902de15593852a2e06a204fc12d182d023e809864d057642ea042c5052c15020e099804281031c8c967407f8c46597c3d6407d8f5a511c2e7878a80bb10143d680d108a9016e3a98d7a80ab17dc2748cf50aee02dc98691bc8023049404840038022000c48a81d7141e000c48a91a30021000e09980550006004402e805b239a070c17e874b1549016e02a805d000600440c1842900ea016c3b7405d90e6060c040805d00fa07d44df407d80ba000c439801112f2) (q (ReplayFast.packedGroup 6 0x1b1a066cc13179a3e545be407580aa32a403a8c4681775984819895a80eb1da42dd813300ea2f9457a845b02522f1a03ad6610e9a01d43d9807d0ede244c433801500620c8405d8aef173615b450a80cd07be35045d540bbacc201d43d9807d1eae1d343b7891f111e24544398913002a00c498b80bb025231d4601856d019a3202094d661288601d205dd66128862c2203acd3d188e015409983ed00ea02ec19081391e32280ca7b8913123e05948d38867017102ee5f78af31e3101d6623813300ea552c5d6863301c22b248d1832107da2454489891f10ba469c433888f042238bc52182d7284210bc3808703259a072c182828480eb311caa5805502660a1c05d86d7025201d469e83ed02724934489891f0f92469c10880e0825302ec02a813302e634f205dd54b28ca0f742fa805502661db448a8913123e469c44781292852078c05d842d060206cc0e98bf5120232120e9d225084217e430586ff08a600c20d9cbe5120231d205dc76d1226469c03a803103662fd405d8be483674a9493487d68253552c02a93d902660f7c5b583ed28362fd439c8339067627a423094dc8177182c91240b994063d5c02683210e9a295c4478f1922ca0fb492694f5042250848f6853505be0704355825d01d606cc1208fda813f14d41424055817203b402a96b3003a359c09c8915013e065a02acb970db61da43dd82871ace02e40768055006204a400e8139123a23944898867234e2454469874d0642295c0e981e71a7a17fc6b580ba83cf21747c888731a622e9c0f98c7c83a70a1c6b380b900aa00c40948d2f07520c843a6801d1ace04e4489886714ae247447291a7122a234c69e80bb8bfe57fc9f68a6528ce41dc1fc83f714b2152c12180bb116249e49a585c90b8e15cc26e4129803a359c09c891510ba1f649658a030062359c61f8c07138217fc1e58723063e401a02acd6701da02e400e80f10272245442e80552596280c6038f852575015600e8d670272245443989130bce03b4092945f00aa0f5c9458171031219cc6b387690252074c7d28b1883a71bf46354139a4624aba02ac0f1003a0152094c34f257a2dca078d66123f503b6b1f80cfacc2524a05cc6db1ace2fca048cd551d0501b609680b8806301b4048812909e603b4067855900621d6c3dc83d7050e0e94939947521fa03c456d40ed819e347c69580cf0c4e04a42798287012215246848601074a15648af40cf967a02441d29523025213cc3dc89f114c60f5c10080ed0f1a033c55a923f174a061411b92c30be204642d886db050e561c19a932d29565a8c130847f221e056c15d8b9282533394668809082432b6c14340f1ac4e127c78d85970271033eb30809100da20ac3dc8d23019e470418b406d994201b416940cf8df62e8a036c06d0df62cf406780f102420c841f694e91a11033e06781d31a3d033e67c8129019e30f459e812d1c2e3422094c6fb00db0cfc03681e708522e8c1ee912f02520bc4048406d967a07b40f580f100da089c61e815986420fb442f406d83ce07b403685f517460f7409480f1167a10a41028c351a0e20640928158840b07b459e81eb01e218045688c3c83db079c68f41598df2056466f406d81e22cf40368c2f1b1630d20f3cba32cc202443db807c8253024409487b705d604a459e867b019e2d8c0e98b93025a385c5cc41d38b620242094cb3d0cf6033c078812916c62e7c19083ed29d22e62094cb3d0cf603c4201812106420fb468f81eb29d2337c87892268243033c61e4117825a159c171406d86420fb40368117164a048443488891256514c8f6842d085e290c84582db0c0a08142c381011b4d04861f6885d10e63e4490c8121044e04a40e9842d06020b0457583dd059e3de41548b0883a707b40f383211116221c446886b234e2394a2991ed1c5e422c52c82e9039d048690c81291f220134113896907da1d4c190809115a21ff4a3d842f0c0e083c445886b28a6000c2b593e50d06199413d4117903204b467c406d87da2a9c67d8b3726324ee4096885b10ba01b48d388891c5e290c216842f05d2070429a80eb04a103c60788090819f024469186e31a46074c0678429012249b43c1906902ea59846918ab101221d7c199866b275e507480294490242045c89b41d381221edc9368d22819f02443c680f0818b0c8c1624091819e03140998bed03a632846948ab1019e348c15081d7127e245463d885d06460d0c1138091062f1be467242a19a52033c69183a30541033e69482bd1a52033c61e81d7122a21740a9813317da19ac0fd8981044e4b141a48c7b024a052467c812d167905261e8823d0bea2c5cad892ad28ae0524a8c42bd816e552a067cd290266552c69480b7044e033a035c66b07de531c0358a1683a7074c15e8d228627001c2fb83d704ea2aec5f38787195e48040d8840710910af615e8d291ace074c04142bd9a52359c01482bd0266007469589d9145e1bec6b989a3044e540215ec2bd062a074c15490d705410af606281d383a60b4a0f9c2bd2781074e6948789187a07cc694801d0f1230f469592d103a6245467c885d27722cf2179c3d10666309c1e1956d2c8502460488d4a85b3120c14342d382662fb2162c91f111e2454439955125b65a84a6c42a381d60662146c3e1244d09ee59c8dbf167507ce50c8a2a8387) (ReplayFast.packedGroup 6 0x5e00b875b0046021c061818b001a405430f8621002a00f4a988470807b008c3248133280603c404380c30b62003480a80150eb6267423687131fa600f40f08266810f16c400690150046192430f8621002a1d6c09980d901323fd4a01899d08da00f40d682672936113c3358186807b32fc0e6866b0229008e01e8f9d0eb6142c207802321e6583c4a6800d0dba0e943cd83cc808f215c149827d058500f60118f9d0eb600342d881330f6e17c49bc81ff1e520f44a0a879f0799008e7ce80230e6e1d6c00682870b621edc9368043093e17bc37382d680471d6c28587b7001a16c4b0780150266005c1cf926d19aa127c17089f50bde0b6c32e837d01ee0a3a00bc00d00860a1a006c2870b62583c00a875b026619142858f9d069e005c74f91cf28060814011835b008e04540c395c1265a05041b6837d007a098465e910f0fe60032023c0170b6204cc74f86451f3a14ec00a91cf2806008c3358cbf0eb6142cb078205069e193c14386790dce074c02c81ab0a3a157406d839f04c2056c65e8725221d008e00a80170b6204cc74f91cf0c8a3e743ad850b2c1e08140118737008e09ec315938e808f14ec322850b0dce193c0e980f10356259428e855c804704540c3814100460cf200bc0ff0c8a3e746c1875b0a16195c143960f002a00c407a8557002e021c99d900f17224d340bf8af12b0e1dfc6eb81c5008e13340b5817681eb03fc3ad86451f3a14ecb07864f0cae16c400a87b701ea048c7d38f65036e06b40c782b3293647a414a8117073e561c18740ff8c8a3e7429d875b0a160f7c3278657050e16c400a81330f6e03fc57a816501ea3f247b28b09024606dc0d681710566526cb1892ab052a21d411788bf033e47a408b419f99fa360459040f58eb619147ce853b01ea193c32b8123033e06da0b2c0ff0eb619142858d830cae583c00b933b201e074ca0192c1022f44ac7bd4047822e05942e1804682cb0b2472f41179ca612fc72d40ff8eb619147ce8d830a16195c143960f002a00c407f81170aae005c043933b201e2e449a695870efe05fc6eb83ff02ca05ac6e88dd50b8636f200bc1ad002e02245c841178eb619147ce853b01ea583c285834f0c9e195c00a87b7024615740db81ad15c60f440c782bf2902561c1458f9e81ff1edc2d886450cae1d6c285960f1f3a0d3c29d80f5057203fc08b42b99ec63cdc34384b2833f0f44a4040f5956a4c3c07a95da822f04cc00a803117a6326408b8bcb1eca318a07fc6452c1e00543ad87b7060a0c0c07f839f1eca33543d782b91eb903fe099875b0c8a142c1ef8657050e16c400a80311c520b8c5f48e0d177a15b445d814d05ce219c07f8f1706c60ca425684b103ca067a171c6451b061d6c28586570b62005401882e305ba2f2c605841707a24fe40918a1117210b8e00a803119ee30c42b682e2822f327460f811719310d3e29d80fb2726380a12ac75b0be20954159434d9bc2170c729434987ba571a0c5c0150c42062a091c64501ea048c2ae430f98122bba133c1ad04ce16c417041e19f3a187c4ff81e1002a1d6ca23846b268225941db83bd2d5a0a5207cc0a305520fec90f893f1d2e091c187912d01f1004696292cb044e00421a3c01500610ceeb30969a81ab598406a407dacc201f219cd66128850a56b308294834b59840d2431bacc246fa18bd6610a0d0c06b30839c85d759847dd42e9acc24efa16dd6610c110b5eb30851685a75984b4542cfacc20dea161d66112b50af6b3093648577598473a42a1acc24e42142d661086d09eeb30861c848759843604241acc21ae211bd661269d083eb308eb8840b59848334203acc24702100d66112190456b30811483db5984a9241e7acc250aa0e9d6611a8d06feb30946c8367598492a41afacc2192a0c3d6610e7505ce3ac88548293171c865863a828b3fbc84681691c9904f609c954a80d7127424a89810bea3cf409a814908ba061c035413980aa213c3b485bb0ed20cc409e8055130204e405c8133028a125424e869502e63cf409a8149035e11ac16189fd052d06be335828722460fbc6b28645053905ce02a80b90d2a41a20a2d66100aa29843b48331027a04e405c822702660a1cb4d877107a2051448a413d82a6015209cc05514be046436f8129892e5a3460780530406263427381af1d2e48540df889a82335984b468497181e100c14383872d360f44066cc7f040502e615e805480eb17a401840558266552c0668075050e1b6402a83a30252046496889151226247c42e91a710ce231c37d86f92d4e04e4a299219166202e209ccaf517b6116c6a6845e8253598403a80cd2c7e1ecc03e83a30df61be45af8c1d016a2dbc22d8b86823301d41d18c9e819b01d4b1f8055019a00541d1813316160334b1f954b02320f444b78647293104663b4828700ea1b64066963f2a964b4448a8873074601541988015083e046492685f918b20d747ee8171227a168c5e7963118b5046637c8bfe819b552c03a82870db2015408c813d074604a4886876b122a217437c80cc825304643b48055066258fcb3083dd027a1aec6a3812082335984143805500ea04e4b1f910d0be21b643b4833107461dac48a8873025201f41ee84152cf6046416585990cb23c6c0d884612b0e05c457c8b09257a2c5209cd6612c7e1ecc03e81298746))) (q (ReplayFast.packedGroup 6 0x38e0048c3281c300245da40d780122e0206ac0091a6902de0048cb4815700246a240a58012341204dc0091915020e0048c50809f00246804029892605ba00ec3c11d79005682491750b8645ba007cbc3006100263b485bb2a9604e4014801d002a1d943978499009e0a1c2fa800f02661da4004942d0dca19642cb81d314964fe414e8af7279a0de40554009802a1cc4aa58139005200743b287630e5e013c0eb891510ba003c004876907ba0f44041819503fe58dc01880a529061b948ec8293044e4b14641408387a20f74aa581390eca1d8c39780830136520c05b409baa9604e404d8028816f0f743c280292a96126402785f5001e04cc3b4865d0dca09cc28280aba29a0a4a04dc72f0c8a44e427484e31079020e3c280292a96124402780d301064de443e81db0f0a00a4069808326f2013c88181ac810714141df4015aa9600742c680292a9600743b480150b764f642cb865914950056aa5813905d600a400e8491093217d405b808326ae04d467a81870062197c04d801507a207b40c2945a802b013caa5813903ae244c099800901c6320c00a8d0e813700a4aa5801d09221264027800f281e026cadb804f001e552c09c81d7123e223c09981fd06ae0b0492596b28137013c0048bac81070bac17483330895007600e963e80d70f74051809a803b00a403580b7009e0024aa5802902722eb468780ab009e0024aa580290272075c48988c7050e007469e833301aa020c69c40d5aa9604e40eb89130eca09d40088143017315dc01840b7809e002456640a5809e552c09c81d71226469c007813300122f445f28bf5024e2f1a041d4f1034600c2035c3dd03a629ca027c0292a96358c094954b023200a6aa5813903ae245442e813300521d8c02780b7130219ac0fd8227047a2c5c0c3831f0686038a027d54b005217d4b1f87b300730c6c95d4029aa960a1c099963f0072013c0a980b7047a00a2027c0ff009e002400781332a9604e40418b1f01aa32a201cc3dd2576552cb1f83dd009e04e414380b70cd64e2c0fd823d225658f406180d7014a157401c963b070e2b6a01cd54b016e08f44c0803909de33b4140864902f9013e3b485bb001e009caa58139127e0f441438133257602dc05c802980d64ebc145833a803b003caa5813300120384654820b1a79003e007954b0da604e2007d54b003a04f408583d70012213c07681330246075c48a885d073600a43b492bb03fa013c60695b718fe4b2c09283130dca455c69e80692a960a1c0eb891510ba4b2c02681250bea247447288d300520024088800f0a8e00c41fa83f30bfe29945d68d390292152c11484ab0aea0892091c10b01da552c1d085f31449042e383813c81ff002469e409f81d60b7c04f40d583ae245442e92c5123e223c01492db1c4a5a847a140b9855e57b201ccbc31db217c40a9866b088603fc0fd8d65007208f48bc95e5055602e49b18a851972520c9b484e906221cc42ef935b0725020e0048c8280bb15dc2bc873508120b2a004c6f900110156a2f803080232ba40c340098012004433d8a7d192a020c6b3400980aa0044679800907ba0b4cb1f40558276015402e92d106460b146b9405580aa0044636405582760044091800900aa49441ef8d0b01aa042c0188def19c1042e6c6810a81ab17e41e785ed285a338c32c860b0266035401840558cf6015209dc67b00520152091c123002204cc33d81550ecd048e0088318807b17cc25381e7079e12bc152803d14e6074c07d8424807b124401e40118022002412383a31fd20a1c01481d7122a0174113956f090611e4366812510ba4b140918c71146a32aa091c3a301ea0022008d54b0be60e8c004812300ba0cfc0eb891f111e2454439885d07ba028c00884af29fe0fec1538c631f4204d409d8401039a59ac1f884770075048e0048315094d03d66c6893e801f075c48991a700524eb49228def0dfe03d2004c6fb001e00745db8747135e26cc3b4813304d6359c1cd81d7123623c448a887310ba244c01484290e0e06845d48b771b8e4b1402686f904562e34004825913fa09c413a94831766197c39b872f163a1adcb1186ff0e06041c23486f31e56071c0d484e910a6212c0188309053e17fc6f79105222e0f7c0ef4009809a0d6c004820d28324e1c0b8810307be08fc65786632c6e588c2b9803081b3176c01840c586ba00c2007c6fb0cf60d5c00780c5089100563a58c96801f58fc33d8769001e300cb278123002a26445848b7101b22dd200ac01500620c8c92e9133029d048e3b4800f0cf604cc601964f13122bd45aa80d916ad03160eb867b0266003c0fe8c0d220e03145db410baa26042a007d63f2a9619ec21d8339004e0f442f8964f03da074c32c8b61131a41e4007809d29de06c2007c411030a29ac1e081f10076003c15b826d04ee0a2c7e0411786b62ffc63740ff8312477c1e88995248e0ab48d040f787be0bec5b540f5a3ca00c2077c47f050d036e896944a81b304cc14386e5002612c48ab83311cc23f4c0ff8105213e1aeca4a40d587a206242f58bc312de4d1204cc0352991021eaae803080f74cac077404380f639fa01ec4990695008e2f781be802f452c8a385c320710036143800d0086005c2d8849f00461d6c02b87b724da500c06a4023802e04cc42085b123d2008c32482550359) (q (ReplayFast.packedGroup 6 0x36bc05f879c81c3093cb0b8f708047008c06dca5d049e033e8aa903b0b86454204ec09d04720814720409d847a3912018c1890061026619087530ff9025e89d82132279020e82d91930b86464203ccdb51f2608e47c340539cca170c734402ba2923904109915280531d8c9ab8186804f01ec1d3802b007a025c09d8029010617dc067804f2cf6009c0298035004200dc0be812505b9014e33583d119a6027436f84e709260262014c3d100523e0c01380cf009e00acb3d803d012e02ac09d866b196e1ef4901810b05e6182c3a8800700a6050423c81df241100a603c80db005659ec01e849300523ac42dd828b020a04842aa82f281b700f401580792cf61b4c1e881850139033e04b813b00f602d401e802b2cf61ef452f849720161a74067828b0241033e1e881d2814b02340e3409d8cd6546434e849b007644b409f82af22350266029889a812f0074070407b81e216ea03cc01d026d009e0c4802b031e01e404680bd018e0324065802704c203c4316407987a2063ca16807b012e027403c80990e72067c1e283c900760bdcafe4099831e191c0184097835206dc130407b87a2063ca16802b012e01ec0db8261038e15048f3409787a20ab41e483c70e6e599a03dc18f00f20f4404e807b0a26354c896803b0792003c8f8839480f71ef40fb856280570f44169802b0b6d01e60d081ab038d00ae01587610e16385401ec01d024500ae00e80e107a20b4c00e86fb001204a409b401d812e05dc067803d03020614015801d00fa03d40139433263e01e2015c177019e01ec01e81850302009c2f8802d07a20aa41e1802b0e721cdc199807d24d602642309033255a52b49a1407ba83605dc01e8333031205c4067802701b62354496807b126a136437f9411014a326471780e281b748140bb832d04d60c7c01e80cf1ed20266013815707f500f61e8950f02ee033c013802d07a2099c13680db25e600f404c80270552308c17f93a2813317c409a8098807b17c41e880a32a0600f40d781b5042e04d4ade40db82ee033c01385f107a209cc0519503026606bc0da8e9f238e4a2406d4273805a049a136c177005a07e4a81812684cf1ce4a254177805a05dc093407980f2308a0bbc2a9014617dc0f690d70f7a0a140bb40238046456a130c189031e075a12ac78d0136012409980ff18ce09aa126cf8f1f2e170c798424ba56a00c2123ce47229e084c8ac416f82de2c6a0d9c1b31eed08fe10981dda0fe357c7f041b39ee208e46d54081810224ea0bcce6d1cce37aa08fc11f2136429411c8dfc823f047c12782051c01047e6fc804b213d0466025820502f1008e8af85c3207d004e01185b12c0e004c33880230232077436880130eba16c456c86cb036642cc08f41ef9c9a08e48b5411f83de047c0c341ef8922156208fc5f50076047c08a805f048e02620eec01300461d7456c86d124ae2c5a08cc0230b6212642ac40238046125c00980af026d008e00485bb00262b6434481190246141428886710dea22bc9bb8023053602ac04d83a71c4e03fa023c0d52332042a012c18b01b1004e02380252c0e004a0c8c60107da07ba068d3011259011e012960713861b4402392170e5e1d6c0c886ee808f0094b03824b01a2011c0ee80252c0e3afc3a985590be6270c90a85430b1a563c11f80d90ada182c4d293e91685011e0ee835b004a581c2ac921515b21b4402340d1804a581c12581dd06b6156490a8ad90da20fb475f80478eb603443d8858d008d092e65683ab195108fe68983ab1a1d08aea2c8f450ac1077601281dd2c0e311c1d58c4d03bb009456c8559092e0bc2023cbd702a6011a0a8d6a706a1022e57a832116922cbc587921910ba0542012c5b10bda2b643688013093a125424b813303ba16342cb8645004a0cc483481d30076003c115824b271e5074167808b058d077624b80ed175e1bf407040258b62165c32b81432b0e09340a0823f004200940af876503b908fe36885b115b2195c2cb81432b0e09340a0823f04aa17b40a1958714d6091c04c90be84ab125c610940a849b195c2cb85b10286561c53585ed0756002424e84972625077632b85970da216c40a1958714d6163411f824d004205740af81dd2661093632b8ad90076046c0c386690946091e28881ac847f00d413b815e847b093c8b0423b8b721edc2dc8ccd0f0108ae29b9320845301d40df81d683471c440db81a32dcd0896269828684371344143420d89aa0a1a105c4bd050d0816261828683fb132c143407180e20a1a037c06f050d07ee264828683e312fc14341e1890a0a1a0efc4b1050d076e2df85808063177401841d78bbe00c20e3c5e1006107162f18030837f13a401841b789da00c20d5c4ef006106a630c80308347188c0184189831200c20d0c57d0061067e2bf8030831f17ac018418b8bce00c20bfc5e5006104fe10d813e810b11b4042417d87a256fa045c08b0499000e0328002827f09b409f4177ace6236a0b7c67b090d05461f6888902a210ba0b2c481050d056e3bf907e82ab071414341538366498a0a7c759047505264b780308013002469d414380122d3a024c009009105060048d3e827b0024570413b80120f6209cc009248104de0048136824f0024b2e41238012591208cc0092d71044600492828217002468b40ff801232c2076c00919e1) (ReplayFast.packedGroup 6 0x5a0214ec02d27a50a6e0168f44852b00b43cb428d805a12ea145ce0900110a1e0168bfe850b38a40044281805a196a13dd26d001109de742800884e7185c004426d805a2daa135c02d16b90186016806084cf00b45ad4261805a27ca12aca390011092eb078008848300b4a2c423da7fe002211dc02d24f908dead18008846700b4a9a4229805a4ed2110c7b10011087e3db800884331de400442178eee0022109c75f0011082e3ae800883fb1d6c00441fb805a286a0fbc02d193907760168c9883b700b464a41d3805a107a0e8c02d19510736016831c837300b458941b7805a2c320d8c02d17a506be0168bd4835700b460d41a9805a307a0d1c77f001106863c08008832b00b45bf4191805a30620c7c02d194906160168cb2830300b4653417d8ef600220bdc77d0011057687f90a52012364c8b9411d805a300208ac02d27c5040e004802b0efe39aa06ec02d1772260a04ec009073e522c6d4824a807b45cc11c8e4a8057002404e80dd0dc60274015803d229205bc53996b281bb452408e9160813b027401e81151ee6390402080091c8200ac0ae877b0dc6127c279820101ba3bd204ed153013a002401e81030f6e4de409086332106045409986e305c25a5424f92ef14963f8c83590c518ae3902084c0090dc208ea081c5b5007b0484004802d02f6454c2d88583022a3dcc015859302ba1dec3bb8e41008200f40f1810903be2d0458880e5207e040c09888031012203440f87e502fa3f8c93b828d294d05f60168d9b2b9e54d4015813302f904260168d9b2b9e54d47b980410b0604cc01580e5207e040c0988803101220343f281091fc605f60e896e51b5a0af489383dd0432565c86240e5832a50b201ece412106039408a8f730082160c015803d207e040c402403d8056420c08a85831c8203947b9804114d600f47f1417b803a057604e9152823b087c72041158266454c04e812100df073408a86ba805704cc720811d05ea00ac0e686bb00de045600487770d22045208ec00902f6420c0e88e4102ba5274017811d066e1d7c0c3817d0b6201bc80582f082fb00243af8337030e16d49e2802b0d220b820bdc1331c8205ac30a8f73065604820bbc00902aa1b443bf815b1c16084c83e4157805a0f7416a414782e24b8c0c441438b6200220a0c00903be056c84f413d873e002209dc01703ad04e686190c10426381a09bd099001103d60d180f48063063c01841278e9e1d4468940f18dc60022029c17901e2081402940f181e2397a076c0ed0372390a078ce5b0b86378a016c02d01e216d2091cb4707562d2a085c245175103fe119800881eb43e42ac40d7947a4ad42cc40cf843e07c472e40bf817e012c0fd82051ca102fe05f8e5904163982066d18b042639aa041c083019a033c06b821f00a7014c6f340d7a2fa170c82540cf809607ec1a640cd819a012c0fd8e56819b39a410f9180810705e482681fd010502fe0fe824f22f500b6acd8008802f00b400b40b7813a38f4037c09d00de455a057cae7045e2bfa055cbe917a62fec0c88bbc81372d045a686011a2501fe01494cf168900a6305802880df012c8a9403b847201bc0ee402d94ba084c06740298bfe2cb2013c5d1017e4d746d7401d8dc200260048027003a00b400e85bb0bda009c18d813d001219ac014878d15ba0a9c32386590286368403f809b0076165c0a0800f06d629ac08580a583be182c1a0409b801202bc013407f80123f4401340298b76002401380ab00fe00a203dc0890149009e004801d026e5a343358027019900260938009074d00f608088048013048c04d8009031a03fa004c03d01ea01ec05b825500f6002437d80d6813700f404d41298ea21e542fc860b0189044631c80430bf2182c0b880c481ff02ac07ac0290246080c3d985ba81db3dd49b69580800f001c2f980b9037e00fc0df802581720092071d2071a9903560df851a809f06fc11481c70e6a3172023c5f9001d00760238137021604cc00e809b009e09ac9a88142809313646fa81be808f011c36d80d4808f012409180470156007412a40d58092048c09e88fa809319ac201804f0216159c2d980d501c61a7402380ab0c16012437f89491256234c2e284d9004e285a024c403009e042c2d980d5008e02ac305866b0dde13640a38403009e042c2d980d5008e02ac305875111ae24bc3ca80f10092009c04d40e38806013c08585b301aa11e48f588bb11a2038c26c8f4f0156011e099804704d5038e01394470cd61bd417c810b08f2013c8f588bb118e124c20185b301aa531cb5b941d006a08840ed8241057605040bd81df0b5202aa06ac5ef0cd626041a381bf01aa02aca2386f508f2124c24d87510dfe0a6c8f588bb234e4aa43c887930bf208a406c8171033e00ec157809b009250649a9826a81ab06fca23866b0dea0be434e8027298d01760df889a808f16f40a1804f00521ecc0f6809b025a2f2c1a3402980520d1c2dd402d84920b32014c13304d6009c04d83230052013ca868142805303b4093866b026e04cc1358da101c605c4016809b06460f742fa832500ba0b4c06a804706860d1411381251ef606c40f18028808f042c2fd885b10c62344472804709ee18da071c10b026e17d41ee8325046e03fc06a939b028500a607f80d5024e19ac09e8495027200a40889226817f)))) (q (q (ReplayFast.packedGroup 6 0x240038029291628f4a4e929e8053002400385b502c2485405b817d27b1008618b85588013001c004821f02be058401a80d3053e0084155827901e20a5a010c007001205840af8037053e0084017949d26d6050c0068133054e0b84a128139012e090434680f68013001c0148217256a057ca4e8161023648540158121030e1a4400482a72d6607acadb4029800e058490a80b6800f001c078803b005219a434b80512c0e16d2028c00701e202da022c075033e0362014c007008a0924078803b016e0f6c0144045800e03c44bf90692aa900a603e8c92800f00ec2da806b007604cc0378af5008a17cc003817d16022d1c0dc86fb00522bb40f3818d161100a637d8b330c0225849cc8cd915e1001e03781b9160200ec0378007024601ac3c6813315ea0fb402891430bf2026c014829b03a64dcc0628163077204fa037c06b0f1a001c01d813300de0454042808b0d760482045c02b0f1a047407082b328fe38143c78e46810b00ec144406f8266561c35d8121000e04ccac386bb00d61e3401d921507b6056c412958f012e23d43c780ec80d700ec0998085014208dc035808b00560a246868b3303d6561c03781768117343468782450df6338c15c8b9c80d702bc05082370da208840fe808b007601140358141059a0b241578233057e4744039c02701a901ae01d85b5015e160c04581df1fc201ac7b881011c7a010403987e100ef4994098406b807616d405780a1008a17cc0038237044207f4099806f0b1e29dc0a98121242a03fc03b828f00d6009a057c0a10116077c11b86d1010a00ec2da8fe1029a02bc0a081eb188502be1648e3d005604842cb80e08143022c5a88d1918a6077c830408b800e2d2c04280070076022c6278d131a6e07ac0a689210b6a3eac644811d1fca08ac0a4408b810a001c04580af0142001c69c40af82662fda050c03b1a66344c11081fd007623840f586fb10ba234c6268bb3029a248490c8fab190e049416682af046647440a383cf0bea06d2045c085000e00ec67f822103fa04cc0458d2d1ada2fc2045c13305b22fdc11081fd025a35b47eb8321188102160c281d104421bec37c81950406076a03bc03b00c501ae0f380ba80c7156403a8221037e03d2028c32107da4e644b08291146d001e003801d007608dc028855900d600ac12282e318560c840ed83ed008a53a46714051841600740d087850f0600ec03b80630146014453994e50b2e551416590d680a3082c00e81a10f0601dc01d8063014628943c2823707b60a240288a4b1e9214ec4f3858f0142090a031c20b003a06843c2813300c60f6c144807d019e2db412b829880c700740318085039a08a417786c880c7082c00e81a101863fd42cb8063010b00740998297053209bc0ea407d81f6073203bc03b0b690146105801d03421e0c51281330512292c0288361051501ae0998559246a00aa003c03b003a08dc69b806b02662fbc6738c43168634340d7832129d6001a035c03b003a04cc10581a10f0a1e0c67395b70146014402f851f29ca1aec23682cb06dd014605186bf069201aa022c55913ca00aa01dc143001a087c0998109008a00ec0789695093e080c4fa80510cae08040159015010a01f403b82832336023c045826680ef04cc10f800d00a2195c015803b01e20424022806f02865a5424f820313ea4054042807d03fe0a3c114808b00c209ac07080768117087c01d80f1008a050c0f6849e810b0a6c54e882280fb44f41278e3880a3087c0a18045007603c424f8203026601bcac396b280770214022803b00a206cc05b8657001a18cc03e82d500c1021600682d503a501f671c8fdd122e41ea028c133001a02dc32b81090286087c9c088410d760214aaa86bf21aa285a01dc045016e195c32281430c6604ccac383352ca20214089800f00762972022c1090286087c09982e700a20684397824b0d2e0114ac3938100b25552022c1210c8a18cc17481231c8a011411f405185ce0144ac380f1168e0b9c0289587024219140a18b2905b20ba2028c2e701e2048432294e10286087c319813327020ba4045958100fa016409c8051047e38f46e485a30d1a343a045c14302664e04092800d043e18cc57a816f04062bc402c8139045e022c05742e9ad463f7c8a2914b0b462cca173c657024104260a18108812f025c71c42dd9b92390c7168e3d0856168c0fb428783d60772120d13b224210ac83e41af831e0fb4621413f83a604fc40a41158482045206ec0dd178206ba06ac07501a9045e08b82871859002636882dd049e0022171d4c11a6d08ae2fd860b1a6d033e105801d24ad033611580cf019908ae72a9183047245da055cbad040633a2016c02d0155009e016802682b700b4115400982b6002216ece0b0011022e016808a81f300b407c400d801a0022132c2650011045e016811681ef00b407b40a1805a028216dc2fd00110b5e016859e85ab500c00442d3805a0e0a0c1c02d03050b3e016886e859b00b4ae742cb805a0e02164c02d06fe0022163c02d075d017e016805e82eb05d40044063805a018a162c933001102560168094857f368c004413f805a04fa144c02d05110aee016896485732f5c00442b7805a5502159c02d0d010abe3cf8008855b4f1400442ab8d860022154c02d1b350a9e0168356854b00b48ec429f805a) (q (ReplayFast.packedGroup 6 0x21a40fb86612cb6216c1a1868d258e285448581dd028606da033c065000201a43ed893100ce07740a181f7258e063a033c3210e9e1984033890680d3019419081f7142a06e2033c56703ed019603286af0d4a019c00180010e021c0c3a783ed00d6514c03e806f03962224445885d11463e4490c82310d1a086c11280e902ce094a032c00300020c84380870300ca47b47e5806880cb00041d580030cc20c843a7878d0dfe07dc0ef86b711e61f6c1b2801b87be065449a818280071bec000c00103a203c4000800310b6219c19081b903ee0d6c37f8a15029a05cc3c786a50d5e40046d4918e80073e4411380f12839000600080f100060c8442d920510ce020c8f640039aa23e42000c00106421d3c032807500ce1aac12e86a50d5e01c4a298083240a228c47b8f91243208b40428961003616740e5810d2ae6000c407856b00ed006e4b085f91f2208b4086856524324ee40b380310ae6006c37e8895091e0892042c00100ea020c90290a081071d3c38187010002019c355807128a61abc35283ed0642222c496842f085a290c0e08305042a477437e82c10686218442d88a50fa6167408681cf1212488c0fa820c80e30fb4038407587da0c848f6807190d221ac42e888b1f850196000832100ca47b40058c8280cb0fb419087010e061d3c355807110ea21cc902886b1112514c21792cd00c901c63a787030e02000403386ab00e207cc641407186420d0c0ac894f27323fe442d81c1060a4aa43e9810d0b3a073c0f582510b824af463a406587da0c8443a887910e6481447b8931111248640838a43085e081c216400b90d221ac42e887311160b42000c00103a209dc0ca400186421c0c3a783ed00e20194000800b0152295c4a7886b046a222c41b830b085901c603a83ed06421c04381874f00d647b4a2986ab04ba1a94357807d039601bc444888b10ba241c45183451f22041c0268235106620340dd81d92ae601c4232822480df10bc037842c80eb0c8438087030e9e01d203ecad100de258203ac3ed00fa09dc57889af00e901f61f68ac9168e01d60358a1480df06f4151406b8fb621ac498888b0f2a10bc15a842c80d3198419083ed0e9e02641b28a37038221b443588f111161adc21680690545018e190892b125a24c442e886b111e0d14b149452800f0274003405f814e001a02ec219000d01660d18006809705ec00340398df6099a011c01d004500ce0198205009636c2019cdb9049e3e2a011c0390c92195c3288033004607fc0fc805880470224046802280b319c41058bfd0d8900ce003803903fe07e432b820b028600cc0bd849f202a01645fe81ed065d0166101849e80a7081411c8e688053014c01491930472462201cc00704660b3409e817b03c619c402f8039040607b42fb89ad285a069c06a899d09b2016404a822b274900e6003817b006616d42fa803880b3001c0998d3717de04f4105829528f21b144f386ff04b2296c621404fa632343201bc00702f6080a019c2c5000d00ae5f78295255631f200fc13d000d006600386fb0cf61e34099813d02a22d9c5088bbd0352063407c8c0a802f05649cc894f06ee3fe40e08065013d002600381a3017e0332003c02b046e03c4015802f0012001c09982da8013005c015800d0112007c019808d017a032c2b0801904fa129412a8008803304dc0154017803200dc044808d04aa005c0124019805600341108007026609ec00c4037805600be00685b4805701ac003802b043e09ec95d802b0bde13cc0358063000e084c66a821f009e11e40f0942d03da331c08281210c8a017c01b802f048e072402c86bd053a1bcc378900f00ba29ac58281ac80bb001c23c817704120ab4319823f2c4a372470f8e2d1b1e09fc0de82e51b0e03ac9754059800e00ac23c805f02ee191403182d903c201ac10f827b0c66025c1638059047e57ac15282dc80b300ac02f864500d6018c003821319aa087c13d813314d604ec26c900f035a049402c936d2452034c14f860b0562023c5d840378056087c0038273006e1c5c069827100dd013e027802b043e001c139806b00c609ec09980df09e6087c099805d01562bc45ce8bb303da19840968b771b8e0c3442d405d824e13ccb5983bb000e0ab43688633025a1bec56481d11a1e159c0ef8589118222ec46288a5118e223c10d82252c5e16b429380e90c1e05a40fa83030865013e03580070056087c13d94b8805f01ac213802b0bde087c0038273037e017402782230e6e29ac017406380c601ae125802a80c700ac10f8007028609ec0cb402b8056001c13a801d00c620e47c44063800e00ac13a806b00c601d433882a080c7001c09980c700c501d6003806f84260e2405882bc80d70c040034063a7160062028c19d285900de1679372806b042c5c6402f800e084c059402b80a200ac017867b000e04cc01a8019006e022404680da80a316d4017867b000e04cc2ac85f3144a0062017c02f0b6a001c078821302ea50749d783330d2500eeaa48286805f00bc4ba82ed000d00be0038133005e2b4c00c402f805e001c0998035006e006405e80c70192032c54c95050a8a029201bc5b5000e04cc0628089003100d60038133060e0062017c00702662b1c00c4027804e018a014c053049e012c8c3918d0b86414a011c08303ad002601181c4800f) (ReplayFast.packedGroup 6 0x14001800b025a07740038c31001a562c67b400d800a002c001812d03ba018c717800119fe008c10888cf244a14d41908a87024a21a4435885d10e6222c1a1842f085a07940f482df033233dc98b8d4d010e31c2003c0050006002c09681dd07da30c2001c0090006001c004801f05aa0372003c00d06b600240058125001e00445f4814d17f60204305817f000e021c0e98fad02d6372a008c00d004600245fd8bf717d200040ef814d01a25342007cbef001a00241ad802c801b007c5de400b801604cc0068277163e00dc006c00b0266037c099800d0012002c001cbef17f6007c001400d803e002c087800500160034007821f001204cc5fd8be117d20fb4071814d010217e41e890d5031200c410e87390475003e09981b0801b0014005800902662fec5f08be903622f242b383e7003e2ef40e9814d01c64fa4193814f02fe001c2fc865f1e42003c34d400b800a00440ee800d0016007c00c806d0355004600580130022007c62140118022002c00f8c3705aa4d44605401180160042009c00b002200340058d8b003e30da008c005003e30c2006c00b0012007c629400b800a002c0ee83211f4607da005c0050012002c67b80052432218c461881d10b6219c0a68a6928a605b4639803b07a208f467d400ba432218c4618a8b10b6469c19095491fe63f5c2b283210012002c0bf807b00ca0b6468c8ce31a1e290c0238cd28017013c0a58d18801300bc002c005009602d2002c0130012001400f800d00964f640788a5f002a006c00889e50326002c122801c801700d46218d0d001629a200dc009000a007c02593d901e2297c006801b072e34340a68b428037005400480f114be006c00f801d98da30ac591892119c5006e00a8009003e012c9ec80f114be09141cb8ddd029a0ed41f08c76802b002402593d901e2297c15b40118012001400f804b01e2003400881fd025e3ff480482391ba5004e09980090096004c9ec8a5f2199004e0788009800a002400e95ac801300140068059002615640048005001a004c2ac85f5003e0a1409981fd00960694107858d015a128c0a9885700ae09940ab8281039a00cc15d812313ca05740814013800a007c00681fd0096004c101858d0b2e1264161815305520a4c13280ff039a0a7c079807280270024002801f001a07f40259215004d004652f8558800b007c0e9801b0c6600140088233059a52cc0098059002a18042ff80c5004a24dc04a4013800a006c31985f5046652cc00881d30096004c00a85fb01ca031200ac0590079004e00d8633000a04cc11994b30022008c0f181f71a262cd461c8c7917d6488c193875710e21ff47cc8889111a217c0b8825f025621cc47280c5075a18ec98d955a8023006c3198005004600441368233293a0acca5980f1012200fa008c011022e012c101803880230014011826b003618cc27980110466527403080591102165c1d5824501fa01e2008c4f3003618cc002802305ae09140b282d322ed0016014800500b2006c0e980110b2e164c00980211bae001ca458093049a00540bc828d02d617ec8534021800a00440098597005204cc02c801b0c66074c0308b0915ea00ac01e916d211e3df472781f715f62cd403f81c100821694021826900b50046014800500b2074c0088061007a006c319807f004100f60f79174802300140bb8029003618cc0e981eb03ee00442fa802101ae17ec0a2401180c2016400d8155002207ac01e401180520a3400d863300ba001401085fb0bea035c030813300b20d0416b92570022163c6eb823903e2395a008c5f50b32004409a833c807b09840fd402180960314012805503360082014c005003618cc49440058052006c3198da900b2074c00485970066018401e879d0172062c8f8804b009a01440e3836b000901360d69293133a2792014c5f500b2006c029828d00c200242cb8033000e522c0b085fb035a00a41b580c1000900ce026803304c5014e02c801b03a6047c01e863522ea014c8b5403d807a45a2026c11f1fee04646eb403f851a09ac16b80612202400c0a6860118a5006e00d81430529006e0a18d0d0036050c63e81d3026634dc5f78059005600fc09280550f3a08ac8b3917503e245aa01fd4d7259605c442d91a7025100ae2c9858d002645b401591750456168c0038ff0805714e4ac796bd007d006e0a1801b026604740158bee8037050c1c58143003600aea3c8c7d03a6016469b8751009a044401587510ada08ac4e3917522e21e541028719125900ae69b833f00b231f4062817100561114b18887510f221ac49887930f2a14d402f81c104b6586c621404d832206dca758a15018a1e8c434401b8bf251e400d8181032224ec0a681b6803731f4a3c85f9067e074c2c18d370ea204443ca892b126221744478353072210bc02680eb21ea24ec02c8da915fa3fc408c8fec8003007c02f800101e2006a032c0ef25f5017e02f8001003e043c58086ff04ee511ca0e93af044e11e41cb8497037e30c42b4812d01cd017e000801f0037006462340018266006c00081b080370004099878d15ea0fb41ad86a10dfe00b45f48bef029a077c040860b02fe0164003900100be400a001c78d0059000603280030f1a1bfc00d806506421d3c033886912560d9c0fb80010b3a1e52000c0650002019c495874f0642))) (q (ReplayFast.packedGroup 2 0x2003c00303710006004800302662bd45a88001003e2c02000c005168e06e459483ed00020494b5785f72d660f7452580a31a4a078c01181b5161210bc5a5818907ca221a000c3ed2432216c42e91a710ce22247178a4328a610b421780010a6a0b7c0e581c2800704cc00f80050006002c09680091a06) (q (ReplayFast.packedGroup 1 0x2c046a88016800b007c002800b00062d0c4be8b2900122d44003800102662bd458083ed283a089c9cc85f91bba4ebc23c8cd3170a0124022400b84ee) (ReplayFast.packedGroup 0 0x2c8003000a00245a8863302662bd40038001003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40974 : (runProg 6 (evenMask 217) (s40974,get4 s40974 0) p40974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h78 h84 h99 h100 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40974 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,(R Z7276 u99 99),(R u1 Z3 1)⟩,⟨(R u78 Z800 78),Z4339,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1581,(R Z5422 u107 107),Z1581,Z1581⟩,⟨Z2407,(R Z6791 u68 68),Z2407,Z2407⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3611,(R Z7447 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),Z4559,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1724,Z5572,Z1724,Z1724⟩,⟨(R u54 Z2566 54),Z6892,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u1 Z389 1),Z3825,Z7630,(R u1 Z389 1)⟩,⟨Z1182,(R (R (R Z4810 u56 56) u76 76) u120 120),Z1182,Z1182⟩,⟨Z1937,(R (R Z5786 u56 56) u120 120),Z1937,Z1937⟩,⟨Z2842,(R Z7016 u99 99),Z2842,Z2842⟩⟩,⟨⟨(R u78 Z628 78),(R Z4044 u76 76),Z7809,(R u78 Z628 78)⟩,⟨Z1381,Z5245,Z1381,Z1381⟩,⟨(R Z2131 u107 107),(R Z6714 u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3119,Z7147,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3443,Z7332,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z4379,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1602,Z5441,Z1602,Z1602⟩,⟨Z2437,(R Z6821 u68 68),Z2437,Z2437⟩⟩,⟨⟨Z292,Z3651,Z7474,Z292⟩,⟨(R Z1049 u53 53),(R Z4614 u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1760 u100 100),(R (R Z5629 u56 56) u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2613,Z6911,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z431 65),Z3866,(R Z7689 u28 28),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),(R Z4853 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1977,Z5823,Z1977,Z1977⟩,⟨(R u57 Z2946 57),Z7044,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4223,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u84 Z1431 84),Z5286,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2206,(R Z6733 u68 68),Z2206,Z2206⟩,⟨Z3255,Z7183,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,(R Z7359 u28 28),(R u1 Z37 1)⟩,⟨Z897,Z4431,Z897,Z897⟩,⟨Z1641,Z5489,Z1641,Z1641⟩,⟨(R u108 Z2481 108),(R (R Z6843 u28 28) u68 68),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨(R u71 Z320 71),Z3712,(R Z7523 u28 28),(R u71 Z320 71)⟩,⟨(R u54 Z1089 54),Z4667,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1822,(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),Z1822,Z1822⟩,⟨Z2652,Z6947,Z2652,Z2652⟩⟩,⟨⟨(R Z490 u76 76),(R Z3939 u107 107),(R Z7738 u28 28),(R Z490 u76 76)⟩,⟨Z1296,(R Z4884 u76 76),Z1296,Z1296⟩,⟨(R u71 Z2023 71),(R (R Z5867 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7079,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4260,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1487,Z5326,Z1487,Z1487⟩,⟨Z2308,(R Z6750 u68 68),Z2308,Z2308⟩,⟨Z3318,(R Z7208 u99 99),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3568,Z7406,Z88⟩,⟨(R Z938 u20 20),(R (R (R Z4501 u56 56) u100 100) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u1 Z1663 1),Z5516,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),(R (R Z6867 u68 68) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3759,(R Z7589 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R (R Z4724 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1899,(R Z5718 u107 107),Z1899,Z1899⟩,⟨(R u84 Z2701 84),Z6976,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4010 u76 76),(R Z7761 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨Z1361,(R Z5213 u107 107),Z1361,Z1361⟩,⟨(R (R Z2081 u100 100) u120 120),Z6226,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u121 Z3055 121),Z7112,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4303 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1554,(R (R Z5379 u56 56) u120 120),Z1554,Z1554⟩,⟨(R Z2346 u125 125),(R Z6771 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3352,(R (R Z7250 u28 28) u99 99),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3417,Z7285,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4348,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1585,Z5426,Z1585,Z1585⟩,⟨Z2412,(R (R Z6799 u68 68) u99 99),Z2412,Z2412⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3615,(R Z7452 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1009 84),(R (R Z4579 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1734,Z5580,Z1734,Z1734⟩,⟨(R u54 Z2573 54),Z6896,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u1 Z398 1),Z3837,(R Z7636 u99 99),(R u1 Z398 1)⟩,⟨(R (R Z1204 u20 20) u56 56),(R (R (R Z4823 u56 56) u76 76) u120 120),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z1954,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1954,Z1954⟩,⟨(R Z2851 u53 53),(R Z7021 u99 99),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u78 Z635 78),Z4192,(R Z7824 u99 99),(R u78 Z635 78)⟩,⟨Z1388,Z5260,Z1388,Z1388⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6718 u68 68),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3209 126),(R Z7155 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3449,Z7337,(R u65 Z25 65)⟩,⟨Z869,(R Z4387 u107 107),Z869,Z869⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R Z2449 u107 107),(R Z6826 u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u7 Z303 7),Z3661,Z7489,(R u7 Z303 7)⟩,⟨(R u117 Z1058 117),Z4623,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1767,(R (R Z5640 u56 56) u120 120),Z1767,Z1767⟩,⟨Z2625,Z6920,Z2625,Z2625⟩⟩,⟨⟨Z450,Z3881,(R Z7694 u28 28),Z450⟩,⟨(R u57 Z1250 57),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u7 Z1987 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),Z7050,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4228,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1447,(R (R Z5295 u56 56) u120 120),Z1447,Z1447⟩,⟨(R Z2210 u44 44),(R Z6737 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3259 u125 125),Z7191,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,Z7368,(R u1 Z41 1)⟩,⟨(R u84 Z903 84),Z4447,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1646,Z5497,Z1646,Z1646⟩,⟨(R u108 Z2487 108),(R (R Z6849 u68 68) u99 99),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨(R u71 Z325 71),Z3718,(R Z7529 u28 28),(R u71 Z325 71)⟩,⟨Z1108,(R (R Z4681 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1830,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1830,Z1830⟩,⟨(R Z2662 u99 99),Z6958,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨Z499,(R Z3982 u76 76),(R Z7743 u28 28),Z499⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4893 u76 76),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2041,(R Z5962 u68 68),Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z7084,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4267 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1498 u125 125),(R (R Z5337 u56 56) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6754 u28 28) u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3322,Z7219,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3574,Z7418,(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R Z4506 u100 100),Z943,Z943⟩,⟨(R u1 Z1674 1),(R Z5531 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),(R Z6875 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3764,(R Z7594 u28 28),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),(R Z4773 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u117 Z1905 117),(R (R Z5740 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2758 117),(R Z6982 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z551,(R Z4017 u76 76),(R Z7777 u99 99),Z551⟩,⟨(R Z1365 u28 28),Z5220,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2089 57),(R Z6410 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z7123,Z3071,Z3071⟩⟩,⟨⟨Z775,Z4310,Z775,Z775⟩,⟨Z1558,(R (R (R Z5387 u56 56) u107 107) u120 120),Z1558,Z1558⟩,⟨(R u126 Z2382 126),(R Z6776 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3359,(R Z7256 u28 28),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3425,Z7301,(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R (R Z4360 u56 56) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1590,(R Z5431 u100 100),Z1590,Z1590⟩,⟨Z2423,(R (R Z6808 u28 28) u68 68),Z2423,Z2423⟩⟩,⟨⟨(R Z268 u14 14),Z3620,(R Z7461 u99 99),(R Z268 u14 14)⟩,⟨(R u84 Z1018 84),(R Z4594 u107 107),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1743,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1743,Z1743⟩,⟨Z2589,Z6902,Z2589,Z2589⟩⟩,⟨⟨(R u65 Z415 65),Z3854,(R (R Z7645 u28 28) u99 99),(R u65 Z415 65)⟩,⟨Z1210,(R Z4833 u76 76),Z1210,Z1210⟩,⟨Z1963,(R Z5806 u107 107),Z1963,Z1963⟩,⟨(R u117 Z2865 117),Z7026,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u78 Z679 78),Z4200,Z7835,(R u78 Z679 78)⟩,⟨Z1392,Z5267,Z1392,Z1392⟩,⟨Z2171,(R Z6723 u68 68),Z2171,Z2171⟩,⟨(R (R Z3232 u61 61) u64 64),Z7164,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3472,Z7342,(R u65 Z29 65)⟩,⟨Z884,Z4399,Z884,Z884⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5470 u56 56) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2453 u107 107),(R (R Z6832 u68 68) u99 99),(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u7 Z308 7),Z3670,(R Z7502 u28 28),(R u7 Z308 7)⟩,⟨Z1070,(R (R Z4640 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1773,(R (R Z5650 u56 56) u120 120),Z1773,Z1773⟩,⟨Z2633,Z6926,Z2633,Z2633⟩⟩,⟨⟨(R Z462 u14 14),Z3886,Z7709,(R Z462 u14 14)⟩,⟨(R u121 Z1271 121),(R (R Z4871 u76 76) u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1995 7),Z5842,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7066,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4243 u56 56) u120 120),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5302,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2280 108),(R (R Z6741 u68 68) u99 99),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z3291 126),(R Z7195 u99 99),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R Z7378 u99 99),(R u1 Z45 1)⟩,⟨Z907,Z4468,Z907,Z907⟩,⟨Z1652,(R (R Z5506 u56 56) u120 120),Z1652,Z1652⟩,⟨(R u108 Z2493 108),(R (R Z6856 u68 68) u99 99),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u71 Z329 71),Z3733,(R Z7549 u99 99),(R u71 Z329 71)⟩,⟨(R Z1126 u118 118),Z4688,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1839 u44 44),(R Z5693 u100 100),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2666,Z6965,Z2666,Z2666⟩⟩,⟨⟨Z512,(R Z3990 u76 76),(R (R Z7748 u28 28) u99 99),Z512⟩,⟨Z1328,(R (R (R Z4902 u56 56) u76 76) u120 120),Z1328,Z1328⟩,⟨(R Z2054 u56 56),(R (R Z6002 u68 68) u99 99),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3030 57),Z7096,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4278 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5346,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2330,(R Z6758 u68 68),Z2330,Z2330⟩,⟨Z3326,Z7227,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z159,Z3589,(R Z7434 u28 28),Z159⟩,⟨(R u84 Z948 84),Z4523,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1695 65),(R (R Z5548 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6884,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3789,Z7607,(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1919,(R (R Z5750 u56 56) u120 120),Z1919,Z1919⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z6994 u28 28) u99 99),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z599,(R Z4023 u76 76),Z7788,Z599⟩,⟨Z1372,(R Z5226 u107 107),Z1372,Z1372⟩,⟨(R u57 Z2099 57),(R Z6562 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7130 u28 28) u99 99),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z780 u14 14),Z4318,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1566,Z5403,Z1566,Z1566⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6782 u68 68),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3376,Z7263,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3433,Z7314,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z4370,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1597,Z5436,Z1597,Z1597⟩,⟨Z2429,(R Z6815 u68 68),Z2429,Z2429⟩⟩,⟨⟨(R u78 Z288 78),Z3644,(R Z7468 u99 99),(R u78 Z288 78)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z4600 u107 107),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨Z1756,(R (R Z5614 u56 56) u120 120),Z1756,Z1756⟩,⟨(R Z2608 u118 118),(R Z6907 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u65 Z424 65),Z3861,(R Z7650 u28 28),(R u65 Z424 65)⟩,⟨Z1222,(R (R Z4839 u76 76) u100 100),Z1222,Z1222⟩,⟨(R Z1973 u118 118),(R (R (R Z5815 u56 56) u107 107) u120 120),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2939 57),Z7039,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4212,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1424,(R Z5277 u107 107),Z1424,Z1424⟩,⟨Z2187,(R Z6728 u68 68),Z2187,Z2187⟩,⟨Z3245,Z7176,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3495,(R Z7354 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),Z4416,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1635,(R Z5480 u107 107),Z1635,Z1635⟩,⟨(R (R Z2476 u44 44) u46 46),(R (R Z6839 u28 28) u68 68),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩⟩,⟨⟨(R u7 Z316 7),Z3696,Z7510,(R u7 Z316 7)⟩,⟨(R u54 Z1080 54),Z4651,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1790,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1790,Z1790⟩,⟨Z2640,(R Z6939 u99 99),Z2640,Z2640⟩⟩,⟨⟨(R u78 Z483 78),Z3915,Z7724,(R u78 Z483 78)⟩,⟨(R u121 Z1279 121),(R Z4877 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2012 71),(R (R Z5854 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),(R Z7072 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z705,Z4254,Z705,Z705⟩,⟨Z1476,Z5313,Z1476,Z1476⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R Z6746 u68 68),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u107 107) 108)⟩,⟨(R u126 Z3303 126),Z7201,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,Z7386,(R u65 Z69 65)⟩,⟨Z917,(R Z4482 u100 100),Z917,Z917⟩,⟨Z1656,Z5510,Z1656,Z1656⟩,⟨(R u108 Z2499 108),(R Z6861 u68 68),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u71 Z333 71),Z3741,(R Z7568 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R (R Z4700 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1871,(R (R (R Z5705 u56 56) u100 100) u120 120),Z1871,Z1871⟩,⟨Z2680,Z6971,Z2680,Z2680⟩⟩,⟨⟨Z519,(R Z3998 u76 76),(R (R Z7753 u28 28) u99 99),Z519⟩,⟨Z1340,(R (R Z5205 u56 56) u120 120),Z1340,Z1340⟩,⟨(R (R Z2077 u100 100) u120 120),Z6030,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u57 Z3034 57),Z7105,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4284,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1544 126),(R (R (R Z5360 u56 56) u100 100) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2339,(R Z6763 u68 68),Z2339,Z2339⟩,⟨Z3337,(R Z7241 u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3596,Z7441,(R Z165 u20 20)⟩,⟨Z969,(R (R Z4542 u56 56) u120 120),Z969,Z969⟩,⟨Z1712,(R Z5558 u107 107),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6888,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3821,(R Z7615 u99 99),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R Z4800 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1928,(R (R Z5765 u56 56) u120 120),Z1928,Z1928⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6999 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R Z621 u14 14),(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7800 u99 99),(R Z621 u14 14)⟩,⟨Z1376,Z5233,Z1376,Z1376⟩,⟨(R u121 Z2117 121),(R Z6634 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u108 Z3107 108),(R Z7138 u99 99),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u78 Z788 78),Z4327,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1572,(R (R Z5415 u56 56) u120 120),Z1572,Z1572⟩,⟨Z2401,(R (R Z6786 u68 68) u99 99),Z2401,Z2401⟩,⟨Z3384,Z7270,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,(R Z7277 u99 99),(R u1 Z4 1)⟩,⟨Z804,Z4342,Z804,Z804⟩,⟨Z1582,Z5423,Z1582,Z1582⟩,⟨Z2408,(R Z6794 u68 68),Z2408,Z2408⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3612,(R Z7448 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1003 84),Z4567,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1726,(R (R Z5574 u56 56) u120 120),Z1726,Z1726⟩,⟨(R u54 Z2567 54),Z6893,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u1 Z392 1),Z3830,Z7631,(R u1 Z392 1)⟩,⟨Z1184,(R Z4812 u76 76),Z1184,Z1184⟩,⟨(R u54 Z1940 54),(R (R Z5787 u56 56) u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2843,(R Z7017 u99 99),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z629 78),(R Z4046 u76 76),Z7810,(R u78 Z629 78)⟩,⟨Z1384,Z5246,Z1384,Z1384⟩,⟨Z2136,(R Z6715 u68 68),Z2136,Z2136⟩,⟨(R u126 Z3202 126),Z7149,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3445,(R Z7333 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4383,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1603,(R Z5448 u100 100),Z1603,Z1603⟩,⟨Z2441,(R (R Z6822 u68 68) u99 99),Z2441,Z2441⟩⟩,⟨⟨(R u78 Z293 78),Z3654,Z7480,(R u78 Z293 78)⟩,⟨(R u117 Z1053 117),(R Z4618 u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1761 u100 100),Z5631,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2619,Z6912,Z2619,Z2619⟩⟩,⟨⟨Z436,Z3868,(R (R Z7690 u28 28) u99 99),Z436⟩,⟨(R u57 Z1242 57),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1981 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),Z7045,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4224,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u84 Z1435 84),(R (R Z5289 u56 56) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2207,(R Z6734 u68 68),Z2207,Z2207⟩,⟨Z3256,Z7185,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,(R Z7360 u28 28),(R u1 Z38 1)⟩,⟨Z899,(R Z4434 u107 107),Z899,Z899⟩,⟨Z1642,(R (R Z5491 u56 56) u120 120),Z1642,Z1642⟩,⟨Z2482,(R (R Z6845 u28 28) u68 68),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z321 71),Z3713,(R (R Z7524 u28 28) u99 99),(R u71 Z321 71)⟩,⟨Z1103,Z4671,Z1103,Z1103⟩,⟨Z1824,(R (R Z5679 u100 100) u107 107),Z1824,Z1824⟩,⟨Z2657,(R Z6949 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z493,Z3955,(R Z7739 u28 28),Z493⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z4886 u56 56) u76 76) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2030,Z5868,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7080,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4262,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1495 u125 125),Z5327,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2310,(R Z6751 u68 68),Z2310,Z2310⟩,⟨Z3319,Z7210,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3569,(R Z7413 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R (R (R Z4502 u56 56) u100 100) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1666 1),(R (R Z5518 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),(R (R Z6868 u68 68) u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3760,(R (R Z7590 u28 28) u99 99),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),(R (R Z4726 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u117 Z1900 117),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u84 Z2707 84),Z6979,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4011 u76 76),(R Z7767 u28 28),(R Z545 u107 107)⟩,⟨(R Z1362 u28 28),Z5214,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6322 u99 99),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z3057 121),(R Z7118 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z758,(R (R Z4304 u56 56) u120 120),Z758,Z758⟩,⟨Z1555,(R Z5382 u107 107),Z1555,Z1555⟩,⟨(R Z2347 u125 125),(R (R Z6772 u68 68) u99 99),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3353,(R Z7252 u28 28),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3418,Z7290,(R u1 Z10 1)⟩,⟨(R u1 Z817 1),Z4350,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1586,(R (R Z5428 u56 56) u120 120),Z1586,Z1586⟩,⟨Z2413,(R Z6803 u68 68),Z2413,Z2413⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3616,(R Z7454 u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1011 84),Z4584,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1735,(R (R Z5584 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2576,Z6898,Z2576,Z2576⟩⟩,⟨⟨(R u1 Z401 1),Z3839,Z7637,(R u1 Z401 1)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z4825 u76 76),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1955,(R Z5796 u107 107),Z1955,Z1955⟩,⟨(R u117 Z2862 117),Z7022,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z641,Z4195,(R Z7825 u99 99),Z641⟩,⟨Z1389,Z5261,Z1389,Z1389⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6719 u68 68),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7156 u99 99),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3469,Z7338,(R u65 Z26 65)⟩,⟨Z873,Z4390,Z873,Z873⟩,⟨Z1614,(R (R Z5461 u56 56) u120 120),Z1614,Z1614⟩,⟨(R Z2450 u107 107),(R Z6827 u68 68),(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨(R u7 Z304 7),Z3663,(R Z7491 u28 28),(R u7 Z304 7)⟩,⟨(R u117 Z1062 117),Z4627,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1768,Z5642,Z1768,Z1768⟩,⟨Z2626,Z6921,Z2626,Z2626⟩⟩,⟨⟨Z454,Z3882,(R Z7695 u28 28),Z454⟩,⟨(R u121 Z1265 121),(R (R Z4868 u76 76) u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1990 7),(R (R Z5836 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7051,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4231,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1461,Z5298,Z1461,Z1461⟩,⟨(R Z2212 u44 44),(R (R Z6738 u28 28) u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3260 u125 125),(R Z7192 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,Z7372,(R u1 Z42 1)⟩,⟨(R u84 Z904 84),(R (R Z4458 u56 56) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1649,Z5498,Z1649,Z1649⟩,⟨Z2488,(R Z6851 u68 68),Z2488,Z2488⟩⟩,⟨⟨(R u71 Z326 71),Z3719,(R Z7532 u99 99),(R u71 Z326 71)⟩,⟨Z1110,(R (R Z4683 u56 56) u120 120),Z1110,Z1110⟩,⟨Z1831,(R Z5686 u100 100),Z1831,Z1831⟩,⟨(R Z2663 u99 99),Z6959,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨Z500,(R Z3983 u76 76),(R Z7745 u28 28),Z500⟩,⟨Z1316,(R (R (R Z4895 u56 56) u76 76) u120 120),Z1316,Z1316⟩,⟨Z2048,(R Z5978 u68 68),Z2048,Z2048⟩,⟨(R u57 Z3021 57),(R Z7085 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4271,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1530 126),Z5339,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6755 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3323,(R Z7220 u99 99),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3575,Z7420,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z944 84),(R Z4510 u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u1 Z1675 1),Z5536,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6876 u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3775,(R Z7595 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z4776 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u117 Z1909 117),Z5741,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2761 117),Z6983,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z557,(R Z4018 u76 76),(R Z7779 u99 99),Z557⟩,⟨(R Z1366 u28 28),Z5221,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2091 57),(R Z6422 u99 99),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7126,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z777,Z4311,Z777,Z777⟩,⟨Z1559,(R Z5389 u107 107),Z1559,Z1559⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6777 u68 68),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3372,(R Z7258 u99 99),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3427,Z7308,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4362,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1591,Z5432,Z1591,Z1591⟩,⟨Z2425,(R Z6810 u68 68),Z2425,Z2425⟩⟩,⟨⟨(R Z269 u14 14),Z3633,Z7463,(R Z269 u14 14)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R Z4595 u107 107),(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨Z1744,(R Z5597 u100 100),Z1744,Z1744⟩,⟨Z2596,Z6903,Z2596,Z2596⟩⟩,⟨⟨(R u65 Z418 65),Z3858,(R Z7646 u28 28),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1965,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1965,Z1965⟩,⟨(R u117 Z2866 117),Z7035,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u78 Z680 78),Z4203,Z7846,(R u78 Z680 78)⟩,⟨Z1393,Z5269,Z1393,Z1393⟩,⟨(R u108 Z2173 108),(R (R Z6724 u68 68) u99 99),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7165,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,(R Z7346 u99 99),(R u65 Z30 65)⟩,⟨(R Z885 u20 20),(R (R Z4411 u56 56) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5471,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6834 u68 68),Z2454,Z2454⟩⟩,⟨⟨(R u7 Z309 7),Z3689,Z7503,(R u7 Z309 7)⟩,⟨Z1076,Z4642,Z1076,Z1076⟩,⟨Z1779,(R (R Z5651 u56 56) u120 120),Z1779,Z1779⟩,⟨Z2634,Z6929,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z472 78),(R Z3895 u76 76),(R Z7713 u99 99),(R u78 Z472 78)⟩,⟨(R u121 Z1274 121),(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1996 7),(R (R Z5844 u56 56) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z7068,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4244 u56 56) u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5304 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z6742 u68 68),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨(R u126 Z3293 126),Z7197,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,(R Z7381 u99 99),(R u65 Z66 65)⟩,⟨Z909,(R Z4470 u100 100),Z909,Z909⟩,⟨Z1653,(R (R Z5507 u56 56) u120 120),Z1653,Z1653⟩,⟨Z2495,(R Z6857 u68 68),Z2495,Z2495⟩⟩,⟨⟨(R u71 Z330 71),Z3735,(R Z7550 u99 99),(R u71 Z330 71)⟩,⟨(R Z1127 u118 118),Z4692,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1842 u44 44),(R (R (R Z5695 u56 56) u100 100) u120 120),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2668,Z6968,Z2668,Z2668⟩⟩,⟨⟨Z514,(R Z3991 u76 76),(R (R Z7749 u28 28) u99 99),Z514⟩,⟨Z1336,Z5197,Z1336,Z1336⟩,⟨(R Z2055 u56 56),(R Z6010 u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3031 57),(R Z7097 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4279 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1539 126),(R (R Z5349 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2332,(R Z6759 u68 68),Z2332,Z2332⟩,⟨Z3327,(R Z7228 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3591,Z7436,(R Z162 u20 20)⟩,⟨(R u84 Z950 84),Z4530,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1703 65),Z5550,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6885,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3792,Z7609,(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z4793 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1924,(R (R Z5751 u56 56) u120 120),Z1924,Z1924⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6995 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z615,(R Z4026 u76 76),Z7789,Z615⟩,⟨Z1373,Z5229,Z1373,Z1373⟩,⟨(R u57 Z2100 57),(R Z6602 u99 99),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3102,(R Z7132 u28 28),Z3102,Z3102⟩⟩,⟨⟨(R Z782 u14 14),Z4320,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1568,(R (R Z5405 u56 56) u120 120),Z1568,Z1568⟩,⟨(R u126 Z2391 126),(R (R Z6783 u28 28) u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3378,(R Z7265 u99 99),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,Z7320,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z4372,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1598,Z5437,Z1598,Z1598⟩,⟨Z2430,(R Z6816 u68 68),Z2430,Z2430⟩⟩,⟨⟨Z289,Z3645,(R Z7469 u99 99),Z289⟩,⟨Z1023,(R Z4602 u107 107),Z1023,Z1023⟩,⟨Z1757,(R Z5619 u107 107),Z1757,Z1757⟩,⟨Z2610,Z6908,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z427 65),Z3862,(R Z7668 u99 99),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),(R (R Z4843 u76 76) u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z1974 u118 118),(R Z5816 u107 107),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2940 57),Z7040,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4215,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u84 Z1425 84),(R Z5279 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2200,(R Z6729 u68 68),Z2200,Z2200⟩,⟨Z3246,(R Z7178 u28 28),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R (R Z7355 u28 28) u99 99),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),Z4419,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1637,Z5482,Z1637,Z1637⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6840 u28 28) u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z3707,(R Z7512 u28 28),(R u7 Z317 7)⟩,⟨Z1082,Z4652,Z1082,Z1082⟩,⟨Z1791,(R (R (R Z5669 u56 56) u100 100) u120 120),Z1791,Z1791⟩,⟨Z2643,Z6940,Z2643,Z2643⟩⟩,⟨⟨(R u78 Z484 78),Z3919,(R Z7733 u28 28),(R u78 Z484 78)⟩,⟨(R u121 Z1280 121),(R Z4878 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2013 71),(R (R Z5860 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7074,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z707 7),Z4255,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1481,Z5314,Z1481,Z1481⟩,⟨(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R Z6747 u68 68),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2293 u76 76) u100 100) u107 107) 108)⟩,⟨(R u126 Z3306 126),Z7203,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,Z7390,(R u65 Z70 65)⟩,⟨Z928,(R Z4486 u100 100),Z928,Z928⟩,⟨Z1657,(R Z5512 u107 107),Z1657,Z1657⟩,⟨Z2500,(R (R Z6863 u68 68) u99 99),Z2500,Z2500⟩⟩,⟨⟨Z334,Z3754,(R Z7578 u28 28),Z334⟩,⟨(R u7 Z1135 7),Z4702,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1893,(R (R (R Z5706 u56 56) u100 100) u120 120),Z1893,Z1893⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6972 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z531,(R (R Z4002 u76 76) u100 100),(R Z7754 u28 28),Z531⟩,⟨Z1341,Z5208,Z1341,Z1341⟩,⟨(R Z2078 u100 100),(R Z6142 u99 99),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3045 121),Z7107,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4291,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5364 u107 107),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2342 u125 125),(R Z6764 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3339,Z7243,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3608,(R Z7444 u28 28),(R Z166 u20 20)⟩,⟨(R u84 Z997 84),(R (R Z4543 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1713,(R (R Z5563 u56 56) u120 120),Z1713,Z1713⟩,⟨Z2560,Z6889,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z370 71),Z3822,(R Z7616 u99 99),(R u71 Z370 71)⟩,⟨(R u71 Z1172 71),(R (R Z4804 u76 76) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1931,(R (R Z5771 u56 56) u120 120),Z1931,Z1931⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7002 u99 99),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z4039 u56 56) u76 76) u120 120),(R Z7801 u99 99),(R Z623 u14 14)⟩,⟨Z1377,Z5234,Z1377,Z1377⟩,⟨(R u121 Z2119 121),(R Z6642 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u108 Z3114 108),Z7140,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z794,Z4331,Z794,Z794⟩,⟨Z1578,(R (R Z5416 u56 56) u120 120),Z1578,Z1578⟩,⟨Z2402,(R Z6787 u68 68),Z2402,Z2402⟩,⟨Z3385,(R Z7272 u99 99),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,Z7278,(R u1 Z5 1)⟩,⟨(R Z809 u76 76),Z4343,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1583,Z5424,Z1583,Z1583⟩,⟨Z2409,(R Z6795 u68 68),Z2409,Z2409⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3613,(R Z7450 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1005 84),Z4570,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1727,Z5576,Z1727,Z1727⟩,⟨Z2570,(R Z6894 u99 99),Z2570,Z2570⟩⟩,⟨⟨(R u1 Z395 1),Z3833,(R Z7633 u28 28),(R u1 Z395 1)⟩,⟨Z1196,(R Z4813 u76 76),Z1196,Z1196⟩,⟨Z1951,Z5788,Z1951,Z1951⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7019 u99 99),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4047 u76 76),Z7815,(R u78 Z631 78)⟩,⟨Z1385,(R (R (R Z5255 u56 56) u100 100) u120 120),Z1385,Z1385⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6716 u68 68),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3203 126),(R Z7152 u99 99),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3446,Z7334,(R u65 Z23 65)⟩,⟨Z859,Z4384,Z859,Z859⟩,⟨Z1604,(R (R (R Z5451 u56 56) u100 100) u120 120),Z1604,Z1604⟩,⟨Z2443,(R Z6823 u68 68),Z2443,Z2443⟩⟩,⟨⟨Z296,Z3656,Z7481,Z296⟩,⟨Z1054,(R Z4619 u107 107),Z1054,Z1054⟩,⟨(R Z1762 u100 100),(R (R Z5635 u56 56) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2620,Z6916,Z2620,Z2620⟩⟩,⟨⟨Z440,Z3875,(R Z7691 u28 28),Z440⟩,⟨(R u57 Z1245 57),(R Z4860 u76 76),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1984 7),Z5827,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7046 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u78 Z691 78),Z4226,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u84 Z1438 84),Z5291,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2208,(R Z6735 u68 68),Z2208,Z2208⟩,⟨Z3257,Z7188,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z7364,(R u1 Z39 1)⟩,⟨(R u84 Z901 84),(R Z4435 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1643,Z5493,Z1643,Z1643⟩,⟨(R u108 Z2485 108),(R (R Z6846 u28 28) u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R u71 Z322 71),Z3715,(R Z7526 u28 28),(R u71 Z322 71)⟩,⟨Z1105,Z4674,Z1105,Z1105⟩,⟨Z1825,(R Z5680 u100 100),Z1825,Z1825⟩,⟨(R Z2660 u99 99),Z6950,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z496,(R (R Z3963 u56 56) u120 120),(R (R Z7741 u28 28) u99 99),Z496⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4888 u76 76),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2031,(R (R Z5872 u56 56) u120 120),Z2031,Z2031⟩,⟨Z3018,Z7082,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z719 7),Z4263,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1496 u125 125),Z5329,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6752 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3320,Z7212,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3570,Z7415,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u20 20),(R (R (R Z4503 u56 56) u100 100) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1668 1),Z5519,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2521 57),(R Z6869 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3762,(R Z7591 u28 28),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),(R (R Z4727 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1902,(R (R Z5729 u56 56) u120 120),Z1902,Z1902⟩,⟨(R (R Z2713 u100 100) u120 120),Z6980,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨Z547,(R (R Z4014 u76 76) u107 107),(R Z7768 u28 28),Z547⟩,⟨(R Z1363 u28 28),Z5216,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2083,Z6342,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z7121 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z764,Z4306,Z764,Z764⟩,⟨Z1556,(R Z5384 u107 107),Z1556,Z1556⟩,⟨(R u126 Z2377 126),(R Z6773 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,(R Z7254 u28 28),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3422,Z7295,(R u1 Z11 1)⟩,⟨(R u1 Z823 1),(R (R Z4358 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1588,Z5429,Z1588,Z1588⟩,⟨Z2418,(R Z6804 u68 68),Z2418,Z2418⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3618,Z7458,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1014 84),(R Z4590 u107 107),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1736,(R (R Z5585 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u54 Z2579 54),Z6899,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u1 Z402 1),Z3840,Z7641,(R u1 Z402 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4831 u76 76),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z1957,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1957,Z1957⟩,⟨(R u117 Z2863 117),Z7024,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z644,Z4196,(R Z7830 u99 99),Z644⟩,⟨Z1390,(R (R Z5265 u56 56) u120 120),Z1390,Z1390⟩,⟨(R u108 Z2164 108),(R Z6720 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3211,Z7158,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3470,Z7340,(R u65 Z27 65)⟩,⟨Z881,Z4391,Z881,Z881⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5463,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2451,(R (R Z6829 u28 28) u68 68),Z2451,Z2451⟩⟩,⟨⟨(R u7 Z305 7),Z3665,(R Z7494 u99 99),(R u7 Z305 7)⟩,⟨(R u117 Z1064 117),Z4628,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1770,(R (R Z5644 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2629,(R Z6922 u28 28),Z2629,Z2629⟩⟩,⟨⟨Z456,Z3883,(R Z7698 u99 99),Z456⟩,⟨(R u121 Z1268 121),(R (R Z4869 u76 76) u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1992 7),Z5838,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R Z7061 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4232,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5300 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2213 u44 44),(R Z6739 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3261 u125 125),Z7193,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,Z7375,(R u1 Z43 1)⟩,⟨(R u84 Z905 84),(R (R Z4459 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1650,(R (R Z5500 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2489,(R Z6853 u68 68),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z327 71),Z3722,Z7541,(R u71 Z327 71)⟩,⟨Z1116,(R (R Z4684 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1834,(R (R (R Z5690 u56 56) u100 100) u120 120),Z1834,Z1834⟩,⟨(R Z2664 u99 99),(R Z6961 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨Z503,(R Z3984 u76 76),(R Z7746 u28 28),Z503⟩,⟨Z1317,(R Z4897 u76 76),Z1317,Z1317⟩,⟨Z2052,(R Z5986 u68 68),Z2052,Z2052⟩,⟨(R u57 Z3022 57),(R Z7088 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4272,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1533 126),Z5341,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2321 u61 61),(R Z6756 u68 68),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3324,Z7222,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3577,(R Z7424 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),Z4515,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1692 65),(R (R Z5539 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R Z6881 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3776,(R Z7596 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R Z4777 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u117 Z1911 117),Z5742,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2764 117),(R Z6992 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4019 u76 76),(R Z7780 u99 99),(R (R Z569 u28 28) u44 44)⟩,⟨Z1368,Z5222,Z1368,Z1368⟩,⟨(R u57 Z2095 57),(R (R Z6542 u28 28) u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7128 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z778,Z4315,Z778,Z778⟩,⟨Z1560,(R (R Z5394 u56 56) u120 120),Z1560,Z1560⟩,⟨(R u126 Z2386 126),(R Z6779 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3373,Z7260,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3428,Z7309,(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4364,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1592,(R Z5434 u107 107),Z1592,Z1592⟩,⟨Z2426,(R (R Z6811 u68 68) u99 99),Z2426,Z2426⟩⟩,⟨⟨Z270,Z3641,Z7465,Z270⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z4598 u107 107),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z1746,(R (R Z5605 u56 56) u120 120),Z1746,Z1746⟩,⟨Z2602,Z6905,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z421 65),Z3859,(R Z7647 u28 28),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),(R Z4837 u76 76),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1968,(R Z5810 u107 107),Z1968,Z1968⟩,⟨Z2868,Z7036,Z2868,Z2868⟩⟩,⟨⟨(R u78 Z681 78),Z4210,Z7852,(R u78 Z681 78)⟩,⟨Z1421,(R (R Z5274 u56 56) u120 120),Z1421,Z1421⟩,⟨(R u108 Z2175 108),(R Z6725 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7166,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z7347,(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R (R Z4412 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1633,(R Z5473 u107 107),Z1633,Z1633⟩,⟨Z2463,(R Z6836 u68 68),Z2463,Z2463⟩⟩,⟨⟨(R u7 Z314 7),Z3690,(R Z7505 u99 99),(R u7 Z314 7)⟩,⟨Z1077,Z4644,Z1077,Z1077⟩,⟨Z1787,Z5652,Z1787,Z1787⟩,⟨Z2635,Z6931,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z473 78),Z3907,(R Z7715 u99 99),(R u78 Z473 78)⟩,⟨(R u121 Z1276 121),(R (R Z4875 u76 76) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u7 Z1997 7),(R (R Z5850 u56 56) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),Z7069,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z703 78),Z4246,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1473 u61 61),(R (R Z5310 u56 56) u120 120),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R Z6743 u68 68),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u107 107) 108)⟩,⟨(R u126 Z3294 126),Z7199,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,Z7383,(R u65 Z67 65)⟩,⟨Z910,(R Z4474 u100 100),Z910,Z910⟩,⟨Z1654,Z5508,Z1654,Z1654⟩,⟨(R u108 Z2497 108),(R Z6858 u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u71 Z331 71),Z3737,Z7558,(R u71 Z331 71)⟩,⟨(R Z1128 u118 118),(R (R Z4698 u56 56) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1843 u44 44),(R Z5696 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2669,Z6969,Z2669,Z2669⟩⟩,⟨⟨Z515,(R Z3994 u76 76),(R (R Z7751 u28 28) u99 99),Z515⟩,⟨Z1337,(R Z5199 u107 107),Z1337,Z1337⟩,⟨Z2058,(R Z6018 u68 68),Z2058,Z2058⟩,⟨(R u57 Z3032 57),(R Z7100 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4282,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1541 126),Z5351,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2334,(R Z6761 u68 68),Z2334,Z2334⟩,⟨Z3328,(R Z7231 u99 99),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z163,Z3593,(R Z7437 u99 99),Z163⟩,⟨(R u84 Z952 84),Z4531,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1704 65),(R Z5553 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6886,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3795,(R Z7612 u99 99),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z4796 u56 56) u76 76) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1925,(R Z5756 u107 107),Z1925,Z1925⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6996 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z618,(R Z4028 u76 76),Z7794,Z618⟩,⟨Z1374,Z5230,Z1374,Z1374⟩,⟨(R u57 Z2102 57),Z6618,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3104,(R Z7134 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z783,(R Z4322 u100 100),Z783,Z783⟩,⟨Z1569,Z5407,Z1569,Z1569⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6784 u68 68),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3380,Z7267,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,(R Z7322 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z4374 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1600,Z5438,Z1600,Z1600⟩,⟨Z2431,(R Z6818 u68 68),Z2431,Z2431⟩⟩,⟨⟨(R u78 Z290 78),Z3647,(R Z7471 u99 99),(R u78 Z290 78)⟩,⟨Z1044,(R (R (R Z4610 u56 56) u107 107) u120 120),Z1044,Z1044⟩,⟨Z1758,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1758,Z1758⟩,⟨(R Z2611 u118 118),Z6909,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u65 Z428 65),Z3863,(R Z7671 u99 99),(R u65 Z428 65)⟩,⟨(R Z1232 u120 120),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z1975 u118 118),Z5817,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2941 57),Z7042,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4216,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1427,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1427,Z1427⟩,⟨Z2202,(R Z6731 u68 68),Z2202,Z2202⟩,⟨Z3247,Z7180,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z35,Z3500,(R Z7356 u28 28),Z35⟩,⟨(R u84 Z894 84),(R Z4422 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1638,(R (R Z5485 u56 56) u120 120),Z1638,Z1638⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R (R Z6841 u28 28) u68 68) u99 99),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z3708,Z7513,(R u71 Z318 71)⟩,⟨(R u54 Z1083 54),(R (R Z4662 u56 56) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1819,(R (R Z5672 u100 100) u107 107),Z1819,Z1819⟩,⟨Z2644,Z6941,Z2644,Z2644⟩⟩,⟨⟨(R u78 Z485 78),Z3923,(R (R Z7734 u28 28) u99 99),(R u78 Z485 78)⟩,⟨Z1282,(R (R (R Z4880 u56 56) u76 76) u120 120),Z1282,Z1282⟩,⟨(R u71 Z2018 71),(R (R Z5861 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7075 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4258,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1484,(R (R Z5324 u56 56) u120 120),Z1484,Z1484⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6748 u68 68),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R Z3315 u120 120),Z7204,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R Z7401 u28 28),(R u65 Z71 65)⟩,⟨Z932,(R Z4490 u100 100),Z932,Z932⟩,⟨Z1658,Z5514,Z1658,Z1658⟩,⟨Z2504,(R (R Z6864 u68 68) u99 99),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z335 7),Z3756,(R Z7581 u99 99),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R (R Z4722 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1894 u53 53),(R (R Z5714 u56 56) u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2694,Z6973,Z2694,Z2694⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4006 u76 76),(R Z7757 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1355,Z5209,Z1355,Z1355⟩,⟨(R (R Z2079 u100 100) u120 120),Z6202,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z3046 121),(R Z7108 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4294,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5365,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2344 u125 125),(R Z6767 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3341,(R Z7248 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z194,Z3609,(R Z7445 u28 28),Z194⟩,⟨(R u84 Z998 84),(R (R Z4544 u56 56) u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1714,(R (R Z5569 u56 56) u120 120),Z1714,Z1714⟩,⟨(R u54 Z2561 54),Z6890,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R Z386 u68 68),Z3823,Z7624,(R Z386 u68 68)⟩,⟨(R u71 Z1174 71),(R Z4806 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u54 Z1934 54),(R (R Z5776 u56 56) u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7003,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z625,(R (R (R Z4040 u56 56) u76 76) u120 120),Z7803,Z625⟩,⟨Z1378,Z5236,Z1378,Z1378⟩,⟨(R u121 Z2126 121),(R Z6646 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u108 Z3116 108),Z7143,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u78 Z798 78),(R Z4334 u107 107),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1579,(R Z5419 u100 100),Z1579,Z1579⟩,⟨Z2403,(R Z6788 u68 68),Z2403,Z2403⟩,⟨Z3386,(R Z7273 u99 99),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,Z7284,(R u1 Z6 1)⟩,⟨Z811,Z4347,Z811,Z811⟩,⟨Z1584,Z5425,Z1584,Z1584⟩,⟨Z2411,(R (R Z6796 u28 28) u68 68),Z2411,Z2411⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3614,(R Z7451 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z4577 u56 56) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1729,(R (R Z5578 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u54 Z2572 54),Z6895,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u1 Z396 1),Z3835,Z7634,(R u1 Z396 1)⟩,⟨(R Z1203 u20 20),(R (R Z4817 u76 76) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1952,(R Z5790 u107 107),Z1952,Z1952⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7020 u99 99),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u78 Z632 78),Z4191,(R Z7821 u99 99),(R u78 Z632 78)⟩,⟨Z1386,(R Z5259 u107 107),Z1386,Z1386⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6717 u68 68),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3206 126),(R Z7153 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3447,(R Z7336 u99 99),(R u65 Z24 65)⟩,⟨Z864,(R Z4386 u107 107),Z864,Z864⟩,⟨Z1605,(R Z5453 u100 100),Z1605,Z1605⟩,⟨(R Z2448 u107 107),(R Z6824 u68 68),(R Z2448 u107 107),(R Z2448 u107 107)⟩⟩,⟨⟨(R u7 Z302 7),Z3658,Z7486,(R u7 Z302 7)⟩,⟨(R u117 Z1056 117),Z4621,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1764 u100 100),Z5637,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2623,Z6918,Z2623,Z2623⟩⟩,⟨⟨Z443,Z3880,(R Z7692 u28 28),Z443⟩,⟨(R u57 Z1248 57),(R Z4862 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1986 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),Z7048,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4227,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1443 u76 76),Z5292,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2209,(R Z6736 u68 68),Z2209,Z2209⟩,⟨(R Z3258 u125 125),Z7189,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,Z7365,(R u1 Z40 1)⟩,⟨(R u84 Z902 84),Z4443,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1644,(R (R Z5496 u56 56) u120 120),Z1644,Z1644⟩,⟨(R u108 Z2486 108),(R (R Z6847 u28 28) u68 68),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R u71 Z324 71),Z3716,(R Z7528 u28 28),(R u71 Z324 71)⟩,⟨Z1107,Z4676,Z1107,Z1107⟩,⟨Z1828,(R Z5681 u100 100),Z1828,Z1828⟩,⟨Z2661,Z6953,Z2661,Z2661⟩⟩,⟨⟨Z497,Z3967,(R Z7742 u28 28),Z497⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z4891 u56 56) u76 76) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2035,(R Z5958 u68 68),Z2035,Z2035⟩,⟨(R u57 Z3019 57),Z7083,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4266 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1497 u125 125),Z5334,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6753 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3321,(R Z7217 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3572,(R Z7416 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),(R (R (R Z4504 u56 56) u100 100) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1672 1),(R (R (R Z5529 u56 56) u100 100) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2522 57),(R Z6872 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3763,(R Z7592 u28 28),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R Z4769 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u117 Z1903 117),(R (R Z5735 u56 56) u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2757 117),Z6981,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z548,(R (R Z4015 u76 76) u107 107),Z7773,Z548⟩,⟨(R Z1364 u28 28),(R (R Z5219 u56 56) u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2086 57),Z6394,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3069 u107 107),Z7122,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z768,Z4308,Z768,Z768⟩,⟨Z1557,(R Z5385 u107 107),Z1557,Z1557⟩,⟨(R u126 Z2380 126),(R Z6774 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3357,(R Z7255 u28 28),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3424,(R Z7300 u99 99),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R (R Z4359 u56 56) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1589,Z5430,Z1589,Z1589⟩,⟨Z2420,(R Z6807 u68 68),Z2420,Z2420⟩⟩,⟨⟨Z247,Z3619,Z7459,Z247⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z4591 u107 107),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1737,Z5586,Z1737,Z1737⟩,⟨(R Z2584 u58 58),Z6900,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u1 Z404 1),Z3841,(R Z7644 u28 28),(R u1 Z404 1)⟩,⟨(R u84 Z1209 84),(R Z4832 u76 76),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1959,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1959,Z1959⟩,⟨(R u117 Z2864 117),Z7025,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z651,Z4199,(R Z7831 u99 99),Z651⟩,⟨Z1391,Z5266,Z1391,Z1391⟩,⟨(R u108 Z2166 108),(R (R Z6721 u28 28) u68 68),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3231,Z7161,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3471,Z7341,(R u65 Z28 65)⟩,⟨Z882,Z4392,Z882,Z882⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5465,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u107 107),(R Z6831 u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R u7 Z306 7),Z3666,Z7501,(R u7 Z306 7)⟩,⟨(R u117 Z1067 117),(R (R Z4639 u56 56) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1771,Z5646,Z1771,Z1771⟩,⟨Z2632,Z6923,Z2632,Z2632⟩⟩,⟨⟨(R Z461 u14 14),Z3885,Z7707,(R Z461 u14 14)⟩,⟨(R u121 Z1270 121),(R (R Z4870 u76 76) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1993 7),(R (R Z5840 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z7062,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4241 u56 56) u120 120),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5301,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2214 u44 44),(R Z6740 u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3263 u125 125),Z7194,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R Z7377 u99 99),(R u1 Z44 1)⟩,⟨(R u84 Z906 84),Z4462,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1651,Z5502,Z1651,Z1651⟩,⟨(R u108 Z2491 108),(R Z6854 u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u71 Z328 71),Z3724,(R Z7547 u99 99),(R u71 Z328 71)⟩,⟨(R Z1124 u118 118),Z4686,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1837,(R Z5692 u100 100),Z1837,Z1837⟩,⟨(R Z2665 u99 99),(R Z6964 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨Z509,(R Z3986 u76 76),(R Z7747 u28 28),Z509⟩,⟨Z1326,(R (R (R Z4901 u56 56) u76 76) u120 120),Z1326,Z1326⟩,⟨(R Z2053 u56 56),(R (R Z5990 u28 28) u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3029 57),Z7090,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4275,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1535 126),(R Z5343 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2323,(R (R Z6757 u68 68) u99 99),Z2323,Z2323⟩,⟨Z3325,Z7224,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z156,Z3579,(R Z7427 u99 99),Z156⟩,⟨(R u84 Z947 84),(R Z4518 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1694 65),Z5541,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R Z6883 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3784,(R Z7598 u99 99),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z4778 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u117 Z1914 117),(R (R Z5744 u56 56) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6993 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4022 u76 76),Z7785,(R (R Z571 u28 28) u44 44)⟩,⟨Z1369,Z5224,Z1369,Z1369⟩,⟨(R u57 Z2097 57),(R Z6550 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7129 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z779 u14 14),Z4316,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1564,(R (R Z5400 u56 56) u120 120),Z1564,Z1564⟩,⟨(R u126 Z2388 126),(R Z6780 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3375,Z7262,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,(R Z7310 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4368,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1595,Z5435,Z1595,Z1595⟩,⟨Z2427,(R Z6813 u68 68),Z2427,Z2427⟩⟩,⟨⟨(R u78 Z287 78),Z3642,Z7466,(R u78 Z287 78)⟩,⟨(R u84 (R Z1021 u68 68) 84),(R Z4599 u107 107),(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨Z1755,Z5607,Z1755,Z1755⟩,⟨(R Z2607 u118 118),Z6906,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u65 Z422 65),Z3860,(R Z7649 u28 28),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),(R (R Z4838 u76 76) u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1971 u118 118),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2876 u120 120),Z7038,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u78 Z682 78),Z4211,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u84 Z1422 84),Z5276,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2177 108),(R Z6726 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7170,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,(R Z7353 u28 28),(R u65 Z32 65)⟩,⟨(R Z888 u20 20),Z4414,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1634,(R (R (R Z5478 u56 56) u107 107) u120 120),Z1634,Z1634⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6837 u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z3691,Z7506,(R u7 Z315 7)⟩,⟨Z1079,Z4647,Z1079,Z1079⟩,⟨Z1788,(R Z5657 u100 100),Z1788,Z1788⟩,⟨Z2637,(R Z6936 u28 28),Z2637,Z2637⟩⟩,⟨⟨Z476,Z3911,(R Z7716 u99 99),Z476⟩,⟨(R u121 Z1277 121),(R Z4876 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2007 71),(R (R Z5851 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z7071,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z704 78),Z4248,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1475,(R (R Z5311 u56 56) u120 120),Z1475,Z1475⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z6745 u68 68),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨(R u126 Z3302 126),Z7200,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,Z7385,(R u65 Z68 65)⟩,⟨Z915,(R (R Z4478 u100 100) u107 107),Z915,Z915⟩,⟨Z1655,(R Z5509 u100 100),Z1655,Z1655⟩,⟨(R u108 Z2498 108),(R Z6860 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u71 Z332 71),Z3739,Z7567,(R u71 Z332 71)⟩,⟨Z1129,(R (R Z4699 u56 56) u120 120),Z1129,Z1129⟩,⟨(R Z1844 u44 44),(R (R (R Z5699 u56 56) u100 100) u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2674,Z6970,Z2674,Z2674⟩⟩,⟨⟨Z518,(R Z3996 u76 76),(R (R Z7752 u28 28) u99 99),Z518⟩,⟨Z1339,Z5203,Z1339,Z1339⟩,⟨Z2071,(R Z6022 u68 68),Z2071,Z2071⟩,⟨(R u57 Z3033 57),Z7102,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4283,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5357 u100 100),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2336,(R Z6762 u68 68),Z2336,Z2336⟩,⟨Z3333,Z7240,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3595,Z7439,(R Z164 u20 20)⟩,⟨Z958,Z4532,Z958,Z958⟩,⟨(R Z1706 u99 99),(R (R (R Z5556 u56 56) u107 107) u120 120),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6887,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z3818,(R Z7613 u99 99),(R u71 Z368 71)⟩,⟨(R u71 Z1169 71),(R Z4799 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u54 Z1927 54),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6998 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4030 u76 76),(R Z7798 u99 99),(R Z620 u14 14)⟩,⟨Z1375,(R (R Z5232 u56 56) u120 120),Z1375,Z1375⟩,⟨(R u121 Z2115 121),Z6622,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u108 Z3105 108),(R Z7135 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u78 Z787 78),(R Z4323 u100 100),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1571,(R (R Z5409 u56 56) u120 120),Z1571,Z1571⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6785 u68 68),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3382,Z7269,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3441,Z7326,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z4375 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1601,(R (R Z5440 u56 56) u120 120),Z1601,Z1601⟩,⟨Z2435,(R (R Z6819 u28 28) u68 68),Z2435,Z2435⟩⟩,⟨⟨(R u78 Z291 78),Z3649,(R Z7472 u99 99),(R u78 Z291 78)⟩,⟨(R Z1046 u53 53),(R (R (R Z4611 u56 56) u107 107) u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1759 u100 100),(R Z5624 u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2612 u118 118),(R Z6910 u99 99),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u65 Z430 65),Z3864,(R Z7688 u28 28),(R u65 Z430 65)⟩,⟨Z1235,(R Z4849 u76 76),Z1235,Z1235⟩,⟨(R Z1976 u118 118),(R (R Z5820 u56 56) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2945 57),(R Z7043 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4218 u107 107),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u84 Z1429 84),Z5285,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2204,(R Z6732 u68 68),Z2204,Z2204⟩,⟨Z3254,(R Z7181 u99 99),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R Z7357 u28 28),(R u1 Z36 1)⟩,⟨Z895,Z4427,Z895,Z895⟩,⟨Z1640,Z5488,Z1640,Z1640⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6842 u28 28) u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z3710,(R Z7522 u28 28),(R u71 Z319 71)⟩,⟨Z1088,(R (R Z4663 u56 56) u120 120),Z1088,Z1088⟩,⟨Z1821,(R (R Z5673 u100 100) u107 107),Z1821,Z1821⟩,⟨Z2646,Z6943,Z2646,Z2646⟩⟩,⟨⟨Z486,Z3931,(R Z7735 u28 28),Z486⟩,⟨Z1288,(R Z4882 u76 76),Z1288,Z1288⟩,⟨(R u71 Z2019 71),(R (R Z5866 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7077,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4259,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1485,Z5325,Z1485,Z1485⟩,⟨Z2295,(R Z6749 u68 68),Z2295,Z2295⟩,⟨Z3317,(R Z7205 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3566,(R Z7404 u99 99),(R Z87 u68 68)⟩,⟨Z935,(R Z4494 u100 100),Z935,Z935⟩,⟨Z1659,Z5515,Z1659,Z1659⟩,⟨Z2507,(R (R Z6866 u68 68) u99 99),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z336 7),Z3757,(R Z7588 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),(R (R Z4723 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1897 u53 53),(R Z5717 u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u84 Z2696 84),(R Z6975 u99 99),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4007 u76 76),(R Z7760 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨Z1358,Z5211,Z1358,Z1358⟩,⟨(R Z2080 u120 120),(R Z6206 u99 99),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3048 121),(R Z7111 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4301 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1553,(R (R Z5370 u56 56) u120 120),Z1553,Z1553⟩,⟨(R Z2345 u125 125),(R (R Z6769 u28 28) u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3351,(R Z7249 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3610,(R (R Z7446 u28 28) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1000 84),(R Z4555 u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1723,Z5571,Z1723,Z1723⟩,⟨Z2564,(R Z6891 u28 28),Z2564,Z2564⟩⟩,⟨⟨Z387,Z3824,Z7625,Z387⟩,⟨(R u71 Z1175 71),(R Z4807 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u54 Z1936 54),(R (R Z5780 u56 56) u120 120),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨Z2825,Z7006,Z2825,Z2825⟩⟩,⟨⟨(R u78 Z626 78),(R Z4042 u76 76),Z7806,(R u78 Z626 78)⟩,⟨Z1379,(R (R Z5244 u56 56) u120 120),Z1379,Z1379⟩,⟨(R u121 Z2128 121),(R Z6713 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u108 Z3117 108),(R Z7145 u99 99),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u78 Z799 78),Z4338,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1580,Z5420,Z1580,Z1580⟩,⟨Z2404,(R Z6790 u68 68),Z2404,Z2404⟩,⟨Z3388,(R Z7275 u99 99),Z3388,Z3388⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40974 ok40974)
