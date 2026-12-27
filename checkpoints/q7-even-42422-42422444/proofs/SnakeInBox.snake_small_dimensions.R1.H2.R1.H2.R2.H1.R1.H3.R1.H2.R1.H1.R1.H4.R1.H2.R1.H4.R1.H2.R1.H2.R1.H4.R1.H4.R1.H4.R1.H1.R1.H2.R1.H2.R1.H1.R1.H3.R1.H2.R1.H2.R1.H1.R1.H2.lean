import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s30882 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774711504212951080) (lf 90117) (lf 90117)) (node (lf 123705863938193) (lf 6493974564656153624584) (lf 123705863938193) (lf 123705863938193)) (lf 175926021586976) (lf 1071984270166999238)) (node (node (lf 918828892453707914) (lf 8486313007608072929308) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 2751766537) (lf 7453232280287582666764) (lf 2751766537) (lf 2751766537)) (lf 1495239061920104516) (lf 202317723467824)) (node (node (lf 46732801187861) (lf 7822257256844736544822) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 7010510430214329516058) (lf 7449600047) (lf 7449600047)) (lf 14698569923) (lf 3195149)) (node (node (lf 50031738724379) (lf 131957099724906) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015642841255) (lf 7674728336952530599984) (lf 105015642841255) (lf 105015642841255)) (lf 123710025162959) (lf 3244363))) (node (node (node (lf 1335443) (lf 13691347020) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 7231916385199915925512) (lf 12013854883) (lf 12013854883)) (lf 117111747289283) (lf 13355992207350703931434)) (node (node (lf 1433739) (lf 131951865233436) (lf 1433739) (lf 1433739)) (node (lf 1044931881915957384) (lf 1044946173620207628) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 5302214727) (lf 974931)) (node (node (lf 30238650343447) (lf 112162668904506) (lf 30238650343447) (lf 30238650343447)) (node (lf 7583703085) (lf 6494019613846566944800) (lf 7583703085) (lf 7583703085)) (lf 103367511432038389123694614) (lf 3293467)) (node (node (lf 1286173) (lf 891797396467007514) (lf 1286173) (lf 1286173)) (node (lf 335897) (lf 7674737355146901635140) (lf 335897) (lf 335897)) (lf 9371950412022486253726) (lf 3277151))) (node (node (node (lf 1122439) (lf 8486204919017992585240) (lf 1122439) (lf 1122439)) (node (lf 12148121765) (lf 1044949471886704648) (lf 12148121765) (lf 12148121765)) (lf 5436399685) (lf 69826438324327)) (node (node (lf 5435957257) (lf 128654135607336) (lf 5435957257) (lf 5435957257)) (node (lf 8633859947400709554314) (lf 1044928581970771988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8781650092566125297862) (lf 7986798679)) (node (node (lf 6715326495144419672198) (lf 126457528238156) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1080961228892078224) (lf 7305703376888051138596) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 794709) (lf 3309863)) (node (node (lf 10537312397) (lf 1071961172771455038) (lf 10537312397) (lf 10537312397)) (lf 1532085) (lf 1925347) (lf 3375473))) (node (node (node (lf 614411) (lf 8043735262827291246616) (lf 614411) (lf 614411)) (node (lf 127005875298467) (lf 6051207673089068548108) (lf 127005875298467) (lf 127005875298467)) (lf 120410416455883) (lf 131407411994799)) (node (node (lf 1543675923) (lf 102266661453876) (lf 1543675923) (lf 1543675923)) (node (lf 11611234445) (lf 7010555464011580047382) (lf 11611234445) (lf 11611234445)) (lf 1008921229322190992) (lf 17114710206)) (node (node (lf 2214797321) (lf 128657222615126) (lf 2214797321) (lf 2214797321)) (node (lf 3557072917) (lf 7674737338654227218470) (lf 3557072917) (lf 3557072917)) (lf 122060489179290) (lf 3440955)) (node (node (lf 14966595743) (lf 5903624711100845686792) (lf 14966595743) (lf 14966595743)) (lf 105015911309471) (lf 15570862244) (lf 3441021)))) (node (node (node (node (lf 286731) (lf 11543830572) (lf 286731) (lf 286731)) (node (lf 1008894837821505680) (lf 7231862342004387381256) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 13356277955) (lf 1071983720075411622)) (node (node (lf 647185) (lf 100066027552796) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 7010555458514021908492) (lf 128104447402149) (lf 128104447402149)) (lf 114912724082885) (lf 132506789224625)) (node (node (lf 117108525670547) (lf 7896161326730020814902) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 1044931880908357658) (lf 16040468655) (lf 16040468655)) (lf 12544308434414017740820) (lf 3260687)) (node (node (lf 120407194837147) (lf 666609718919331852) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465887019174) (lf 1044949474571059248) (lf 104465887019174) (lf 104465887019174)) (lf 140202833862815) (lf 3457357))) (node (node (node (lf 872488965) (lf 14362435670) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 1044931879700398088) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 116561924366530) (lf 129207851638955)) (node (node (lf 1695879) (lf 6863008542915004121128) (lf 1695879) (lf 1695879)) (node (lf 90067113590792198824411146) (lf 7453160227091591118868) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 7449731143) (lf 811059)) (node (node (lf 84023517546408279848181766) (lf 119859250413626) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318524526761) (lf 8781442900588476366880) (lf 97318524526761) (lf 97318524526761)) (lf 122609976533143) (lf 3473693)) (node (node (lf 18143888187405) (lf 855777395541000234) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957909034) (lf 8781587035567761784900) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 53332689952801) (lf 3514795))) (node (node (node (lf 1677795333) (lf 92369177608216) (lf 1677795333) (lf 1677795333)) (node (lf 88858040197222780681601030) (lf 6051198665889813790732) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5436399625) (lf 110621361574202983892762670)) (node (node (lf 9731940489) (lf 100067101294636) (lf 9731940489) (lf 9731940489)) (node (lf 1417261) (lf 7305793440084505690132) (lf 1417261) (lf 1417261)) (lf 7583965261) (lf 1007723)) (node (node (lf 7896026205551422750854) (lf 117661971955796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 8781532974780047196196) (lf 3959873587) (lf 3959873587)) (lf 52232909840411) (lf 3375405)) (node (node (lf 2214846487) (lf 127557308424272) (lf 2214846487) (lf 2214846487)) (lf 1482909) (lf 15504007363) (lf 3482023))) (node (node (node (lf 1663115) (lf 117657945423896) (lf 1663115) (lf 1663115)) (node (lf 8486322021408760414342) (lf 6493947545257412608012) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 129207314784459) (lf 140203773452463)) (node (node (lf 12013707411) (lf 8265096207105371308084) (lf 12013707411) (lf 12013707411)) (node (lf 11611185293) (lf 7674701301061115166742) (lf 11611185293) (lf 11611185293)) (lf 1080987069898653840) (lf 3187075)) (node (node (lf 88520954929301) (lf 126458467762266) (lf 88520954929301) (lf 88520954929301)) (node (lf 99517816152213) (lf 1044939578563608618) (lf 99517816152213) (lf 99517816152213)) (lf 53332690034775) (lf 3277119)) (node (node (lf 12819095703) (lf 7674512142180183867400) (lf 12819095703) (lf 12819095703)) (lf 140200551833775) (lf 13208400242012121219110) (lf 3359103)))) (node (node (node (node (lf 548899) (lf 12080734260) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 6494001586253917896712) (lf 2617548835) (lf 2617548835)) (lf 13624729795) (lf 16175145129)) (node (node (lf 647215) (lf 8486457122796149047324) (lf 647215) (lf 647215)) (node (lf 97318121808009) (lf 7674701295563557027852) (lf 97318121808009) (lf 97318121808009)) (lf 114362968260748) (lf 132507124760752)) (node (node (lf 117110136316053) (lf 116560447045686) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226791) (lf 7674737332057157451802) (lf 12819226791) (lf 12819226791)) (lf 117112082825364) (lf 3211543)) (node (node (lf 120407194820755) (lf 855760902866583564) (lf 120407194820755) (lf 120407194820755)) (node (lf 855784546461073558) (lf 7674737351848366751806) (lf 855784546461073558) (lf 855784546461073558)) (lf 140202699612319) (lf 3359063))) (node (node (node (lf 1409392645) (lf 15033524320) (lf 1409392645) (lf 1409392645)) (node (lf 10773132748219717271556) (lf 7674701293364533772296) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 118211393151171) (lf 129207784521898)) (node (node (lf 7600842271574581133446) (lf 102265856147496) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129204361732267) (lf 6493947549655459119124) (lf 129204361732267) (lf 129204361732267)) (lf 14966989007) (lf 1859763)) (node (node (lf 118207768879251) (lf 128655343566906) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030833321) (lf 8781505950983259668512) (lf 132503030833321) (lf 132503030833321)) (lf 122060220711062) (lf 3211553)) (node (node (lf 1279039888305586188) (lf 855780694075883568) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325099) (lf 8191291226307494019142) (lf 12819325099) (lf 12819325099)) (lf 15101313232) (lf 3457383))) (node (node (node (lf 756688309946753158) (lf 98966247473176) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 88859811120685952352403462) (lf 7010429357724455305228) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 565257) (lf 132507192090799)) (node (node (lf 10805715081) (lf 117659287601196) (lf 10805715081) (lf 10805715081)) (node (lf 26941055082509) (lf 6125057705276382412822) (lf 26941055082509) (lf 26941055082509)) (lf 123709085573325) (lf 2089087)) (node (node (lf 2214797335) (lf 126458065109076) (lf 2214797335) (lf 2214797335)) (node (lf 12148170899) (lf 7453277330577507614758) (lf 12148170899) (lf 12148170899)) (lf 12765696389844702937114) (lf 3178801)) (node (node (lf 4228112411) (lf 5682227753418909384712) (lf 4228112411) (lf 4228112411)) (lf 4228341815) (lf 15638225093) (lf 3539315))) (node (node (node (lf 81000834017446539126980612) (lf 126454038577176) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786663461) (lf 7010483400919983849484) (lf 26940786663461) (lf 26940786663461)) (lf 8634004080183119200394) (lf 9372026984762365821102)) (node (node (lf 14161207443) (lf 117659824472116) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 7674737329858134196246) (lf 3288719399) (lf 3288719399)) (lf 6107619411) (lf 3482023)) (node (node (lf 720660063086346376) (lf 139652607492186) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228309043) (lf 7453376411968333201450) (lf 4228309043) (lf 4228309043)) (lf 105784551419033653416149022) (lf 3522881)) (node (node (lf 2214830105) (lf 6124994647185017716744) (lf 2214830105) (lf 2214830105)) (lf 1144019321196298398) (lf 128108608643239) (lf 3473791)))) (node (node (node (node (lf 1597575) (lf 12214951990) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 7674593206973476683784) (lf 11476967587) (lf 11476967587)) (lf 15235375299) (lf 61030076604459)) (node (node (lf 1302673) (lf 119857237147676) (lf 1302673) (lf 1302673)) (node (lf 792726454291169416) (lf 7674737324360576057356) (lf 792726454291169416) (lf 792726454291169416)) (lf 5436465227) (lf 958547)) (node (node (lf 954862087250813074) (lf 126456051843126) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1450033) (lf 8781388857392947822624) (lf 1450033) (lf 1450033)) (lf 6376054855) (lf 3326231)) (node (node (lf 8043492070650799079562) (lf 999876090942701580) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 450585) (lf 8191291221909447508030) (lf 450585) (lf 450585)) (lf 8265145767599913156766) (lf 3440987))) (node (node (node (lf 73735) (lf 16107044871) (lf 73735) (lf 73735)) (node (lf 11611185315) (lf 7674728314962298044424) (lf 11611185315) (lf 11611185315)) (lf 1035941177349128326) (lf 69826572574827)) (node (node (lf 3288473613) (lf 117659019165736) (lf 3288473613) (lf 3288473613)) (node (lf 129204361715875) (lf 1044919785877618708) (lf 129204361715875) (lf 129204361715875)) (lf 16040714443) (lf 958517)) (node (node (lf 100615985488019) (lf 116561923440716) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961229026328744) (lf 6494001601647080685604) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 5839167513) (lf 3162407)) (node (node (lf 10537361549) (lf 999895882152001584) (lf 10537361549) (lf 10537361549)) (node (lf 12550758555) (lf 1071984267951456326) (lf 12550758555) (lf 12550758555)) (lf 15101198496) (lf 3457387))) (node (node (node (lf 1138699) (lf 9371765728147973521432) (lf 1138699) (lf 1138699)) (node (lf 100617059377319) (lf 7674512144379207122956) (lf 100617059377319) (lf 100617059377319)) (lf 99740291179273090748661770) (lf 140203907735759)) (node (node (lf 14027071633) (lf 128654404042796) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292645) (lf 7453232285785140805654) (lf 97318390292645) (lf 97318390292645)) (lf 123709085556881) (lf 14093884496544902398014)) (node (node (lf 204823) (lf 119861129461846) (lf 204823) (lf 204823)) (node (lf 12550824099) (lf 1044939578295173158) (lf 12550824099) (lf 12550824099)) (lf 122610245001371) (lf 3522869)) (node (node (lf 6375858207) (lf 6493884492663606050824) (lf 6375858207) (lf 6375858207)) (lf 8523341879) (lf 15571108036) (lf 3219847))) (node (node (node (lf 774704907479523466) (lf 6862945485923151052828) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26940786663433) (lf 6493992581253686394892) (lf 26940786663433) (lf 26940786663433)) (lf 1679437) (lf 62129856716849)) (node (node (lf 1220629) (lf 126455917625396) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 7305631313796454940698) (lf 4228243499) (lf 4228243499)) (lf 14295916691) (lf 3227913)) (node (node (lf 87971199107208) (lf 139653010145376) (lf 87971199107208) (lf 87971199107208)) (node (lf 3691307031) (lf 8781587021274110623786) (lf 3691307031) (lf 3691307031)) (lf 123710025195735) (lf 3260743)) (node (node (lf 123705863954589) (lf 6493947543058389352456) (lf 123705863954589) (lf 123705863954589)) (lf 516145) (lf 131407143526599) (lf 10201653272))))) (node (node (node (node (node (lf 155653) (lf 11274616843) (lf 155653) (lf 155653)) (node (lf 123705863905425) (lf 6125057697579801018376) (lf 123705863905425) (lf 123705863905425)) (lf 1597507) (lf 1071984270166999206)) (node (node (lf 139275) (lf 98966515908636) (lf 139275) (lf 139275)) (node (lf 3288670217) (lf 7305676342096147333132) (lf 3288670217) (lf 3288670217)) (lf 1495239061920104460) (lf 132507192074449)) (node (node (lf 86321931657363) (lf 8633913996089433210934) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 6494019610548032061466) (lf 11879702699) (lf 11879702699)) (lf 14698569875) (lf 3162383)) (node (node (lf 50031738740763) (lf 139653681234026) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015642841239) (lf 7674737344151785357360) (lf 105015642841239) (lf 105015642841239)) (lf 140202833862871) (lf 3342667))) (node (node (node (lf 1597587) (lf 14228185172) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 7305703361494888349704) (lf 15235080355) (lf 15235080355)) (lf 13758931139) (lf 131407411962059)) (node (node (lf 1695883) (lf 139648446742556) (lf 1695883) (lf 1695883)) (node (lf 1044931881915941000) (lf 5682272796012252938260) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 6375989323) (lf 974899)) (node (node (lf 84022336846697872777953286) (lf 116560715481146) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672337) (lf 7305703374689027883040) (lf 62125695672337) (lf 62125695672337)) (lf 122609976631495) (lf 3326235)) (node (node (lf 18143888236565) (lf 792721503199559712) (lf 18143888236565) (lf 18143888236565)) (node (lf 1405152774043533336) (lf 1044943978355015748) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 1843297) (lf 3318163))) (node (node (node (lf 1237127) (lf 85772107743256) (lf 1237127) (lf 1237127)) (node (lf 810742502202319010) (lf 5534689831825006821388) (lf 810742502202319010) (lf 810742502202319010)) (lf 581701) (lf 69826438324303)) (node (node (lf 3288604689) (lf 131952670539816) (lf 3288604689) (lf 3288604689)) (node (lf 8633913991695816810634) (lf 1044931880505704468) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1712209) (lf 7986798647)) (node (node (lf 7895918115861830975622) (lf 128656551526476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 1044931881579446308) (lf 1466419) (lf 1466419)) (lf 696345) (lf 3326247)) (node (node (lf 720662262378037388) (lf 1071965570817966150) (lf 720662262378037388) (lf 720662262378037388)) (lf 1532077) (lf 1859779) (lf 3408241))) (node (node (node (lf 1155211) (lf 8486457120597125791768) (lf 1155211) (lf 1155211)) (node (lf 127005875364007) (lf 6272568601973985820684) (lf 127005875364007) (lf 127005875364007)) (lf 129206509478091) (lf 140203773485263)) (node (node (lf 1812127763) (lf 8855355988668131672116) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 1044931880639922198) (lf 11879686309) (lf 11879686309)) (lf 1080978823360118928) (lf 17114579134)) (node (node (lf 2214797321) (lf 131955757547606) (lf 2214797321) (lf 2214797321)) (node (lf 11363716796102272647188) (lf 7010555475006696325162) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 120410617757850) (lf 3473723)) (node (node (lf 10671579287) (lf 6124985639985762959368) (lf 10671579287) (lf 10671579287)) (lf 140200551866551) (lf 1892455) (lf 3473789)))) (node (node (node (node (lf 548875) (lf 11543863340) (lf 548875) (lf 548875)) (node (lf 1008894837821472912) (lf 7305649318299359805448) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 13624713411) (lf 16175145191)) (node (node (lf 385035) (lf 102265050841116) (lf 385035) (lf 385035)) (node (lf 97318121824393) (lf 7305703363693911605260) (lf 97318121824393) (lf 97318121824393)) (lf 112713566560397) (lf 132507124957392)) (node (node (lf 117110136283283) (lf 8043735279319965663286) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 7674701303260138422298) (lf 11745452199) (lf 11745452199)) (lf 117112149942421) (lf 3293455)) (node (node (lf 102814874558611) (lf 720652914447876108) (lf 102814874558611) (lf 102814874558611)) (node (lf 104465887019158) (lf 7305793463174249873470) (lf 104465887019158) (lf 104465887019158)) (lf 122610245099727) (lf 3490125))) (node (node (node (lf 1409359877) (lf 14630838362) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 8781442887394336833544) (lf 1351717) (lf 1351717)) (lf 1630279) (lf 130857656139978)) (node (node (lf 1433759) (lf 100066832859176) (lf 1433759) (lf 1433759)) (node (lf 90068884478223274941366282) (lf 7674521155976508391444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7449862223) (lf 679987)) (node (node (lf 84023517546408279781031942) (lf 9371927876426256826426) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030849709) (lf 7674701306558673305632) (lf 132503030849709) (lf 132503030849709)) (lf 122060220809414) (lf 3490077)) (node (node (lf 1279039888305635348) (lf 882798993305272362) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11585104751532957909018) (lf 7674755370644922777670) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 6510223393) (lf 3359079))) (node (node (node (lf 2751602697) (lf 94568200896536) (lf 2751602697) (lf 2751602697)) (node (lf 88859811084653856798556166) (lf 6124985642184786214924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 581641) (lf 132507192090855)) (node (node (lf 10805715085) (lf 102266124582956) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131685) (lf 7674737328758622568468) (lf 26941055131685) (lf 26941055131685)) (lf 62128917192781) (lf 1007707)) (node (node (lf 1253401) (lf 119860995244116) (lf 1253401) (lf 1253401)) (node (lf 12282405043) (lf 6494019617145101828134) (lf 12282405043) (lf 12282405043)) (lf 50033349713947) (lf 3391789)) (node (node (lf 4228128799) (lf 1071971068376105040) (lf 4228128799) (lf 4228128799)) (lf 1417373) (lf 15504007331) (lf 3359091))) (node (node (node (lf 1155085) (lf 119856968712216) (lf 1155085) (lf 1155085)) (node (lf 8486322024707362447494) (lf 7231817308207136849932) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 129207314800843) (lf 9372026984762366017742)) (node (node (lf 14161191059) (lf 8486457135990288580660) (lf 14161191059) (lf 14161191059)) (node (lf 792728653582860428) (lf 1044939577221431318) (lf 792728653582860428) (lf 792728653582860428)) (lf 1728595) (lf 3227907)) (node (node (lf 84122774184073) (lf 9371981937213971415130) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148056213) (lf 8781505956480817807402) (lf 12148056213) (lf 12148056213)) (lf 69825498701915) (lf 3350935)) (node (node (lf 14966579351) (lf 1044916486537379848) (lf 14966579351) (lf 14966579351)) (lf 140200551833759) (lf 13208400242012120989734) (lf 3383707)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255623) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 7231871349203642138632) (lf 2885984291) (lf 2885984291)) (lf 14161600707) (lf 131957033582760)) (node (node (lf 81605370723245044590002182) (lf 116558702215196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 128104984289445) (lf 1044939576550342668) (lf 128104984289445) (lf 128104984289445)) (lf 112713499443340) (lf 132506722107568)) (node (node (lf 117110136348821) (lf 117659958689846) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452263) (lf 1071984264998666266) (lf 16040452263) (lf 16040452263)) (lf 117112082825364) (lf 3227927)) (node (node (lf 120409073901723) (lf 891789700288266252) (lf 120409073901723) (lf 120409073901723)) (node (lf 450613) (lf 8191246185913173721150) (lf 450613) (lf 450613)) (lf 140202699579599) (lf 3424599))) (node (node (node (lf 2483134469) (lf 15436177510) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552483) (lf 1044939576281907208) (lf 95119098552483) (lf 95119098552483)) (lf 127008023044291) (lf 1071985919098699946)) (node (node (lf 1187857) (lf 9371783751342576058408) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 7010456383720266088468) (lf 102815948431523) (lf 102815948431523)) (lf 16040730831) (lf 1728691)) (node (node (lf 100615985504407) (lf 9371999934020294885434) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833297) (lf 7305793446681575456800) (lf 132503030833297) (lf 132503030833297)) (lf 999917328870719638) (lf 3178789)) (node (node (lf 88521223397525) (lf 909823889604427824) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325083) (lf 1044949476047454278) (lf 12819325083) (lf 12819325083)) (lf 15101313184) (lf 3359083))) (node (node (node (lf 83572548509830) (lf 9371756720948718764056) (lf 83572548509830) (lf 83572548509830)) (node (lf 96218610196643) (lf 7231790286609372577804) (lf 96218610196643) (lf 96218610196643)) (lf 663561) (lf 140203907735783)) (node (node (lf 11879456905) (lf 119858310889516) (lf 11879456905) (lf 11879456905)) (node (lf 1351106279510458404) (lf 6272631657866327261206) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 132505178595533) (lf 69826438225983)) (node (node (lf 2214797335) (lf 128657088397396) (lf 2214797335) (lf 2214797335)) (node (lf 12550856883) (lf 1044931881713664038) (lf 12550856883) (lf 12550856883)) (lf 12765696388194831515674) (lf 3244337)) (node (node (lf 6375596059) (lf 5903588682303826657288) (lf 6375596059) (lf 6375596059)) (lf 4228341807) (lf 15638225061) (lf 3252619))) (node (node (node (lf 112710479126669) (lf 128653061865496) (lf 112710479126669) (lf 112710479126669)) (node (lf 2751782949) (lf 7231844329804901122060) (lf 2751782949) (lf 2751782949)) (lf 8634058124478226456714) (lf 9372026984762097385646)) (node (node (lf 12013756563) (lf 119858847760436) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 6493974574551758274586) (lf 4228259887) (lf 4228259887)) (lf 14430150867) (lf 3383707)) (node (node (lf 720660063086346376) (lf 126458870415456) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228309031) (lf 1044943976610185258) (lf 4228309031) (lf 4228309031)) (lf 105785658228184424664121374) (lf 3547567)) (node (node (lf 6509830173) (lf 6493929528659879837704) (lf 6509830173) (lf 6509830173)) (lf 1144019321196232862) (lf 131407277777095) (lf 3506559)))) (node (node (node (node (lf 1204363) (lf 1053944576715079738) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 1044926382142177288) (lf 12013838499) (lf 12013838499)) (lf 8338874188302428700867) (lf 13355992209000575549514)) (node (node (lf 1433745) (lf 123155772080156) (lf 1433745) (lf 1433745)) (node (lf 1044931881915957412) (lf 8191246158425383026700) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 5436465223) (lf 958515)) (node (node (lf 954862087519248530) (lf 128655075131446) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 62125695688749) (lf 6272640670563140157472) (lf 62125695688749) (lf 62125695688749)) (lf 6376054807) (lf 3195163)) (node (node (lf 8043618172539944263818) (lf 1071933684980760588) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 434217) (lf 1044949475510583358) (lf 434217) (lf 434217)) (lf 9371954918371161194654) (lf 3473755))) (node (node (node (lf 188423) (lf 16107266160) (lf 188423) (lf 188423)) (node (lf 12148056227) (lf 1044942874816839688) (lf 12148056227) (lf 12148056227)) (lf 1035945575395639430) (lf 69826572574823)) (node (node (lf 5435957261) (lf 119858042454056) (lf 5435957261) (lf 5435957261)) (node (lf 129205167055019) (lf 7231844334202947633172) (lf 129205167055019) (lf 129205167055019)) (lf 14966972615) (lf 8523800679)) (node (node (lf 118208171532435) (lf 117661435084876) (lf 118208171532435) (lf 118208171532435)) (node (lf 8855234388183685070992) (lf 7305658340891777351716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 794711) (lf 3211559)) (node (node (lf 88521223348365) (lf 127555160940592) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911276699) (lf 1044949476315889738) (lf 105015911276699) (lf 105015911276699)) (lf 1859683) (lf 3285391))) (node (node (node (lf 106507) (lf 102264782405656) (lf 106507) (lf 106507)) (node (lf 127005338443943) (lf 8191020978444014092300) (lf 127005338443943) (lf 127005338443943)) (lf 99740291233317385855918090) (lf 140203907735727)) (node (node (lf 14027202705) (lf 131952938975276) (lf 14027202705) (lf 14027202705)) (node (lf 11879686315) (lf 1044926383081701398) (lf 11879686315) (lf 11879686315)) (lf 132505178579089) (lf 14093884496544365527102)) (node (node (lf 1677893641) (lf 9371927891819419615318) (lf 1677893641) (lf 1677893641)) (node (lf 12550824083) (lf 8781505954281794551846) (lf 12550824083) (lf 12550824083)) (lf 120410684874907) (lf 3309881)) (node (node (lf 10805829787) (lf 7305541231908302716936) (lf 10805829787) (lf 10805829787)) (lf 69823216705591) (lf 15571108004) (lf 3375485))) (node (node (node (lf 918820095555379338) (lf 92369446043676) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 2751782921) (lf 7305649320498383061004) (lf 2751782921) (lf 2751782921)) (lf 44535388921869) (lf 202317723713616)) (node (node (lf 29139004497941) (lf 128654940913716) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 6493992588950267789338) (lf 7449468971) (lf 7449468971)) (lf 14698602707) (lf 3260681)) (node (node (lf 87971199090824) (lf 128658296356966) (lf 87971199090824) (lf 87971199090824)) (node (lf 34638307680295) (lf 1044939578966261808) (lf 34638307680295) (lf 34638307680295)) (lf 123710025195727) (lf 3293511)) (node (node (lf 123705863954585) (lf 7010456377123196321800) (lf 123705863954585) (lf 123705863954585)) (lf 516129) (lf 131407143526567) (lf 10201686040))))) (node (node (node (node (node (lf 286725) (lf 11275427880) (lf 286725) (lf 286725)) (node (lf 725166411895472272) (lf 6272631650169745866760) (lf 725166411895472272) (lf 725166411895472272)) (lf 4765294659) (lf 1044962122311188646)) (node (node (lf 253969) (lf 9371756723147742019612) (lf 253969) (lf 253969)) (node (lf 97318121824421) (lf 7453250294686092181516) (lf 97318121824421) (lf 97318121824421)) (lf 1495237412451287052) (lf 132507192074417)) (node (node (lf 99516071190675) (lf 102266795671606) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 7305676349792728727578) (lf 11879702695) (lf 11879702695)) (lf 8043744303020015894674) (lf 3211535)) (node (node (lf 85232590957989897410068490) (lf 139654083887216) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 100617327796375) (lf 8191246178216592326704) (lf 100617327796375) (lf 100617327796375)) (lf 123710025162911) (lf 3375437))) (node (node (node (lf 1597603) (lf 14228217940) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 7453277314084833198088) (lf 12013887651) (lf 12013887651)) (lf 14295802051) (lf 131407411962027)) (node (node (lf 1302663) (lf 94569274638376) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 5903633724897170210836) (lf 1400875) (lf 1400875)) (lf 7449731147) (lf 1007715)) (node (node (lf 84023517438318590189256710) (lf 117660227125306) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7583703081) (lf 7453277327278972731424) (lf 7583703081) (lf 7583703081)) (lf 122609976631447) (lf 3375389)) (node (node (lf 18143888236557) (lf 855771897982861344) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 8781541999571487998020) (lf 1531963) (lf 1531963)) (lf 6510338129) (lf 3342687))) (node (node (node (lf 1368199) (lf 9371648634557661675544) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 5682263784414951669772) (lf 1368103) (lf 1368103)) (lf 4765294601) (lf 110620845065368920025317422)) (node (node (lf 5436088337) (lf 139649252048936) (lf 5436088337) (lf 5436088337)) (node (lf 8633913990596238000266) (lf 1044939577087213588) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 7583965263) (lf 7986667575)) (node (node (lf 7896026202252887867526) (lf 131955086458956) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691421747) (lf 1044939578160955428) (lf 3691421747) (lf 3691421747)) (lf 794649) (lf 3195179)) (node (node (lf 1302559) (lf 936859781019861066) (lf 1302559) (lf 1302559)) (lf 1532061) (lf 1859747) (lf 3441009))) (node (node (node (lf 1269899) (lf 116558433779736) (lf 1269899) (lf 1269899)) (node (lf 6715398561535624495238) (lf 6493929530858903093260) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 120410282221763) (lf 140203773485231)) (node (node (lf 10134659219) (lf 112162266251316) (lf 10134659219) (lf 10134659219)) (node (lf 97318390243469) (lf 8781442895090918227990) (lf 97318390243469) (lf 97318390243469)) (lf 8855446076609906966672) (lf 140203706269886)) (node (node (lf 270361) (lf 139652339056726) (lf 270361) (lf 270361)) (node (lf 12148170917) (lf 7305703380186586021930) (lf 12148170917) (lf 12148170917)) (lf 999919527894007962) (lf 3506491)) (node (node (lf 12819095707) (lf 7010429355525432049672) (lf 12819095707) (lf 12819095707)) (lf 140200551866543) (lf 61029808136231) (lf 3506557)))) (node (node (node (node (lf 286739) (lf 12080701492) (lf 286739) (lf 286739)) (node (lf 1008894837687255184) (lf 1044925282630533128) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 14161584323) (lf 15638257833)) (node (node (lf 385031) (lf 112160655638556) (lf 385031) (lf 385031)) (node (lf 128104984289447) (lf 1044931879968833548) (lf 128104984289447) (lf 128104984289447)) (lf 114912724033677) (lf 132507124957360)) (node (node (lf 99516339658901) (lf 8486457137089800208438) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 1044939577489866778) (lf 12819226795) (lf 12819226795)) (lf 14295908548) (lf 3326223)) (node (node (lf 120407060603027) (lf 792710508083281932) (lf 120407060603027) (lf 120407060603027)) (node (lf 100617260679318) (lf 7674728344649111994430) (lf 100617260679318) (lf 100617260679318)) (lf 140202699612375) (lf 3424597))) (node (node (node (lf 2483101701) (lf 14630871130) (lf 2483101701) (lf 2483101701)) (node (lf 29140078370853) (lf 7231979435594699227144) (lf 29140078370853) (lf 29140078370853)) (lf 6912925767) (lf 130857656139946)) (node (node (lf 1695903) (lf 9371765736944066543656) (lf 1695903) (lf 1695903)) (node (lf 90068884532267569981440010) (lf 1044917586854330388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14027448523) (lf 111830139851395718072385586)) (node (node (lf 87421443301523) (lf 123157785346106) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030849705) (lf 8191210140623480274976) (lf 132503030849705) (lf 132503030849705)) (lf 122060220809366) (lf 3522845)) (node (node (lf 1279039888305635340) (lf 891806192560029738) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11585104751532957843482) (lf 1044946177512521798) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1585320401457250336) (lf 3408231))) (node (node (node (lf 79790579942186610048679940) (lf 8043591147639215128600) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120682653817520134) (lf 6272559594774731063308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 663621) (lf 140203907735787)) (node (node (lf 11879456909) (lf 112161729380396) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131661) (lf 6493947550754970746902) (lf 26941055131661) (lf 26941055131661)) (lf 7584096337) (lf 1007675)) (node (node (lf 18143619768341) (lf 9371927890719907987540) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550840499) (lf 7010555472807673069606) (lf 12550840499) (lf 12550840499)) (lf 12765696389844703002698) (lf 3457325)) (node (node (lf 6375612447) (lf 127558247948382) (lf 6375612447) (lf 6375612447)) (lf 102266662387868) (lf 15772442819) (lf 3424627))) (node (node (node (lf 42334217805837) (lf 9371927857734559154200) (lf 42334217805837) (lf 42334217805837)) (node (lf 8486322024707295297670) (lf 7305604284502109274124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 129207314768067) (lf 9372026984762366017710)) (node (node (lf 10403111059) (lf 116560312827956) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 7305793441184017317910) (lf 1433647) (lf 1433647)) (lf 5839167571) (lf 3252619)) (node (node (lf 88520954929289) (lf 9371999951612480929882) (lf 88520954929289) (lf 88520954929289)) (node (lf 99517749035156) (lf 1044942877098541098) (lf 99517749035156) (lf 99517749035156)) (lf 69825498701911) (lf 3375425)) (node (node (lf 14966841503) (lf 5903633718300100444168) (lf 14966841503) (lf 14966841503)) (lf 860289795624386718) (lf 131407277777123) (lf 3408255)))) (node (node (node (node (lf 1204359) (lf 12214919222) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 7305658325498614562824) (lf 2886000675) (lf 2886000675)) (lf 15235342531) (lf 1925227)) (node (node (lf 1187979) (lf 9371900838335818137628) (lf 1187979) (lf 1187979)) (node (lf 128104447385737) (lf 8781505939988143390732) (lf 128104447385737) (lf 128104447385737)) (lf 114362968211596) (lf 974965)) (node (node (lf 810733705035423890) (lf 119858981978166) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16040583343) (lf 6125057710773940551712) (lf 16040583343) (lf 16040583343)) (lf 14295793812) (lf 3277079)) (node (node (lf 120409073868947) (lf 936825696159399948) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691421737) (lf 1044943977952362558) (lf 3691421737) (lf 3691421737)) (lf 140202699579551) (lf 3359067))) (node (node (node (lf 4630618117) (lf 15704580202) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063587) (lf 8781505937789120135176) (lf 99517145063587) (lf 99517145063587)) (lf 127008023109831) (lf 1957999)) (node (node (lf 1140957193) (lf 112161460944936) (lf 1140957193) (lf 1140957193)) (node (lf 129204227498147) (lf 7231817312605183361044) (lf 129204227498147) (lf 129204227498147)) (lf 13893198023) (lf 15168323762)) (node (node (lf 118208171548823) (lf 131953878499386) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030800529) (lf 7674728328156437577760) (lf 132503030800529) (lf 132503030800529)) (lf 6510272597) (lf 3195173)) (node (node (lf 10805813403) (lf 936845487368699952) (lf 10805813403) (lf 10805813403)) (node (lf 12550824107) (lf 8781587036667273412678) (lf 12550824107) (lf 12550824107)) (lf 123709957996704) (lf 3391851))) (node (node (node (lf 92368641532038) (lf 6863008534118911098904) (lf 92368641532038) (lf 92368641532038)) (node (lf 100616656707747) (lf 7305577262904345001996) (lf 100616656707747) (lf 100616656707747)) (lf 1663051) (lf 132507192058063)) (node (node (lf 14026940553) (lf 123156845821996) (lf 14026940553) (lf 14026940553)) (node (lf 1351106279510458380) (lf 6493992586751244533782) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 132506252353743) (lf 14093884496544902529118)) (node (node (lf 1677910025) (lf 131955623329876) (lf 1677910025) (lf 1677910025)) (node (lf 12282388643) (lf 8781442903887011250214) (lf 12282388643) (lf 12282388643)) (lf 122610245066955) (lf 3375413)) (node (node (lf 4228112407) (lf 6051162634893771505672) (lf 4228112407) (lf 4228112407)) (lf 4228341791) (lf 15235326117) (lf 3449251))) (node (node (node (lf 112711552868493) (lf 131951596797976) (lf 112711552868493) (lf 112711552868493)) (node (lf 22542605918217) (lf 7305631306099873546252) (lf 22542605918217) (lf 22542605918217)) (lf 8634058123378647646346) (lf 9372022478413690945710)) (node (node (lf 14161240211) (lf 9371927873127721943092) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 7010483408616565243930) (lf 7449485359) (lf 7449485359)) (lf 14698586323) (lf 3178761)) (node (node (lf 87971199107220) (lf 128657893703776) (lf 87971199107220) (lf 87971199107220)) (node (lf 4228309015) (lf 8781541985277836836906) (lf 4228309015) (lf 4228309015)) (lf 105785658228184424395685918) (lf 3211591)) (node (node (lf 87046200935750735069642768) (lf 7010438362724686807048) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1144019320927797406) (lf 131407277777063) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 12483354682) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 8781397851398063046664) (lf 15235063971) (lf 15235063971)) (lf 1613893) (lf 13355992209000575549482)) (node (node (lf 1695889) (lf 126454307012636) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 1044943974596919308) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6376005711) (lf 1007735)) (node (node (lf 954862087519273109) (lf 131953610063926) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3288703017) (lf 6494001599448057430048) (lf 3288703017) (lf 3288703017)) (lf 5839052823) (lf 3244315)) (node (node (lf 8043618171440365453450) (lf 720660610626617370) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 434201) (lf 8781587032269226901566) (lf 434201) (lf 434201)) (lf 9371954918371161129118) (lf 3490139))) (node (node (node (lf 319495) (lf 17046757502) (lf 319495) (lf 319495)) (node (lf 11611218085) (lf 7674737322161552801800) (lf 11611218085) (lf 11611218085)) (lf 1035945575865442438) (lf 62129856897071)) (node (node (lf 2214731785) (lf 123156577386536) (lf 2214731785) (lf 2214731785)) (node (lf 129205167022243) (lf 7305631310497920057364) (lf 129205167022243) (lf 129205167022243)) (lf 16040714439) (lf 8523800663)) (node (node (lf 118209782145171) (lf 119860458373196) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080961229026328720) (lf 1044926384021225508) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6510272537) (lf 3227943)) (node (node (lf 10805813397) (lf 127555160989744) (lf 10805813397) (lf 10805813397)) (node (lf 105015911211163) (lf 8781587038866296668234) (lf 105015911211163) (lf 105015911211163)) (lf 7181492323) (lf 3309935))) (node (node (node (lf 221195) (lf 9371783742546483036184) (lf 221195) (lf 221195)) (node (lf 127005875314855) (lf 1044916486805815308) (lf 127005875314855) (lf 127005875314855)) (lf 99740291233317385788735498) (lf 140203773485287)) (node (node (lf 7674638256168252833928) (lf 139649520484396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11611234469) (lf 6494019608349008805910) (lf 11611234469) (lf 11611234469)) (lf 132506252353681) (lf 140203773386943)) (node (node (lf 1677893641) (lf 123159664394326) (lf 1677893641) (lf 1677893641)) (node (lf 6863008549520194945170) (lf 7305793449980110340134) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 122060489244874) (lf 3359035)) (node (node (lf 10805829783) (lf 5534689829625983565832) (lf 10805829783) (lf 10805829783)) (lf 96114251522628260181950494) (lf 127558517031076) (lf 3391869))) (node (node (node (lf 918828891648401546) (lf 94568469331996) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288670245) (lf 1044925282898968588) (lf 3288670245) (lf 3288670245)) (lf 42336231399437) (lf 202317723713584)) (node (node (lf 46731190542357) (lf 131953475846196) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 7010501423015074758682) (lf 4228243495) (lf 4228243495)) (lf 14430134467) (lf 3293449)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 8781505959779352690736) (lf 34638307581975) (lf 34638307581975)) (lf 140202833862875) (lf 3342663)) (node (node (lf 88521223381137) (lf 6051252706886319079432) (lf 88521223381137) (lf 88521223381137)) (lf 4228259873) (lf 127008828350631) (lf 10470088732))))) (node (node (node (node (node (lf 155659) (lf 963864887586111532) (lf 155659) (lf 155659)) (node (lf 1008894837821505688) (lf 6493992579054663139336) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 5033746499) (lf 1071984270166769830)) (node (node (lf 385041) (lf 7822239228152575868956) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 1044928581433901068) (lf 92919941079177) (lf 92919941079177)) (lf 1495239061920055308) (lf 132507191877809)) (node (node (lf 117108257235091) (lf 112162400469046) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 7305703371390492999706) (lf 12819243183) (lf 12819243183)) (lf 5704818709) (lf 3244303)) (node (node (lf 87421711769747) (lf 666609718516678668) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 8781541988576371720240) (lf 105015642742935) (lf 105015642742935)) (lf 140202833862863) (lf 3391821))) (node (node (node (lf 873787397950750854) (lf 14362402902) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 15235113123) (lf 7674638242969750470664) (lf 15235113123) (lf 15235113123)) (lf 14295867589) (lf 131407411765419)) (node (node (lf 1433735) (lf 98967321215016) (lf 1433735) (lf 1433735)) (node (lf 58827831877675) (lf 7010438369321756573716) (lf 58827831877675) (lf 58827831877675)) (lf 6375989319) (lf 811091)) (node (node (lf 84023517546404981246148614) (lf 8634058113476532584506) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 91882494582086001678942224) (lf 1044931881311010848) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 118211661586583) (lf 3440925)) (node (node (lf 15944730714125) (lf 936838890298933284) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 1044949475913236548) (lf 34638576050203) (lf 34638576050203)) (lf 6510338081) (lf 3408225))) (node (node (node (lf 1630343) (lf 6862945483724127797272) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 5903624713299868942348) (lf 56628540153895) (lf 56628540153895)) (lf 663623) (lf 110621361578709332299202606)) (node (node (lf 5436219409) (lf 98967589650476) (lf 5436219409) (lf 5436219409)) (node (lf 8633913991695749628042) (lf 8781505944386189901844) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 6510223437) (lf 1040507)) (node (node (lf 7896026205551489900678) (lf 139651667968076) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959857203) (lf 8781505953182282924068) (lf 3959857203) (lf 3959857203)) (lf 1794139) (lf 3309867)) (node (node (lf 2214846491) (lf 1071967769841221706) (lf 2214846491) (lf 2214846491)) (lf 1482925) (lf 15772475619) (lf 3457393))) (node (node (node (lf 1400971) (lf 9371900836136794882072) (lf 1400971) (lf 1400971)) (node (lf 8486285992611741450374) (lf 6272586616372495335436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 129206375243971) (lf 140203773452495)) (node (node (lf 10403094675) (lf 8043735278220454035508) (lf 10403094675) (lf 10403094675)) (node (lf 11879686285) (lf 7453340372176197894166) (lf 11879686285) (lf 11879686285)) (lf 1080987069898670224) (lf 140203706269886)) (node (node (lf 204809) (lf 123159932829786) (lf 204809) (lf 204809)) (node (lf 12148170901) (lf 1044931881982099498) (lf 12148170901) (lf 12148170901)) (lf 1826911) (lf 3522875)) (node (node (lf 14966579355) (lf 7453151213295266594824) (lf 14966579355) (lf 14966579355)) (lf 140200551866527) (lf 13208400242012121219142) (lf 3539325)))) (node (node (node (node (lf 548883) (lf 12080021515) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 6272640657369000624136) (lf 1335331) (lf 1335331)) (lf 15235326147) (lf 132506789404841)) (node (node (lf 385055) (lf 8043735265026314502172) (lf 385055) (lf 385055)) (node (lf 128104447402121) (lf 7305766414088694906892) (lf 128104447402121) (lf 128104447402121)) (lf 114362968260804) (lf 1085498367650955440)) (node (node (lf 117108525703317) (lf 8634031089679745056822) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 7453376403172240179226) (lf 16040452267) (lf 16040452267)) (lf 14295908500) (lf 3162391)) (node (node (lf 120409073885339) (lf 792710508485935116) (lf 120409073885339) (lf 120409073885339)) (node (lf 104465886920854) (lf 8781532989073698357310) (lf 104465886920854) (lf 104465886920854)) (lf 122610245099679) (lf 3490133))) (node (node (node (lf 4630585349) (lf 15033491552) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338053) (lf 7305766411889671651336) (lf 29140078338053) (lf 29140078338053)) (lf 98531217821735768159698950) (lf 130857655943338)) (node (node (lf 1695919) (lf 8633913988392851816488) (lf 1695919) (lf 1695919)) (node (lf 96218878664867) (lf 6125012668180596998164) (lf 96218878664867) (lf 96218878664867)) (lf 14027448519) (lf 1859795)) (node (node (lf 100615582834835) (lf 126456320278586) (lf 100615582834835) (lf 100615582834835)) (node (lf 97318390276241) (lf 1044939577892519968) (lf 97318390276241) (lf 97318390276241)) (lf 118211594469526) (lf 3178785)) (node (node (lf 1279038238836817932) (lf 1071950177655177258) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104749883086422042) (lf 8781560015069509140550) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 123710025113761) (lf 3424615))) (node (node (node (lf 92919001391241) (lf 8486313005409049673752) (lf 92919001391241) (lf 92919001391241)) (node (lf 88859811120685952419553286) (lf 6493920523659648335884) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 5436383241) (lf 132507192090831)) (node (node (lf 14026940557) (lf 116559775957036) (lf 14026940557) (lf 14026940557)) (node (lf 24741897609229) (lf 7010483406417541988374) (lf 24741897609229) (lf 24741897609229)) (lf 7583965201) (lf 25502367860)) (node (node (lf 18143619768329) (lf 123159530176596) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 7305703377987562766374) (lf 12148170915) (lf 12148170915)) (lf 12765696389844703002650) (lf 3522861)) (node (node (lf 2080595991) (lf 5460866824533992112136) (lf 2080595991) (lf 2080595991)) (lf 1564735) (lf 15772442787) (lf 3473779))) (node (node (node (lf 81000833945388945089052676) (lf 123155503644696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1384489) (lf 6125039685380314759180) (lf 1384489) (lf 1384489)) (lf 8043708269824413548682) (lf 8855513644349823500462)) (node (node (lf 12013723795) (lf 9371900851529957670964) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 7674728322658879438870) (lf 3288719403) (lf 3288719403)) (lf 6107603027) (lf 3318163)) (node (node (lf 88520954912905) (lf 131956025983066) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 8781532978078582079530) (lf 1499191) (lf 1499191)) (lf 69825364451415) (lf 3408193)) (node (node (lf 1318945) (lf 6051207670890045292552) (lf 1318945) (lf 1318945)) (lf 1144019321196298414) (lf 128108608643271) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 12214255627) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 7453232278088559411208) (lf 11208532131) (lf 11208532131)) (lf 14161633475) (lf 61030076801099)) (node (node (lf 1187975) (lf 117658213859356) (lf 1187975) (lf 1187975)) (node (lf 128104984289417) (lf 7305793435686459179020) (lf 128104984289417) (lf 128104984289417)) (lf 1695823) (lf 958563)) (node (node (lf 954848893111279762) (lf 123157516910646) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 8781505959783715651750) (lf 6493992592248802672672) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1761367) (lf 3293463)) (node (node (lf 6862900449933387776138) (lf 936825696562053132) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 450601) (lf 8781541996272953114686) (lf 450601) (lf 450601)) (lf 9371954918371161194702) (lf 3391835))) (node (node (node (lf 2483200005) (lf 15704612970) (lf 2483200005) (lf 2483200005)) (node (lf 11342749859) (lf 7305793433487435923464) (lf 11342749859) (lf 11342749859)) (lf 963883583311200390) (lf 62129856929895)) (node (node (lf 2214731789) (lf 116559507521576) (lf 2214731789) (lf 2214731789)) (node (lf 129205167038635) (lf 7305604288900155785236) (lf 129205167038635) (lf 129205167038635)) (lf 14966972619) (lf 958549)) (node (node (lf 118209782161559) (lf 139650460008506) (lf 118209782161559) (lf 118209782161559)) (node (lf 797232803100295312) (lf 7674737335355692335136) (lf 797232803100295312) (lf 797232803100295312)) (lf 712789) (lf 3227941)) (node (node (lf 10537361557) (lf 936845487771353136) (lf 10537361557) (lf 10537361557)) (node (lf 12550824091) (lf 8781650087062056714310) (lf 12550824091) (lf 12550824091)) (lf 123709957996704) (lf 3441003))) (node (node (node (lf 92369178402950) (lf 100065759117336) (lf 92369178402950) (lf 92369178402950)) (node (lf 127004935774371) (lf 7453151215494289850380) (lf 127004935774371) (lf 127004935774371)) (lf 58829979623499) (lf 132507192058031)) (node (node (lf 11879587985) (lf 126455380754476) (lf 11879587985) (lf 11879587985)) (node (lf 1351106279510409228) (lf 6494001593950499291158) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 132506252353741) (lf 14093884496544902529086)) (node (node (lf 1677910025) (lf 139652204838996) (lf 1677910025) (lf 1677910025)) (node (lf 12282388627) (lf 7453340380972290916390) (lf 12282388627) (lf 12282388627)) (lf 122610245066907) (lf 3424565)) (node (node (lf 6375596055) (lf 6272523563778688778248) (lf 6375596055) (lf 6375596055)) (lf 8523341883) (lf 15637979301) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 139648178307096) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670247) (lf 7674566187574735667212) (lf 3288670247) (lf 3288670247)) (lf 8634058124478159274122) (lf 1974385)) (node (node (lf 7748434236364146507923) (lf 123157382692916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 7231844337501482516506) (lf 3154468903) (lf 3154468903)) (lf 14295916739) (lf 3211529)) (node (node (lf 84122707067016) (lf 131956428636256) (lf 84122707067016) (lf 84122707067016)) (node (lf 7986470967) (lf 7674755355251759988778) (lf 7986470967) (lf 7986470967)) (lf 105785658223678075989245982) (lf 3227975)) (node (node (lf 88521357631641) (lf 5903651732698609958920) (lf 88521357631641) (lf 88521357631641)) (lf 9371806279240076607646) (lf 128108608413863) (lf 10200743943)))) (node (node (node (node (lf 1597579) (lf 12483387450) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 6494019600652427411464) (lf 11476983971) (lf 11476983971)) (lf 5704884293) (lf 13355992209000575352874)) (node (node (lf 1302667) (lf 128653330300956) (lf 1302667) (lf 1302667)) (node (lf 1044928033423917192) (lf 8781541968785162420236) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 7449747535) (lf 974947)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (node (lf 62125695672361) (lf 7010510433512864399392) (lf 62125695672361) (lf 62125695672361)) (lf 52232641372183) (lf 3277083)) (node (node (lf 8043618172539877081226) (lf 855768599447978010) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 3557105689) (lf 1071984267414585406) (lf 3557105689) (lf 3557105689)) (lf 9371954918370892693662) (lf 3539291))) (node (node (node (lf 581639) (lf 17046790270) (lf 581639) (lf 581639)) (node (lf 12148088997) (lf 1044943974328483848) (lf 12148088997) (lf 12148088997)) (lf 8486466157489704943750) (lf 69826572574767)) (node (node (lf 3288473609) (lf 126455112319016) (lf 3288473609) (lf 3288473609)) (node (lf 6862972516324592599178) (lf 1044926382947483668) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 16040845519) (lf 8523800631)) (node (node (lf 118209782210711) (lf 123158993305676) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026295952) (lf 1044928583044513828) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 712729) (lf 3260711)) (node (node (lf 10805813389) (lf 127556100464702) (lf 10805813389) (lf 10805813389)) (lf 855786745484361882) (lf 1892579) (lf 3342703))) (node (node (node (lf 352267) (lf 112160387203096) (lf 352267) (lf 352267)) (node (lf 100617059360931) (lf 8781316788803793485836) (lf 100617059360931) (lf 100617059360931)) (lf 113813212455107) (lf 131407411994831)) (node (node (lf 1204243) (lf 100067638165556) (lf 1204243) (lf 1204243)) (node (lf 95119232770189) (lf 8781415873493153955862) (lf 95119232770189) (lf 95119232770189)) (lf 1080987069898670284) (lf 17114710238)) (node (node (lf 204821) (lf 126458199326806) (lf 204821) (lf 204821)) (node (lf 1482805) (lf 7674728331454972461094) (lf 1482805) (lf 1482805)) (lf 122060489244826) (lf 3391803)) (node (node (lf 12819112095) (lf 5682263782215928414216) (lf 12819112095) (lf 12819112095)) (lf 105015911309487) (lf 15168209060) (lf 3416479))) (node (node (node (lf 7527046286980976582794) (lf 8043591149838238384156) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26940786647049) (lf 7305658327697637818380) (lf 26940786647049) (lf 26940786647049)) (lf 44535388872717) (lf 1657386792661942320)) (node (node (lf 46732801155093) (lf 139650057355316) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 6494001596149522546714) (lf 7449468967) (lf 7449468967)) (lf 14430134419) (lf 3178765)) (node (node (lf 32437673631771) (lf 139653412798566) (lf 32437673631771) (lf 32437673631771)) (node (lf 65425170161703) (lf 7305793455477668479024) (lf 65425170161703) (lf 65425170161703)) (lf 123710025195679) (lf 3195211)) (node (node (lf 123705863938201) (lf 6125039683181291503624) (lf 123705863938201) (lf 123705863938201)) (lf 401441) (lf 131407143297191) (lf 10470121500))))))
set_option maxRecDepth 524288 in
private def p30882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9b2134c04504d1099e022826684d7011413542c780ce0b1a15fc067057d0b0603382c08587019c1614bdd80ce2f72162c067058910e602384388283010c0a041478086051a0a4c043029101ee031807a80ff018c03f4145808605120a1c04302852f360328bcc833301940cc419780ca065a0cec065033910ee023843a887b011c21e4437808e10da606c4111819344606a8bf8978b01145e24d0f862a32b2639c1dd008605a46394d0d8b9a009a3a6c7c90e9901e6065806305d201e2029c04302da03440294cc183a200f41be8cc09a1700540118438887f011c21f4d0983c21682683c59d0b3e341627d85629a0719343724a2584ee2892680c3790df9289613d8a2495b30dcc1ba8ad88f071dac3c1414d81c205340914cff80ca079c67b40558082015267ec1dd016133ee09780f68e8b1d141564bdf80ce2f7a675c30f0ce9152e2a58be08e1300f467540938e12024a67cc4af016133de06d8c9f896202c2389cc9f00e11c1e14b80548e0700e404980390e061c1c3eb87d30dea1c4c026812304de0dbc1324cf580be32923bac71b0ee933ce2038cd8990b32140494c6185ee3182678c0db19d925ae216896a99df1dd43bfc7d90efd33b60338303016111ce034847299d70dcc1284ce9866602c2673c6d30aed321e0498c87024911de034847699cb011418280b099bf074402e8cde99c712c42d04ce186fa1bf266fc0e319bb0df46524cdb813a0cfa635cc6b01251c36386809299b3186422e4cd78e06024a632cc65049522a61eb88a899ab1a2419f4c91807209d4016804c98e3053c05e827905e21bf23a0c09901561b4c3238677067d1bf601c86fd0f461d04124800d000a31c237ec0390dfa1c5c6484c85990a093a3b4c7bb0ed1334e344833a8e8f1e8c3a34cd183d20e22667c3090ce91df63b5877c999b1a1419f4c9f993e024a665c21904851c16382809299930c243454cc7819a0cda662c2170485330e04c83369983038c09142a9874e0aa262ec04518b932fe18383f2997b017c1544cbb8fda1d7e3ef875e9973018c06682e500f132de182826498bb0c1462e4cb58fda1e5e3ef87968e171c2c049475d84b20e22379c6f30eb932ce0f4838c996307941fb4caf86920f6c1d54c8181963202656c4b3016132ae0648c9c9953026404f807898ef03441024745812631dc3a24ca7842a1794128473d8fa61cf237cc7d30df1329601d8093190e04aa651c7eb0eb91c063ec87008ea31d441934be18d5a1b3c5f087ca8db31b643f4c6cf17c21fa2650c7d90e893216642873c992b00f464a4c9f8e061f5c37f40b981720b441934c9d80c601e264dc70701251dde3e98776993316742954c97896e168264ac2150495324e203851f085d1bb60718c828dd300ec05f828302aa024c38187070dd21bb437a8713192301340018122991f01a4646c4ad0161322e64380929907320c0494c898fa61c4a643c713190b1f4c3834c838e1230540914c8180c606ec03c470f8fae1c3a636c03b005a02f40a78c5f809a024c62f86f48e3f1eec38f473998da1ce263fc1cf024531f6020805298f71f5c39c40518082014238dc7d90e3531e6049871b18ef1f643824c758e5e07d2635cc6b0e15066e032819a98e703940a047158e2a1eec39f4c7182460134637c70f18db1f5c37a4c6380ce318a605c069181531ae12486ef8dde1d02634c3110719319e3f687b58fbe1ed2632c74101261bbc3854c63861a0b0a630c21504911d46049875118bf1f5c3814c5d842e099202bc04100ad316e0228311042e099a62cc7f10f8f19f4378c6f10f8d315e012824298ab130c247419f80ca067a629c4bb0b410fc625d85b087df0fc405583ee98a302b41f94c4f8ca61b82626c22104461ad2625c137071931260398494988f06040d54c4581b20822621c1ed07e602bc2cf4c3d8d9e16b461e87dc9883087401346f38de61db261fc6bf0db130f63ef87a6987713cc61cc10f0a1d30de36386d88f9b1f3435647278e4e1e363ea878c986b03cc35a4c338f3a1ea43b247958fd61e52618c0d7066d1e463f587908eaf1f543ab4c2f844e0c3c1604c2d861a0afa615c30b058130a6213848e89d311a424744df89be02742744c27804610a2612c21905ba0afa611c5290a4603da610c069096a104423b4c1f81ca045260ec7390fae1d4260dc447147d306602080d102de014a60bc779182b1eec38a4c13887230462f786b4981f028c0548026843b086c10e86b4981b011c25a8436981712dc23b4c098d161a4c1848c07897e02c2602c0eb0a09300e357852c980323441e18924841b025c0528208840f083404c820697ff16bc25884e697fb02ac1044bfb8082034c148805497f3010414a805497ef035c19e4bf5847e17825f5c06908162faa5f9c4af0b37011c20484388b2f166c056859697e3010406a805497df07842d784b10b392fb602080d500a52fae24484ad08dd2fa6257843697cf08ec0134be58d96115c5f1c54d0d9e1e545f0c7eb0fb52f7e18782c297bb087c15f4bdb8d96115c30f4bd985a62f5e367874d0f921f8a5eac6b304ba0e325e9c6b303c607941c54bd18d96115c2a94bcf8fd61fa25e6c0f503312f2e27b84f9004d2f261908680978f1b341a483d107512f1610f830b04d92f0e365856909e215325e0c32105a52efe26484cd127d) (ReplayFast.packedGroup 6 0x153a714c0470a61389e25e86de9c4b03640658a589c4717fc1364e21860e0fb270fc067061a02c270ec62d1841386e07080e31489321e01d8c869c33160c1f74e178b921ad270ac2ef04260b2c1554e13813a0152708c1e301da0522707c4bb087937f625a8dfc9917072464581289b3307941de830d07d906be03684871b3206ba706c79d0fe61e6c3dc86390c36382e34f86d48683033403e43398682026c19c4e09854e18e45b54e0789f6157a702c0e7032d380e35785d89c0313d42864dff861e30926fec411087137ee3e886f10d0137e6067807c9bef122c6fac40b085137ce35885de9be313d42874def88d235f26f6c4f50a2537ae27a8de9884e144a30fc7db0f66187a6f3c23f06d9379609b85329bc70d2c6e94de18fa21ee43104ddf8d5e176420684289bbb13cc2874ddb86960db26ecc4690ac5375e21385de9bab135c2dc4dd3826e0e2a6e8c78f0fc1373e31c861e9b9b17043154dcb88d215726e4c72b0fc1371e09b852c9b8b17140134dc38e5a06ba6e0c30d07e535fe2e28d7e9b7f13d42ae4ce9865633a26decdb70b6936ee32d8659016236dc26e85b49b73196c0584db7840207e40584db583de16d26d9c3150cdd36c608081ae9b5f1ee43e84dad8992120a6d5cca30e4936a615b862c9b4f18446d2c5c10bb5368e3ed834719460eba6d0c7890f352d5e10c82c095cf07cc0d64ad995ce2b641bc8b569b3f12c426e80b09b3b12e43374d9b89de154a658c30d077a32c26ccc7890e511dee01e877b0eee1bbc64d80090495365e03180cb01611f2e3d887ca87bb0e9c1ee4d9588e611dc20584949a9703646a54d9383c2036464f4c178076147c3ea8c170255364638786fe9b1f171c3154d8d86121a1c259866e95cf2b645734d8b8b16362627d855c9b0f078c07681969b0b155c5e64cd38526334a6c1c375024535a60698d689b030874086835d0d6a08746bfc5c3004d35f627d85790ab906ce07381db0366065a038c0bb006a11fc0384d7b832e066c07a855c9af302bc2714c6b80ba00f417e81d118d5343601481a500dd2aa62e78d0c8bf317e435a415d82ba055c5544d77860e0cf26bac5830b6135ce20a84130d6935c61e481168e8b017c17c83a70e8935be64284289adb12bc21c4d6b89e614326b4c29700a9359e32c86de9acb12f421c4cd581b633526b1cd250755358625d843e9abf010c0f480b09abb160c3714d5b83d605026acc6630dbd355e1bc81229aab17042ec4d5387960cda6a8c64d0c5d32be17b821500be00f464d870b0e7a1d1c6574d4f86e6318267ec04319f935362a381849a9716bc1044d4983da0fb26a3c30703da33da603c1ed180d351633986711a87171c3184d418c9e02c269fc0e50291343e0f480431a1d34f62f184388e6307d403787010e6134ee69283a89a3f12fc68f4d31897634c269cc409086d301e18a8c069a6712ec6994d378b8218c269ac715049d34ce294843c9a6310246954d1f8dba347a697c37918fd34b61a383a89a5714a421b4d298b5607d2693c4af09c1349665187da9a4710242144d218a3e04aa63ac77318e91ab63b386ac9a3f0c543394d1d86de0fb268dc409087d32be1248caf0559346636e85a09a2f12f42cd4d1587de344e1f683150dbd33ce072814099cf1dc43674cdf837e327266cc37918c21c5463f4cd781920152657c36f074a0fb2653c0cf091a01f2649c15b00993216207840d0d6931c60268c6f18fd31b62c186de98cb1fa436a4c3f8f161f8260dc14f18fd01e60df80788e070114381474189561d02389c05b0e25304e01e8c648fd700f464246d98d8e1b623f3c04718251f960e48c6c8553017c15447e380c233623efc06119e51f762558ce68fb30bf466f47d7807e329a3eac4a3192505360e4814c8e0f011c38347d3839231c23e6c6cd195d1f263638c3e8f7f114c60d404d8072013230fc6c90c3d188636486208c3b1b2430e461b8d92186a2a8c6cb0aa11536365854c849300f4124407180b601c2155c05f0555061602e818488b3018422c442f807e10ba126c03d0499094601e8250849700f4125424f807a093a095c03b0255049601d8124824f00ec0934129807604a2091c03b0245116e030845a80df016c03747bd899612021b1c6b906c5142635b8508855b017c156445d80c2117236ac6c70da90ea636683a88aa71b2c2a9454f8d96153a1d7c6cd075d0eb636683ac87571b341d546d78d8e1b5a36dc6c70db51eee3ea87cc8f5f1f543d747938faa1e4a3d4c7df0fb91e1e3ef87868e971f7c3a540138fa6004a39bc7d30e6d1dce3eb8cd68ee31dcc3b847678ee61d9a3acc7730eb11d3e3b9874e8e5b1dcc396479d8f521e723c7c7a90f1d1e2e3d4878a8e571ea439547b98f921ee23d8c7c90f611e263e487888dd71fac37547b38fd61eca3d5c7eb0f551dae3b587be8f4b1dac3d247a38f461ef23adc7a30eb51e863dd87a08e6b1f6439a46cf8fce1b3a3f0c7e50d9d1f763ee86ce8fb71f6c36747d18fc61b3a3e7c7e10d9d1ab63e886ac8f971f3c35646eb8f961ab2009c6eb0025318601e8c6098ff038c01d8c7e996f011465b4c2f80ce30ba615c067185530b60338c2c984b019c6124be9808e2fa25ffc0d917fd11be034846e8103018c040407d80c601f2132c04504c911c6034847088eb01a423a426d808a)) (q (ReplayFast.packedGroup 6 0x1adc4764f718c76390a7b7c1db0161322e01d8c8a9bc31b246f04f6d864a37ea7b5c30f0d1d3da60f981aa9ecf13346fd4f658d8e37ea7b1c30f0d193d8610f830b058d3d7e073811a9ebb076c1044da38d9a368a6e1c6b70202370a793c30f0ce1391e29a88f08c3f1b2430f474583a21d12398c0b70e61340613d8d00992700f47234575893a15d260bc1d7182d0f7617c83dc805700ac6494ba388962e8a768c1d31da138de06d8e369c830c1c7204cd381b6334a6c1c1d51b050aa617c82a88fc712943f147df89421f7a3eec1d90fb91f5e17d87d68fab00fc3ea4cc5850e331278ec1e71e4d3c3e0f38f1c806300c47874ec983ba3b22711c3131c453d6e1ec87c89c9f033c7274d4b83c2352a0a6c03b02991c1e06987069dab079c76a4f218be23c8278dc30d1e3536160f38d84985f18946174bdd86162f72353c6a70aa5063e0c785609eb312fc7abc30f01613d5635c86cd0fa13d4e5eb82d49ea30d4c1c44f4f8d7a1b527a6c30504d5337e0658cde9e97085c1344739849e1ce40264f498d660e3262ec28518b93d1e0a38d3f02f53d16067807e9e8712e418786270cdd3d06108827304913cfe25f81ed0dba1672763c2151d8d3cf62c68e069e771b0435e897e954b2a940ac815f82be27725d9c5bf0c011efe5d987bf14812ece2258bb298a7148c6294ed581ea3b5279cc21105fa0922064c0c900f53cde072816b022d3cd627a855e9e67079c7024f318d6a3214797c5cb004d3cb62f98d649b6f07fc6db8581028530ae10f8c2a9e230bf41b987ea96772cec13c8f109e57058405e804c9e531b7c1f94f27896e15642ce4f258b9a119c3154d5381ae354c1024f23805602fc026466d842e09b2335c66b015e19b2790c6af051a313418282669e3f084412482310e6a1cea29cc5390a7a253a771c5e51dc51cc601887309dcf08447734f1d8ab2066278dc3b118493c660e480c3190d3c5e28286b49e2b075c789c51f02493c4613a8b409e1f06a405b806e8e6306a43984f0d8bb23c2e35785129e130df43e94f0784220922782c2a7178d3c0e1e281989e0302fc13c82f10ee6321c37a800300992e8e2288ba29dff08546094c9585ee325251fca3f088628ea77ec00f085d3b9e1388ee69767114c5d94efb8b7e176a514c6af0a5d286e5148a1a9df3184c2df85de9def0bf46704ef5948e07245214e4b801610ba536ca6d15f2069c53a4a6d8352068c5364de989e637a24e9c4690c5527460e78e4a841b08344f089cf034a277a106c20d13a6069c4fb420d8352068c4e8410d82f205dc086820c95a314745684b3b967609fc5a74eef8152029402380430b3e3bbc2ce4ef3808e010c778c4f30a5d3bbe27d852e93db05644f64aa582c2056c0aa8aa49ddb094438a812a945309c45144eeb808a010c1f1835307213ba62df86049dcf0bc46094d0182aa3402772c2c707860b02771c2ff04953b8660784389dbf171c3194edd8bee394276dc09d01361b7433a4ed989163b5e205846e9dab155c0cf4ed3989a0992768c54903093b3e0e780e302553b3601d81d70e153b2e20c86b49d9305a40a14ec785ee0942762c1d502553b0e2308d8a9d830e841ce88a69d7f03642d94ebd8972188c20c84709d23160c6368d5d1bba397474885b118e60e0c279852b0a1a17e45f94ebb8eca1e742a7479b8f721e6a75cc0751d6f36542484eb58086050c00d80b09d670114133801d01611c9e03687269d63194c36f4eaf89e61ad2756c1371d5713ec2ae8dfd0a653aa627a85af0abe06cc6f84ea783be387a6ffc5c11a6e37fc3154ea588d2124a6facdf50bb13a8e2e082b10c593a860368e9f8fa21e242434e9d804e2f2c2878109020e081261fc56b0a991ef661f87bc9d3718dc2de861a8e4f06c439385089a8701a40338d429d3318645aa4e978d6e0d241ed8d3a9d2b132433d4e9380d201942b04e9189e6160c2964e8f979e1b5a746c45717853a2e325868c968b18d41e786e095272a4c1678b449b87370c3674e8980d2018c26b84909d0f01a4032857d0ac13a1622b854c9d0701a403284f50ac53a0637d80290099398e7408e63103e006c04f814901420fb474188188bdb17b435a4e838ffe0d2403480651d061d9c1d581811a0a20b2741c7f51d0a20b40c08e829d0b01a403284fb1cde159441f85670f913a0e032899f0d9a1b3a740c81f07a2206273fc4c31cfb1f44378867a9cf71ee43b14e798f8e1f4273bc5bf0d6939d66d7861c9ce71fa436b4e718fa21bc433f4e6f80d2019427d858d0ac939b603480671aa134ee3668d3a9cd71d9c1d54e6989ce1242733c56b0a9d399603480651a09398e1e48e6190320e4c4084e5f8de21f4272ec5830b65396e185821f04cd39661828217050a099a72bc13709e61434296852f0976166a72ac6c70c821ea43f68e429a770a9c69d4e53844a089c35a4e51842e0a241334e4f9bf20f2c03d4cef8942101c2178cef08b9139606d84e49c9b129420385e5085d392e0718c869c93381c23b4e4785fa076464d4e4582ae04a22bac5a50ae9390e35d86d69c83035c71fc1df016138f606b8e3b83c202c271cc4bd087938de34484af09c538d618182d91c67086415f4e318046385c5e581169c5f38bc514827b16a538be13b8283143538b627e84150d6938a60218e289c57055c5214cb5996a) (ReplayFast.packedGroup 6 0x42843ed50dd8d7a1afc48950db813a168286cc3d90fd23dc21f2c3e521af196c3704dbb9b761b7a86ac4ef09e225225e8c4d909a202c23cdc79b17a1154630d879b0aa1434e1ce886ea1a31ad4797c5c91e5d41a621085128d571aac2a75061a0c241a2820d04111e5433e11a8026a19b23fc865c393123d432627e8e1686ef3fb447b43718f521dbc200837106ee2f827f1cfe311c9431e7e588f2a18b164c36f4751818e19e417a87509b4336842404e8f9d1e1f02861c0930f4215c265ac6bd09e215bc65a8c36a1830d1436287baa17f159c36c4e0b9c16187285ec5bd0d8618dc12385e8a1771e6c30d50b9804a141285bc457090142d66b9843ea16714b429784bb0b3942c62648480a15f0c4c76950ad815a1382272c4e501b602bc19e50ab89fa2f9a62ac45518a939c61908e70a15312dc23950a7863e19f2852c4fd0d69428e1908e78a1431e542a7509f8c723e8284ec3210cf9426e2f487ab8f561f0284cc6c70d92260a84bc7a90fda1b6a84ac4b708e1424e36487a8a123086482c508f826e0e42846c0250851422e29286b492db1b244b650898ace4032733c4ef1ccd421e2a19074a10b171411b85dea1071afc36b5081899a0c7c6fd507f863e0b4a83ec541122d41ee639852ca0f3259c277894ea0ef23dc2a088eca0b70e4c82d507590de150443249e182ce05944f0507387362122838c4b108c2123a837c3211bf539a60318069012a028c73444c180e637dc24684c1016141b6837854120d914e6837854110ca14e44a4506f929e14dc4ae506d8a762522835c5bd0c6e1872834c8510732237a833ce1102e12e6604e85988b4b16945cc85ab165916962d385a5165541961ac835b004d418e2e28228a0c30e4c1ce8856a0bf13345e4505d8642236282dc39b11553ee67dc8492a0b30c0c16050578d660f8c1c55055881611c2829c3590b8a1ad2376c03b0dd9414612e85bf0c1a180a827c45718cd41362e285bf1dc13d3e2b78f4ea097181430184bd086d412610e82429f7b13c47de469f8c72186c34f86d692db1b1c365896ca08f10642ec5045884e1432821c05502f1333e667868aa0830e74435503f922a0f644b8503d8b961ad281dc0cd0d210ece1e183b2921b15bc2b5895c87670ecc48650398c22176281bc10f1e1940d61a98eaea06701b457350319b923da2817c6110bc13fee2e282370bb50ece7fd83b3084e3802816c5bf0c161762815c36105ad40a61c988c8a04f12b4812c4b90d1d408e1ec8e54a0430f0c7f8501986a60efa633cff718ce40321d9c3b32031407e277901d89da25627e9c4ad1fa540661e1890ca01b190435d86d49ff30e6c45d4fd389ae11ca7bac0cb1939214e07e8852921f33247e9490d9fe23fe423b49098ada1b521d9d00d1fae1b7c31a8f7520320ecc4878eb11fae0e4c22a890d121216f4360842d0c36406e3db87af0bcd40664768f75a01a40647ba88faa033406436f86351fae3ac422a86c90d6e1f443dc83930c3616f448c50199d621b7c31a84550d921adc3e887b90c3616f447c43b39e7a0ecc3714f759fae3dd280bc3350d2540562de86411eed40367fd900d00d23f6c2328455202e1ae44ab86c712a6208c3e887b91fee25447ee8027046e40526e2cdc50bb5405e80688eca02b0e6c45b4cc999921a4a809c6110d25333e6678692a01b3fec800900ca01f0d4c1c6500da01e3fec35b90110a821b1c22a89750fa21ee41c98ff7122e25cc1a9900ca02315044bc500f8a8223da806d00d0b7e182c7ee8c0d0bb212243498bfb0f7d403627d852b1cee37f2805c0d7066e40260558204a00f135c2da500589ae1a2a801c335065a02c2800c4d70b613fee1e18ffa9d97105c7654fff8fa21ee47fb4ffd84563f727fdcff11ff211c27f8c0251fe13fe6057809d095a12e47be868b0c220cda7fbc5bd0c82186a7fac0db066d3fce25c80b0890b01b43f0878b09093fc620c840b0bbe176430882429fdf10a42ef4fd19fa223b27f4cfe906c53fb61c989169fd73f1c4414fe98d5614227f3c0cf00f53f9626185b09fc70e4c4834fe1873622d27efc17d1c0d3f762df860b0bb53df62568f7c9fb7140c0ca855e9fb312b42384fd787c61b8a7eac411096a11c27e9c4b90ce93f461c989109f9f0e6c45e4fcd872622227e5c39312293f26453839711bd3f1e1cd887a9f8b0c543484fc3813a11da7e0c06917961434287840b1f7f04240134fbd8ade15327ddc6bd0ade1b627dcc477095a12527dbc10719f53ed63508c369ef73dec4064fb38d722032619cc33075d3ec60f283f29f5f0e6c4614fad8042067a7d5c39d10ed3ea6266867a9f4f0e744394fa589fa009a7d1c5d90bbe08f43094fa18d7e0f6436b4f9f83ee02c27ccc3e30dcd37862df86088d4f12e41878f988c431a9c34b86990c421e6c2a946a78fb637843ca86a69f3b106420585d89f37089c10c85da9f330b1c01284769f2f1abc2954f9583c603b40cc4f93883a177a7c8c1f303613e3e6e481b09ba337442844f8d8f6a1f0c33d4bb78ade2eda7c5c6bb0c761b527c4c3e107152ede2168bb69f0f040407f8844987f13bc61f4f85804e0d6c7c1c4ff0d693e0627f813d0a65243e1c9890e9eff0e6c4604f7d89721a427a3cf4702f13dee1c9881499cf339c2004f7985b61a427bbc42d0bcd3dd61c9891a9ee7))) (q (q (ReplayFast.packedGroup 6 0x10a26dbd1f3065a18448f781f907e636dc891c5db0d6235ba6dbc1f9184e0a14214838f003e10240a18db7224547ce196861121f210a400f85c323da47c614885daa3d7070c03291eb038547be2dc85b319fe070a8f6c1ff0b7205e42d981eb1b3d21561eb8854a3d7062405884d50af616d28a4c5c11bea4522691c6110b7e09746918604a3d307b41f951e7a21205c28f2c4e10d15478e02780dca3c32f2c8b051df89ea13e40cf51dd8b8a08e42ed4cb38d6232ca89ac90d226a259a8edd13d0d1612fc33a51858b8a4612821c353189506e61e4904303723b048ed83c52259476e8218ec1187647667e791d50736475e29d88b8a3ab14ec478512d821e07fc2d981c31daa143a821c3c91f9244b4760910f03fe16e426e910503fe04dc8215105a20a0e6c8e9c53711e13f867f088e49ff33fe447951d18486473e10b8c4a9c2f0d2c70b51cd836e10a42068562a39719448d08690a3930a9c16951c78af247140da85b2a38b15e470351c3a3263df28e0c42d12c946fe213849492671b34364893292571b2c366892aa37b109427b8512a377192c31651818d4630da8bcd1811c6a45e28dcc56300ca009a8a4d16b229146de1cb88c89f5b3eb415f51b5a10e1a3a8c5c0692315461e8c38feea04b40947f89095204f377c2ae9027234540967f8847508ee134c81251b387ae0eaa8d8d13f234d46be68285610962167a8d6c09501420cda8d5c5e109121a2a87bc18d21ed46a618182c2a34f13ec35a51a59fe211da8d1cff108e1464e0579192a3430c0c184862ca33f17047ee864b1c6a18b28cec303057d42b604c90aca3374504843868ca333078c0a14e8b8c163a2a661c0ab1985465e8a59195860e0cda8c9c09d066d464610c82c4a2f345ac8c891788437086c12151918c9e3df46e6518f83ca067a8c6c0210485462e2058026a31311d42e191878816177a8a4cdcd0b8245248c2c0251fdd460e05782bea303170431686310c9e45e67f8846e8983130446342ab8c320aaa0e0c41708dd06e68bc81b9038145fe1c6838903d2050a0e0c1c10a2945ee8b490ab9f0642aa88ccc370f9244628bcc3c922f20f2c76081ff22f616e286dc09921b545f645f839b11f143b6452839b118d3dce35c8f729e773cec876517b89ae37e28bcc3c9225945de09b8c4b071645d61888266a2e70c5433a5171897610e2112c22511b945be28f89d0a2db24dc1e8891ea2d717046e68631043245228b4c34b0d69459e2368dcc97030e9c4234a27944e2e042228b82993302ac05784391931458e281818d22c6459684a8562a2c715742af8471031a303a80ed0d5203a252a0dcc3c50371450634991410d19331e45b85411179329e45e84c7116906e60dc860b0796329c6635161a27e1ad28afcc510d69331e3498cc9198d15b6496856d1249457635b90eaa2b71ecc30e48b388123b82456c8ad07a222ca454c3d9115145668a48dcca2af0d1c69d515591e20e6c45c51539caa25d28a8c3d71245453e1c6914d81e21ad28a5c09b01320fca875c3d71ca9130647082a711f508964c182a7126d06e61e58ca7044a033419b83090d160f2c11280cd00fa122c19b830506060c2405780ab014e108c2138ca700c617442eb83c90372337c26085b51f9244fc11480271f0643aa260c48b1a0e3f24260906c844b0f2c65382250d25452631891478ca20afa76cc5c10c62332c2ed42258796329c03185d1044a37dc205848b00fa025c04c809d01960f2476c8fc9227e3abc2dc84f50b3e06e42af4c51869e0d4401342258bae17441e58ca7044a375c6288cdf0b71314666b81c119be05ec83a44c180c643e489f86b509fe009c114825f098214c41c58c51087113060318527027e130289fc355227d43e602280a721f1089611283cb194e01f48438690a28b23542a088cea28707ac0bc50eba1d61682843c09b013a19d2112c5d10796373431886511cb60afc11283c9210e3f228a0c4b309c144fe1ab8026a27b12c4270513b8626099a89cc6d50db61aec1eb892e9e0300f47805087871a44e41c45075a10e41d42a2894e875b0f5c61b8cbb075944e618681e907e544de4988641125d3f3e7e788f6a26b15b44ac513391fe0e6c46241f7830e040c0fb81c2a26313fc1ab86b4a25f2f2c01381090a1d44b683b910f0a823f3a895c1371b8e14c427e8438a2531b6c72189690ad625ca893c3931209449609b838ea24714ac890c6b30711368e35c8da2a23f41dc1c9911da0fa2442808d01112ad446e5e38922a2331aec48c511792522f1c48a511591e615bc478511387ae0ea242ec3d110b943ae2818562a0e710a408c834b19093b068758ec120e54446888839707322122888c857074222aa887c8b7073623b2886c3d907ae2412885c9230a6e24927cfc3d7075232ec36d40e981d203ac35a41fd83fa3e7a884c1df07e5441e45b91058a6e22e2659c38919660fca881c19f0385440610581c28e8b08543a250ff87ae3dc287ec4c91bf543ee4da8dfaa1f3010c05283f3071d43de281855ea1eb04fc2994fc9a0b63f22879c8fd064a229a878c50108e143be878854321dd117e2488d9508be302a878c9490a7e2192877c53710d143b635d895ea1d73b044284f7f9efe23ea7d5cfab11fd43a6204843aa1cf31f415050e58b063ac2871c6371eed43861ce88eca1bf) (ReplayFast.packedGroup 6 0x186a6c4c58d1b11471e48c839311f132360ed806501b232326c8c1db032d09a662682689003019c03182eb1001348612183c11859327e06a804103da327a113c2c3057e089c315414d83ae3482018c0311b220532793c6271e4d46e62e0862ca36b193434651ab899630f2880c64d0c5914f64178043008244040bb88270a7a1fe2880d1ab2202209a05ac0b5005231c28d5c827014a20bc04b8043008214f43fc810f235546be0528097008601048d5c20902f1466e22a862aa2f30d1c1d55149823605da8a0c04500861ac41c65115808a010c1a5838ca21719346e65101904614d44174d959fa636521eec1d107b901de03b84928d4f189c353492b8d8e24aa499c6c712653b260728ec89c630094718454b8d96152a3a0c3010e81320e01d8c82a1ef1cfc37d804d000a092a4e8c05d13a1439e2c185b4a0e3309c08b50678cd21b8281bceb10ca6313c3058d470d19409e2c485b4a04b03646564f978c22176a6dcc6cd0f5132661908400988719646dc47c9861238f20dcc57d0b6902a62b587c880fb18b45ee860880330f241e583c5015206e4308801900fa135c7448693066a16c42dc81f9181104ee25c85b5037e124203ec1b9003218447fd83c500fa109c1d685d90d5e144c08481190152009a08cc06300d2124a03ec3c5015201f40dc8019078a18447fd8119205a176435786b10b86063409d8c991a0e009c87b90710b3e07ac8308c430715341e03280690ac532667328a29004e04f4830413b8032046481681b90c2217642e185c100fa3ee4039906d1ff617642e185c11f72018c013818d0d5e178464c8f97204e28a4605866d21ce04ec67b848e831b37f46b6848e823301f40dc80190c223fec21181191a0e1abc2e085bf0baa3a7481290f7031a45c42b18461204e167c05586752355409e09e8a28a04b1abc08c902520d93a7674e809b065a31f4151502599323a747e0c13d0a5e45c42964e9d84da46d419a829a9a0f06e43088ffb003201f421181190036418489f8f8320d907de12e813d071904b689f8f828233009c08c806500c6025404f910080fb00640dc861100fa109c81b407d878a02a40dc80190c223fec0fb85d90d5e1ac42e1807d025a009c607818780ca01a404f8d071d2501f60dc861103ee17642e18ffb00fa00647dc8063030e009a0fbc1b9003218447fd842303ee1abc3588e9d025a462c8dc412d820643dc0c680f70ac604c409684610b3d3a760fb801908463a7400d809f014641342ce8f9720d93a760fb85d50032108c0dc86111b8a061e08186b10d5e41b409890b3030e03da6fcc12f071907de00c83c503ee01940318069013e0284051849107e646bc2ce906d223e37de09b8dc710e71acc1c541f7837218442ed801908463fec013887320da040c09881f7091a01e4349829102e121ce281818d0ac637dc2448461199221ca0fbc13109fe07dc859407d803206e430885c100fa360621385d880fb06e400c83c50c223fec2e085d90bb645ac6fb848908c601f4054887380d2462c0fb80b103fa0cd48f1407d865a19443474019879606e43088ffb00320eb41e280a900fa3a0c897407d837201f43088ffb00320eb41e280a91bf241847d58d8110e632ce2df81b690e70f143088cb310e6445447988f911f6413c47248738d720e7442d887121d621ca5b8c2a716e137e68968063225d36061e281b90c223fec00c83ad015230ec691912e996717048bc85da80fb06e43088019078a02a47fd83ad00fa3f742df8cb320c206dc757913f1a471fec1ce881099670f14054810f187606dc8978e6322820a440bb41b784ba412a054d0f91ef501f60dc8611003206dc7fd83c5058a01f48cd8335065a32cc05491e4875b170c21285d880fb00640dc861120c230ec08791bd036e3dec7fd83ad23360cd4196829100fa479483380a3015a3a721d6c01903721844830810f0bb61abc28741b7837200643088ffb0b82176c0db83c522d643e47e041b7803206e40db8e830c2217042ec84251ff63dec89741b78c2217042ed83c522f100660dc86111ff6377c0db902d1a46309c00c8429003e0f141ae8f30836f06e43088ddf23b60f148a481b721f236046fc90250d1a409c8e385630c6a159c0be910b075a440e4b28db78a6e255a1d6cf3b075a44e43f6875f23660d1c2604d818c220f1487c91491b020f143088335065a01f46598c2723e636da6fcc3c50c22377c7fd832d1bf232cc0da8c271c23462c2b14df9878a18447fd8335065a01f465991eb184e462c8e64d819bf21a34349908709aa19d48b980ab04b20e3c15090e7025e05b40b59102836f06e430891db078a45248918ddf1ef641840ff91ed1bf21a3434984d50cea028405581b70b66168470881031b0138460ba81c30262067a0dbc3c5229240940ff8ddf1afa158c70881b702e947b60dc861123b641847bd83c522460cb414881ff23da398c0bc51db837218448ff919b0372184488f832d23fe0f146ef8335196610a4204906d23b614aa891d1230bc147fe0dc8611078a45228a0c0952281419e83381c2996717842ec8285196502a621281b9014602a489f91fb01521094051912ea3cb19d48f251fd8d620e2a8fdc5c5046e47e612a8228a36b31f414f4df980fa37e48da51f784b20fca8fac4ef0a1147be2b385b29b6f04646db40198032)) (q (ReplayFast.packedGroup 6 0x292c13d873899e30bc417b8a4f19e22932961c13702da4b0c52c92e514a20e0c9738a550952327c18a8a5ea5cf35cc5f452c3826e126c24c849f14aa295c52f92c324314b961fd8a46a5c7321401352e183d6050a96fc4471c494b762fb8a5ca5b74af452352c7842e0a1c133400384fa000a64fc4a7258e296a001c0031496327c96cc44b139d327e2238a5917e2093e1478a5c800705641788379049e3d0452f873f18f6305437a8ecf024e04a45228003010a07540eb8065009a294452d8447139e0c5464f8a58a5af4b6c96c8a431ad2293c96b814b049e292c1478efd81a20152127c2f509524b2c2f28379049e1cfc3a18c150efa3bf409352db8a3a290c96cc16d25af2fb475ac44714b131ae28b92d70a3a290c0ee80d102da46640a38eb5148a0dbc1848315061e0c4c5f68051149e29445268a4b14b209bc063821518d54b5e25f851914b54b561798a50a5a711244e74327859609c41935263896e498a968c13307154b3e16d8cc29dff017c77f52cd9a222972965c27104f2297452489cf2592344452c52c994ba11244e78bf901a24aea82ac48920a94b1e250849b14ae29640348c9ea58b15646104f1b85e2304c773821514923c6c52652c38be62972960c3f914a133865218e2b19c14afe95f8447089629645f689cea57f112c4e7816d148e29746b492bd87fe293a95dc3ff148d4ae60b68c7c880b179420284a9085d4ade2878c391c094ad60588c431ace12c434852b3866a1a4c06a82a2924f1b24493527190be0e74472516d89e649c242ec85d10a92166959826a90ab215442c49ed82ce27b2532d10d22d9298653082cf05962992530ca61059a2b52959c66d0545219e4298866a56347b41c552afa27e0e2a956c13f0a59249e36586cd124d4aae0e4851d02513e1e2c38d6691230e2c0f280f68fcb12ac3f2488583f616da440c1fb0b652106420889101fe2202429cf8710a62212954c59d030e02c2561cac313d609e455f52a781e6065a952d1a12547194434641bda53606f2950c1f3188d4a6e2df8653253618020dec5bf0ca63ac40de8600a53f0fcc892429d9fba09b414e5209847e4732542c09f012a0822533c6af2411206e153806900c6019c032806d150a299c22b8181103542ee21381189a63050c1c5454d88ae42ec2a641bd813e02548168fdd0d1a34c45fd817902ee06f4104529d8d5e18c20c3c0a3030d4a6e051801f0ca631b421b4edf80d2019c76f52978d6218028add1c9054e456c3a44ab784ba0a82243c06d090d29b66518bc693b34a5c40249d794da2ada4eac9d72536275416589d8a5370b341678a06a533028404f83eca52f0e6c408529580ce01941f19018943b01a40338630941f283c30c8a1ca52706940fa4a05994645e23bac7d50eea3b424ebc9d7140a0b4450f52558b8e49527bcc64d1ef24402948c02500460d72785c4271e16375a947c0230a0248862b192210ab915ee230857b0ab94a3603380691a6d4a2e2e282391bad4a262c686dea50f1824606862aa50b159c61e5283891a01ea940c26d053149fe0fd85850b6549f62c98d66a4e71374939527b912603fc44152798cb61a3293bc7c90d1549d632b9024a4e7080c2dc455188ae1542938cd650a6549be35f86c707b639ca936c5c70c593d369078f4d0d1949ae2e392698cba18b2933c1ed0b313b4e3048ed307021ad2769c3111da549961f58142a4c7105c2aa8476a4c303a4013525f84562f0292ec389071a07a48a78eaf0285496e27a92598a1e495e2b18f330ab9495632e8600a4a71324340525181f23772096c12d004d40de329860b206e1a2a3e4c4bf0f91063e234818e9e6316543714b3d8c221a2a50dd13f1e61283659e8a1b14192cf659e827904ea2d0a59ecb3d04fe2d4a5aac2fb05ee0bbc5aa4fb789ea0d4c0ca8fb6a49f13cc926c1370a5d492e2798dc6a4930f6c1a483a89d0b13c47425247826e05da922c6390c39490e19a82672377171c8dd524181ce03ac2af523f8c96363a75fc067061e409257bc287042e0e1c18882648fd319ac33784bf0dc51b5e18782c68d3f1b2436b87b90c361a7c34b87e88daf1fc43e886950dad29ce257843c94d729ac139827d16a529ae5a1827716790a6e12e829a8c431b2431041a99d7e16c20d3c6b70f51068e0d481a7034629ca0d4ca6b03522bda55bca55157a069455b522d805a48b291ec16302a627ca91dc16302a627ba87bc27921ed48de2e09236a47303a408a5237a34233da91ace53057d48ce0f283bd1af548c625b8ed6a45f394c616522d84fe0132915c0db09c548a604c80ad09c5489e0788148a0ab12b482a522588aa1572911c349075548860f38196a43f1094013521d804a008c1ae8c849a530314694521b843e0c2c132519981da466290cc4b5082210fa90bc00b0022304a2eed2010ac6157c2ee9215881642528e6c5bf2399484e2558648a42315f42af414581ca0512907c31304d5483609b8178a4170c4c33652098ca61802903d203227e312a902c2610485480e2e484330c09473e1a591cf22ed103e11f8ffb17ea176c1b6840f020a009a900c6af0abe158c20c9094a3ff1b7c2c691f3896e11ba8f6c6b30a591f2e3e585e6a3d71b1c73951e5979614328f1cf7d0c9e18aa8edc2450711473630685da95cf0d2457383d10e4a328c1d54f8d9f1a) (ReplayFast.packedGroup 6 0x292c1be8a5d038a02ac77b8f3918c202fc524870f949a293c381c2d919a505860ef81e9148e053c52140c79ca60b1a025c2c708ee0e946a640018002012c523805303ba38ac4e7404b8096031c0b080018e061c3c0008a5125ca077440381fc824b030c05f800f948e014c4e740018e061c3c007804b038a07a40f288471486386c52a8001024a297c98a8e22908f07140f481e503da290c70d8f1314b51c0e02586f50e06093c4e74703809629741468289149e292405f922c801f012c007828914b9003e0258a49001e4c22323ca5317e629520fec1dd03b6290c63f8a44801f07f44e7802d06de003c05f804d0dea1c3c96081df03d207945238c1b1485095e02992da83fb093c025c04b03ba291c071c1e925d5012e0078a4303fa297c025825701c5146e2fb826681c7290c00781c50156273c3a080e3017a146c7228c150df60134225802d14ba295476e8a4883fb07f4637422182aa273a0fec09900aa290c4e781fd139e290c0f7814f02e627420fec15501c7291c0ef8a5103c2296c0ed8a45015607f4133826518de178c1b78a5f18fe12ac180871701c61e8c05f870283fb291c0ef8a5103b6291400780ad0156029404f89871312088410f8a4d077e0e9c42381fd1f1e21e228dc51b1701003e1378099001e052c0288741139d003e137809900aa003a107c26f0097026402a400f8156273c52e800f1ca24c42007ca5d139e00e40e280990156178c2fa85f714be2954254800f148607a40f181eb03ba29445228a5b148e0c04369805d017a1114382870b14a632843d186470cee012c132921b041e293415482c9063e0cec527404b814a027c130838502724b8a007ca5d0bea297c2fb8a550952273c025800f1701012e4e780ab04ca085c988400f94aa147c52f85e3038a0dbc09487190efa10bc025800b001e320c17a82fb149e4b3c5264c6f81564bec1334b8194b607b40f092eb148d27464e781c5042e292401689d1170229440ef81e903ca07b45238a431c36296c05e851b009a31bc0924b81939e085c4e8821f149a08841e78ccd148e076c52283bf170133361e792ea93a3292413f8a5d199a293a3bcc7a10ef11d060b08a4703ba38aa381c741149d0006137800103be291c381814f018f4af44e7400194a2031c000408393a2291a000ca5104de273c98c805d0002001c0418a4503b6291c0a7804d0dea1c3c6c15319939e05544e78a5106024bac52381db03c2291452d84ab263200b4524828501c602fc527531983c2296c255830104de00ec0e28c5f017e4c223f2c28d14b91c0e0f28a4500ba4af44e7931d0e061f9498c470383da296c25581e5148a017470d81c5015a02ac4e780bd263a45bc3818a54a63b0bd4984425786de02640558265243609ac10b8a4d1492017c17d931d0fca095c4e7531d86ea2942666c0990156333260dcc1b14894c6e1fe8a50a633085c5244d399f0610da4e8c3fd149d038e071805d038a0dd4641470380ba27443818517005e34e452947e583be07b452387e514b5095e12b8054a62f01544e75315a5f6145c01293130a3a2952989c4bd087d4c461408a48a61f035c67e530d88922952985c045070a1ad464280f117961412984ca5d051a293a983c313097a19ba977c28f25dd4bde02992baa5af0a5c66a52bd85164af2091c375042209cc17e82490e7e1cf460a8c9b000e048a5fcc05325c9201e1ba8a428007147400140c78516201a029ca5d018e29540298bf8818f03440638a4b1c270a3c02a40c7818e2fe65288bf91df9014e96b8a5f1c26292c02992b989663ad270acf411491384e068824f00a934d669a8128818f031c0294cbd9bfa295a635cd7308712fe614b880787f2293a029c0d117f2292410882450082077c7538a4d05ee3bf41378297149e0bac95c82cb04921cec39f8ca1182a32f41d2805314aa4b5c52f8315193e02c463580652532201c5228c7d026e4bda029c04101a23a9c5268bf914923bf414b8a4f05ee0844137824503be4ae4124873b1942385430a930514be186452b8c0d184213ec28b8dfd0bc6014c5218ecf148a4b1429640c7818e292c1478e12818f12d425784bb092e010406881df260a297c0638ecd9ad2293a063c2ff01a22fe452b806114b6296413b80c71492084412280d118fa05b495c8a4304921bbc7665305862a3cb425e801f01614ae60688a4b06f24ae45214eed87fa291a60ec3a7030909460ea803b06fa002464d8ca50e7a00341284009800e002477643278cf2031c1768311061a292c52692c92596292464a8c1d064d4c0e1768305060e292c528821506fa3b3e12887151d9d4c0652f84a90956129452a8a5b14ae49b46108ddd0af21634808864312ea15044a952ff88a6273a97ec38702924536077914ca5bf112452c52438282290a76dc0f30d6a008c0108065062201142fd826d25fa359452a8f81180e347c76d9243149e0ffc96f8a46a5fb07941c08311043e0ef41638625234e3e0c0cf52fb8bea297297cc36f070e4bde7678a42a5eb158c2d052f38bfa1ad2978c615058d4bbe2fb8e1308714bb602080d301614bae1fd8a50a5870f0c36b473980be0be464d4089a586273c24b81370112296424d8a551a72113c5294089a586273c0448091092e04dc0a5873925d3112c52a473986de34e4539843714a6178c6b9802f070a)))) (q (q (q (ReplayFast.packedGroup 6 0x7441e7803d00ba0a941d38ec7077e240c39f873d0ed2326c32183dc807f0004043812f070e294401f825d07f20fec5278d53148d00fe0618a55010e0e1c528813d01da291407880150036000401f80b3018a02c452c84ad096612c452b856514be296c37385490da625ac4ad403f81862954043838714a202fc0768a45010e0e1c52880c314aa0084133803f14be005400d8001204a4b9201fc03f03a2017400180150036000425480930f42093452c82f30162389406d92da85e7296425684b114ae296c2a485190fb9093612792d2818703b45228087070e294407780f10d6a04f401185fd2626486421f8a5f14ae12ec52d85650dce15243698970811b11741d292f0811710ac029824d25b5021e07880ef004209b435a80138be22972001c2ed0186297c010801300064bec13640038186297c00992fb06ae0dbc0618a5f011a29540458013010e0bb4010826704de1f9452782ef05e629345288625070e1ad452180f5148a0be44e782870006292217cc15518e200b45248e5114b9030e045801305da008431a82f5149e030c6c7828b8fca099a061c2f5149e0c04528808d0116004c17680210002030c1368265051a49541fa40c381160bec526862905ea293c1808a510c6a023452a8013010e0bb4010836f06ae0e1c35a8a430a0603d452280c30c020a2c6b489ce851711145298beb25bd030e1338e5904de0a2c52489cf005a0554638408d8116004c0468a5705f2297c18080c314a10be601180211c4617fc31183570ae5030e00d82ed002a00040468a57096a02c404580130046008417d82f50186293452786291c820be4132832f057e3e141e092fd02e2418217cc08d14ae12d404582fb149a18a401183571a710236045801308aa02341ab82f914a20e1c2d48a5f05ea293c3158f2114b916a601185ff262613fc76d80f685f30d5c045801300460c0417c8a5f149a17fc31285739f064c4a17fc0150036035467c408d88aa022c00982ed004209b47118d8e8117004c0468a5f05f629347b083010115023604684b3097a1bea046c01305da005400d8021000202c404682c7149a0bbc52792fb0cde0cd4133408d80360bb400a80010162004c011802120ca0234108826d0cde099c33a833507c64b5452742118bf61ad2046c0230036005483283a500260bb406f8021000203c428180f509fe290c23b8a4514ae02342f185ff14aa048c3ba8d1914b5048e1e18c2b077d0236136867507c63b9480c401394960bf417b8a51149a0ec452582f1149e000400d82ed00264bb44e782fd14a200543878a5905ee293417f8a5f00460084163862507da37041ab8f830cba4c4c986401394960bf452882ed0002004c1f982f7149a0bf4045c3b114a1004e17f8a5f0972295c25e8a55080e12fc52d80150e1e296417b8a4d05e2293c17e8a510122023c046808b05da037c01086d10cc60b0416382d9074a0ef45248a4504221524768871d0e46004c3d2802d0ae6273c2d481228e1f0bfc52f8001096633c2383c4b90c463922381c025087202742298e13139d1bee52c8571888e2952155c29717e1095e1848cac849b0a5c1458606841f0bec15541e394ba4bdc766416194ba1c1c12b40e3a5ba292a061c00105da0bd49768a4e800f1bbc763400183c6273c0298a470002296c0f692ea8003078c4e780990002052c63e400183c6273c0298a470002038c5214001800e296424e81e3139e014c52380c5018629540008a4b015a083c0f28a5105fa0df40b085e3087a37f428b8a5700c2322a107c0011496078c4e7820f05e2293c5fd8a49042229140038a5900a6291c2d4849d018629540e280ad06f234bc13987170e321bbc3d2824d0bc610f46fe851714ae15242b8420f948a017470d800714b212740628001149607141bc8c8283c7001c2298a5882c30004525800714b203140b081c505fa0df410787ea82c3001c52c80c5018629540008a4b015a018402e808b14ae291420881e303ca290c52882510a2e10da062c0c1018a003a091c053148d030e0038eb4817f296422480be800f001c52e40bf97f2273a003c0bf139e014c52380011496048c52782f10186001a091c0ab25ad001e05f89cf1a2229240298a470002292c0038151148607a40f181eb0df629445228a5b0e7a01740fe8c92800f0004525870f14b607f4091805d000e29140f181e5148629440b0837d0e051c3e38781eb14851c3e0f38a4503da29440008a4b06fa3304381c7150e0507f625381fd14a91c0e0008a4b017e273c6888e14824702fc4e78d1114920004525803d038a024c3858c150dde1bec0918a428df7000452581e914a20dcc7a04123817e273c6888a490002292c01e81c502c2386c0f2812314a105860008a4b038a355a05fc001149602fc52881e903ca05845218a450df6305469746fb94ba02fc52881ed14b605840f281df148e02f43818a5503fa291402e8001149600f40e286fb19222924387809283fb12ac2518a5f03fa295a387c001149602ac17b82f10e1d1c0e05f8a5103ca291402e81df148e02f40f68a5b03d2290c70d816114ba000452581c50156129c28f8f151e0245bc60a8a4f05ee1bec5268c910e06292205fc0bf1486077497241fd88223cb205fc7410002292c1be82fd038a02fc0fe8a47017a340205fc00114961c5c377827b0002) (ReplayFast.packedGroup 6 0x291402e80030046012c52d84ab0022273c0468a551a7a049477f8a4d061a3c44528408d824a17947738a4925924b3452c4011810600f40768a4500ba000c64d87770e161bbc000808d14aa179477187eb002200141b7842f18be145c0a58146811b00fc05780f101de008c043c7e714b9012e011804b093e12a452c808d14a9012e01e8125010600fc0768a4500ba03c4077800300461c2c377804b14a2020c0768a4500ba00fc05780231a5629542f28f10809702bc1868a4d042a3b8c0258a54810700fc05780ed148a03c4077802303a6071c52d8a4700a6273c974804b8a522974608843e807f03b45228023010e4afc52a803f03a634ac52d403f8036005400080870162012c5238e2506fe297c9878a4f093e0f74059808314a200fc52580ed148a017422e8f1a80970dfc52f80bf009502362948be8809703b452281c708ba023452b837f14be0f7400d80150002021c05880b3007e292c01e805d0006037c011802101261c2c38f87a307ee3bfc3248a4d0c2a012a22ed2bf14aa021c0118d3c87ef03b452281c7010e4afc52a80230da234f401f8a4b007a03b4522805d0006006c00a8001010e02c405980930e3e023452b83dd0106294407880ef01be008c3f58eff06de29341fb83a5030a151c23b83f58c521ad2046c08d010e008c21b83f50da20dfc52f84a5003600540008087016202cc01f8a4b007a03b4522805d01de000c28b8c2314b6074c2a480930f4215da1fac37f14be129400d80150002021c05880b30106294401f8a4b007a03b4522805d01de000c06f92bf14aa0fd409e8c2307ee296c1d281d318f23b421fad2bf14aa0dfc52f84a508aa0f7400d80150002021c05880b30106294401f8a4b01da2914078800301be008c21f85e30ae64bd452d437f87ba006c00a8001010e02c4059808314a200fc525803d01da291402e80f101de000c011854b06fe18542158a570aea146435a862507ea29341b7813d042a318439d873d19421dfc64d82ad030611722bac0ef01e217e4046437f8a96021c0418a5101e203bc1bf91728ae700f402e81d30fd6024c1b7871f07ee0e94768454b87ba006c00a8001010e02c4059808314a200fc525803d01da291402e80f101de000c06f802300421b4436e86b514b6074c2a58a5709461524049870b0e1a1c7c3d086ef0f063b442bb83a50a2e11741638a4d1a3a318222ec6150b8e1174989840714a90f7604380f101de008c52e83dd0fce29521eec01b0002021c01f8a4b2596293c97683dc8a97188c2d44087810e09bc01f8a4b013a01541eec27b139d021e01f8a4b07ba021c5268497010629440768a450002152c52a84bb096a12f452d8a5714be074c30c8cae8a973ad41ee8087149a125c04e808314a200fc52580ed148a000c00d84af1a1e12c452a8a5f14b617940e98efe87bb031452c84af06f72954179c1e325b1021e0768a45010e074c52d84bb09621bea043c087096a12b437d408781da291402e8003092e00fc525803d01261c7c3868783010e037c0108a571b9a0b1c1d28ed114b612ec046d2bf14a9021e24b80df004212f425f84b914aa296c52b85491da2101c0464083807e292c01e80ed148a017400180df0042074404380c301061c7c1bd8497097a12fc25c870d14aa296c52b87830a923b4420383a705e611721bdc08701e203bc1bd837f8bda29721bdc01b002a000405880830e3e021c06180ed148a074401f8a4b01e203bc06f802300421464369837b14ae15d47728c0b149a151c60e437b8046021c06180ed148a074401f8a4b01de03c400d8015000202c428c80830ed21c7c06f8021130e15cc7728675149a1b441d383dd0d6a06141bf837b0b76152a2b9c03d0c2a1ad431285728da7021c06180ed148a00fc525802301de03c400d8015000202c428c80830e3e037c0108a5b0da6295c76883a7149a3b9431286b48da729142ba85a98abe11da2bac03d0c2a189c2b9c7451499146628c8a5b094e128c52a8a570acb4c4c38386b48a330be452a849b14b214642508a568a33146426d8ebd0d690be629493128107021c06180ed148a074401f8a4b007a017407880ef0006008c04982f914b6020c24d849914aa295c29485f92431020e01180ef01e2021c0768a4503a20174001803f149600f4061809300360054000849701620be452d8a591c4a33dc04145198cde10ae31186b485f3129c52a85f91ac9030e00a801b000202cc06280b109662962043c0ed148a00fc52580150036000452f8087016603140588a59095e12c42568a5514b6295c2a4851901850bce30a8ee51499030e72687790fb9021e52f80ed148a074401f8a4b007a017400180c305e61c2c0498c9b0dde1e843bb80870a2e0be452a85e5085e004438442f98a2e03b452281d1004614a452d86d30aea35b452c408781da291402e800303a200fc525803d05e61c2c3d186ef00460be452d80870bca10ec52a40878da600fc52580030042484c30a8ee5149a3b1c1b7808685f300fc525803d01da291402e800303a20bcc38586ef0046358452a85e506e63c447a092cb04f629245278bfb139d0bce07780ed095612a42528a5b14aa295c6119218810f03b4522803f149603bc00180211dca29341b98086818703c40778e76817f03bc07680230956127c2548a5b14b229546118be8810f)) (q (ReplayFast.packedGroup 6 0x17c2f182650022290c0eb804b14aa147c01d800301be0054643870d049a1df452c87d514ae05446468a4681071b7c658403f8012292c00583110022290c0eb804b14aa147c0078a4501ea03cc00180df007e329402f8061149a295c1de83f51ec100fe0108125010e020c527400b8012292c0108a51007e002c0928a4f060a021c041c5e30515002e528804b14aa037c0088a43007e053438c877d1912002452581d70a3e003c52280f30076000c0108ca50e72002c526842f0616178c1c5826c8013051c0458a4f009629540498a5f0bca020c0088a4303ae147c00180df010e00246524083809629540088a4301be0c0c1838a4d14a20df4041814c8127022c52780111486075c0258a550a3e003c522800301be000418480c3011a321c652809302960dbc1be8a4714a2035c1f6818b040902360078a450046008402f8061149a023452b40938116293c18480c30022290c0eb804b14aa147c00180df024d022e0088a4303ae012c52a851f0006037c092808b139e014c52380e314be024c093c151190d024e010805f00c2293452b80930c4e1b5a071c1250022290c0eb804b14aa147c00185e5259600f2049c00f148a0ef498d408b824a022a046c4b90c4e0b1c0ca847681170044521800303ae340201ec77b242e10ba007c03d0116297c0078a4b0022290c0e780030036000418480c3011a4bb468089ce811b022c52f804b2572295201ec0111486003c5258379149e00f40078a4b009629540088a43002a006c000808d14a2024c24b849b193e02c471289cf0fa6291a049ca4f024a0882046c03d024a003c5258221009629540088a43002a006c0008497093602c452c80d51c4a273c7848a46807b04940458a5f001e292c0088a43039e012c52a800301be008c00080af062a0c3c5288a4d06fa0e9c01e8221030a129c250854714b6295c23b86650b4213fc297408b801e292c0088a43039e01740258a5500061794254808b0126293c092808d0492273c1be812714a1024e045804b14aa003c52585e50022290c1818a4d0a3a4c0a045c04b14aa003c52585e50022290c0458379010d022e0088a43001e292c1bc8248810f012c52a80111486037c00a801b000202cc06280b114b212c42568a5b182e295a007c021001e021c0928a4f060a0a2a043c0870022290c045831114a20dd4110408b80ba004452181cf0006003c043804b14aa037c010826d06de038a043c04b14aa005400d80010952129c24d8a5f14b62964189902519ee4b6a007c17d00962954008801500360084000825b06220be40498a4f010e09941b7835701ee140c27f800f092e12a425380b114be296c36e90da801f004452181cf00ba000c06f8c830dd2054400740878126293c0be825b06220be40088a43039e01740258a550076000c97d8a5f010e022c2548289139e1dcc52486f502aa48b2049c02101261f9465b409380ba004452181cf000605f412d831105f200ec0258a5505fe296424d8093182a147497c42ff82fa096c188804b0022005400d800101b6095c043828d19a90be62f1804b14aa004452180df002a006c01080010166031409280c3016229645278087096212b41468cb714b6295c1b78c1684b700440108a5d04b60494527828d196e0d5c1c5425b94a229742fa8a5f007e09260258a55095208860258a550022290c02e81cf01be000c071c51d1949021e94b86010d5e03da025c0870096038a0b0c4af14b1051e00883791485049e183830d149e293409282791dfd012e0088a4306f2012a077ca511c3e293205fc0111486005400d8001017d021e0118087087102fe6a380db14a233941be8a4a810f012c1b7801114860084057826d06f2292a025c04b0976296c0088a43092e075c2578a59018a037c00184b514ae0184641814b013a31f4110404b8022290c0018023000210dc21c85170bc602fc52c804b139e014c17f80d5148e015463e81c904de096c0a58d351495012e0258a4f024a008c21c85e3086e00440018e2b010e305487b80e2809702fc52c8023087210dc00a801b0002012c06d825719da4c0205fc16125fd021e0088a4301be145c71581268097004452180df0046012c18283070606292c5288a4d086e10e428b85e31d8a020e38a8ec680970044521800301be008c00a801b000202c497680b301ae273c523814f0392320c02e8a4501e603d4043403f8022201a01ec7210e8e1c7439e821506fa0aa418e82488023000c06f802301da03bc0788a4500ba00fc041801114be0c2418a830f0626293c5288a4d149604941d3803d017e012c52a82f914b6159452b8ed1094631e2025c03f0022297c1848a4f0626292c13b831514a20c3c5268d4f007e004452f8313149600f40768a45062a29441878a4d074e08541848a4f024a020c057805d0006037c011873b0e7a328438d8c9b055a06142508615009502fe008857514bd004601f8011149e0c1c181830514a2293452580bf0e76051c2f183731d8d051e05f873b007e0044527830514960c1c5288303149a051c52a83730fad051e01f80af1a1502fe0768a45007e0044527830714a20c0c52683a7060a292c10a8083015e000c06f802319421c6c15681850c2a1864025c54708ee295a008c03f0022292c18892c0802300fc04d801104de09e498b4011824a020c01f80af01da) (ReplayFast.packedGroup 6 0x4112043c6370cf5021631a91b8810736942ee4061856e18c202fc4690c6101360f88321164a2ca430c8b208097327404d80cf09d20b0201ec48f0926033c64e402f8d620e22016c6370b7a456a009c23d239900460ac816702bd002e18a8e3e801321541ec885c800f001c5b382cf1685001e16882cd167d001618486870679000e3358673097218c2000c0010006036c01e400383c6273c2298a59149e000406c92ba800300f400482f314aa12bc02381e3139e00b402f8a4b04f2049400080050106387c526800b0bc62fcc529802f00061e0437c873d009a021c630400385e62954257800b0bc610e42018a730026295c52f8001008e00140418e1f149a186400380030fc611642a384791a4e004452d81cd03a6291c52281b50331004629485af1de9002e0098a5714be0bcc52a84af0002011c00280831c3e293430c805f14960854003802d05e2078c4e782790006325439d874319421dfc3b582ad0c8a0e9433b84e308f2116c2a38183001500160098a5700c20bcc52a84af000e011c016805f14960bc40f189cf04f2049400080111dfe0014077401183c6273c2f18010800b001c016805f14960bc40f189cf04f2049401c80030002304c3f5800506de0df462f804b1485020e52884af000207540ec81cb1486296c5238d330a522ffc2d78c4f0b3d004e1798a551bfa178c02f800105e629540238c8f005a0c64009831714a21044034800714960bc40928003181a145c1288a430a4e394c013401385e62954257804703c6273c0008e1f1bfa020c2288a52800f0bcc52a80070026297c2528cbc802700041798a55008e001c52f84a514ae125c016805f14960bc409281e3139e09e4042801314a2387c9808c0c800f022452d802d00be292c178812503c6273c13c8085002629441798a55008e001c6034089805a017c52582f1024a078c4e78279010a004c52882f314aa011c000849d0956128c52c8a5f14ae0c54647408585e629540018001011202140a1408985e62954001800101120524042c52914b61274255808514b1021e1b780030002052c0909242810b002452f405f80be0c4452883f90059020e04291bb20a9017e1bd805f14b2011400084af0162007c52e85f71ad900b6016803d80be2962016ca4f06f6011c01e8a5d03c6273c00089871312130c0048689095e38dc52f8ced149a0bec0438a4b042a020c1378293049629243a18c7b005a1dac37a8f2b148e2ffc52d81fd08a2294c2448a570c3237ec3224083800229741bd84af010e292c0238ced149a0854344800914be00f419f8339060e0b2452880830e761cfc65087a1041e0aa452b8a45181a145c6fe8a5f0bde49b470e92c50a8e1f7452d408383c6020c4e74087851a0c142fb8eb2810b1224271408384f6325201ec1e3139e00f4525808314aa179452f800925bd020e52e85e300be296471b8bf31bfa124a02fc1e325fd014e02380b1003e10e201eca5d051a0c1401e8cd514b100f62f18a5d051a00041828eb30ae20c1401e81608097052c0a0403f989a099a01eca5d051a1c0c28d401394860754670401188961144323400f8b82177a004c00914ba293c1ff8a4700a6273c228844b14a629542048f2c8013297400482ab0be64ba44e740098012010402189cf02ee38ac3fc40099b1a000494680088017067c522400981b6095a003c003003a007c0348a5714ba128452a85f31dc1000e011804b14aa003c52280f301ea000c24b84a9094e128452f8a5b14ae156421584768007003c52280111486000c06f8015003600040048a5b0106001c0058a5f011a12fc058801314b2389467f80d5148e293c4e7814f1e31002e003800914b600540078a450016293c67f8a590027012c2b8400b809629540098a4b0bca002452d80070016020c0088a430006005400d92cb007a072401f8a46800f020c0098a4b009629540088a430006017c003808714be17941288a51060e0c345278a4d25960c9c64a8a590e861df4726840514ae2fac5294007815e020c0098a4b0012296c0258a550022290c06f8085018a049452c8a4f017e0c24181812b14be293438b85e5000d021e041801314960044521800301be0c541878a51149a07541be8cf480bf020c0098a4b0012296c0078a450022290c00180df0ab2295c030805f010e297c18a8a5103aa3372043c05f001e29140048a5b0ab2295c2a380830026292c0258a550022290c00185e504a233bc5288619061a293202fc0af0106002452d80111486037c04280c5024a296452780bf06120c0c0958a5f149a1c443bf805e8107012c52a80110a3a290a01fcd931d69004e0098305149e0c44528803f1dd9017e0078a45009629542a385590fbe295a01fc0111486012c52a851d00a6273c0098305149e04940088a43062229440ea830b149a017c00180df1c56321a009c03f139e003c52280f50046005400d8021049e0994133801322c100fe01f804b261900fe0048a5b0016012c52a80111486005400d800114b2364c2588a470162072406a89cf029e14740048a5b001e29140258a550022290c00180df190e01842228a5714a615645f5400b802a006c00080b3018a02c42588a58801300840048a4b00160c4401f836f04ca020c09293088107003c5228567001600fc1b780210012292c188826d01ea03cc1088083149a))) (q (q (ReplayFast.packedGroup 6 0x16ca2c7c4f30a59162e6ba80d91cb914a60f791ee81fb14a493d80fd01f623b2294c86510860404428417f878605fc1e58846835715e427d852c82ff0f0c1e587eb02fe40440bf83c307961fac1e38fab07860f1c1e581ab1a0a13ec2af817f0fd63bbc29490cc82ff13ec0d5855f0b1e162c2b38d0507860f2c3f58d07078e0b243d08eef1be2143407c840b0fba1f8c08387d50a523104626910d13121bec46f817f12091bee0f983c307de159c1e386bf0db23f244d287d702de0a620bfc1f30d8e1ae41c987750e0e30f484b8813102e0e6c0bf86fa93133f3444147e39be203e444787e311cf23841ce885a8fc71f8c3fbc54510a11f8e1eb81f30d8e1ae43ba839d0e0e425c61e839b00ba05fc3fb86fa8fbb1fac77788f70726245c86985298fc614a46f884fb0a1a102c683913f2362163c3f581071e5e1f7241cd0d311ed1e8627d855f078e0f0c1e587eb0592159c7778f730d8e1f6c65184fb1a0e1e84473889322a2248c4769097107245e2473c3c3078e0f2c27d8d070fd6159c77785410f4120e631a805d1ee607cc0bf8c3d0c92130c18c86790d2223ac41c826f0df51e867b986c70f521fb47ad891711ee24b41eb86d91f9e0e7435d886f03c625ca0d5c3cb07861e84799817d0fd60f1c47388a312f223fc49b81f30d721b343f0872b1be206ac4ab48e787860f2c3d0858f032e00542b3817d0fd613ec68383c7131223841c9839b073a2414458885b03c6239a4c4c3d7130e1a5434d8c37197646ca4c3c3d70d8e1f6c36c8ca30d4646ca4b5d1812365256e6e082ea8f4313ec1e583c30f41242669287cc92070f4491148eb9f5e23f2473cd87254e1f72447c883073a210a43fcce90d1921e62ef800f2401218e35887dc90bb4bcc1c8485589ae1a4a427d12711c1211e2bc87a2908315e48004807872623823f5c4fb0b1a1e8479e47e79b823d841c747e58dc6079415b47e39be213ec9278c1f0a5d1f7e1e583c724711f761c6838b23ee116a3ebc329065e4aa23eac4fb1a0e1f1e6ee8ef30aed1e964bb81f311411e8e27d8e070f43361c296479b978a09b418991b88f0708f481747819d7a15723bfc3c7221d1dee65187508ef347142bc8d910b691dde2e085db1bea37fa3bacf690ed736ac3a847698c9a4a223a8c3d722f1031e35980c68e8b164c71347438aee143a3a0c0f303391b1686e86c5123d1cfe89a89708aef041c01340b7838e02da06cc0d90aed1cf60a992aa8e771af448441bd8c1606f239cc60b25351196232928e8e4700848b142ad870e0ab2390c5ff260d001606d80048e3f05ac60f471d860e442238dc4b91e4d09263688f3a837706ec1244715819e4a0a387c01f1c611c361a590aa8e13309c83947078d72339a381c357229d1bee24f87508df31ae486046f58b864132379c35520791bbe3158631097a3d5a05bc0b725251b4e187862716ad199e333844b088e110c51c46678cce11442268a3c8ccf2e842298a368ca31ac411046498d9a339a323c1111bb919161e786350dcd18a621383ad0bb21abc2e28fbf0a25180631d849c8bf3098411445efa44e34fc28745ed9f2a048a2f5c18121bd1776606848e8b9316fc6eb45a987f21f1a2cfce0120aa36fa2bbc4b3001515d692584979bba13cc24b45738352138c2d84571864218ec62c8f8a8acb1acc1a98355032e38420d5c101035505ce2dc8bf102e5152e47e85278726247228fc51f12fa19044c0451f8c7218ec4bd451992fe261431b898289d301b45eb82d6896b19746c744ab871249941c644a7a5860baa250c6310c560c3c339449d9d1e19ea24dd2770d2500ce0198a6114c5125e83d85b288bb0d1c1b1445b87160e34188803e88b30c44136442b830207c41e88c471b56488a207c4570f36186a1bdc63b06f510161a5917a87ef315c89f91d087eb163475643dd8b1a13ec6e543a98d8e43621bfc05f0d5e37621becaa90c610dee62c86da85bf1b247b3404b8b82017c0078ea504320b7c025432d8bea483a193c5870cce1b7a168c7ed006b1d7c3cb86ab075500ce0358a6115a60b4456e4029805200cc01a8a08861735cc21b42ff8042045a17cc3111a910bce04d900885e3210417880fd0202213a178c86301f623aa165c0cb00fd0ade68986e2855b07a418883ec85572c5453782cf16350aa60ef820901360fb2145c2a720d5096e0758fa484af16042db84af0a610946088850f0d6613dc27c90cf06d9093e30e8e7b075109366e48c468497039c0cc4249819601ea110cd73087507f6281850117cd078e12e8c4b026e1acc358852f086645820ecd10d123d075e1e88bc70de610020ead13512f1073601282bf058a0c3c79241cb88d235420dbc5cf00bd06d60da81b7140209d458e41b784fe09c44ff41b5962e27f413c8b148317106423a41858c9a1b820c1c4f309ee06da0b2c32d24f1058609983531f11057e3288d4082ab13cc6ee924f0a1a041c2198a1a829f0d2c6e983c124fe0fca0a6c5c9086618020a3c3c107e505061a58c4a82570f048a54127899239f2092c023022903fe07f888f01f6239a07fc0fd01fe21fa090c8db11aa132c46640ef80d201141898ff281c701a425b8e3a800f001c5468a7d05962a1a062cbeb246216c2061c42d0bd502fe22b8da11d09024e7c39273016102360b289ec81171844207408989e6) (ReplayFast.packedGroup 6 0xf4c01c89e913c6279c4ee84990fb100e601c815702ba11ec55546e993ca055c553401182fe01641e383cb0a0e0bf400a85b909ba31f4008458b908a06044364011823a0044421818110d5141e02c83cb078e0f0c93f858b008a141c26a912b0c87352c4f54507a4fe01642d885b90b02080c2578507016a0c4c348458ba4fe01641e583c30b1612bc1f885831a9610441c744af80b20f2c298852f0b06352c257458b87860f1c1e5927f1cba28e217ec3c305fa14c42c285830a3714bc43989d107e5141e19883051d6512be1e1887308230fcc1838fc485fb0bf4195c2f70b3635aa17ec2fd082212bc195805907e2160c2c283c30a0e1a4428d8575862a0fca28dc32b2249141e2dc83c30b061c7489242fd895e16e419583c302fe0f2c02c83f10b0a066c2c182f7008e00541b782fd0406262455c85070e3a33a455983d7107d141e0238691260a0e3a17ec3cb078e0f0c1028863023a02cc8a580d713be2a8c5588aaf1566055c13c82fd07aa1bf2257c3c302fe0f2c02c83f10b0a066c02383c70b5e13745f98d6b1ada290c4f58c7d08222ad422889de88230f2c1e380fc865701641f883c7016a0cac12c83130d2216bc5f8920d1d8102d602c83f10b06161417b83c307e6104405a85b88823137402943f18b6214b427e8d6c85ef12bc1f8421583be0fcc2c18d6722561bea05ac059002a0f2c1e38d5d10e60e2c8fe852d189a0d0c2b385850b02352c13383310d22014c6fe8635210e080c31882a51f3e214a02cc867016a35ac2ba924f0812160421c8867016a15d42c0924f1ad610246ee81071de63a4427983c324fe04dc00a86f3004e462c0338059012a02846a18d4507e6085417b85af224a0cfe12e8bf124190bde1b783c70b7205bc1c780130a360cfc8998f7f07ae2e7c5758a3316f60bd432181cf0dd1085605a84f310ce04dc927927f1d220f0c6ee81071ad6102477986f3004e02841f9809502fe0f2c0cd838f0026146c19f8b0d07f22c2205ac86724fe04dc05a85830dc631b46ba8e5d07d206a47148dc70a62300c75f8c8f0c621c847a440c996a62c245718b6705ee085205ac0b501f2219c09b927f002a05fc1e583c7078627b406483d70822159c0ba81ef0a0e10043b7876d0ebe2f3c61b86a30d7646cc15888830ffe22741cd81e310f5141e1e383cb016a141c37790f30202443a283c41110ce04dc05a83c3078e0f2c0bf801524fe27b40648567143616043f3888311261ffc1b085070b1602c40f1913f0d6227446fe84a10cd6147c204823d16911f9e7b982b1130d1bbe43d832511410ac60c082b088230f0c433927f1b8e04dc4e783f31bed0ac64a5810111e5032606483cb114503261e1886724fe27b405a80f9078e05fc1e5819b026e0054158818102ea286c0bb883f0b161acc35891ed0a5e16046a580b1134a104420484330dde123c02a866b0fce032419482eb052a146458942b1929a040447a40b58786219c93f80b50b0627b41e583c7148a27ac44a80b50b0620fc4338203078649fc2c189ed0b020ac42c54a45816a160c433927f131128e64f689ea912b0f0c433927f016a160c4f683cb078e22544f5495b878632fc4ad49eb9472006c1ab858a912b00541eb83c310ce49fc05a858313da16041018989112a04dc0bb83c30d6614bc158801f01420fcc1c792ef15890ac609b86b30a5e1ac40bb83cb1a960f0c4f6817f0336052c05889a508221024377848f00aa1f9c064826f04b20ca4175829515722b045568cd9157d02d61e1817f0796219c93f819b026e0f1c2d881a90b6638a46e3853123da300c25782b1016a225644a858a91df23cc6238882912b02841f98dd2816b13fc09b814b06de1b8c63683e91c3e365c318811b0cde1c8400085f317aa015455c89eb155a0cfc56180b490cf0f2c1e38a45149e214e2c18faa81f70f2c1e38a510b06214c433889501f623ba522c3c7079605fc00a8a4501fa2922529c18101fd29461e58a4e949300541e383cb02fe29145248567149f16cc37d813f149b077c9584a4994920e74432884310d606042778ebb0ea129162798ddd01f20454072852d0ace291452486b9073a292e43588430302261a524c851111e07c44798a4787ae06046238725179e328c4b54a459d223eaa521c023023528f635886af027a03da431c3cb18ed00561e583c70786207c473927f026e218c51e80150082452251ec3c3078e239c50d83cb103e49fc43181370b161acc358835723da14bc2c18581016228e46a5898902ee2694208840900aa1bbc24783290fce01ec11e82ea947304dc08d81749437080c2dc80d52419162e6e98c4b06220fcc2c58c6c90c704dc2798ddd1d2235ac779810714363cbc4314a1ba2623abc08a8a1b227d28de8b88a28943710249274a099fba16fc21280e9188128063308d8e93ff06042778ebb244527b609b8045008e029c29783f30d66423a4e8c52f139f21cc1888f48934b04dc3eac0a1227e1f524c4c3c307960f1c4c483f30622312c1ab811a931304dc1e583c723fa44c408d48618202248a426c39311051f8e70c8d14894701742a484a321851f7611980268563323c2088c21056218b43308d6c8faf309c08d47d598d24aba3d0c0a107e51c4e5f7858e81ff03fc4308101109911ee23d8712842b0854767471389321c4a37dc1a9040a)) (q (ReplayFast.packedGroup 6 0x173c114401187960f1c07d8035005200441d5889287ab193436f43ab8726223c72b88888667315473e4011879600a40088541113505fe3098da4805300440bf803501f60f0c014892d12ce06041ce8fed10de395c4a7907902020ccc3b087650f1a1cac3ce85091b62366c20e847d00d61154249893e866706048bc8751079e0fec4bc86e3188e159c850872481971cac62381ef02e900a62a081f302fe00d435c83c70786129c014894b12461b2c0c0839d1fa2032c692917886571aec2b58c3681970f0c1e5817f10ca0ccc09b836f12462094411826f0a2e0f3c1fc83d522a244944ab82591e621b8437184bf016202cc197804f15e62b344fc80cb025229a460a8e808053129c1e5817f006a03ec1e383c3095e0cac1ce80290302431a014c4f303e600a407c87750726247c42b81070a1a067423d852f18e61c7c1d5432b895e00441e5817f006a03ec1e18e57040e0cac1ce886b24a206043fc87fb03e64a843ba872510ee328c8bc83cf07f23cc437086e315e612fc1978329016112be01a80fb078e0f0c1c988e71cae2412253c0fb078e1dfc7608e571f911266198823d0c22369c24c868c87572be422589f6806b05fc1e383cb0786220c47988e103020eac25780fb078e23e40bf801107960f0c470888311ee07cc47981810756141c47e803511f616f4408880d0f4e1fb42d6900d098623fc93e84a7079e1b8479886351886154475c88e4894f0f1c1e183cb02fe00441d5850711fa03ec47c88e1110623dc0f988f3030200d447d87ed201a23fc93e87a70b5a130c3b785bd1022203420083190d2218d432d855111ca129c75b806b00ea2b9c95a83eb11bd129e2538f31041203440cd845313f500d647988f70a3600d43b787a70fda10042d6831909861a4431a864d225223fa28dc3cf07ae061447f4507910623dc0f985070f4e13342d6450791c2220c4798181095f1e5c2a786991b710eae1e3817f11e6004447b85670ad623fc37186df079e18d41d587c3095e3ea447e44af878e00442b3817f11e623dc2b588ff0dc60f3c1e5888303e603ec47c83ab0ede100418c87ad0dbe18d41e188e103021b2c32688fb0b7a12647608fc9114e492c13b8f730bd21b3c3518e6a89330f2c11e86110f06404c8ee821487570f1c1e188e10796220c0c0875f07561a6c6dc40fb878e0f0c07d88e1093205fc00888f707961fdc479818111ee07cc83b8811101a37740aa80f911be23bc6d58902894f2bd459681e7033503ee1e180fb224e0f0c07d881f103a129c1e3815511cd03ee253817f01f620b4415839d1f96055443540fb8932004407d84a7095e20bc4188393122e055486944a780220f1c25380131f9d12be0f986cd095d129e0bf84a70a82252a253c49903e6129c36680fb095f1ae412644a780220f0c158c92d0a82248a07dc6b9079605fc24c83c7078603e4080925101f603f415883470d9a0f1c014910f026e09741c783cf1ac5126600883cb11360f1c1e584990ffe1ff444781550a82224a24cc3c70796220c1e58fcc88f710243a2843887e313cc6ee924f0aee1024286433f83be3cc2195c19d01ea008c19543338e82066c0f28dd286571d040cd8f95015a079c87a81e510ba10e217ec43921e90bc62e086b482bb107400740299bba3f42008c17f07960f1c1e180110052057417880f91bba3dcc064892b072623fc479888303022422178c02902ba0f0c00880c902fe0f2c1e3839311fe23cc44181810f9a1d943b3872b0fea23bc2948f5a842b1c54253415d80520f0c1e3880681f72384430888a80530f1c00883c3079605fc48280c9219a0f5c07d856711be222448a818100521d4207dc5b303de03ec07c8ddd01ff237c44481011fa103ee46f90c7111206043b58c468193160c3718e5d00b3077c15b40398f3e1e743b387f312d500a63b287670f3a1fd47da854e802b0f444ff40118786016400890e521f20164008803909ba135400a8029016a032409b8dc70b5e05d2064c3c7019202c432b887f0c1e3b0205ac585255900a602c801121ca00e426e84d502fe0f2c01480c901f6161405a85b281f71abc37d80b118a6098c32b860881930f1c691402980b200e400a801109ba04dc5ea805502ed005600a83cb078e00a427f811a805300e41e383cb002a047493f83c30c86371a00ac01501f60f5c02c801121ca00e426e85e306de05fc28b83cb078613cc6ee8d6b1de603e4014858f0e26161479980130b7e3f743058a0900aa1f7c17182dd01420cfc1f980c914662cbc57587d316b103ee02c801121ca0f1c0099132816b0bcc1028cfd149900e602c8011078e0f0c2d885b91aea161420890f9007204dc892851b0bee17fc34540399a463b04307849a8023016401c84dd0666004409b83c720263b0201cc01100720f1c1e58137027e214c37d403980220f1c1e58137027a04546ee813f0df6159c00a817f07ae00a417886bb186e1fb43af8797111e294c07f86ab236500a600a8137027e0f2c10286fb0ace0f1c0bf8c7d026e04f408a8ddd1ee62784525401180521614008832b1de100a61f8853080230f0c1e580590022141c17982151aba0f1c08e82fd002a05fc28b82c90df612bc10288630ace16046a580b50166032c06b83910d220d0c3588dfd0b3618d433a8631054a0b747cf858b01f6000401486e907aa) (q (ReplayFast.packedGroup 6 0x16e1f58f30807701947b74031800e202a006c041042e0a1c02a861b012a026c04e92c7001a1a6c2fe85d9081244fc0968436801b010410b82870c36015404a805701364b1c00685fb0bea3bf401887bb0076090c02d8c850fed016e89f835702ea0eb41e5811a80770e1409b87d9261500c606a809500820d2c09686b5179616e4836400d842e0a1c30d805501364b1c02b80d51dfa2ecc04785d705ea0034223803108862cd2018c5e302960dbc05980310a3a1cf438c877d007612a47258c8a8077110c5d4403188862bba006c041042e0a1c30d8055012a026c9638bb305ea21342eb80d5013a026477e800d166e00c42d185a717621664700906c80630a1c02a80d5001a2ed477e8b3717f62e0c04d92c7176617c401884a5175602441fe8b9080630104143805501364b1c02b82170c362ecc17a80d5001a2bc477e8b370392335c54c805b0076023c2f8814b06de02cc5fd8c8b0ee6320c02e872f01c22c440fa8acb03421e5c1c0859a801b0a1c02a809b258e2ecc66b85d7001a113454b400d850e015404d92c717660bd42eb800d089a2bb2006c28700aa026c9638bb30bae3bf4006844d166500365fd800d07fe1e62006c28719ae015405982170c360dbc02b814b011e026c9638bb30bae00c40e4811f0076016c24f8c8300ba1dcc38580df001a1bfc39787471a520684038844d159101c61438bfb00aa026c9638bb30bae02dc17782c900e20ffc5bf40b7850e085c02a809b258e010404a8bb30bae02dc8f2811a816f0a1c02b805501364b1c02082170c362ecc2f8814b17f63bf466b834b0fce166c0488b05016e2c3c166820e8063072402d80e10062320c24f847e811f2fec04786ed05ba0bba048c217050e186c77e805715ee0e0420b8174811f0a1c02a809b258e2ecc048808f05df33141e08bdc81230a1c02a809b258e2ecc16e808f850e015404d92c724da0a1c02a809b258e17c410b861b0bc6015c0a580d5013a02545fd8041011e024417a8adf05de2b9217ac28700aa026c96385f1042e186c06a809d0132025477e805700822bdc1c281370fb21ad42d58bcb0b6e41b2048cbfb06020bec17a8add15ee2d8a047c091011e0dbc28e81290e321df42178403080e111c89f87d908ee2ef417d8b768ddb1bb45c382fb16c91bb617782f516e9166e4308ed280bb0174376441780d21ad420b859a90c7155425b81c088ff2e9423f8a9e90c301945e987d9049521760c08cb4828f027c0a3469f8c721a7a429cb27151a0694584484d8a5e28a4359812c908b0c7419288da905f2f2c289412da14a04b2403c913072e22e23fbc59b02e9099618982648a2315dc28847f3833603da3f3c34b07151f7e1fd83ff15c11f6635a87d38a06140401347cd923a0f4449a47c990f60e5c44447bb8b7e17623d3c4171c2d16ae37085a0816f2c8c5838a8b0b5602da3cfc91d072e230a3ccc447170d1e5e3cb851d07fa2e0a3cbcae90a3a2e423c2c8c3064222923bfc0eb02351dd62dc81e10b611db62e08a0109411dae2858c048ec316f431b854c8eab1b8c2d980d90b611d0e03084b91b511d06056846e8e4308f48e685c11f451c7e47b845d12591c76027820301b91c5626e86908e2721d41ce88fc8dfb1b1c36689368ddf173c15a862c8dd73c0c1df46e997ba318c1c446ab832a140c07b469b851e4bbc2fb802500aa026c133465b80ce3d621ddc1e507764a9a321ca371805186e02a809b04c916b61bc8aea8b370104930458f8206070a2c5c6e10f921b8a273c0db09cd146628f85188aa3135c3498491019a129a294ced51e66143a253cc9d09211206278840f8302103a1d5c685237103167ee860b05c61a4a03dc537112500d61e580351126004429b8896806b0f2c01a807b11421e0c1d5407b8796129c4468035078e220c0088897073621ec009823d113a177c00786c10b76227c26490e30f56021a01ac3cb078e220c7e383cb0786222c36683c711061ae43ed83cb0022225c24084f100f60f1c44183c311160d1c36686b9006a16ec2e386eb0d82227201ac3cb006a129c2408547018a14a4444807b0ffa1ffc31882b5084a4782294c3cb078e2132240c3cb113237c41e5889909ea01ec01a87fd0ffe0f0c44583c71106004444b80f90726222429484810eaa1174447822b020e4884205918b227e153e15a85cf23f114a61e783d71146146e2be86e28903328c5e784f522f205f49088f351146159c35e8c3680f70f2c1e388831f9a0f2c44f8481078e220c1e1888b068e1b3435c8011112e01ec01184f70816488444c84f10a36228c35e8be08a370f2c253888d0902115c1e38011112e13c4294861b0c6a220c35c851b0dbd14a61e383cb11060f0c44586cd0d7236ba03dc3cb113e0f1c03d888e8a37159c5f244818b7a004c44e407b8796129c446841d006a0f1c44183c311160d1c36686b90ffa1ffc00888970a5201ec44e86c10b7a146c27584f50dd61eec44c87850f323a1422b85671fca120228dc5290a1e1ad42e2857680f70f2c1e1825d07120e3409781330fba146c4ad914b00f5146e193851a8a531acc1aa87428a3709741c4838d07d60fa409780b10fba0cbc283c04f053112be1858608894f0f2c1e38883073621ec11e847da08a1abc6eb43ab87960f1c7f540fb86ae33ea01ac3cb1136004429d88968053) (ReplayFast.packedGroup 6 0x4144ee4b0f961e4032570cae1162308dc0134a6f8f7629ba587cff70ace4892586c17b16132fc42dc4b078b86171452d4ae78d621abc22d80e5028602ac0f48ae6960b295c3fb4af98b7e2a6257bca050b692bd625f85b095e713cc05a4215a3ba17846d28214818b401442a84d7018a2bcc25c8ccf05c63692579c4d705ce1242062c4d701892bc62e0913095df07b42ce4aed9a1e1a32181c2c106063daa575c13d08b52b9e2e28267005d2b9632b82630c052b8e0ba8177009e3d72570c4090bb12b7e84a83b295bb42b46224adb884e380c8224ad7804e2774569c4230bb12b2e3fb85c3080920f62f0842310792b2610d85da958b05dc77e817495870eb421380b70bb217142bb46438b86190a560c07118952afe26d84d3016112be1f584ae808b0f140224ab987ae3eea559c4571ffd243e80284d7121e1542558c9f90162136c3494aaf89621a2a556cdf11e6a49046c38d9102f12aae79a84b715452aa6113862e954f2fc40bc4aa389ea495a54fc4f50d692a663dd89de952f04cc1c74a8787d202c21efc3df07c202c253ec5010a0611c46c8856094df15dc287473d86a63d4439e812294d317fc2984a6383f605e2530cc310b711cc639882d681cf039c0ce4a5f8406002a52ec5831489296e085802694b31abc3014a5786ae37e252ac109105d286e50d8bf693db1c0c8bf42d189fa27b2054c3db015215ac0c082d094a704446f846618cbe19840584a4b854e292a528ce530589293e1a981eb03ce048c1c84a4d8b320ada525c45709e2060461985529103162444043998c9a1a2a0e0c1850dbe07041cc407d8cba171c03e84b48fd31fa43704a498ace2912523c7bb0a1d29163aa86de947304446ed4a37813635e2194c329065e02c250dc09b17f9282637281df1e51281e32e86e6940b0274056820493f7164c058419fa31e067c257c5890dc512361f4906683071abc0c140cd8d5e1acc2574045a25a30e408781ff0a2a16e42d9848d1daa0112047c0cd00fd005e00b808e905f005c417465b802e196a01dc0170075213600b884c8fb3005c3ec47d3802e1f4a3aac0170ea904b600b812c8a23005c2884091802e02421f8c01707e1162e00b858a8fbb005c3ee4577802e15da3eac0170fa90fde00b83f68acb005c2b240d9802e036224dc017093518a600b862893f3005c801437d802e0df2128c01704a1055600b815483fb005c0fe408b802e022a071c01701c5096e00b825a93ef005c6de49ed802e43420f1c01703c527ae00b920693d3005c8af4093802e024a0afc01702bd279e00b8c8e93cb005c971400b802e002a4f1c017255d278600b92b493bf005c8b049dd802e35fa4e8c0171f09269600b90369313005c91b4987802e487a4b5c01724e9256e00b8ebe929b005c8124909802e310a47ac01723151c3600b870c91df005c8d84405802e101244ac017225d21fe00b8c5090db005c5e8486b802e44fa433c017219d218600b9064907b005c6e24835802e3a9a415c01719d91c3e00b870e904f005c71e4823802e387a40ec0171c81205600b8ce8901b005c6cb4809802e367a3fec017180d1fe600b8c088fef005c5f340b1802e02c2013c017004d1eee00b8bca8f331ed43d64773802e1dca3cbc2930d211df61f18d5c8ee7160c6ae8c6d07ce310c26e82030b6d1d1e2e690a48e7b46641c5472f86a60f8c6e947258afa484487885608397193423481cb044e1c6618681848e173d1481d807e8dff05f42b046ed802e1b8c1f58dba8daf1934203469b89862f22311cd7b0ac1186e358834f030a30b488042c7858e1b5c18686e08bfb135c80085b919be117a2fdc5671b6901f6606807c83830c3411381c1245d0e666a88399220117c600b864d0d1646d473686df1a8e06122d6c021217107060e088631ab1169e1dc8dd8877b169c1de8dd88b4f11a402f862f0b8e347a2cdcddf0ab9063e6e5818f0d5e14f2254c017251a1704254453d88d2017c91985608953017c15e83b50fb112962be86af0aba188c203447f802e2aa2217c0170afa3a1c3aa8406882f080c0dc44078afa1b7a201c017046a433c2e687d887fb199437043998b9a47ca1c0c65d0dbd0dd62be85b286e7163429643018d52187217dc6cb17c50bd6210850c84eb03940a1420ba29a050a0dac44516bd058e2de90e282af1acc2974153836a48f40b18153247609c44f8410d84ea2b5a053c9d502ae00ca052c6372139025e2a3846e808f1acc28940459c9e070a021c63711f5010636587ce802f005c88a80430082011c0228178808f20541cc87f8808b07bc0228017008601040bb81ff01f204440238e290ace15e42c183c10ffa20ac41e8a471039011e41385371045011600b804300820434052809700860104105808d0ff1005e4068043008a3dec1c783cf1e9201041ce87f902ee05e407c81ef008e3bac00b881d036607fc90887fd1056311c0c08a050e49011e02180451ef6403c87c40179dd620741ce87f9008a010c1c68343071e0f3c8a08f491f66029c02380170a7a14ac8d786dd07960afc404862d1a7620d2177c37916990b361e082b6850f09dc503420f86ea0dcc56d41f58b5a2d620e4c4f51799038635886b30c0a42bc94b40df8c5618c41879234816f109c78640b3832a0f32048d0531f09023e074850b188101c62e282170bb5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c144a14cd9925e235c4bd897f1d2e246266ac95312a219044ab4cd3a26e24da224cb97173a112451a4c7192a631c44914ccf847e003a5d3c5cd039b07345d34ccd894202bc6464cc5813602743394c838cd611fc31280a1190533062e6915886130c2419e4cbd809e080c0bc4c658d8e31925cdc0db0679106e236841a946728cc5cd844917292cc659883ff16f932ee49781d7123132e6481894b195b0604449430585460c1414f4c9390160a9c40f4ae9801e23d406f47978f2e1a2a4fac0ab013232b20d2c6af143a1eea0b3c1a5108505660ac816713e90546574815116550d361a6887f039a324a65bc4391aca37f40578aa8996323d48ac4c8980463222657c0ab01320cf2656c33d250132962fa862c8c6710f48c18632994311b45514c9f8cc6431264dc6cb0d9a24a2649c6b1174e21fa648c465030e009a647c825106214d44144c8d857e2d2a645c8931296248c49c848112913226236922093ff255448e88a112de27fc49a46018d761802643ca1d0259320e2e68619181e19ca5d3c4670c612e462358d8a8e7f132c6fd41d5a26a075439f8b8d8ad225925bfc8db130224d448e89551d2e261255acdfb126a24749378984841b350c1064a0f9cd211fa13dc27b141d29065df8945098e25da070c43301c128863098d54889f12c4271444594822884222844f172129065c68a2d08922e2a4ebcc6d09662e0a106c5c705a1068e4eb820d088a068c0008a41034a2ad2168cf8305a2009a55eced709412aee227844916fd290655d8445157928ee51d8451089a290251dca3b08a62e9a18bc31701612d7630985da95cf16fc5734a31813a129a510ca2f088228c2319cc0d0c650cb66068e391b9909de90d832d237106d60da827716ba288c513844114412e8e00788f51a6d18ce71c86329697000c31646198c5a18bc034847e84f709dc13d8618941f283c1418b4a96c338e420d4a1392c214dc4a941b5836a284a59cc023022d28ae16c9090944b10dc3334a1f9ae6303c1854a1985060a0413d8b38942728645098441142918665128a2b0c32287a5aec27b036b06d4227844916b906d60da8b6096972d2c74c8b50942f28842208a22941f283c50b4a3f974628fa63fc8490a7e22e25dcc8b9085a22fa5d6cbb9175a18645b94c7998f2151429d886898f321bc29f895c98ef25dc2a2887498eb22d422b88ba98e70a9c5e64c71854e233a637c4bb086e11942cc4c6b861219ba634c41f1d4106ae09b81aa98c327e48094c5f93ba21ac75740cfa176109c8de8fb9105e4a2c64e809d019e11dc6144c59895e3a2458d8092832f12bc62a857d080e188c25c84710e4a008c0cb4c5587c6146a20bc4af064e123443684170161314e27a8c090816158a628c6cd1bf5311e20e8484831306243924c459902327426c85b898870c4c3704baba1763c2c6eb810713b92d5e11f8df31bcd21062df860d0bb1011e023836c8ee742ec0888b568a63132c5e4437389f60dca22fcdd509ae21048008203193a117a166c2cd013e14c2166c583059914c67c390e51aba160c3b98d15175631ac2984c418b7e1f62619c351069e177c2118026984727e43484c21a176307e94587bb2089307631c8e94983742ec60bc427208a42143dd4c15847e022c817801f1d1210a25e9c3ad14dd2c365e98efd1619304e3088ad30aa2401442a84b913f211dc0fd857f200d2f4e287817b02ee13e40fd81488117022c11f86b11f2d2d5e2138b0717a62d5c2894c1195a61fdc41e4c0989ea459479a4c0784561722601c5bf1d5d2ffe77c85e091c7131c4714bfd838e31d25fcc42510fd2fbe60583b297d331b45c184b3140a439a4fdc4cd010d16562ca89fa860b0c141364be7847e40ba5afc42d16e52c1e6eb90bb160e3c2a579c62916bd190e2df8642949f1ae484943e187c2293a23dc47b21d1067e579819e97c7135c24a48858b0a22123b5c40d0ed52f5e36488fa837b06f44d247398e722692391c0230e452b4e2e18ad297a713dc8344bd18d9a17aa5e6c6c91ce90936366824c853b184414e456586ae15925e5c2191a411c36357870c977b477c95b4bb5869645da314d0bb0c512626946898882c71b040b14bb38c1a125a5d8c4c917912eae6ae85830fc607a48f64aab954611c40568e0515550eee35983bb24210cfe6ae87e3067e48a48734ba989c61efa5d2c6b5190a142c21441478142051a5d0c4f50afa1f9490840598afa06e402c86e28e7713dc52d43418c721cea172c2e506812e1e0118470970735746d98c6c970307ac0f486e296f7165436f4b778766158242cc85905412dd679889090dc122be36686c9115d29661f38f308d570d6c35546078c0e3f5452c453183da07a42984a5994b215725b3c6af24ad2d7e26b842710aa125465c85e096af13e43fb4b5381f206c21ddc57d07761b8a24bc5bf1b01067e2c284968313067c0c4857d056d292e00c83cc8cab0d2452544358caa10d43034b49842e099a44ac42511292d0e0f58598967f2c6c25780928f031abc2be8781080d2cde1f592d0966b2ca42ec4ae18e062b82599d1b91a6e198c2374b2f81d2045a596c0f107152ca62df8ee90812412a593c02713ba4292592c7e90dc20c4c1c84b2380b649f458d92b301612c8609b8530963b13fc7e04b1b87d2435a57cc42515f12c563dd850c9627) (ReplayFast.packedGroup 6 0x2064215882c93ff232c42588c910fa10ac46947cd8f9a27fa619c19b03ca308e0f386e28e8330b418683ed004a1d0212dc02704b603942964c159a921b7a20ac105026e05043ea825508292fde11f8ddb020a050412a8027181e2e0c7344bf3884608fc6ed8b0707922cbc08b8b9d173f08fc227cb0721dd056e5a590db089e056a5cec6af1f812e5e357850c971f0d2c11f8ddb1717333c2e08ba496ff109452d4b7d97f23aba5b5cc851e2d2da635980df08160eec2379231015a0ada5adc5c1251a4234613825b15d12d561b686b30fd6037c64f8ed6969715cc05686fa968f23d415f86651b992cc619a84a69657041420a45fd885e17f258ac1b908ed10561a58de3026e051c8f4812d04b6009c20a85329617051c3e98ab4958f160c8954a1d943a0732433d14b1939173611a834b190e0e341c485cd027a051c43342a382be18b207bc34b1bc6050409b82a304b2041427f80f707823ec220dc7d3083527061a583c9071a33444e04abd91ea143254bc6850c5911fe348828d0d15073623f81cd004d0a8e1a58de30282051c12a847f02590016341800505451ff686d85a10ffa2a5a55acfb123d2157a1eac02708da0df2113cddb030a39b43268b1b07820d2c08881050c3225c45ee922f044e009462583d50a092a5632684d709a60614549d2670dbd0f5673683d508d616444fc85070161287604f8147143a050c8fe4a518216009c6428b14946b3a0c6f88ca114b527061a583891bb60f0465f89c0946332bc8d48cbf005e08a2514c34b020a28a41b6475d87d21d72517c5250df528b625785830df528a60978a57001a05da4e0c38d1e6e0a624b8c47f004e3b2c31586310cca0afa499c4f508d24962485ccfb07160fac0cd490188fe1ad492e82550f751cce74187328cc3198431648878c7642723efc5c7250d1296252851b8a3612bc2be840707d2367431144a5869612bc2be84071d0e129431187d91e8608d48fc47a384a204440338069253a143a3b4c90b1202221c0c085528e6f240c39b8bc6838319343b481c08f3719340e0453d8afa129429e86e28ea7159c6df4737854a05f41bf47358d8e1b2c4b8473388fe2a7a38dc9f90d1d1bde83589528deb17041148ba28887254c46789231e0a2442182c06d1ea508c6271815a800708c40018443182a0c122d2ce3914e61a2a2cec15f184501ee03d8896860b000c17b84430462000c1b58105060a05ac7cb86f5145241b2182c36b000648243088ffb0609139e3089122889737f465b8449804a3302221c0030462044417b4231800608c417b437b90fe0db217bc23f1f2e1ac41b64213847e084a129ca9316d108c6001920906d6084e3088ffb1d3906365f6901718f9056e3ba82050b7103062e78166800708fc00140b985ee10f201bc4e70b3900ae8a18f46800748241e083ef078e0f241af826f031a000c3ef866b0a3229944e08b4704a60db456386b30d6200dc52885db16d6089410982310e661cdc39a8c7b0ea61bdc0158cab051e0a5c54a8b5b16aa2df464a8f07075202e2015c66b0a3227044998a3502b600ac79180c11569094e3358519078e0f24129837b18322e7c14b8b3086f719ac28c8a3506f6110c5f9844b172d110e2248409087228c4214437b9bfa4154224425386ce042c28589dd0d69000e1e383c10b82000c1bd836c82a30d4457440038b8248240a883c70782000c6e68d37094233141848bdd096612fc14c8c190b69000e1b38443241205441e383c1081610a424485a50b821e6c001862d043e0ae414c8bf70b71000e38d800304a608a23cdc5c10f361e8c64644438b822874212887f06da142c35a418da4120f041f783c7145a333c335851914ca27045c785df210a170c1628b6b18e2089420f8443172e06344a089450752241a516c3c1078e011c0858ccf0fbe283e4ee85de8fbf02840518cde8ce70db4359850e8c67044460c8ce08b4b30642dc459d9716112c51644e788a2110c51742ef8b8e2804719863082a308fc0a84159996e05642e6863282a3054473482ef06da1ac461942ef957a41b455e91cd07820fbc1e382ef126619ac28c8b7f14ca27043ef87db0f5233645e787c31c8619f419088dc85df05447348abd07820f1c8e68159001e108c1e48da514ca41d4082802706ce1704507822905720fbc88e84e71e6e306414b82ee89cf40446748299094219cc5fb8caf09ce11a4224859d0b4a25dc31d8972941f2f145074abd960e0542507ca0f0c320c4c5a5416788fe320c033861882a30f041f7815102cd1e8e8d0829882a30f041e3815106da1ac41bdc6b306a20d3c574415187820fbc0a88167926629948e684df0cd614644e08b9d0fb62efc5e789851f4224720a8c15120da044463c415187820f1c8e681510b82003c214908d081633320accdfd196e105421884a082a3473467384df07820fbc1e383c90222042c10380810b82003c946842514b6056463e80991c0a33cc1bd8b2b15222c2c0a8816686f72efc63b415987de33a455e87a30ace356c0ac887510ee212c438832106f533a6057809d16960cf410f829899cf0f045324cdd99ba248258fcd73181e42d2567ce930fa6157a3efc95312ae39544a842ef959e1f7c1ff82ee959f2b3c1bc8b1e99c32fb42dc4cdf8ce2019c1f788371016207c41f883b14ca382266ec907119a)) (q (ReplayFast.packedGroup 6 0x191c0648367047e326c73489dd0bbe1ad420e84eb056218cc35b89111126252c4a783d1030207cc4cf82a9133918ce3e786cf0f1a1d9c2848cb9122112961798633134212943398874934318cc179887501ce0414088871999360d2c11f82210e3221e42e089dd106e202c419828d107521e65b585de90eb12ac31947cd92be19be29b89508c670bcc00287730c660bcc0028773047e06ec08284430bbe04644ee444381ce03e420e90e90e3219bc64d87cf0d9e1e343b384430ed3407c284466f883a17ec1bd90e901ce1c6407c866e8e331adc49189511292252c2168cad134119be64d87cf0fc21b3c851878d0f3a1d9c31a8dcd23721154152911721aa142488d87688bf7258c2e6c53712a90dee467853711a106ee002823f1bce2d5c35986b1069e0d442118ae903750bce179837b000a08fc5838ddb0b4b2ce42c9cb2f173a045a1bdc005047e2c1c179837b18f641d21bdc23f160e333c2e0928d08462cbc1bd434d869a0db2179cb9f00090a3631b90a28383320c38c867882432814179866f141100161e483c1024200142c9828d0382000c1a591a709f608fc4e0825924022ad46c3838a8807000c7328ddb046a0d2c2e6840304b204f4585838a8b27001409080030b2616942fd46679e6e0e3a2fdc34b047e379c0828d6f0c5516960028003069604446f34593851a43ba297c949085a2542146c52f021604840028003047e2e3c55584250c55056e001836b138104862d280050006056c1a5823f06da270412a82591656001400185a5047e270412283c706960db404080f9171e1ba4495870917ce177c5fa866b0a3216ec14688750e8a164c73e84c30bf604822c9c92b130a22840f885928bf724ac3d487ed0a3219ac33385930bf644e23a2c6b718e226ba2c9c7a90b261eb435d85e88ccf251c112898509922de22d2c1c1000a000c0ad83c7011a1d122c9c92f113a09344b4415b847e056c273800502b607041e3808d0a5e03e42c9841d0bbe2c4c87745938a3224ac50987a30b49056e0ad836b0a5d056e0e083c7011a14bc085815b13ba3e5a0adc0050a5e04440ad8c788a5f0014295c4ab00050cfe3418666838300140e0433d8ade3192128c25504b232320e0cb8f000500161e380050fd6001412881c1011a08fc17b8be70c223e5c7fd86b116fe35ba128c33f067a0944002823f0a560d2c6ed87eb011a41d4625810504aa2c9a295c0050fd614ac11f8251067a0cfc002808d20ea04144ee87cd0bbe009427e9075081214bc0b585928f9b08fc7f7452b800a1fac11f836d0d62176c002833d069e164c14b85df08f61acc12884df067e325429585670f9a4514190881b977e43ea2c9c26d13ea0a6415b859318d63884370474586963abc11f85c30b8a296c6ed433f800a1fac19e808d09e608fc19f810b13ba2df42ef433f86da2fe4289433d800a0cf411f85c1199e2d6c5aa433d800a1704667928d16f90946002858304a231ec5c189d70e8a2c8457b4251971e0cfc002c3c7067a09440028111047e139a19ec33d000a19cc128462b90f2177c03289dc867b094419e80050c56065c046834b020a04446b7823f141d18ae19e800504a20444217862b05851e8e35b901f1ba118ae64a8a130c5618dc497889d12be25a448c89410caa235a19ec3c7067919e63268c15030919ce088906c867b0cf40028251022218ce217906c867b00141288111020a333c19e908d168d094612884ab8696379a128c4ab04a208fc6f386b30d620d442ef9221081611c490a84b90dbd094617b8251078e12ac002823f1bce1ac41a885df083a41b449382c3011a220452281490ace05d40f78a130c5618dc33c892f11ae0a9c65d462b8b4a1adc29b90a311a116964a885bd1915094625583c7000a0234128441b8836009a255c4ab078e08fc2e08ccf1bce423461386b315d112ae3d18004885718c431586651c65063611f8b671f2d011e5558ecb154500160c685390856001402384f51556042c5518025157910ae002818d1be214e20c6c005008e27fa002c00518f105161c592e10dc5023641b87ff103e202c410881b10590016877823f008e0f1c046861105ee3e5c7fd818d0b4a042c8c48c2f13ba1efc41b883310520014053c42d1759023611f8047011a0d2c6ed84af02161ba48c484ab04aa294404a8205009902360238673028a020411f89270c662d2c2c380a7011a16e49158874814f161c07c842b0102249c1798827014e21d2339c23f0ce5011e02390ee867b333c599840b1a6d011e19e834f146a0cf41b3804688b329b43ed4047867a0d3c35886b3078e31dc1b280df0c5a011c3318ed6867b2e2c6f3404d812a028419e804c84db09b422c8c4293ff0dd42be8a0514fa1c942ae8b871b21029e2c382f3104e306405342c39302251448e896311b622844b786551269094e1e882528377009c05092990fd106ce0dd8fe70b71029e502808101f206cc053872513fd029e17982c3014d325636686c9126121d643a884b10be210c19084c900da26346fd4c8397be318c3704c7d83be1b8a3fdc2a703ad013605080a30ffe1fec4058837107619bc0264c7b970635742c180ad1a2919e61908679119a236446880bf11a5048673e90a3024131de15f8c2d015602bc3328c76985f0afc6168c2f015602bc63bc5ab0dcd10ae3ff87fb103e) (ReplayFast.packedGroup 6 0x1abc0fe85de819b01f464183391866094c06687c9236e0c7c1cb891b120a08d448a40cd91b624d4450898112de0a9c0c0831d1605026e00a809b1d62313c0f683ed015e0be4329815b02220334287409b802a000c04d911102e704446f68e830b7e2fe454f409b813608a4001911102e60ce464a877305860c94142c4df103505ce00184148137005419380030b7e05cc36f86e105f2182421b809b237905ce00a8ba1064e08a4001866902b61dcc08888810bde05cc101808d0161094e19c88a5118222c443d8785117608d61538181160508a603e801483af16f42074015878e00520e0c397116905fe22c88bc813704448884015802a026c1b2817e819f37ac067417f86a20d3c35886b30006176c2ef842311ea21fc607861300ca027c74485631499026e00a8365013600541a886b10d66000c0bf81c10452177c0eb9221081611ea114c00303821acc1348003067209443098a6a83831ac42ef8bf91d0602320bfc0030c3605fa04dc09b06ca005204dc01507761ac400181c1011a026c2ef8bf905e507063588b69001d06ee30985e0802b00540e081ba8183253c491891118e203020ddc003100e12ac1cb81bb1221005600a811102b5075e0eb809a8427015451f41c1802a056c088810503820dac21782131d12277443c4213802a056c1b5842f0222000c2218bfe838300540ad81050222000c0e082130f020dac5d2862a84270bcc04d41c1802a170410986d7038244043a08d0324620dac0074213802a0dac001817e82cf0c7c31b867d0f861f143da87af051642f4482402d88fe352c2eb8494802b00b4836801506da08ec01680031e9608ac0ad8773237a020421d8167232211ec2018df104a60a143e441679cda1704880882f057e175c9524015805a0db40ad800302ce1dcc00a81d7900e089c1cb81bb8a6a245a00ac22b046a075c00a416782ce056c001861303761ddc5628d87094a480410941bb9be2059e1b68003005a0ce4115861302ce08d411482c282cf37fc3bb91bd037500b61b6815b005a059c0018b0d05e5059e0018b0d06f6135c74481670afa07f40dc855f0af6080c03c803b092a175c66441678006059c64a88c1117e22e445588a5116222dc2de86c106923c1435b901f0d59059e2e0816686f7000c040837b1d0e15f40fe86d70aba464490c8403882e21ea1bdc0030f36026e20188a4805b000c1b68f4b02b60ce4295837b005a184c5698e2f19563bf402a80950136026404e84d9162a022a016c37b00062c340168e870afa07f43c082130ab900b611582c304a60c941cb82f7123200b4482437b80062c342e08dff0ad237fc19c8b0d1e9616443098d551c5e122c77e80550bf60dec04c831f0336214c3e44591961a37fc2e08212846b08d446145698a7a084a295c00302b62c3488344ab917a22e429a88b6838307046a844a59b0e158c2b08591244d11fe6a5849a88f7470c2384459872e245a128c8af04a2229220bc8c1114a22c445a8bb9054e01b45414415a3ae22f200ac8bb117a22e42b48014850b0c7414282f723920a9c3a48795194633745e39117122e3a3448944039176230443d88b9115622c432a88b485ef0e5c48d4015917622dc43d88ab002a22c2179c227072e0ac629b8912850b24bc4828929124224c4123845700da2d440478a8084a746dc4524251918222dc45588b1047f0a9c35b84588453137c5df8228846b230445f88a511621e140164229864a2e22113c911072e22da109c6131be9075e2348dfe83772ccc8f98bcb0d4e1b920cbc23b148d0636001861282cf2a5488091cb1c65056e001911082b335748e281e50fc504e67438407082e19740cb40f7864e03da001d209000503de2be87e50e4903265138abb142d03060f981d680070f04001408b90da1242002c6371799000e1e4808b018203240028003047e3e5c17b85c3082a164a002c08b01ee032400280c1078e1844487906c81ef04e41b58da70181039e142828910a9030611f808b018204e400180c91382095412c85a51656000a060c13906d6022c00180c90272030428c866b078e0d2c37e800501ce1194877810501ee0b1401387451016428c41d40f784aa171451882290532318c33340e78116000c0648139078e039c87781050e310326002823f160d03060458003078e063406480f70182056c12886af04b20d2c17f811701ca0e2c1f981ed02b243d2060c34b1d5e042c06040c980060d2c6ed8403046a321c3578167147a03240cd418d811604e40c6800500060d2c1e3823f199e170494690ef04a2041437a81cd057241b412881bb015a12842448774837721b46e0838f1d9216e20c6c00500060f1c088810b143a08d45834139811614aa064c1391121022e1e380c90376022c11f8f9717ce0bcc357847b2499022e10980c903760ac4179818d00d2022a109c0c903760ac4002822704a608fc7cb86110b86084c83642f3800a2fcc5f3421384261542129c00506d62c1a113c34b0eba1934736818507d6094c55f822708fe09d41c642538c9a39b455f8796837703240e081bb047e022c3088063253220644058253103d0ac617b80c88427302c23b9007015e196450441bb842603261e382f3094a03240a08bdd095604140a082550696001411f8ba317ee170c85240c9894a1fac1798005094a06ec073810501f2))) (q (q (ReplayFast.packedGroup 6 0x42c02887f71ae6378483686dd0ea9042e02885d70a29014600a834b008e001c6ed8111020a0f1c73b85bf10f2177c1288d6f02721ba473485f91881001e00a80470006001c0a08051176903766558c81241901463098070800f001c00a834b008e2cdc001805118b608ec5a487e722760284057812f0dce1fdc4ee85ab0a021ad2028c015008e001c0018ddb020a2d7411189dd0142099a003c0150696011c1c6805102d6044400183c70672001c217818d1c5e12aa003c015008e0d2c1c6805102d6044452b80070476030458f818d147d001e0018015008e0f1c19c834b071a01440b5811107120fa452b88790d5e277491a8613000d01460288015008e0d2c1e38ddb14ae08ec03e80dd0a36323c075c9dd0fb1037600a834b008e295c6ed823b163e014400180c10c26000c2ec89dd0232033e051809500aa2ea2060c5d516d501f6946897080a3000c00a80470696376c8de8a57160a08ec3b9809501462c7c2718613009b01543df40478782011c026807d002a0d2c601400780c6001a026c003009a014410b8c5b22761b82028c051009a000c12982ff056d0146001804d008e00541a58eaf09e6088c16182a8809b01441b5804d00fb033c83a404d878e0054023804d0fd60144085834b1d5e2c1c04689dc809b0054023804d00a20d2c3a38e6d03760d2c75785cf14b501361e3805106d601f4026804720ea160c4eb8120809b01f400a8051008e0d2c75787eb09e63a440858b070b8a170c0c580c1040e0134013407d80a2011c03e81ba80a30f1c02840cf802a28b40234051808e0054075805b0fd6094c067800301ba0254102805120ea4a3400f927d069631b42c185fd0b6e35bc21c8683147d03ae1298015008e050c06e80eb251a2fa4734414386e639bc09e8aca81d7094c00a804701ba4a3407540dd86960372075c0150696023406ecacb080a28f409e819b07d60e42067c253008e13cc00a834b1d5e175428940478782033c1b590ef160e033c00a80eb0696050c02380dd0e1e082c1308a5b078e023206ec0cf002a0d2c0758143008e042c58d80030416099c00e8025189a142c1e380810442081c0a283eb058e1b7c02b82290d0a03720a2c34b0289088658d8003095e3e1c02b86fb10122892105c0150696033c085917e8287042c39983c70f3503ae067814301d616fc59741bb8b822cba075c015019e050c17f834b000603ac1339175015609d41c540eb819e000c00a834b037603ac072845a837700541a5917e828731e406780150696050c2178e770ed616fc1b585de8287033c00a84af0696042c0a1842f0006082c357876b09ee088459281bb18b627b20ddc0030375088694687f7001d082e00a834b0006116a003c007141a2002018c0630061033e1e083c704620884357823f002a033c88085fd04163ac462783eb18de182c533420b802a088435780cf16360d2c00182cc819f31e41108231002a10bc25786fb0b0e08fc357820b24d2123493180cf05e60bde00d801f0a090bce436808b101a16e2105c20b044108c663c90ef05e61ce4193822109ee13e412987f7012a08c2166c2cd04a50bce1798c78859b2d244f64121824216da105c0150d5e12bc10580030c260b342ed42f38442094c00a86af095e082c166c23b0d5e0d2c00189ed139e099a163c2c70b320cdc05189e08587000c16142c781322e62161c2112275088600a834b0d6a39dc11042b7a2760aa68ba86e0844300541a582530ba617541548221147d0aa60018056850b0b2c7a285b884a7376c00a423f878e0f0400a834b17ba320c11f86af13d909461c08555096908fe91783fd246908d66fe8d650c5d08a651f8d6d1475079625984b10dc905fe43d88b500da22920b3cb3b142a09c451140158782005206ec68301ba24220adc105004d05663328663016103de15380cd9a762d145e64059872e246200ac3c9002a01642c686e3056e0794703405982b601640de80cd000600540ad864700b20b341e3822702fe249c12882f7236e1f2407b823f20f903de35b892f120a24a40f9831d0b7a13bc1b840cd80b219e40c2864d061a46e2060ce53058d026e35b87d080b30164001879e80b3033402c80150006026c0ac80f702ce0f1c19287c901820e5c83e41678b7e375c6f483691d5d056604d80cd01ee0f1c19280030672325414240f7802a000c2c182b724fe444204dc0cd000603dc1e3809a81ef00540018e91078e0942066c0590b7e0054001865d019a46e430480f7061a2dec1f640f78866197476f85c7140e148c4f440cd8cba486c9364059878e0054001805918f6033446d891d126a230c3d28981063a1fea066c003002a016463d809b236e0bdc1cb816712310166001879f0006016404d8015019a0f748db831f193605fc88887c9072e191c11381f3120a245435b84ef0bd6192485185670c89033602c800301360c9406683971222241448b89070d6e1b3439f40cd80fa005204dc339117a22ac458887b0f0a0f440f9864913460aa44d8407d800617049468b7d14410166001879f000600547488159044e1adc64d8d5d0b0634540f48c3318da483c31a8059214646da02cc339115622c443d878511760604566837915fd00561e3801500b2313c94c89a480b3026c8368003002a01f40668e870afa016407b86e3056e079490885610912) (ReplayFast.packedGroup 6 0x21f446a88dd119e232c01c88d2870f0e84425426384c60e1c8f346c5808a1ab629b910e8957057c345403987ae15ac255818100711a9e44f810112a51a3e4a88101113919e62a088b68ce722845e8896e8cd3115417d439f91ee0e7c437428393fa0a0c58b42878cd228641438a028cd309f413982811421199e3be852a8ccb02c40af8f7d155108ce1aa823280530d5412a821d1ca600a2331c6c70bc10cf635e833c8cbb1fbc3d790148cab21b40398eb6873b23c41ce88688bcb21c41ce88f8886b0974307843500b63ac43298b1b13f2165434780d50bc919167d388fa8c67212c1ce88c68c574384432461b826e3b8456384db2499182629b88248bff20c400f801b003a3b849278541104917f629b895e8bf3474c47645eb84ba183c4f545e58c1e2ada2d5c5ab13f5178635d863b0b531f442d48e72849b0ffc12645d58d8e18ec73e432b86560f3c1eb8dd306a624d2195c97d0d760cac61b896f0ace3ab22e5c54112a916de04385ab8f56058a2d2c8f71c8e23b22cec4d515ea1a4220bc13314c505be0b784170b71037e20580de8b271d5c38f45918786094a2a7c1070aee1f74435854e8af714ec4b242338466153a2bad1c112fd15a649d842d12811536496917911ed14ce29d88d08677036c05884d5067514ae1f1873c8a470e34072917e8a2718d4851448b86aa122a24acc97094d10c666b805501aa1252029c13718963d248f6924d22e210c402942218faa088217ec9eb04c20fc2110c3f323d202b417e41e1a496493c25d822115de0784892800d2419144601387bb0a170d5c0978107121513e61a5801b013e051c69844f7871a0e2430481330ae902d612e8137224a410c5ea852d016a160c3d081e2818f02ac09980c707190ca643680b1065201d438e44eb815602b433a44678ffa401a210c4211e4a119c5b044db87e621ca259cd070af602c2231c3e31ea10806010835504aa45fa0fcc0d7007506fe0fc8201037e124403484630b390af615e80268963314c70040e3a396038a255c1811ccd1286080836286ff361c0bb437d972a17945ac42e78e6e274c3b3863509410b8674484d708d2124403a82e705c21a441bf837d0322057a252c4eb0a1d128e31a8d8e89431fd47d0448b84aa312a23dc0110799116e3268c6c872315bc1c84311895e056436f86e10b0e2a1a0a7cde3029e0c440a044598cba09743ef44538c6a49b2228c6c70f9d110e0368457154110ce31b8e7c882f0354271414f800e053a20ac4f51911103e0118b1c8807000c5da43fd8006473a111c5cb04450fb63c1872087bb145c36242f589ee0bd21dec6c91565074e36590de839f074c251418f877a063a02ec1cf00b90f46057876c87771ed430e43ab8b7a0e46278854c87071974370437ba5223b2a1bcc46b07650dce0478f450d250dc61a990571ced0c2692785f718950ade74184f51c021bcc57c429fa34e13ec15b42319fba1834118825d20a20a7c069830886d31bc417f433f87d20964892430f884a3a0c435872313ba2a7a17fce95216218d48cd42f9801e1704212886b120213e435a42f786a60f8c3708b250fd204bc18786ea85e70d4c94a83e31fae1b841f084bf0b3213d47db905301d50b36946800f15e20a6a163cb970bbd0b0e2798510842f395c10b42b7870614ca147d043051e491a156c2bb05450aa627984251f820a6e2128c5e84a7496c6f88e0108162aaa128c4250a1908fe1598a988463183414d422386aa17e2110c4f3026e42ca10bcddd09e604947e08114842722cc92642118eba1fa2105c1370c85081e147817683bb422c1c541bb8c9a46e20cdc45108a6121a0c6c46913a6018425084bf015a188a02fc46900be0ad401387d3186a158a0c5c2b50dde34dc32f846e82f707ec101815e82e71a248d08a6081bb184432680dc829305ec0bb81dd029105ae23489d30942331425984a6828b115431a8dcc828709842fc838d224204cc6e04121a3261a4203fc07f210e1c2a08cc5b11baa311410180e3092103766e680cf0d22464c76b40cf8d062fac6e640c1a33a0eaa046c93900da233a028c397123d011e18e8b62802b21143c2400787920f040238007037a011c00a8051000e49f409b81410c8e2c6c1a58b3700062ed48e78e5b1d66116c1118ddb078e440427d918509b6037475b407d85060ffc4fe4051800e01440de804680a30f1c03e8051008e02348364093867e28fa046c23b0006044428787bb012a2a1402a817a80fb00541a5800700a208ec023800316362d2452b8b1f166e01f4049842f012a0bdc06086b50ba6084a03ec015008e0d2c0288003000e2c6c5a48a57047601f459f8a530ee60232028c015008e376c088906d002a011c1a58b37000e2c6c049842f18b239b40464007802a0d2c003804700a2050409b810b1cee033c006870d150a4832085cc6d0b0629a2067c5bf028209841a590c90c8e376c2ed815b0bea177c6368e691add014600a8047000e0144067817302720d2c73b8c8f03f9033e028836b0216001c00a834b008e014400681210422050c2ff80cf14520462067c4f909ee000c3fb8773019d050e028810b001a001c02385f506d6048637082ad02ed042e085836b00a104662df80c10bb1042e08580070b7e2cd2085c007002a0d2c085811905ee39da08cc007002a0d2c023838914ae)) (q (ReplayFast.packedGroup 6 0x17048a940cb913623dc4a78101026e259c4bc892d04420f5c0c0854d0eca046c06540fb81be07744bb829303aa03ec7e7430f8f32187207dc8f7107241b43088ffb12f21b1c35c84f5075a15dc01380fb1f6e05f449682cd8ef61f6a149d02d0c16142c14941d581be25740ee897712e610b47e7859703aa00643088651107241b43088ffb1136235405b8081127e01b454d42138b7a2f3206fc0df042647541378ec102aa41da149d02d0c163f749028b2884b31af432e900c84270e6c06f413d881e046c56240df8426037c09e41e38c223fec1d68c1704b104f68ea82cd20ed037e10981e301be19e40ee88c3134a475c72b8ec081bf037c09e80df052641b214fc18503760f8c6164293852604f62c684351b121b8c7558dfd053e04f44ee42938c22305c01483ad1ff609666048e01004e0c3c05940df83ba172c0ee80df0b1a492c38940df83ba14ec4b1402989ea170422c8029153e0cb41ab835310d6037c20d41e383c619e410982cd23ad078e109829320da078c83a85eb02c30cac3088ffb09f612841a9904302c204b46e982590b86151456f8563032a03aa2a2cec3157e45cc38d44a18656006439b86b9044215143ed87cf179e1d5c11086111ff6006427380eb0af608ac1a188a30942255a2bdc6111ff613ec27380eb13ba009c11583430bb210241b18de50d1e422435345458c223fec648432b8c223fec2e08af11aaa469c47788f506a611220f1d06d0e6e1ae40ee89850e26078c3ed8bcf0655142e12e8b28892f25944af892521d6258221cd14717bd0a4e10982cd042613d40ee853b18f230e42bd89628427077410988a711fa18447fd8293134a41dc29d83ad11e2009c43584388527006483b85450af62142109c1dd04260a4c46189a51d82150429d88b71cae22e2149c213092e0a4c27ec611163641d4836805b24fa04dc4fc80b120261a34027894d02f10a4e3088ffb134a0eb43dd802710d61ad42e0843909fa0bcc149850a89fb14ec1ce443980b649f409e89f908720e2c3468f3f1f01125e0ee86b912de1b2c38985410a7625544b18c1b1876492c52087a5250910863068cb28427077410988c31d82150429d88b7117207860f08fdd1cad084e0ee84210a8214ec24b80190c223fec2bd906d026e078c321840f1f2e176458884fd042515ee3088ffb075a009c3dd85770a6704bc57180fa892f25544b181e31cad02de5698577016d0b7e2e082df0c1a3602210c7350d7207743898fab208215ac00c888f0a8a41d460b885f03e6131c61e42df81120b7a166ce01056e0aa20eec1dd04de3f3c16681dd04de150488742cd83ba09bc7e781dd04de19dc2668ec10672005487682f10c260fd426f8bab059a0cfe27a9048859b022434087c30e960cfc16643f5936e43ea19fc26f084e2eac1158c5720fe0b5c152806b24d63ee2178c9bd137637ea166c73503aa165c4dc8dfa82ab055472b41dd83ba0b347e742df8b82109c84287bb105e10842bb42cd83ba23dc41c82cd09160fc40f189730bc20b7c4bc86cd0e5e24b216fc8d511ee1ae43d487c310720b3424585e1014a428c4bc89750c6a1cbc19f85c1057e18b2166c8d520da257416686cb0d9a1b244b3892d12ea13d41a982f0859b1ae433b82cd12e6183482884970c6a290473842cd8d7219dc367874f0f521f0c3d6832102c642746fd89750c6a29042e0862d0e7e2eaa0eec1dd0cee3b0426688a7002a1ae48eb82cd0e5e314445842cd83ba19dc00a91d7114e1ae426687371bf50a4e0878a4683bb15ec30084cd03ba23e4463832117921f0c3e287b50f5e0b7c1fa87a90d2a1a5c7b9829308c61cbc81a82450b8217a431b864485273dcc27988c70cee238414588fb15e20b34014829b1aaa073414984df13690fd636586cd17ae23cc39988e085bf47540eec6b9099a07742f288d7064237ec16f86cb0d9a25ec4b4892f0b820d4c3978a9f12be14d44a841dd8d72133429983f506a60f8c231872f048a1a7431a86371f3219142e081dc87eb1ae426683f5192a37ec73e863720b90fd635c84cd0d4a181473e86cd19360fd447346058c6a1b9c2c686048dcf1ae464d906e8d4b18cc465848b067e1b3415f80851cf914ce33b85330d4a08461a983e304211a9626686e7192a18dc82e8dfa8a6713342e085330e7a0d4c1f1846307161ad4122869d0c6a3e646e685550e811a7673e867b0d4a1a7484d47419f32373425b8b428e7b133429d832118a22492373c4cd1cfa19ec35286cd0d3a1f1449287af1eed18162e091b913a6459c5ee87031622003c373922f185a13d4846457b8af6180630685bf0462097457086048af713342bd86950d2e1ae447f88f9118e2f24300863b0f8a0f3c1eb87af11c217a41a991da8af713342bd88d70e7a25fa39fc2a524bd15ee266872511ba0c846fd87370af51cf61908f648e6f1bf439a90990e670d4c2e091a68e4b13342ea42cf96820a041398a23169e335c72d8a8b059e2d92390c5c113a51c7e72f90a68bc31b1c38f86b70bc11c7e474871d8d72198a328c65121d21762110c023027a13fc11089e28e330d1c1eb824e8e1f0d4c09644158b822a7c20a886a8e1b171c5ee8ca48b5b099c2d6803e8e171ae41de46fb884621aa37ac13f145d1bce1d0885e870f0e1c45246e987820d2c1c4838d0256465c57686928daf) (q (ReplayFast.packedGroup 6 0x24c2dc84d71fc21ab426a84dd09ae130c55385b3026620242d08df11c0203e41e6841d084a06bc069817d181103be66191930b41024e2dc84c311d6005419c861305e10136000805b1d8244cc3638feb21da013404984c309ae3f840778f7318d2443a077c20303f6135405885af079a0d4c1ef80d30b3e039c091838f224205a428740e78392092c28740d38b820ab2049c05b00023b04026820303f6455487680d305963f840499193232a33941c7912102d2143c35640939fd601b40f7915522661a4471c817b01263dfc88780e7083e03bc276872681df040418e88f111f210b454540938d261a4410181fb0b623bf42ce80931a12196c05884250aca175c189906314dd039e12488b9114e22fc80a8a4f0f59034e10181fb094e039c8c9919519ca20ac069838e81cf080c25381fb0d223df400580ef02f60e3c67580d3825e0f342d88f0f2031013619c801511d6184c02684c305e1013610186130ca20132017c5ad0c2600bc56483888197034c02a40c38cc211da039c8b9118a22d445d8391118101062e091851fde177c0118cb08053436c24a40018052000430681d504610006014805b14ba01043088ffb0052032c02d8019042e243c000820b081e030a020c05b0052010424581370416103c03980c303fe48340ba825702dd030e1f881370236491c013884d0812177c14a85d880e7122c1f88073248e48340ff811a80e7009c5698423052a177a020c0290e6e1c4c2f28fab008249c426480731ee61752039c2a91ad5010638985e51f5618cc0448f730c76428a014c05b008201cc149802880e712bc7c38b1b016227e426e901280530104014805b1ee6006487780730186474c7b980c3003218446ef80e711a2259449d88970d8e107c03681010fc212146e1878f08aa05f42b1876881cf3dcc29b80c3803218441b98ddf0ca2233c4a4852f12a2224c4ab8939011a1b044c986cf0e5a030c53a83ff07f613a4739822b1b4e3352061c89303de11fc0d68a9b02fa15bc2af894a80e718446098551200a369c0bd864f08d2039c23340418c0200a42fc80290bf60584020802900b63dcc0c1807301ea030a0cdc4c31ce103d629b88d112760c842648dfb0d961b344ac8c551249030e4a883c5033501ce06185fd00e60f142178c9b0a6e2344146896080e707fc21783c5062217045d3807309b231244358b6b0d6a03d42c740c3885e0f14297895112460d1c1e289230d9a252436088cf203a077484e87cb0f8a16ec2de87af12a6030c188824509b2312452b81b083bb0f140ff84af0c6a18dc370895307d20c442e091b910da01cc6248fad0b1e06c637d8b6a8337248c36688cf1eaa428c3dc863503ba101c36f8dcd203a252c2b3866883070584020802900b60f341a983e318aa118c108838b0b8204bc43c8b6b051235520b0c0290bf61f3407e871d12c9047e70792190876104c2ae40fd8e3a36da000d2710c66223c08e80fd0001017629b862a808343bc014c05b00520a4c3088ffb0ca20eb4537839d0bca10b4020805d003218445798ffb075a29bc2f292710c66223c0368fab0d8e1b043dd86b90d9e1cb428781f716a5010631986111ff60a7c3338c830c8a239c1538b728053010402d8029118e23f419088f111f2047c60b88e5008a13244418bc900da1f0c3e2874b0f0e1ebc16a848302c60a9422a8d3711f5047e01488f100bb14fc42840298052010612e860d1652060c28640298d72016c1b7819b0052052c022842f182e291414285671c1e01744b1897d12de1b0421684f1008219cc3c989350a420d4c1f1811f0715017602e89690d9606c202ec05d02c223444ac83210d9643f20b0c42d099205841908dfb0d96264c036889882c3132446986cb09e21d8473e82fb028a236202ec93b119a15a449e86c106421b2c2788dfb21461f6c0e984c5099e18f43c8805d0a4100a60cd86b90e2617943198321040205842e082f9005208ac82087bb0d961ad48518bd906ae18d4152861883c718dc2de84808337016c1218c17008a020435c819b130a228c46e8575128e0c84264806d21fa265c539899283371ae436381b103361c744b141b191ae25f44a0832121f9066e35c86c703c6020435c86c70fa21ec43c486cf0e5a1c7446d894500da10b4124901513020cb454e819b13b60a5414b8a7b15160d841ff81b084873eac389871d0bc907de0f783fb217e16ca0f1c89d1142228c446863b024d00060368081000107862e0800f08d210aa0eecc710ded0586322852b0c6e16f463988e682ab260c112821312fd032e3088ffb0b821c3c06540fb8c9a06140dd86df1b9a0fac1f1922f096e15542cc40df8c223fec56b40cb8c223fec6d38af122d623d46aa40b788d2488202dc1dd01be25dc46a80cb163626944b98fcf0c223fec05b8839053e016c93e8b23026e1cbc4ba80b113f208ac49685bd009e404c34682a7129a18d430e81710f6e03e42c940b781be07744bb80cb163623543088ffb10720a7c16080b703c613f205bc9a512e618447fd895d085a13f44b38975134a19441d680b705e624fc23a892d08ae2dc2065c0df03ba25dc07d8fcf03c2032c47b883902aa05820f0c60b1fba075445e821b04862b041cf41d584ba480c43581f71621032e7e78973003225e447b86b90c223fec41c81e101960d4c6e9812d079e) (ReplayFast.packedGroup 6 0x1ca016c02d00020dac01a408d916e231445888bf22ba2302020cc6502a900d60168001078e00d4040800707821bf407c8003017e031c082912313ba184c2ef8041018646148c38fef083a103416292570f46224c2978c71011a2a0a063cae720e2177a05fc3c701020f04003800314722b9c1c385df21d231fc37983a1063a21dc43488711086216c21683d700da0b3c8cb8a8e806b00041e0802d000e0f1c0018b07089e04144ee8c110bbe108c309815b20da135c6ea8775023205a4208825f071d00b600083c706960db401a80b9005a08ec1e0800700060204017822b0dfa024e88380bf0d6e031c29b889701262342063c537127500b61a5836d078e000c0168ac50c2604bc60840bf817e255a061ca73087a38e409040bf8dfa224c49c9151119e023418e84e91322465c4c640b980020d2c1b6823b148e43ba049c31d09d100b68008dd51eea00b202dc3150d1900d6000906d0696065c1b6400180020f2c07880f50126016c09b80350b06042c8f68c4a806b016c049800101e200d405c80c30c1600d4078805b0002024c05c80c31fc244cc05f88ea818704dc2df82fd01fa176205fc4c901ea03c401a81ab1ff21b2c2df80bf1ee6443c3f08e7d0f52107c3c586390f860bfc7bf40bf87e20d5418440b9826e16fc04480d304722b14521825b13a21f548f489e280b703c401a80930002455402d8fdd047200bc356405b806a455404988eb0d5a03d407880350b7e000415b8c211ff200bc7f0802504720d5402d82610446062c264823f071210740638f7f1b82292405f409381e200d404980350172441488740b981ea03c401a8001184204e459f8133078602e42dc85b309aa1a0c553852903d620242d08ea3096102e609c917d017207ec77e91331842455421680e31ff2030c1f984111b820c546a591b9176e19047bf40e383f62ef41018e0124b62ab46298ea90ba2038a061d13322aa3fe42b7813d0b3a135434282db0b6246e425b8f7f018619045d7413d902a16845c283f9172504e63098133a3ba2f4a093c65f237101f613e807c81fb1f5c56240f58002004401a91d881e300d4760405f8d5e170c4358aeb004d016e2e282390bbd00d600080110069013e4e784da806b00d424c8000806b016c00080f5006a258c47e85cd002625f411e80f1058e260421285bd005e21ac12a91fb055e0a940b082b3130a146438c8934806b013c02d80f502663dcc0008013006a017c3e680fd12c224ec3648637024d03f67b980fd027232543e787af02c6284a09cc4af18aa0bda01ac04f01ea04cc7b9800100260b2402f813912c22524478895f12ca1b2431b83cb0fa20f0c01a8c010a361bc40808959049a19f209cc05b0002004c07a8133009e017c7b98a130cde440c21786c90b7a1b04257901d148a2f842c383430eba0ca202fc13d0cde14dc38e88ec809f000402d80f5026604e41f685c1047a440c02f8311085e309c197804f197a2dac1c2829881fb03f447f41398002004c09c813d91e21c744af4139800204cc7b980130cc619ba099c05b000203d4009823d01e20b1c212802f10d609548fd82af054a058409e8249027204cc35c88f082c329141c4838d05b6161c2838d5e827b25fc47f89830a321ae410941398002004c11e805b058e43a407886d10492147c33581330d72270c21688f88267000407880130a3e1b1c2d440f1846600ba02fc23d046617041f68da50df6108c02f86b5004e301407882071e9103d607a906c8207170402f40f58002004c11e805b1756290407a810312c62594478895f0d7204cc09c8960826708cc1f683c3084a225420a85108207040c0008013026614ec4b9413380b6000411e8bab148204cc29d88f712ea1ae409cc6c9086504ce11985c107da109454c40f58002004c07a896311e225744af86b90e4903d607a81038a7625da07ac6d10002004c12486c700b608f45d58a4109be03d4335851913961ea473987c307f219fa07ac05b000208cc1f683cb084a1eec013854f0a65017635c85d480b7000402d80130bca0e7408180f500b9040e3899271099216dc32240f5800208f417c405b982e43ba026cb2d0d6900be53787bb04a10006000805b005e040c0268a5d01e9040e017800100b604cc39b8ec1035604dc1fb81ff18763fe40ba8f73221e13bc07c810313ba1f843c78f930a1104ce017800100b6013407ac6c522a9032608784270a2901360008ec0805f000402d804d005e160c6ae8c6d1d822c8425e8a5f026e2a9c873402f80b60134000802f167e3b02061cf7f1fc231d422b839b11e500be02d804d00023b040178139079a0d4c1f1846306e20e0c2f6402f8002016c0268ec1005e3fac8768fe100da23ac00a83390c2613245c48f45151900be30983cd15860f8c62a84630dc20c4c017404d80023b0487691331fd61b1c02680c307ee3f7419c801511d60324069cfdd026e2ffc77d86fb189609842fb884c81870134149800122661b1c7f590ed0672005447580c301933f8403684c907ea3d144c690fc8187000402d8ec121da23ac00a833922aa01342df91330d8e034c5ff822b18ae10c406484c309a2136434087c30e96069c16b82d3221e01ac15282b70926105c06140c98bba0322069c4270d5901360008ec1009a024e09b8e5702790136000805b1d8245547f590ed009a))))) (q (q (q (ReplayFast.packedGroup 6 0x2db438f866b0c1a22aa057c5a3054e18e436388130d6e187c3e887a90d9e2f3473c87b90fda1d9c354853706360c8c70581cf075d026e1538639122e133433d86390f861f043af87b5179e491470583410d52159c2b58913075e3f7c48a405d80ba241c2e08dd7223a017448385c11bae2444007841d0d6e0b2436388190fc21e3c29b89131bde245427785430a1203e404d834d11bd026e35b86c70d9e1d9c3e886f10b460e94368881710260d1c08081d906422f2484e91b30c921314267863f17f90176363806700ba246c04385c11222107c04d878906d1021e1d282c9010e237c35c847d120e02bc444804520c102be363806709923a840ae891a810f19dc36886c700062c1c00a8339120e0fbc0ec89b121f901f669b83d11c65017602e8917099619dc23c84df1392019c48d805d1aaa10746d28917074a0b2436387bd0e4a1154177891880bb245c2658067123619dc23c80af09be01f400191cd00b901f61d286d10d8e22ac13b9081010e269a033c06700fa245a057c6c7099202bc001860d00bb237c02e8918815f174c1158677059211e44558613063e494c3e186f10e96026c83f91c905ae2444152891b00da18c409388890792315c19f846e810f22ac18f867705920fbc0ec833904e62d3203ec639054e01f415386cd08aa115c48a8d7d21ba021c48886b7179a1b3c63286a90ece159c37f83ae810f13d46df8563010e05f43f6875f0f6a0c041d7407d9b9e1ed43e18c1c80cf01f446484cb0d920c84033800311be1ae46fd406780fa019c44481f311920c8403684cb0cee1b2423c83391bf6029e4d182cb131901f603e83c711bd019e03384cb0d721b2483788c881270f1c7e4407d8cee01f2043c5670af2437436a407d923a1ae436487a90f8601f448384c9010e24640098f6d115501f648e86b90d921f3c3d780a7012616fc48c816300f9029e48e86b90d921ea43e1839b1156004c48c86370cf9024e48e86b910320c944558013047a24642ef8dd7079610744888889020202bc48d80a7012502be36486370b7a1f3c73e878d0f5e111c28486a10bcd024e48e85c1122a1b2c35c83ed083a024c48387a90fc21f0c3c582fe81270fb42138092814f0fb421181028127244429b807d8022244a039c3cb1191019e1e488de80af01141e4906080a717cc71c400d801a014c02b827102ce14744f84057941614744f74053967609fc13c8ad0801b003428e8ad5021a27ca027c8a91159011e18592e700e500ce0578cda801b059c5a040018002003400183c1000e051c94683c7005b46b40338805107e207c405804f07ae011a00dc06900ce201413d8836801b00b401980570002276405a80a30142027c04a801f0036007430d8ee10416014c1e2924f0236491c147800d0bb5015e00089d9026e028404f807d00ae09740de900f253d01f6000928d13b204dc05180a100ae09748288bd5224a19c436e852c80af17fc0004033800227640198499052600044ec8033093218449468057252a017e051801f087e019c4198829009e2d7a02bc00113b2028c308928d014219d4024c0a3003e10fc0348067106e20cc0538828806700044ec801f084200b4019804900021824414404980024a3474190bb008a012494a883b106e20cc414882d10421ffc0f1881e80930004051809f0b4215ca019c0010066276424c82930091013e6498836809300046478001251a1264051809f1d0642ec2cc8049252a1b8c1e7881f102220dc405804d8d72455a024c001014602542708611251a028433a868a806700044ec8001003e1084000928d106620dc414883b0b5620c2016c02d0792000404f802d0066001c1a584f9180639dc1e0804f0dea41d2019c34b0006000405180a1013e02547598389000e051a016cd23000300cc0168001069643242df8e77180644c42028ddb000e02e40618026806700b428b80010696000c1af836f078e0134024814b0792100c1fe814f1bc605043238137020a171410f825f0782469c0ce85df189a001c36b804f0256465c88481c5195201544ea803302524234388871708f21c043ad83a300fa0a041418a7915f602f468640498002000c1e3802d012602fc1c3800707920f041a5835f06de015c02f86e9071a0e2409f8cbf082204ac1f98dc1050e1a0c1028c9d05da231443d88bf109246e44ea81f11182012415586411e3e2c6202fc001005a0f040038221009a0f2408b834b000613cc7578c4d00bd024e0018092817f00040168003009a0f04003861317fe088441e829b0e11024e11d805f080901361a5800306da08ec02f812c805b00b42df80010696024c7ee902d04761f643058ae5000e39dc4f28af90ed61c0c02683c1001a44248f482630b6614e2049c001000e00b4000834b017e39dc04980c38b7e0d2c11d83c10285024e0008093017e0d2c0ad8c8506d6000c5ff40bf80020d2c01680930a4609842df8e7701d21cec6b840b987922cba049c001000e02e4000834b06da08ec1e0802d0b7e024c3818a1f09ed024e05c802d00020d2c1b685bf0d6a07f41e0892b04761eec11583c70792000c0068263009a27942ec80bf0102024a05fc34b06da0f041e485bf078e175c38680bf0f4e00f205fc34b06da1ad40fe83c107920f1c3fb8fb910ce0132039c4bb0b6900b600083c9005900d645f88c10b7a) (ReplayFast.packedGroup 6 0x11ba09ac5c1251a47140c983b9054504c6745800101d6037c2e0928d0c62373403082bb0272057c0cf81310d06377c76c88590b0a2fb409a852c8263037c098413981be1374098d013021103ae22d801908f6037e1e080eb048245ac00180fd01be344477e85b881bf116c1e080eb04821704946840501be45ac22580fd0bae0fbc532803681d717042ef85db07820f240758847019d03ae2e083c10bb64a348e58003078e16e43ba81730cca080c03b40e981d246e206fd19f1d1501261e083c5021212a4024405b87be4062024c0491d263f6c06f4049878603ac11b861100962b4c02d86b30a0613ec2ab92630fa6303c21b83bf0aa2061c53386dd0091016e3088ad31a0e218406f81950ac60efc23081ed13f2016c55840eb878612a402b8f970c2240bc35786b10b8a012c68380eb032a3f6c2b183bf08c241540f68c60820b2cc434940c182e201da02bc3c10211012e16090591ec500e609b800110ae237c4558007123e1b1c1e388c9078229941f78905063a00e448d8057054e24740258e5517b23ff402c404b936246a44d44039800222ac1e388c9063a0f0400383ef14ca0f242e0804b00721adc4d8891106721dcc8ac80c10011012e00089051112001c1f78a651156008411d834f1b4a0db413b8111230a012c48a819d03022c041398afc8073000445583c711920c741e08007103200e4007813106da04140ad88f5174611241e882be8263170435981508073001c48f83c1120a0f244448a6511921b1c40c822b06d60d9427489070ee607340258911122a00e40c08917196a244c09884ff24fe1fca09bc14b00ed044e025891480ef044c03b4133877a23ea097cfb9193a3f0c01e412d8002152a095c3e306a61baa016c00700064a340a3802c813316f43208098825314949134099854e0d2404c407180e2099204dc3d7013500162de8004824314dc06940598002471c02c8003117d046627886f880b3000402c41178d861aec48f40cb81962062089c003016d043e2fa83131691042e0008fd081db2224080891081c3000473040d3800223c41c989128197083c0fa40ad8a8e165a04ec01f01c20b4204cc3db049d020e19384af091a02c2034c68505b246e2004c06901a63e74004847508de027405684aa8013034c3498f9d01fa02f403480831e3a156c04c80090b7e277c62e80cb0c96180a065c4710972181a004c099010603f405e8f1d1f3a034c03480091fb61fdc0138b110766086406582350f7d002604c8e59010603f405e8f1d01a601a43458cc909723af433a85d91a2e2fec6648e3502160f54920819101da02c406b838f02e22a940048a3282170b8c11d8a4a821300047e4409981a6176c75e868a810702640418f351be902667ce86af0b8242542af40838ab2218c04180d319921a2c75e82e30da601a42ec840b13d2042c04c810d09360b9419b83cd1622070c0848df4821b21841df410b85c612dc05e806913f2006407a40fd81a601a4349868b199212e475e85d90bb63b5c08180fd093616e2081c55903f216d207ec2e30b6a157c61882370fa503d61e6821b077d03c60fe89e881d338d434640d381a6038e7ec9055208d034e2568d551dae17046fa8df1081601a400b8da4817b061405e840b08321764063c6110187000405fc0071f9102f6238909509721b9205cc3c9078e402a05bc001222102d6089810f00ed02be46088bf18ea319a043c0010291017602e86110792332a03ec1ff079201de000906080cf35946b6868a80bb0f1410c82bf1c6a4a8c8c8404b895201dc02e89170096247403384690e4234dc21c8021015e02da03bc06700ba245c1e18011122614d4499891080cf012c48e83c500ce0f2c0e540678096006448e405d809624741708067078a072c00c404b8cee11a42e080b500ba012c2ef8077078a01f202ec0b500ba22241e2808680bb109c02e911c816b19dc05a888901720f14234807703c102e633b80b511120f1448286cd000e237c35c87210c6a206421181032146232205ac05d016a13d488e40b5834211a405a8d371bb2372c0f386250b4e4a9c35a40b5800e237c2348dd902fa18bc1528da3120a063c37040af89ea13ec4888535122501760578469247e017448e40af834214f403385c1012706340b5406788d2135c17084911eea375202ec093119202bc03389150782001c48f867700060ce446483210b8e20644828ba703b20fbc02e87f713623eec1a88f83122502be04981a1079a171c40c8fc9176618344888ffb15a6274415840938026024a04dc6b90d9a18e434f8db90fb61fb465186db0a921d42043c9050792237c35c891f03b21b3404385670f521f6c3f68ca30db634b431a8639054a46e448d40878792237c35c86cd010e24443ed8ca30ea205f470382b0810f237c35c86cd1e6a05f41664067800e019c48f805707822412033c0030cee0b2419c83c9111222ac18f800707820fbc0ec8067120e02040368a8880cf2414164891f0cee11a403e805c80af246c15386390d8e019c48380af00ae244435b83330c3d015e05a891b015e18e4153809b00ce241c1d282c900ae021c0449191007a1154606861f135a1a5c2208f8c816b246c05a809a815f026c0338907084e02bc48840b5923602bc48882a70c7219dc1d282c90da21b1c0338087120e464421389ab16de)) (q (ReplayFast.packedGroup 6 0x7b408683cc805b1f5c0ba8076802f00343088ffb0006002c2c285810b06006424c804b002e404c34684dd005a02c432b8035081e066402d847a806b003400b90130052160426e86110d1a00b42c280b10cae18d400585831ff6000c2b38059022e01dc0178f73006a432c05040359ee63192016c0290b060064005800d0932005c8098f450c2242a40464017801a184400580290b06006424c85810b0a42a44fc808f011900360068017005a159c00d80b70212001c077803500a61a4c0f58aa6806b0424003800120b600a4005860b0069014e86d8ce30ff1005e014800b005a004400b85830ace014c0844017a05a16fc7ee860b005201546ee83ad002d01562df84291bbe423462b9169013900b6006800b005242a402a8583003225b40328057005a20cc41f8821106e204435c80aa805b0f04016405780c6182c04640558146027c06185a080a70d7c01ac069007100c67fa868a8053375400dc0290062175c00d807917c5006e018861100523bf4305800b006a135426e86890d06000405b8fc9017e3d2c0fd82410782006c8c883ef062d00d60188611018600c43088109006a00c43058691001613ac1e084110c2200a40878efd0bae0d940298445036a013e000804e80a7014c7168f2c806b16c40188611018600d4018861100523bf430582e32326330c2e980190b42402c02a83cd06ca0dac1fe817702521ad202ac685078204d201ac035006218440148efd05c646b42be80192016015c1e681fd06d60dfc2b1403580621844014800b1dfa0b94171919308e2468c6ca802306d60f241e080b90ef2021a018c029006216bc24d869305c601548d64031801640042d880e3006200d403880d900fa00a403c800b011a08f41e389d8811b202c3ff88371042110c41640718b6200d401484d503521a34171881d232a015600180e0806b000403b81fb03fe002c80085b10062135401480350dca1a345158bfb05c601548d6807104760dac1e0802f011a008c613902d0451023611d802f06be1fdc0a4814d00c20232038c0f5231a066202ac0031cc227e201ac07703fe002c80085b1006207ec07e81a9005200d400180551cc225aa02ac029001606a480080fd0b6200c403b81ff03f600d47fd80030d0e482c150816d0196002c02c81fb200224240178f73014203c41c9891b122a0ef4483403592b61a1c31a805500e238bc45588c1100a31d44b5890915b200d47ca81690022377407a83c1011900c62cf8102805300a4018800700ee0f040ff800306be00e47ee805903f6002c26b85af02660f1c3118d7b005a02bc2ed86b10b8617140ad836c815f3d140e090990d060e5c46088c502fe02ac320899a805300c40018077000e0f040ff835f007207ec7ee800b0b620f1c0148a53072e0232014c567001601a422f802880d30e5c05788c4807716f418785e6806300ec7ee8031019e04f4005806901d6126a09ec031026904e635d86c112c9033e018807703f6080c01d85670b0615f40678135967a0422067cfdd001618d44848e8900b220dc410882d075620a201dc5b1006301dc0fd820303fe16bc01d84d51fba002c37186df148a208c6c68683042a00c201dc00b09ae16bc01d859f019d04ce7ec9055020b170c2ef410381c6166a078c0df11fd039e000891e807701dc0ff803b03f6135c07380cf89ce0422050c8e511fe04cc479403b801601dc10181fb09ae13542d78fdd00b207fc01d80a101e23f4c06788e511fe23cc47d83bd08ae16f43208f73138e0e44163842512b60364478810d08f503c62d784d509ae2ddc53e855e819f135c06780df8002432a067c0cf07260346000891a819f1ae402c9099015603160008fe2815719042de86bb077a39cc5e683cf07ae40fc1529019125100ee4f3803b016215844088837104220b4385883e80d30284051867480174a3400584d700d202ac00584d70b82033c7bc80c4819f01a406b800b0b82135c8e5928d1862000c81c8611167a06fc21184ab020a0f340ef81db0c4e0432062c00b0b82031416d8a9680d33754005c00b01be184402a80d1161101861cb8038806f1844006c3c70211002e2e0806923c64a340068103006e06a441a800b237100de00680df020606a42d886831b9a00dc4f381fb00ed00de0348e8b01be184408185b10d0646e4681800d00c217048f1843d057603c40678131006d03c675191b90576459c754842901e1040e0068069251a16bc055c69102f601da006c0df00d216cc2dc8683001a07b4081400d80d23a2c06f86110b721a0c8dc8e5b1b9a13742d980610b82478c21e928d017a02ac236857f01623a8c15c80f10bae10a40178df118fe09d40a9800d10d103c62e0928d0bbe03c466540ab8d0637348dc85c1019e11bc2d085df01560b7461283c11fe104c60008a64820717048f191b90e2a208a06fc5c11b4a03f43188dff1f360ed435a81a51bbd01a606f806901d7184408440df80d2000c2e083c702e501a607e923f1b9a1a146d28bfb0d0e193c03085c10bb2346c3df40618b824a3406f80eb026201a46e680610c9e1a143438ed913f2221403b40698b8204c48d080eb251a01a48e2819317220f0c08189f9067501a609880eb01be170403484d50e86193c59e919280d317042378ed71fe23e7403485de826303ac06f85c123c604c409c81352042) (ReplayFast.packedGroup 6 0x66068801881170ad40db407588d21f4c073808b00ea12ca07ec55d009503ee79a804a81070c9c24684af085e1954041408d811a230a066c349019903de000902881eb1ae43ed40f39e7a012a077c00300690096217804a803f009400f802e81d704948de40e985be01da073c57f03222b3a064c63911f5015e3808056807b18d431d80c8801b0f0c00684270079012e0258003017222ea071c937126a18e449840d781ae082205fc0bf006503763148dd7084e184c11b8a55162102de2de80b6816721b409d89f68133001c090407d800e04b201bc1131235002600480370165019e3098d8080bf1b8c25f86e08063042400580590006001c46288ab07b200c400c803700fa229402f88bb07820fbc4588099118217041738ca702fe02045488add14e1017e001887b000e231445e80a9078222c2018c3c70006019c2e092a5006218d46aa841d000e00d402f800b000202e4455887b00fa22941ec8fa10fda1fd43c3877108020c6434984c3090e331c56d88b480cf019c35b800100b2001c01a80b91182408c455406780023d341138001000e016408b83ad0782019c1f78a6506fa26fc8f5815481b3126408440d187960252058c0bd0162242434683070dc102860f383be806300c434640958012001c050805d24fa468c6c480090016017400080a1000e49f48d180d1012a20b440c88371062204441084e1072a115c26388050c222eea068c05d0002269406c80dd018618447fd816501a20cd434980d505390376212810481b301742798007043a03648c68c57130e0b0c03b40d9934a00043088165075a034419a869301aa2162068d27d16ea165405881e922da1b7a05ec659155e359a050c089084e0284247850d09a6002c35784f51b021a0c54986e08143001c21380090a1a13d49318d6723490176005800700ab00cc021c53b01a50026004800722163fc4326800b0086109c8ff80fb00aa03742f840558376442c05e8d99061a3cd40508d488087001c0dd85c12072332c2ef40098b82001c004903902110026946864d000e442c7f881bb0b820364071805d0bae332c588877f023a3d7c02191b501a203946ec805513f20a440bc81df0011038e6d3810881b3001c8858ff10186193488585c1251a18446d39039167a034402191b51622122425686ab13f207a400440d1a0722fac59e40cf800e042a065cc27211a0d7202bc0570e09028e0058612808f132c73887d1014618d43a6822b008d03269368058817f133447140b9872e0e6c1378038816f0d1c07b40b38c9a010a057c8a1113e18e445140ab81e60832051c4cb001e10743de81451cf902860dd910b076202f204fc6b70d9d0276472888300da231a006cff10019015e04e8393101e000c02b8802813b000440b408d800604b2043c007006501fe11e810880fb21ec0f988bc80f743741ee896480f320742c540719842032417a84271c0204ba034c58918fa409a031c56b212d01861ed908280bf001c00c405b8002222202bc39b00c100360068ade80ab12dc1bc405380021f22028d0bb1585012e00090c68093000488f4047a3720a945e0404381d2369201dce0d1d0900ce0008376805b1ae43f0402b825a0d7c0018061118500a6019922a8047117400dc0011209005e02188fc801b01245f7400b803600341ba80230c161844005802b002d002e006801b001615e42d9400b8046182c3088047005214bc35b81090016008c3058059078210b424b4029804600a4025800b001a182c02c803b023e184402883c7078201fc883805300aa00b4509405591ba08940368a83063a46a4545402d8b7a04e484c8641005a179c63881a70f59014e4a18939128e4574490405181d6008a023c00d0046182c02c8611008e10b45dc805114a60e844344051873623c2023c0230c22011c02883c7226501460058023008e00a44a38611118a0034025860b00b200ec08f807f11ba01b453f824701cd011e0058029001a012c011860b00b200ec08f8611008e250c460805100fe23640368a7f048e0342028c04b001a00a40058590808f008c3058059027216f432085e70f621fc43d687b5001a00ac587403b8272227c4518897202a1eb43da85371fee224c22a875304b100ae00686af0a0213d40148fef001a13d40258029007600ac174808080770dac3bf402b8046175c359801b001a13ec02384f5009616cc2dc8d851a22068c03d4023801a00a4028803b0ac6341c025802b004a008c2e192210bb20edc4f2402b801a00a4028803b0ac6341c025802b000612640598ffb004d00ae00d800d007635f401480510aba00040298bf1005601da029c01b0b7100ee7ce803a8097012c00c405189ea377a025c00d001600a439183c5003606e42be8e8709aa1bb40c4403b8052006c00590951fb216d201ac8c500020142016c6bb0c8200ea00bc00104d10036006801b0b6500360068611001600a48548017005a00d424c858902ca02040259013011a2022025c00d0052002c8548017005a00d424c86110102161c2c4808d13f100d62c4861102ca1ce400d800b078a0f2c2dc805f101100b600c8017001a184402580350059012e02980a30b4100b63088ffb001600a424c804b0006006c0f381ed03d60f341df86b1005a176201ac00d0c223fec00584990096005c001801b075a16e4671809f03ce))) (q (q (ReplayFast.packedGroup 6 0x202a041c1130d72311a034c0e507820452018c0110062000c03b8c3b079900c6051803118060d9c23d40318002398c07289dd0bb6184c7ee803080cf232411688aa80430d8c05c83451155005e1af812c800b231c1d28067025a1b3440880050ace005c7b986df0dc618d418a80850166066c0344017800a159c46383a500ce204474888f1002e2e9c1c085c101ba0f3200bc12d01ce020c02c86c1085a005c14585bd2035001600280590042020e5d9810e8043231c1d28067000a016401286cd10223dcc067811d08aa12d407383cd01061b3c46f87671e09001646383a500ce04b40108f73023e039c2608004823f00940678f73118e1b3408e84550a26373208ec2fb004900862f188c7074a00840334079910602142b380788237020435c8001025a00cc01f839301ee07cc02380bd0642262c50d898e803b000c00e4119a39a221c02c41138782204206ac0d50d69025e25c809680c71b2c2b58c3f00c6446422a84a2808f232448e8047122d033e27780ce808f011c48340fd920e046449d40f39b9a039a075c0b9118a000c07840e98456473205ec8c900da241a054c12d09922392051cc3b00ed0286068850e811b24345c68978806302e4018408581ae231c04280a3025a02a43678771011a028464c40a98d8e1b2c01288fe8147002c04240a183de16ca046c3cf0002237c1ec86e311fd02164418033010a2384075811301421f6c818879501f202e4051808d001223fc054856b1cce074c25288ec815302a407480fc815302f41d940a381d6035c04288e10226028405488c68143204436586c911f603cc05e80a301fa1abc05082bd0c61044e441803301ae231c47290330e521cb437886cf0d8e23fc0048531025903ae01980d7118e05f407586c70d961b2447f88fb001204b419080f311ca0274265810d80be26dc7a2898e81e702f406140eb82fa03ac074804a81d7035c463803301d602a409640eb8f521fb400488ff0ad601d67ad8074810b220c06b88c7074a1b346dc86cf0ede1fb4396876701d623fc00088df178e3e841528085098103ae36683a5006607cc0048067025a239464c8321060a0e9c81940e9812603aa06cc37b012d035e1e188e10d9a009c07486cf0ece00cc06c80d701e64752075c0d10b49035e1e188e11106060406b40e9804e0f0c47086cd110600940c086cf0ece035a06cc3c311c21b34367876702fa035e481807481ab151c28240c78a8e11ca025c55f0095030e2b0804a8183158c02540bd88d2012a05bc46b009502c62bf804a815715e402540a3832a012a050c5010095024e27d804a803f007c075408b8d6e0cf203cc1f3235500ee22b856f0075009e1e188e111fe1b1c0138f7300f2002c09687a907ae1fb47b8805900260422013c02700f30284019402780f213d408e88ff00f2004447886bd11c20f5c01388e5001604b440884c904a601dc01786ef0c6a127203cc8e1009602dc47f402791fe009c07380d9025a1b1c03c8f730f521fb484f807480f3204460f4027804e002c05140278b820f2c47f83c3004e00cc03c853b009623c4234808b012632440558d04804f0f2c40883c311c2170444188ff004e02c402540a38066028c83b40b78796220c058c3d710ba0044478402788d2024c2328a01004d028e29d808911e1028600891d480cf028c05080b110223dcc2e080e900cd02c609688e10d9a02a601987a90f86417a051c0a124d60a9409688e10d9a00cc266832120be37ec3e18f730e96028a050c0a1025a039c31b80590592130447086cd01523dcc3ed8ca3016102a609682c90982238405480b1978e01d2054c7630e9a028e6038bc081430b2426080e7025a23843668033099a39f433d869707761f0a04ad1cd00b101060058009126e0d7c35c82930ada334c124804080f301d41e58883078602a447040758002237a02fc009195e001c441809d03e6023c06b84e514ed017635c809d1329016e1af810a80a7000c0294051910600fe1c9805a804f022c03a8026804301dc0288c1b0145007605c88b08013031c00e8001001100761e1805d003a1ac4061869323e2002c02e83c5017a1a4c0108a8500f10086061805d0d260cd4010801d06b60f14003803f01822e0473080b0807f001c04a811a803b030c02e8399003a0c0c0108007017a1a4c730833513f200fc1f380a0803b017434980c3003a0f940058007066a00fc2ca8054807f1b7c37183e71211008602e8399021a2c6c94a83e306a63f5c02f83e10d2627e405b802108c630ac091803f0aae04aa05bc3e300be01741cc8fd707c24a5434989f916360434133846280bb000402e810d02260f941368359016e0f9c6118122816f0434136801d04d619b495980b080bb02dc52c805c816f0f9406a811f01b602da08fc11f157e002c09240d58016047c55f80d5024b242489e86de823f4a540038e60816f0a840614009816e0024073411d816a143a066c0f7118d02de08f811d021a01642de8615000e02547b980b711be231c26080cc816f025407b810d00b2001c7b980b6823f001c427411d8932030a08bc347068a2412089c10d178a44042e7826c821f02e4453410d81860434198800700160254024410d8ca61a3430780c2820b15040854103817222da073c001123602e41c988c1000623ea064c8ff019204b2068c4f50095) (ReplayFast.packedGroup 6 0xa60188025003608ac01a802904561ae41af86fd0f521f0c07881090232033201ac01b0d7200c41e186fd0f521fb41af80df000204245328f71012900c6012801d00361ae400a8615002600041c980ed006e1b2c3e7878d23ea1074018822b001d00c600e801b0d72005430a800100260e4c01b86cb0f9e1d5c07680230786006c012802986be005c090402580b6006e044801b000e000c35b8015004a1bf43678767017200e446288b124de0ea40238bc6804b0f0400dc6b7003a02142b380310d6e007406b804900260014470806523a5005600a8007021600540038f7300360094014401b81320056021801d0092005401a801b00a6220a00dc049003a010c00a803501ce1adc00d863901de032200dc01b01de23fa00dd0930fda3e8400d86c90d9e1d9c84987ed07ae1a7c8f586db08aa1a8c2b391b302fa060406140358d6e039c36486cf0ece424c3f6803501be18e435b86c921261fb4098810106be1adc3f0878f23d63dc435080590a1210744208108806b039c451888b015e0f5c3a8809b0d3e1b6c0be845500d1005600a804301ce00d435b83c321261fb400b91031f420f0c00b85370002244a01ac00301ce18e4078401581ce005431c8034802b012402186b701ce0f0c84987c3002a19f2021c07502150076000801c800b001c002401d878a00741af80430215011e152845300b1010e024801d06be04b400e811700c2015c53283cb0d9a1ae41c9891f11920c841cd8d3b1156039c22887a90fb61f4409b87070eae1fb43ca8ca30e9a43fc8d98059038e010c23c803701d2018c398802280870184024801d06be045c02b8a6507960e4c48f86b90d9a232469d87db194646cc0be9113054a1ea43f690ff00b2039c021807b008e34dc09380d8808f024c02580ab008d010e36686b9013e47ac3b38635008634b202bc01d0092149c00e86b900c21b343e8874d0fb61ecc02b83cb072623241538bc104560b24145809500cd015e00e86b90d9a1f443a687db19461ea43e1801308f206840738393102601e41528da31a5a07441e9807307962324190822f1ea62f2485180bb00de127c02b4073978201ca03cc6cd0d720f2c464851323710186893801d80c20f1400e88e080c30f241e588df009204b47b986cd0fb6328c5e382a50f521fb41d284c100f203ac01e806080f30014009404980f2002c2a08049006501e6024810a80bf040401f404980060d7c00480b9007222dc46286bf07b21adc36383c7114a027c3b391eb0c6a01244588017220d0126782924901ce010e15291b88053001c02440258012009463686cb14ba35d431a8e7f1075004e003801300520044021404d801e039a014c007020a004e0048007025a013403c8087000e03141e58025000e017c0738457011e016419380c7002616fc36687d100fe1e242ef841d099242da009c0130012001c35c90f3136602a401489c4811f009422b800700be1b3431b8e9b0f723d543e888830d32075a03ec32524a5013603c80070066001c066808f01ce009402f82a7000e3d5402687b9079e01f45ed80c4811f009402f83a5000e039c47284c108ae18840c0888300ee009400381ff008a3dcc06791ef17c901f631a86e080f3021c0038079021217049468025000e01dc000805f074a297406683ed00fa00bc37788810bde32f40ac407d800e487461380cb01a901e69468087000e01dc164807902162974090407980be0e9400380450799017e003808f004a00cc03e80c101ca028c1e2805f0fa21d343f0872b00f202cc07b803f00da037202fc0e5078a028c00386b900be220a047c08f000e02f40538882817b023c01f80a7878a0392047c001011d01e60048007025a01e4472405f8b46068400480070d72231c096809d017e0c840f9805f014d023e00380a30342039400b80c1001202f4463812d11ca23c404e832109e203fc05480db011e3d144da40db8012001c4c6805d01b635dc0f284e281ff001c004812d0642068404283050ace0a9417d8be508aa03fa05ec0a30182002435c8393120e232405e891d064200b4182878b054a36b422a845701ff34dc07340e5800e024206ec32120563e42060c00701221b2c01283c50146002400380c1118e04b404e8033017e0c8408640c18d92039c3658025078a028c0048007023501f6004807c8167001c06240a3800e0f0c048c8e10002449a010c6b90d9e1d640008020802f0f1400b408991da01d60018102802f005c0058074810701b444d40758022000488e839300c9005e03a801700c901d6000806501ee01d4032835f01e20044032835f0d7211443ab839301fe020c0338020810724441af80ff0d721b1c3e886f108a21e343ab811904563fa42268bc880eb0194008807506be012203ac39310322972034c567018501961e0801111da3dcc04280650b061504019406580223dcc042856711da00c647f86c7034e1fb403a40119bba01dc6b58425020e0444008800100623984588403182220422008c011006201dc0888d6b23da055c0848425239a45c2018c0110c863aba008c031078a00c46b5842500224a342e088611d5d004601880690112039407380830b8a27740328010810700c46b5842509e6020c03280908107039c018806901120394279905300231b246b5842509e61f1c47a88210ffe030422b80830022)) (q (ReplayFast.packedGroup 5 0x22e2003c001078e0032001c0010796000400a80031842004c4a3400388f2004c00140018002001c012400580e201da000c00d0016000400284c90055001600480c480030024062800100520012000c00100a10016066800d00160014190802a800b0014004800d001600040408019001e00aa00cc995131a28dc5cd400f8d8e3a7c2748e71083a08ac31c804c801b008c00a400580120012000c0150002028405a80148013005400080d12089001600980f080030024009800d0d960054008800100b204e4002800f0d7203d43e887950de200644b189851f7a15bc63284550c6a373428f401980b2004c4438bc90992251a007c015002223c447f812d0ade15c2002c0150022034c00283c500120034000800f018a005400880130016023405680590032413c07340198016016400a8011065a02042168a9b0a76020a007c013001600c2000c009001a004c00286cb002a004400088f111ca23fc2b7800f025a0c8401d80e7078a02a404e80811bf626344cc805d195e2622007c015002223c447f856f0016182c00c80ad139a0212000c009001a005400880d30d961ae43e886f10026005400880010ade02344a3800b17622612000c4f10d961ae43e886f101ea1e545e787cf00260bec22a8001213a3d3c4c28947247e0072000c4550d96005400886351b9a039c7428617000203f2006c013002a004446888c7119a237427886b90ade1af463282fb17ca18d422a80f2801300140068009019900361e28015084e1b2c60d800d001e08ac087802101f21452004c02d00561bc400a8427001208ac2e4800f00b20294073402d8d961f4435c80150172306c4534009864200543a686f105ae2f2403584c3237d00160668035002a004404880050012002c4b288ff011a006427886b917a2228a002c03501e202440098005005a11547aa86f1006e04b2016c0050122005400880d30d9600b43ce84f11786154c0c08033007d00de00a869b185100d600a80110da200d449288e10d7a13c42b786b918ca0bec36c863508aa29946e6804101c500d600a801101a60f5c42e8ab90d72220c29d8033802a01dc02280328007000c07840318a7625e2014c06d019900961e480028047004402a401d97ca039a00dc6bd186e159c2b780fa8007005403b80b900060f0408888c51162013c0508015002222e442e887a800b004c0048007000a238200bc0590a32390a00ac0490056007400d86b9004a00c4014801507861bf436783930eb2017c0114015805200c4012801d00361ae41af80150c2a00041c9803f01e2033407686c708a20c84274875717b2241c01182a5006e005c01e808b01a5) (q (ReplayFast.packedGroup 2 0x1bbc15a8631012e02dc0508573036602c417589892342209c2dc4005802a00040708c1e8007005400280070002000c36880270d720f0c00586c70f521f0c00489351242038c74a400980061b440008007004e1ae436387db19461ea43f687c30016005400883d700fe1d4400b817d239a006c49d896300fa) (ReplayFast.packedGroup 0 0x41e380010796001400a80010006170400380e10016007c03b802f0472)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30882 : (runProg 6 (evenMask 217) (s30882,get4 s30882 0) p30882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 39] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 33] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h64 h66 h94 h96 h100 h114 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s30882 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4124,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z799,Z6782,Z799,Z799⟩,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z2660 u123 123)⟩,⟨⟨(R Z298 u66 66),Z4947,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u28 Z984 28),Z6965,(R u28 Z984 28),(R u28 Z984 28)⟩,(R (R Z1945 u46 46) u54 54),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨Z459,Z5421,Z459,Z459⟩,⟨(R u7 Z1149 7),Z7323,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2126 121),Z3373⟩,⟨⟨Z609,(R (R Z5869 u60 60) u124 124),Z609,Z609⟩,⟨Z1378,Z7707,Z1378,Z1378⟩,Z2432,Z3665⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4548 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z6831,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1743,(R Z2744 u54 54)⟩,⟨⟨(R u71 Z325 71),(R (R Z5054 u60 60) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1021 u92 92),(R Z7025 u52 52),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u7 Z1990 7),(R u57 Z2940 57)⟩,⟨⟨Z499,(R (R Z5540 u60 60) u124 124),Z499,Z499⟩,⟨(R u32 Z1197 32),Z7423,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2215,Z3447⟩,⟨⟨Z652,Z6265,Z652,Z652⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7798,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,Z2453,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4746,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u114 Z908 114),(R Z6876 u52 52),(R u114 Z908 114),(R u114 Z908 114)⟩,(R u36 Z1819 36),Z2836⟩,⟨⟨(R u7 Z341 7),(R (R Z5188 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1072,(R Z7116 u52 52),Z1072,Z1072⟩,Z2024,(R u57 Z3032 57)⟩,⟨⟨Z540,(R (R Z5745 u60 60) u124 124),Z540,Z540⟩,⟨(R Z1234 u96 96),Z7515,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u44 (R u36 Z2253 36) 44),Z3505⟩,⟨⟨(R u94 Z695 94),Z6597,(R u94 Z695 94),(R u94 Z695 94)⟩,(R u126 (R u94 Z1533 94) 126),(R u121 (R u114 Z2538 114) 121),Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4860,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z958,Z6903,Z958,Z958⟩,Z1899,Z2864⟩,⟨⟨(R u1 Z389 1),(R (R Z5338 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1110 94),Z7239,(R u94 Z1110 94),(R u94 Z1110 94)⟩,(R Z2078 u100 100),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u28 Z563 28),(R (R Z5812 u60 60) u124 124),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1302 28),Z7613,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2345 u110 110) u125 125),Z3593⟩,⟨⟨(R u71 Z740 71),Z6733,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1591,(R (R (R u114 Z2612 114) u118 118) u122 122),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4246 u60 60) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z808 u96 96),Z6798,(R Z808 u96 96),(R Z808 u96 96)⟩,(R u65 Z1689 65),(R Z2665 u123 123)⟩,⟨⟨(R u7 Z306 7),(R (R Z4964 u60 60) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1000,Z6983,Z1000,Z1000⟩,Z1951,Z2923⟩,⟨⟨Z473,Z5464,Z473,Z473⟩,⟨(R u71 Z1165 71),(R Z7351 u52 52),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2161 u46 46),Z3386⟩,⟨⟨Z629,Z6031,Z629,Z629⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z7725 u52 52),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,Z2437,Z3675⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4616 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,(R Z6837 u52 52),Z859,Z859⟩,(R (R Z1760 u66 66) u100 100),Z2764⟩,⟨⟨(R u71 Z329 71),Z5088,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1044,Z7047,Z1044,Z1044⟩,(R u7 Z1996 7),(R u57 Z2946 57)⟩,⟨⟨Z518,(R (R Z5564 u60 60) u124 124),Z518,Z518⟩,⟨Z1209,Z7443,Z1209,Z1209⟩,Z2233,Z3455⟩,⟨⟨Z663,Z6457,Z663,Z663⟩,⟨(R Z1469 u30 30),Z7811,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2463,Z3763⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z4766 u60 60) u124 124),(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z938,Z6887,Z938,Z938⟩,(R u36 Z1825 36),Z2851⟩,⟨⟨(R u71 Z361 71),(R (R Z5220 u60 60) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1076,Z7145,Z1076,Z1076⟩,(R u36 Z2042 36),(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z545,(R (R Z5759 u60 60) u124 124),Z545,Z545⟩,⟨(R u57 Z1248 57),Z7545,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2310,Z3527⟩,⟨⟨(R u7 Z710 7),(R Z6681 u52 52),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u126 (R u94 Z1545 94) 126),(R u121 Z2547 121),Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4874 u60 60) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z967,Z6921,Z967,Z967⟩,Z1905,Z2869⟩,⟨⟨(R u65 Z421 65),Z5375,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u94 Z1119 94),Z7260,(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R Z2082 u100 100),Z3318⟩,⟨⟨Z573,(R (R Z5830 u60 60) u124 124),Z573,Z573⟩,⟨Z1322,(R Z7658 u52 52),Z1322,Z1322⟩,Z2402,Z3610⟩,⟨⟨(R u71 Z748 71),Z6743,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1597,(R Z2635 u52 52),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4308 u60 60) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z6807,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u65 Z1698 65),(R u114 Z2705 114)⟩,⟨⟨(R u7 Z316 7),Z5016,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1008,Z7004,Z1008,Z1008⟩,(R (R Z1974 u110 110) u118 118),(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z482,(R (R Z5471 u60 60) u124 124),Z482,Z482⟩,⟨(R u71 Z1172 71),Z7378,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2186 u108 108) u122 122),Z3424⟩,⟨⟨Z638,Z6065,Z638,Z638⟩,⟨(R Z1393 u123 123),Z7777,(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2443,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4668 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z888 u50 50),Z6851,(R Z888 u50 50),(R Z888 u50 50)⟩,Z1802,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z333 71),(R (R Z5113 u60 60) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1053,Z7057,Z1053,Z1053⟩,(R u71 Z2012 71),(R u121 Z2962 121)⟩,⟨⟨Z523,(R (R Z5582 u60 60) u124 124),Z523,Z523⟩,⟨Z1221,Z7460,Z1221,Z1221⟩,(R (R Z2240 u108 108) u123 123),Z3470⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6497,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1475 94),Z7824,(R u94 Z1475 94),(R u94 Z1475 94)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3789⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4797 u60 60) u124 124),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z943,Z6892,Z943,Z943⟩,(R u44 (R u36 Z1833 36) 44),Z2855⟩,⟨⟨(R u71 Z365 71),(R (R Z5283 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1088,Z7202,Z1088,Z1088⟩,Z2058,Z3211⟩,⟨⟨(R u28 Z552 28),(R (R Z5781 u60 60) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1271 121),Z7582,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2319 u46 46),Z3545⟩,⟨⟨(R u7 Z719 7),Z6715,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u32 Z1554 32),(R u114 Z2589 114),Z3841⟩⟩,⟨⟨⟨Z270,(R (R Z4896 u60 60) u124 124),Z270,Z270⟩,⟨Z971,Z6937,Z971,Z971⟩,Z1920,Z2875⟩,⟨⟨(R u65 Z428 65),(R (R Z5388 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1135 7),Z7273,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2095 57),Z3335⟩,⟨⟨(R Z593 u92 92),(R (R Z5837 u60 60) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1342 28),Z7667,(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2423,Z3619⟩,⟨⟨(R u32 Z770 32),Z6751,(R u32 Z770 32),(R u32 Z770 32)⟩,(R Z1602 u96 96),Z2643,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4364 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z6813,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u65 Z1704 65),Z2735⟩,⟨⟨(R u71 Z320 71),(R (R Z5034 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1017 u92 92),Z7017,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R u7 Z1981 7),(R u57 Z2936 57)⟩,⟨⟨(R Z490 u66 66),(R (R Z5501 u60 60) u124 124),(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1182,Z7410,Z1182,Z1182⟩,(R u44 Z2194 44),Z3430⟩,⟨⟨Z647,Z6089,Z647,Z647⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7788,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,Z2449,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4721 u60 60) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 Z897 114),Z6858,(R u114 Z897 114),(R u114 Z897 114)⟩,(R Z1814 u100 100),Z2827⟩,⟨⟨(R u7 Z337 7),(R (R Z5163 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1062,(R Z7066 u52 52),Z1062,Z1062⟩,(R u71 Z2019 71),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z531,(R (R Z5715 u60 60) u124 124),Z531,Z531⟩,⟨(R Z1230 u96 96),Z7490,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u44 Z2246 44),Z3498⟩,⟨⟨(R u94 Z686 94),Z6521,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u94 Z1481 94),(R Z7832 u52 52),(R u94 Z1481 94),(R u94 Z1481 94)⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),Z3806⟩⟩,⟨⟨⟨Z194,Z4812,Z194,Z194⟩,⟨Z948,Z6896,Z948,Z948⟩,Z1894,Z2859⟩,⟨⟨(R u71 Z369 71),(R (R Z5308 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1103,Z7221,Z1103,Z1103⟩,Z2071,(R Z3234 u64 64)⟩,⟨⟨(R u44 (R u28 Z556 28) 44),(R (R Z5794 u60 60) u124 124),(R u44 (R u28 Z556 28) 44),(R u44 (R u28 Z556 28) 44)⟩,⟨(R u121 Z1279 121),(R Z7603 u52 52),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2336,Z3570⟩,⟨⟨(R u7 Z725 7),Z6720,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u32 Z1560 32),(R (R (R u114 Z2607 114) u118 118) u122 122),Z3868⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4907,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z976,Z6948,Z976,Z976⟩,Z1924,Z2888⟩,⟨⟨Z440,(R (R Z5410 u60 60) u124 124),Z440,Z440⟩,⟨(R u7 Z1143 7),Z7300,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2119 121),Z3353⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R (R Z5852 u60 60) u124 124),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u28 Z1349 28),Z7681,(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2428,Z3647⟩,⟨⟨Z788,Z6768,Z788,Z788⟩,(R u32 (R u28 Z1611 28) 32),Z2651,(R (R Z4042 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4183 u60 60) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z802,Z6793,Z802,Z802⟩,Z1659,(R Z2661 u123 123)⟩,⟨⟨(R u7 Z302 7),(R (R Z4950 u60 60) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u28 Z987 28),Z6975,(R u28 Z987 28),(R u28 Z987 28)⟩,(R (R Z1948 u46 46) u54 54),Z2910⟩,⟨⟨Z467,Z5427,Z467,Z467⟩,⟨(R u71 Z1158 71),Z7332,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2128 121),Z3382⟩,⟨⟨Z615,(R (R Z5871 u60 60) u124 124),Z615,Z615⟩,⟨Z1379,Z7713,Z1379,Z1379⟩,Z2433,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4582 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z6832,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u114 Z1744 114),Z2757⟩,⟨⟨(R u71 Z326 71),(R (R Z5056 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1022 u92 92),Z7037,(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u7 Z1992 7),(R u57 Z2941 57)⟩,⟨⟨Z514,(R (R Z5549 u60 60) u124 124),Z514,Z514⟩,⟨Z1198,Z7437,Z1198,Z1198⟩,Z2226,Z3449⟩,⟨⟨Z653,Z6305,Z653,Z653⟩,⟨(R (R u28 Z1418 28) u60 60),(R Z7801 u52 52),(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,Z2454,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4749 u60 60) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z911 u66 66),Z6884,(R Z911 u66 66),(R Z911 u66 66)⟩,(R u44 (R u36 Z1820 36) 44),Z2839⟩,⟨⟨(R u7 Z342 7),(R (R Z5190 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1073,(R Z7126 u52 52),Z1073,Z1073⟩,Z2030,(R u57 Z3033 57)⟩,⟨⟨Z541,(R (R Z5748 u60 60) u124 124),Z541,Z541⟩,⟨Z1235,(R Z7520 u52 52),Z1235,Z1235⟩,(R u44 (R u36 Z2257 36) 44),Z3506⟩,⟨⟨(R Z700 u110 110),Z6649,(R Z700 u110 110),(R Z700 u110 110)⟩,(R u126 (R u94 Z1535 94) 126),(R u121 (R u114 Z2541 114) 121),Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4863,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z961,Z6905,Z961,Z961⟩,Z1900,Z2865⟩,⟨⟨(R u1 Z398 1),Z5370,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u94 Z1113 94),(R Z7246 u52 52),(R u94 Z1113 94),(R u94 Z1113 94)⟩,(R Z2079 u100 100),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u44 Z564 44),(R (R Z5814 u60 60) u124 124),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1313 u30 30),Z7634,(R Z1313 u30 30),(R Z1313 u30 30)⟩,(R (R Z2346 u110 110) u125 125),Z3594⟩,⟨⟨(R u71 Z742 71),Z6735,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1592,Z2613,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4248 u60 60) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z809 u96 96),Z6799,(R Z809 u96 96),(R Z809 u96 96)⟩,(R u65 Z1692 65),(R u114 Z2693 114)⟩,⟨⟨(R u7 Z309 7),(R (R Z4977 u60 60) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1002,Z6985,Z1002,Z1002⟩,Z1957,(R (R Z2925 u118 118) u128 128)⟩,⟨⟨Z476,Z5465,Z476,Z476⟩,⟨(R u71 Z1167 71),Z7365,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2171,Z3388⟩,⟨⟨Z631,Z6043,Z631,Z631⟩,⟨(R (R Z1390 u92 92) u123 123),Z7769,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,Z2438,Z3677⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4642 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,Z6838,Z864,Z864⟩,Z1765,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u71 Z330 71),(R (R Z5100 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1046,Z7048,Z1046,Z1046⟩,(R u7 Z1997 7),(R u57 Z2947 57)⟩,⟨⟨Z519,Z5565,Z519,Z519⟩,⟨Z1212,Z7456,Z1212,Z1212⟩,(R (R Z2236 u108 108) u123 123),Z3456⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6461,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1470 u30 30),Z7818,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u44 Z2472 44),Z3784⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4782 u60 60) u124 124),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z940,Z6888,Z940,Z940⟩,(R u44 (R u36 Z1827 36) 44),Z2852⟩,⟨⟨(R u71 Z362 71),(R (R Z5233 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1077,Z7153,Z1077,Z1077⟩,Z2044,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z546,(R (R Z5766 u60 60) u124 124),Z546,Z546⟩,⟨(R u121 Z1265 121),Z7567,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2313,Z3528⟩,⟨⟨(R u7 Z713 7),Z6685,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u126 (R u94 Z1546 94) 126),(R u121 Z2548 121),Z3833⟩⟩,⟨⟨⟨Z247,(R (R Z4881 u60 60) u124 124),Z247,Z247⟩,⟨Z968,Z6924,Z968,Z968⟩,Z1911,Z2872⟩,⟨⟨(R u65 Z422 65),Z5377,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1125 u118 118),(R Z7263 u52 52),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2083,Z3321⟩,⟨⟨Z574,Z5831,Z574,Z574⟩,⟨(R u94 Z1331 94),Z7659,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2404,Z3613⟩,⟨⟨(R u71 Z749 71),(R Z6746 u52 52),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1598,(R Z2638 u52 52),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4361 u60 60) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z6810,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u65 Z1700 65),(R (R Z2717 u100 100) u124 124)⟩,⟨⟨(R u7 Z317 7),(R (R Z5019 u60 60) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1009,(R Z7007 u52 52),Z1009,Z1009⟩,(R (R Z1975 u110 110) u118 118),(R (R Z2930 u118 118) u128 128)⟩,⟨⟨Z485,(R (R Z5479 u60 60) u124 124),Z485,Z485⟩,⟨(R u71 Z1174 71),(R Z7397 u52 52),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2187 u110 110) u122 122),Z3425⟩,⟨⟨Z641,Z6075,Z641,Z641⟩,⟨(R u32 (R u28 Z1395 28) 32),Z7779,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2444,Z3719⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4704 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z891,(R Z6854 u52 52),Z891,Z891⟩,Z1805,(R Z2771 u125 125)⟩,⟨⟨Z334,Z5114,Z334,Z334⟩,⟨Z1054,Z7059,Z1054,Z1054⟩,(R u71 Z2013 71),(R u121 Z2963 121)⟩,⟨⟨Z525,Z5583,Z525,Z525⟩,⟨Z1224,Z7461,Z1224,Z1224⟩,(R Z2241 u123 123),Z3488⟩,⟨⟨Z679,Z6509,Z679,Z679⟩,⟨(R u94 Z1476 94),(R Z7825 u52 52),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3801⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4798,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z944,Z6893,Z944,Z944⟩,(R u44 (R u36 Z1836 36) 44),Z2856⟩,⟨⟨(R u71 Z366 71),(R (R Z5290 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z7203,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2059,Z3231⟩,⟨⟨(R u44 Z553 44),(R (R Z5784 u60 60) u124 124),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u121 Z1274 121),(R Z7586 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2320 u46 46),Z3547⟩,⟨⟨(R u7 Z720 7),Z6716,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u32 Z1555 32),(R u114 Z2590 114),Z3854⟩⟩,⟨⟨⟨Z288,(R (R Z4899 u60 60) u124 124),Z288,Z288⟩,⟨(R u28 Z972 28),Z6938,(R u28 Z972 28),(R u28 Z972 28)⟩,Z1921,Z2876⟩,⟨⟨(R u65 Z430 65),(R (R Z5395 u60 60) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1137 7),Z7296,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u121 Z2112 121),Z3341⟩,⟨⟨(R Z594 u108 108),(R (R Z5845 u60 60) u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u28 Z1346 28),(R Z7671 u52 52),(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2425,Z3620⟩,⟨⟨(R u32 Z774 32),Z6753,(R u32 Z774 32),(R u32 Z774 32)⟩,(R Z1603 u96 96),Z2645,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4408,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z6816 u52 52),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1706,(R Z2740 u54 54)⟩,⟨⟨(R u71 Z321 71),(R (R Z5040 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1018 u92 92),Z7019,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R u7 Z1984 7),(R u57 Z2937 57)⟩,⟨⟨(R Z491 u66 66),(R (R Z5504 u60 60) u124 124),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1186,Z7411,Z1186,Z1186⟩,(R u44 Z2196 44),Z3443⟩,⟨⟨Z649,Z6097,Z649,Z649⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z7789 u52 52),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2450,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4724 u60 60) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u114 Z899 114),(R Z6861 u52 52),(R u114 Z899 114),(R u114 Z899 114)⟩,(R Z1815 u100 100),Z2830⟩,⟨⟨(R u7 Z338 7),(R (R Z5170 u60 60) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1064,Z7074,Z1064,Z1064⟩,(R u71 Z2021 71),(R u57 Z3029 57)⟩,⟨⟨Z532,(R (R Z5723 u60 60) u124 124),Z532,Z532⟩,⟨Z1231,Z7494,Z1231,Z1231⟩,(R u44 (R u36 Z2247 36) 44),Z3500⟩,⟨⟨Z689,(R Z6525 u52 52),Z689,Z689⟩,⟨Z1485,(R Z7835 u52 52),Z1485,Z1485⟩,Z2507,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4824 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z950,Z6898,Z950,Z950⟩,Z1895,Z2860⟩,⟨⟨(R u71 Z370 71),(R (R Z5310 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1104 94),(R Z7225 u52 52),(R u94 Z1104 94),(R u94 Z1104 94)⟩,Z2072,(R Z3235 u64 64)⟩,⟨⟨(R u28 Z560 28),Z5795,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1280 121),Z7604,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2339,Z3586⟩,⟨⟨(R u71 Z733 71),Z6724,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1566,(R (R (R u114 Z2608 114) u118 118) u122 122),Z3873⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4919 u60 60) u124 124),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u28 Z978 28),Z6952,(R u28 Z978 28),(R u28 Z978 28)⟩,Z1928,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨Z452,(R (R Z5413 u60 60) u124 124),Z452,Z452⟩,⟨(R u7 Z1145 7),Z7309,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2121 121),Z3355⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R (R Z5864 u60 60) u124 124),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1352,(R Z7703 u52 52),Z1352,Z1352⟩,Z2429,Z3649⟩,⟨⟨Z791,Z6770,Z791,Z791⟩,(R u32 (R u28 Z1612 28) 32),Z2652,(R (R Z4044 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4184 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z805 u96 96),Z6794,(R Z805 u96 96),(R Z805 u96 96)⟩,(R u1 Z1663 1),(R Z2663 u123 123)⟩,⟨⟨(R u7 Z304 7),Z4951,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z997,Z6976,Z997,Z997⟩,(R (R Z1949 u46 46) u54 54),Z2911⟩,⟨⟨Z469,(R (R Z5429 u60 60) u124 124),Z469,Z469⟩,⟨(R u71 Z1161 71),Z7336,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2131,Z3384⟩,⟨⟨Z625,(R (R Z5872 u60 60) u124 124),Z625,Z625⟩,⟨Z1381,Z7715,Z1381,Z1381⟩,Z2434,Z3671⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4584 u60 60) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z6833,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u114 Z1746 114),Z2758⟩,⟨⟨(R u71 Z327 71),(R (R Z5071 u60 60) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1023,Z7038,Z1023,Z1023⟩,(R u7 Z1993 7),(R u57 Z2942 57)⟩,⟨⟨Z515,(R (R Z5557 u60 60) u124 124),Z515,Z515⟩,⟨(R u32 Z1200 32),Z7438,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2228,Z3451⟩,⟨⟨Z654,Z6313,Z654,Z654⟩,⟨Z1447,Z7802,Z1447,Z1447⟩,(R u44 Z2459 44),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4750,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,Z6885,Z917,Z917⟩,(R u36 Z1822 36),Z2848⟩,⟨⟨(R u7 Z343 7),(R (R Z5192 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1074,(R Z7143 u52 52),Z1074,Z1074⟩,(R u36 Z2036 36),(R u57 Z3034 57)⟩,⟨⟨Z543,(R (R Z5750 u60 60) u124 124),Z543,Z543⟩,⟨(R u57 Z1239 57),(R Z7537 u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u44 (R u36 Z2260 36) 44),Z3519⟩,⟨⟨Z705,Z6653,Z705,Z705⟩,(R u126 (R u94 Z1536 94) 126),(R u121 (R u114 Z2542 114) 121),Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4866 u60 60) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z964,Z6906,Z964,Z964⟩,Z1902,Z2866⟩,⟨⟨(R u65 Z415 65),(R (R Z5371 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1114,Z7247,Z1114,Z1114⟩,Z2080,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u44 (R u28 Z565 28) 44),(R (R Z5816 u60 60) u124 124),(R u44 (R u28 Z565 28) 44),(R u44 (R u28 Z565 28) 44)⟩,⟨(R u94 Z1319 94),Z7636,(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R Z2347 u125 125),Z3595⟩,⟨⟨(R u71 Z745 71),Z6739,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1594,Z2632,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4306 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z810 u96 96),(R Z6804 u52 52),(R Z810 u96 96),(R Z810 u96 96)⟩,(R u65 Z1694 65),(R u114 Z2696 114)⟩,⟨⟨(R u7 Z312 7),(R (R Z5010 u60 60) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1003,(R Z6990 u52 52),Z1003,Z1003⟩,Z1963,(R (R Z2926 u118 118) u128 128)⟩,⟨⟨Z478,Z5468,Z478,Z478⟩,⟨(R u71 Z1169 71),(R Z7368 u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2183 u108 108) u110 110) u122 122),Z3390⟩,⟨⟨Z632,Z6057,Z632,Z632⟩,⟨(R (R Z1391 u92 92) u123 123),Z7771,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,Z2439,Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4644 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z875,Z6848,Z875,Z875⟩,(R u36 Z1773 36),(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 Z331 71),Z5101,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1049,(R Z7051 u52 52),Z1049,Z1049⟩,(R u71 Z2007 71),(R u57 Z2948 57)⟩,⟨⟨Z520,(R (R Z5570 u60 60) u124 124),Z520,Z520⟩,⟨Z1215,Z7458,Z1215,Z1215⟩,(R (R Z2238 u108 108) u123 123),Z3458⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6465,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1471 u30 30),(R Z7821 u52 52),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R Z2478 u46 46) u64 64),Z3786⟩⟩,⟨⟨⟨Z162,Z4791,Z162,Z162⟩,⟨Z941,Z6889,Z941,Z941⟩,(R u44 (R u36 Z1829 36) 44),Z2853⟩,⟨⟨(R u71 Z363 71),(R (R Z5266 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1079,Z7177,Z1079,Z1079⟩,(R u36 Z2047 36),(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z547,Z5767,Z547,Z547⟩,⟨(R u121 Z1268 121),Z7579,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2316 u46 46),Z3531⟩,⟨⟨(R u7 Z714 7),(R Z6701 u52 52),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R u94 Z1547 94) u96 96),(R u121 Z2550 121),Z3837⟩⟩,⟨⟨⟨Z267,Z4882,Z267,Z267⟩,⟨Z969,Z6925,Z969,Z969⟩,Z1914,Z2873⟩,⟨⟨(R u65 Z424 65),(R (R Z5380 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1129,Z7265,Z1129,Z1129⟩,(R u57 Z2086 57),Z3322⟩,⟨⟨Z577,Z5834,Z577,Z577⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z7665 u52 52),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,Z2407,Z3614⟩,⟨⟨(R u71 Z751 71),Z6749,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1600 u96 96),Z2640,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4362 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z6811,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u65 Z1701 65),Z2719⟩,⟨⟨(R u71 Z318 71),Z5020,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1012,Z7008,Z1012,Z1012⟩,(R (R Z1976 u110 110) u118 118),(R u57 Z2933 57)⟩,⟨⟨(R Z487 u66 66),(R (R Z5486 u60 60) u124 124),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u71 Z1175 71),Z7398,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2188 u108 108) u110 110) u122 122),Z3427⟩,⟨⟨Z644,Z6081,Z644,Z644⟩,⟨(R u28 Z1396 28),(R Z7780 u52 52),(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2446,Z3733⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4714 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z892,Z6855,Z892,Z892⟩,Z1808,Z2825⟩,⟨⟨(R u7 Z335 7),(R (R Z5146 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1056,Z7060,Z1056,Z1056⟩,(R u71 Z2016 71),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z526,(R (R Z5584 u60 60) u124 124),Z526,Z526⟩,⟨Z1227,Z7463,Z1227,Z1227⟩,(R u44 Z2243 44),Z3489⟩,⟨⟨(R u94 Z681 94),Z6513,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u94 Z1478 94),Z7826,(R u94 Z1478 94),(R u94 Z1478 94)⟩,(R (R Z2504 u110 110) u128 128),Z3803⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4799,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z945,Z6894,Z945,Z945⟩,Z1871,Z2857⟩,⟨⟨(R u71 Z367 71),(R (R Z5296 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z7204,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2064,(R Z3232 u64 64)⟩,⟨⟨(R u28 Z554 28),(R (R Z5786 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1276 121),Z7587,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2332,Z3563⟩,⟨⟨(R u7 Z722 7),Z6717,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u32 Z1556 32),(R u114 Z2596 114),Z3861⟩⟩,⟨⟨⟨Z289,(R (R Z4901 u60 60) u124 124),Z289,Z289⟩,⟨Z973,Z6939,Z973,Z973⟩,Z1922,Z2877⟩,⟨⟨(R u65 Z431 65),Z5396,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1139 7),Z7298,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u121 Z2115 121),Z3351⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R (R Z5848 u60 60) u124 124),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u28 Z1347 28),Z7672,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2426,Z3644⟩,⟨⟨Z780,Z6755,Z780,Z780⟩,(R Z1604 u96 96),Z2646,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4414 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),Z6817,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1712,(R Z2741 u54 54)⟩,⟨⟨(R u71 Z322 71),(R (R Z5049 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1019,(R Z7020 u52 52),Z1019,Z1019⟩,(R u7 Z1986 7),(R u57 Z2938 57)⟩,⟨⟨(R Z492 u66 66),(R (R Z5506 u60 60) u124 124),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨(R u32 Z1193 32),Z7412,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u44 Z2198 44),Z3445⟩,⟨⟨Z650,Z6233,Z650,Z650⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7790,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,Z2451,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4730 u60 60) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u114 Z903 114),Z6864,(R u114 Z903 114),(R u114 Z903 114)⟩,(R Z1816 u100 100),Z2832⟩,⟨⟨(R u7 Z339 7),(R (R Z5176 u60 60) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1067,Z7075,Z1067,Z1067⟩,(R u71 Z2022 71),(R u57 Z3030 57)⟩,⟨⟨Z535,(R (R Z5730 u60 60) u124 124),Z535,Z535⟩,⟨(R Z1232 u96 96),(R Z7499 u52 52),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u44 Z2249 44),Z3501⟩,⟨⟨(R u94 Z690 94),(R Z6527 u52 52),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨Z1487,Z7836,Z1487,Z1487⟩,(R u57 Z2518 57),Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z952,(R Z6899 u52 52),Z952,Z952⟩,Z1897,Z2862⟩,⟨⟨Z386,(R (R Z5312 u60 60) u124 124),Z386,Z386⟩,⟨(R u94 Z1107 94),Z7227,(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2076,Z3257⟩,⟨⟨(R u44 Z561 44),(R (R Z5800 u60 60) u124 124),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1282,Z7605,Z1282,Z1282⟩,(R (R Z2342 u110 110) u125 125),Z3589⟩,⟨⟨(R u71 Z736 71),Z6731,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1579,(R (R u114 Z2610 114) u122 122),Z3874⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4935 u60 60) u124 124),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u28 Z981 28),(R Z6957 u52 52),(R u28 Z981 28),(R u28 Z981 28)⟩,Z1931,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨Z453,(R (R Z5415 u60 60) u124 124),Z453,Z453⟩,⟨(R u7 Z1146 7),Z7311,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2123 121),Z3357⟩,⟨⟨Z599,(R (R Z5866 u60 60) u124 124),Z599,Z599⟩,⟨Z1358,Z7704,Z1358,Z1358⟩,Z2430,Z3651⟩,⟨⟨Z795,Z6779,Z795,Z795⟩,(R u32 Z1614 32),Z2655,(R (R Z4114 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4220,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z807 u96 96),Z6795,(R Z807 u96 96),(R Z807 u96 96)⟩,(R u1 Z1672 1),(R Z2664 u123 123)⟩,⟨⟨(R u7 Z305 7),Z4956,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z999,(R Z6980 u52 52),Z999,Z999⟩,(R (R Z1950 u46 46) u54 54),Z2914⟩,⟨⟨Z470,(R (R Z5462 u60 60) u124 124),Z470,Z470⟩,⟨(R u71 Z1163 71),Z7346,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u44 Z2151 44),Z3385⟩,⟨⟨Z626,Z6029,Z626,Z626⟩,⟨Z1384,Z7717,Z1384,Z1384⟩,Z2435,Z3672⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4614 u60 60) u124 124),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u65 Z856 65),Z6834,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u114 Z1755 114),Z2761⟩,⟨⟨(R u71 Z328 71),(R (R Z5086 u60 60) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1032,Z7044,Z1032,Z1032⟩,(R u7 Z1995 7),(R u57 Z2945 57)⟩,⟨⟨Z517,Z5562,Z517,Z517⟩,⟨Z1205,(R Z7442 u52 52),Z1205,Z1205⟩,Z2230,Z3454⟩,⟨⟨Z657,Z6381,Z657,Z657⟩,⟨Z1461,(R Z7810 u52 52),Z1461,Z1461⟩,(R u44 Z2461 44),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4754,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,Z6886,Z926,Z926⟩,(R u44 (R u36 Z1823 36) 44),Z2850⟩,⟨⟨(R u7 Z344 7),(R (R Z5206 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1075,Z7144,Z1075,Z1075⟩,(R u36 Z2041 36),(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z544,(R (R Z5752 u60 60) u124 124),Z544,Z544⟩,⟨(R u57 Z1242 57),Z7538,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2295,Z3524⟩,⟨⟨(R u7 Z707 7),Z6669,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u126 (R u94 Z1544 94) 126),(R u121 Z2544 121),Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4867,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z966,Z6920,Z966,Z966⟩,Z1903,Z2868⟩,⟨⟨(R u65 Z418 65),Z5374,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u94 Z1116 94),Z7259,(R u94 Z1116 94),(R u94 Z1116 94)⟩,(R Z2081 u100 100),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u44 (R u28 Z566 28) 44),(R (R Z5821 u60 60) u124 124),(R u44 (R u28 Z566 28) 44),(R u44 (R u28 Z566 28) 44)⟩,⟨(R u94 Z1320 94),(R Z7641 u52 52),(R u94 Z1320 94),(R u94 Z1320 94)⟩,Z2401,Z3596⟩,⟨⟨(R u71 Z746 71),Z6742,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1595,(R Z2634 u52 52),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4307 u60 60) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z6806,Z811,Z811⟩,(R u65 Z1695 65),Z2699⟩,⟨⟨(R u7 Z314 7),Z5013,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1006,Z7002,Z1006,Z1006⟩,(R (R Z1971 u110 110) u118 118),(R Z2927 u118 118)⟩,⟨⟨Z479,Z5469,Z479,Z479⟩,⟨(R u71 Z1171 71),Z7377,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2185 u108 108) u110 110) u122 122),Z3422⟩,⟨⟨Z635,Z6059,Z635,Z635⟩,⟨(R (R Z1392 u92 92) u123 123),Z7775,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,Z2440,Z3713⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4666 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z881,Z6849,Z881,Z881⟩,Z1791,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z332 71),Z5111,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1050,Z7055,Z1050,Z1050⟩,(R u71 Z2010 71),(R u121 Z2961 121)⟩,⟨⟨Z522,(R (R Z5579 u60 60) u124 124),Z522,Z522⟩,⟨Z1220,(R Z7459 u52 52),Z1220,Z1220⟩,(R (R Z2239 u108 108) u123 123),Z3469⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6489,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1472 u30 30),Z7822,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2489,Z3787⟩⟩,⟨⟨⟨Z184,Z4794,Z184,Z184⟩,⟨Z942,Z6890,Z942,Z942⟩,(R u36 Z1831 36),Z2854⟩,⟨⟨(R u71 Z364 71),(R (R Z5275 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1082,Z7193,Z1082,Z1082⟩,(R u36 Z2049 36),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z551,(R (R Z5772 u60 60) u124 124),Z551,Z551⟩,⟨(R u121 Z1270 121),Z7581,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2318 u46 46),Z3534⟩,⟨⟨(R u7 Z716 7),Z6713,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1553,(R u121 Z2551 121),Z3839⟩⟩,⟨⟨⟨Z269,(R (R Z4887 u60 60) u124 124),Z269,Z269⟩,⟨Z970,Z6933,Z970,Z970⟩,Z1919,Z2874⟩,⟨⟨(R u65 Z427 65),Z5381,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1132 7),Z7267,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2089 57),Z3326⟩,⟨⟨Z583,(R (R Z5835 u60 60) u124 124),Z583,Z583⟩,⟨Z1341,Z7666,Z1341,Z1341⟩,Z2413,Z3615⟩,⟨⟨Z758,Z6750,Z758,Z758⟩,(R Z1601 u96 96),Z2642,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4363 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),Z6812,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u65 Z1703 65),Z2731⟩,⟨⟨(R u71 Z319 71),(R (R Z5027 u60 60) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1015,Z7009,Z1015,Z1015⟩,Z1977,(R u57 Z2935 57)⟩,⟨⟨(R Z488 u66 66),(R (R Z5492 u60 60) u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1177,Z7400,Z1177,Z1177⟩,Z2189,Z3428⟩,⟨⟨Z646,Z6083,Z646,Z646⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7781,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,Z2448,Z3735⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4716 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u114 Z894 114),Z6856,(R u114 Z894 114),(R u114 Z894 114)⟩,(R Z1813 u100 100),Z2826⟩,⟨⟨(R u7 Z336 7),(R (R Z5155 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1058,Z7061,Z1058,Z1058⟩,(R u71 Z2018 71),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z529,(R (R Z5586 u60 60) u124 124),Z529,Z529⟩,⟨(R Z1229 u96 96),Z7469,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u44 (R u36 Z2244 36) 44),Z3491⟩,⟨⟨(R u94 Z684 94),Z6515,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u94 Z1479 94),Z7831,(R u94 Z1479 94),(R u94 Z1479 94)⟩,(R (R Z2505 u108 108) u128 128),Z3805⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R (R Z4811 u60 60) u124 124),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z947,Z6895,Z947,Z947⟩,Z1879,Z2858⟩,⟨⟨(R u71 Z368 71),(R (R Z5305 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z7216,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2070,(R Z3233 u64 64)⟩,⟨⟨(R u44 Z555 44),(R (R Z5788 u60 60) u124 124),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u121 Z1277 121),Z7599,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2334,Z3566⟩,⟨⟨(R u7 Z723 7),Z6719,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u32 Z1557 32),(R u114 Z2602 114),Z3866⟩⟩,⟨⟨⟨Z293,(R (R Z4903 u60 60) u124 124),Z293,Z293⟩,⟨(R u28 Z975 28),Z6941,(R u28 Z975 28),(R u28 Z975 28)⟩,Z1923,Z2878⟩,⟨⟨Z436,(R (R Z5401 u60 60) u124 124),Z436,Z436⟩,⟨(R u7 Z1141 7),Z7299,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2117 121),Z3352⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z5850 u60 60) u124 124),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u28 Z1348 28),Z7673,(R u28 Z1348 28),(R u28 Z1348 28)⟩,Z2427,Z3645⟩,⟨⟨Z785,Z6764,Z785,Z785⟩,Z1605,Z2649,(R (R Z4041 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4416 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),Z6818,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u36 Z1723 36),(R Z2743 u54 54)⟩,⟨⟨(R u71 Z324 71),(R (R Z5052 u60 60) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1020 u92 92),Z7021,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u7 Z1987 7),(R u57 Z2939 57)⟩,⟨⟨Z493,(R (R Z5508 u60 60) u124 124),Z493,Z493⟩,⟨Z1195,Z7414,Z1195,Z1195⟩,Z2207,Z3446⟩,⟨⟨Z651,Z6257,Z651,Z651⟩,⟨(R u28 Z1408 28),(R Z7796 u52 52),(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2452,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4732 u60 60) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 Z905 114),(R Z6867 u52 52),(R u114 Z905 114),(R u114 Z905 114)⟩,Z1817,Z2834⟩,⟨⟨(R u7 Z340 7),(R (R Z5185 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1070,(R Z7105 u52 52),Z1070,Z1070⟩,(R u71 Z2023 71),(R u57 Z3031 57)⟩,⟨⟨Z538,(R (R Z5736 u60 60) u124 124),Z538,Z538⟩,⟨(R Z1233 u96 96),(R Z7510 u52 52),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u44 (R u36 Z2251 36) 44),Z3503⟩,⟨⟨(R u94 Z692 94),(R Z6593 u52 52),(R u94 Z692 94),(R u94 Z692 94)⟩,(R Z1499 u125 125),(R u121 (R u114 Z2535 114) 121),Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4857 u60 60) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z954,Z6900,Z954,Z954⟩,Z1898,Z2863⟩,⟨⟨Z387,(R (R Z5325 u60 60) u124 124),Z387,Z387⟩,⟨Z1108,Z7237,Z1108,Z1108⟩,(R Z2077 u100 100),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u44 (R u28 Z562 28) 44),(R (R Z5809 u60 60) u124 124),(R u44 (R u28 Z562 28) 44),(R u44 (R u28 Z562 28) 44)⟩,⟨Z1288,Z7607,Z1288,Z1288⟩,(R (R Z2344 u110 110) u125 125),Z3591⟩,⟨⟨(R u71 Z739 71),Z6732,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1590,(R (R (R u114 Z2611 114) u118 118) u122 122),Z3875⟩⟩,⟨⟨⟨Z297,Z4944,Z297,Z297⟩,⟨Z982,Z6964,Z982,Z982⟩,Z1937,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z456,(R (R Z5417 u60 60) u124 124),Z456,Z456⟩,⟨(R u7 Z1148 7),Z7321,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2125 121),Z3372⟩,⟨⟨Z602,(R (R Z5868 u60 60) u124 124),Z602,Z602⟩,⟨Z1359,Z7705,Z1359,Z1359⟩,Z2431,Z3663⟩,⟨⟨Z797,Z6780,Z797,Z797⟩,(R u32 (R u28 Z1623 28) 32),Z2658,(R (R Z4116 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30882 ok30882)
