import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s37498 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 57349) (lf 57349)) (node (lf 10805829785) (lf 1026922976333217803) (lf 10805829785) (lf 10805829785)) (node (lf 97926681079912863791333380) (lf 1116992771199516724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 6493992579054663139336) (lf 1843297) (lf 1843297))) (node (node (lf 79791760605869319544422404) (lf 3178841) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288670245) (lf 1117012562409111559) (lf 3288670245) (lf 3288670245)) (node (lf 936859236700815496) (lf 8486511180285328752694) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 6913040425) (lf 101164465717260) (lf 6913040425) (lf 6913040425))) (node (node (lf 12013707411) (lf 837753102634795032) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 8265096191712208519192) (lf 11879702695) (lf 11879702695)) (node (lf 7449862223) (lf 8265096220299510841420) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 8781532972581023940640) (lf 1007699) (lf 1007699))) (node (node (lf 828750302635262088) (lf 1026915282369413164) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 34638576050203) (lf 1026937269984591912) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 1103512759985618956) (lf 53332287332425) (lf 53332287332425)) (node (lf 3318163) (lf 7305793455477668479024) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 1116998269764829248) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 1008922871206674484) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976714698912) (lf 8781442887394336833544) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1663115) (lf 3375457) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 1035953267949748324) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206509478091) (lf 9150485882748046737466) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076604459) (lf 7674638249566820237332) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14295408787) (lf 1116976278524854279) (lf 14295408787) (lf 14295408787)) (node (lf 91880723694654925561987088) (lf 981879282806915112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6510223433) (lf 8634085149367948017748) (lf 6510223433) (lf 6510223433)) (node (lf 958549) (lf 828755801064947750) (lf 958549) (lf 958549))) (node (node (lf 10805797013) (lf 116557292929076) (lf 10805797013) (lf 10805797013)) (node (lf 35738356244535) (lf 1053968763756265512) (lf 35738356244535) (lf 35738356244535)) (node (lf 50033349713947) (lf 101166076616740) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 936857586492899398) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 1117002668079775816) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893181639) (lf 1117018059967332404) (lf 13893181639) (lf 13893181639)) (node (lf 15504007363) (lf 5903624713299868942348) (lf 15504007363) (lf 15504007363))) (node (node (lf 385035) (lf 3408241) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 954846689523728408) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 9150503900445091135552) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726117) (lf 7453250300183650320406) (lf 15906726117) (lf 15906726117))) (node (node (lf 12282175639) (lf 109960491499560) (lf 12282175639) (lf 12282175639)) (node (lf 837769598262853778) (lf 1008906378532012072) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6107586579) (lf 9150639022727563657306) (lf 6107586579) (lf 6107586579)) (node (lf 1007675) (lf 8781541983078813581350) (lf 1007675) (lf 1007675))) (node (node (lf 846764701211852940) (lf 136348770959412) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 106115288670369) (lf 8412580083304722071596) (lf 106115288670369) (lf 106115288670369)) (node (lf 999919527894007962) (lf 1103496269726875696) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277079) (lf 936857580050448454) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 1026937272333533268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 7822338321638029361206) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 7231844329804901122060) (lf 1892455) (lf 1892455))) (node (node (lf 2214731789) (lf 3391869) (lf 2214731789) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 9150404799263056248856) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 8043735289215570313288) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911055) (lf 7453250302382673575962) (lf 16040911055) (lf 16040911055))) (node (node (lf 48930482233353) (lf 136347495235595) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107859607) (lf 1053947873035026472) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308436063486509076) (lf 891787500862357512) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2097374) (lf 8781532978078582079530) (lf 2097374) (lf 2097374))) (node (node (lf 6375858207) (lf 1008906381418037302) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 8412724198492798189612) (lf 15235326147) (lf 15235326147)) (node (lf 1576312102422429726) (lf 134703731114058) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3309861)))) (node (node (node (node (lf 548869) (lf 3244337) (lf 548869) (lf 548869)) (node (lf 123705863954585) (lf 1116994970222805003) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853827) (lf 981890277923356724) (lf 117111478853827) (lf 117111478853827)) (node (lf 53332287299617) (lf 828753600028393480) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 900803497552822404) (lf 3359067) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1400875) (lf 1026943867054456843) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 8634103147273783115830) (lf 1663051) (lf 1663051)) (node (lf 8121016393) (lf 828744804740546580) (lf 8121016393) (lf 8121016393))) (node (node (lf 14161207443) (lf 918817895927611416) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 8265123213309972791320) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 8634085144969901506636) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 828753601907441700) (lf 679987) (lf 679987))) (node (node (lf 10404224882845061103626) (lf 1116987273641295883) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 102816351084699) (lf 1008926169741606952) (lf 102816351084699) (lf 102816351084699)) (node (lf 48933972287513) (lf 1103489670777962516) (lf 48933972287513) (lf 48933972287513)) (node (lf 3514795) (lf 891809489148756016) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 954873077803057159) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 1117009263874179124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214430625952) (lf 936849886690279432) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 9887652990688889487364) (lf 3490145) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129204361715875) (lf 1117018060974129252) (lf 129204361715875) (lf 129204361715875)) (node (lf 120410416439491) (lf 8412697184591615311930) (lf 120410416439491) (lf 120410416439491)) (node (lf 13355992207350703931434) (lf 936830091722735636) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 14295408773) (lf 94560953106443) (lf 14295408773) (lf 14295408773)) (node (lf 12886352046) (lf 100059182432296) (lf 12886352046) (lf 12886352046)) (node (lf 123709085573321) (lf 9150611997831264501844) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007253) (lf 828759099599880230) (lf 2007253) (lf 2007253))) (node (node (lf 10403094669) (lf 119852807651339) (lf 10403094669) (lf 10403094669)) (node (lf 35738356211743) (lf 981879282806980652) (lf 35738356211743) (lf 35738356211743)) (node (lf 12765696388194831515674) (lf 1103496268921569316) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244303) (lf 114361558040656) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3260741) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 1026932874555457612) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 8043618185729653817398) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8634112179769926238370) (lf 6493920523659648335884) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 81605370723245044590002182) (lf 3424627) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 1053925882802274328) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1495237412451287052) (lf 8486457142587358347328) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676909) (lf 792716003695263766) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282224791) (lf 116557561364520) (lf 12282224791) (lf 12282224791)) (node (lf 1387172460461588500) (lf 1116992771199516712) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14295916691) (lf 9150621011627589025888) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 792726997066711082) (lf 2105565) (lf 2105565))) (node (node (lf 990895282450497676) (lf 900819985864507399) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1153027620096901296) (lf 9150485875051465343020) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1810651) (lf 134703463465030) (lf 1810651) (lf 1810651)) (node (lf 3162395) (lf 1071971067906162768) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3490125) (lf 188423) (lf 188423)) (node (lf 819750800901554310) (lf 1053958868151468043) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166948361) (lf 8043735279319965663286) (lf 48933166948361) (lf 48933166948361)) (node (lf 61029808136231) (lf 7305658327697637818380) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473609) (lf 3506557) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 8412553050711841521688) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 8634031099575349706824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909361) (lf 101165405241370) (lf 909361) (lf 909361))) (node (node (lf 101715094462613) (lf 819749693805658123) (lf 101715094462613) (lf 101715094462613)) (node (lf 828762948696850582) (lf 981894675969933352) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1098995421161226388) (lf 134699301928968) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2105569) (lf 936842186887659562) (lf 2105569) (lf 2105569))) (node (node (lf 10671579287) (lf 1116992772206690358) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 8634103141776224976940) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195679) (lf 5460866824533992112136) (lf 123710025195679) (lf 123710025195679)) (lf 3260711)))) (node (node (node (node (lf 286731) (lf 3391797) (lf 286731) (lf 286731)) (node (lf 15101075617) (lf 954868683447631936) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182403) (lf 1008916274136809524) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401054597152) (lf 828755799051681800) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1138699) (lf 3490139) (lf 1138699) (lf 1138699)) (node (lf 58826892337187) (lf 1053965467167572064) (lf 58826892337187) (lf 58826892337187)) (node (lf 58829979623499) (lf 9150639002936354357302) (lf 58829979623499) (lf 58829979623499)) (node (lf 827433) (lf 720657308400746516) (lf 827433) (lf 827433))) (node (node (lf 1220629) (lf 981868290710913048) (lf 1220629) (lf 1220629)) (node (lf 35737416622121) (lf 8486511163792654336024) (lf 35737416622121) (lf 35737416622121)) (node (lf 14966972615) (lf 9150621000632472748108) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 7674611236765148987428) (lf 2007219) (lf 2007219))) (node (node (lf 14698143899) (lf 100064886702132) (lf 14698143899) (lf 14698143899)) (node (lf 846779546229620890) (lf 1117012562409111592) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526963769369) (lf 1103472079396962336) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227913) (lf 108863999754302) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3277119) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 1008916274136809483) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 1053962166686400564) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7181492323) (lf 909801896486092808) (lf 7181492323) (lf 7181492323))) (node (node (lf 11610988677) (lf 3457381) (lf 11610988677) (lf 11610988677)) (node (lf 8633859947400709554314) (lf 1117019159478976519) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634004080183119200394) (lf 9150611983537613340730) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411962059) (lf 8781541973183208931348) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10256524826167014998022) (lf 9328558120) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959857203) (lf 123151745187880) (lf 3959857203) (lf 3959857203)) (node (lf 123159329751244) (lf 8412724223781565628506) (lf 123159329751244) (lf 123159329751244)) (node (lf 2039929) (lf 891813892429758502) (lf 2039929) (lf 2039929))) (node (node (lf 14832328845) (lf 123154631229492) (lf 14832328845) (lf 14832328845)) (node (lf 1581121) (lf 7527091331768779194412) (lf 1581121) (lf 1581121)) (node (lf 122610245066955) (lf 101166210834470) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178773) (lf 1071964470836232254) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 125355399856260) (lf 1117004865827602439) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899528773) (lf 9150449851752004452406) (lf 4899528773) (lf 4899528773)) (node (lf 130307497681093) (lf 7305577262904345001996) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1302663) (lf 3424633) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 9150359763266782461976) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323595) (lf 8634085138372831739968) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960551) (lf 1071939182068744214) (lf 7449960551) (lf 7449960551))) (node (node (lf 13745439023113) (lf 123154631229480) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 1008908577555300392) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 9150639028225121796196) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 7674638261661448142890) (lf 2007229) (lf 2007229))) (node (node (lf 2214846487) (lf 918834384642424843) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 8043735273822407524396) (lf 4765294659) (lf 4765294659)) (node (lf 14832804045) (lf 12349038680) (lf 14832804045) (lf 14832804045)) (lf 3293467))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 1117009265149542484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416009) (lf 8634031089679745056822) (lf 5436416009) (lf 5436416009)) (node (lf 131407143297191) (lf 828759097855049740) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436219409) (lf 136348770959367) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 7822320290746845429784) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 9150566955237920948296) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 7453250305681208459296) (lf 958563) (lf 958563))) (node (node (lf 88520954912905) (lf 954857684640038919) (lf 88520954912905) (lf 88520954912905)) (node (lf 136902151184567) (lf 1053952271081603112) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967005335) (lf 666609718919331852) (lf 14967005335) (lf 14967005335)) (node (lf 17248821441) (lf 891813893100847152) (lf 17248821441) (lf 17248821441))) (node (node (lf 1318945) (lf 918836583665713163) (lf 1318945) (lf 1318945)) (node (lf 42336097181763) (lf 900819985864507444) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101321375) (lf 6493920521460625080328) (lf 15101321375) (lf 15101321375)) (lf 3162411)))) (node (node (node (node (lf 548899) (lf 3522869) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 1026926277485690944) (lf 2617548835) (lf 2617548835)) (node (lf 125908377215173) (lf 1008918473160097844) (lf 125908377215173) (lf 125908377215173)) (node (lf 141302345490593) (lf 792708305369038856) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 614411) (lf 3244383) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 1117015861950873696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 8043681238323460374586) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991273) (lf 6494019607249497178132) (lf 991273) (lf 991273))) (node (node (lf 10182836929063844724740) (lf 1026904287253135384) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3288703017) (lf 9150611964845915668504) (lf 3288703017) (lf 3288703017)) (node (lf 6510223439) (lf 8634058127770183745620) (lf 6510223439) (lf 6510223439)) (node (lf 134155586912434) (lf 882806693040783396) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 102815008776339) (lf 109960223064116) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548475) (lf 1117015860944044072) (lf 1548475) (lf 1548475)) (node (lf 12691900407449987383320) (lf 134700912541728) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178765) (lf 891820490707484740) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597603) (lf 3408193) (lf 1597603) (lf 1597603)) (node (lf 29140078370853) (lf 1035937874786959432) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736542807803314182) (lf 1053965465221333044) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15772459235) (lf 7674755336560062316552) (lf 15772459235) (lf 15772459235))) (node (node (lf 918828891447050372) (lf 3457387) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1417261) (lf 1117021358502264843) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 8265042170506912530496) (lf 1679437) (lf 1679437)) (node (lf 1071986469458690218) (lf 1071938082557329428) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 100615582834835) (lf 102263909990440) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388643) (lf 136347495333928) (lf 12282388643) (lf 12282388643)) (node (lf 6107603027) (lf 8486529214475047567450) (lf 6107603027) (lf 6107603027)) (node (lf 16712106168) (lf 999900283486847014) (lf 16712106168) (lf 16712106168))) (node (node (lf 12684894349) (lf 128652189450292) (lf 12684894349) (lf 12684894349)) (node (lf 1441187619047604256) (lf 8633895976193365557292) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 999920078253867210) (lf 134702523875376) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326229) (lf 130849266401342) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 56628540153895) (lf 1008922871206674439) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453641) (lf 8265042165009354391606) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099008066820260004) (lf 8191020978444014092300) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1695903) (lf 3539321) (lf 1695903) (lf 1695903)) (node (lf 103915460010125) (lf 1035911484024455192) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 9150639008433912496192) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407411994831) (lf 1071939182068957206) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 48929945346057) (lf 126450682626059) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437512784544503578646) (lf 900825483422728232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48933972254741) (lf 1103472077786349576) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153055660864929980) (lf 936849888971980842) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 4228112411) (lf 954863182198259723) (lf 4228112411) (lf 4228112411)) (node (lf 5570650179) (lf 9150539918246993887276) (lf 5570650179) (lf 5570650179)) (node (lf 53332690034719) (lf 1103496271203270726) (lf 53332690034719) (lf 53332690034719)) (lf 3277089))) (node (node (node (lf 22541666230281) (lf 3424597) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663433) (lf 1026940568519524363) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 8486484158687564480566) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857387475110) (lf 882806691430170636) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 5570207763) (lf 83571943833624) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 8633977029991542095896) (lf 4228243495) (lf 4228243495)) (node (lf 6375989323) (lf 8486529204579442917448) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 8781442900588476366880) (lf 974947) (lf 974947))) (node (node (lf 720660063086346376) (lf 1008900883591462956) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136351858475160) (lf 1026932871938015272) (lf 136351858475160) (lf 136351858475160)) (node (lf 14899888278) (lf 1103478675124649996) (lf 14899888278) (lf 14899888278)) (node (lf 3227907) (lf 1071957878195994672) (lf 3227907) (lf 3227907))) (node (node (lf 10625756950164884619280) (lf 954865384912748602) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 42336097181701) (lf 1008906378532012084) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967070927) (lf 693629113566707720) (lf 14967070927) (lf 14967070927)) (lf 3309867))))) (node (node (node (node (node (lf 90117) (lf 3506477) (lf 90117) (lf 90117)) (node (lf 12953329823) (lf 1035930175722176523) (lf 12953329823) (lf 12953329823)) (node (lf 97926681115941660810297348) (lf 900822184887795764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690018385) (lf 828752500516749320) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 79791760605869320014209030) (lf 3227993) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 2751766537) (lf 1117012563415990362) (lf 2751766537) (lf 2751766537)) (node (lf 110514207752328) (lf 8634085132875273601078) (lf 110514207752328) (lf 110514207752328)) (node (lf 991335) (lf 1071957875780075532) (lf 991335) (lf 991335))) (node (node (lf 14161191059) (lf 864774700667502616) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 8412670144302153367576) (lf 16040468655) (lf 16040468655)) (node (lf 14027448523) (lf 9150539935839179931724) (lf 14027448523) (lf 14027448523)) (node (lf 1007667) (lf 891800693055733792) (lf 1007667) (lf 1007667))) (node (node (lf 1269787) (lf 1035922479140667403) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909034) (lf 1035944469373550632) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526963769429) (lf 1103472078591655956) (lf 66526963769429) (lf 66526963769429)) (node (lf 3350935) (lf 7674728336952530599984) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 1116998268757737483) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 1026937269984591924) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214564941984) (lf 882806691161735176) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 1053967664244621323) (lf 129204227498147) (lf 129204227498147)) (node (lf 120410282221763) (lf 9150503897146556252218) (lf 120410282221763) (lf 120410282221763)) (node (lf 13355992209000575549514) (lf 8781442893991406600212) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 10268876933) (lf 1116976279532273688) (lf 10268876933) (lf 10268876933)) (node (lf 106114751783085) (lf 1008900880973791272) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553310987325458780586000) (lf 9150593983432754987092) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958517) (lf 7305676356389798494246) (lf 958517) (lf 958517))) (node (node (lf 10805797005) (lf 116553870114827) (lf 10805797005) (lf 10805797005)) (node (lf 35738356244527) (lf 1117019159478976552) (lf 35738356244527) (lf 35738356244527)) (node (lf 12765696389844703002698) (lf 134701180764196) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3326221) (lf 108863999901766) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 981896874993221643) (lf 55528894275589) (lf 55528894275589)) (node (lf 15503794375) (lf 1117019159478976564) (lf 15503794375) (lf 15503794375)) (node (lf 15504007331) (lf 6051198665889813790732) (lf 15504007331) (lf 15504007331))) (node (node (lf 385031) (lf 3457393) (lf 385031) (lf 385031)) (node (lf 1351106279510458404) (lf 1008889885857480728) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920104516) (lf 8043735284817523802176) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15906726093) (lf 7231916392896497319958) (lf 15906726093) (lf 15906726093))) (node (node (lf 100615985488019) (lf 112155286634507) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387172460461703204) (lf 1026920777309929512) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1745107) (lf 8486529217773582450784) (lf 1745107) (lf 1745107)) (node (lf 25502367860) (lf 8781559997477323096102) (lf 25502367860) (lf 25502367860))) (node (node (lf 990879889287708812) (lf 837769590141796363) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 141300197695665) (lf 9150449846254446313516) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101305051) (lf 134701986283568) (lf 15101305051) (lf 15101305051)) (node (lf 3293463) (lf 1071965570348023878) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3375437) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360931) (lf 1026937272601968724) (lf 100617059360931) (lf 100617059360931)) (node (lf 5436416069) (lf 8043699250522946633782) (lf 5436416069) (lf 5436416069)) (node (lf 7449927751) (lf 828752500785184780) (lf 7449927751) (lf 7449927751))) (node (node (lf 3288473613) (lf 3416479) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 7379535382582227583000) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 8265096218100487585864) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040911023) (lf 7231916395095520575514) (lf 16040911023) (lf 16040911023))) (node (node (lf 10330573015638421454868) (lf 136348770959400) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 100617327796375) (lf 1116998268757737512) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330671253) (lf 1103490769484300296) (lf 121510330671253) (lf 121510330671253)) (node (lf 17181819102) (lf 8781541985277836836906) (lf 17181819102) (lf 17181819102))) (node (node (lf 10805829787) (lf 1026920777309929483) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 8486511174787770613804) (lf 13624729795) (lf 13624729795)) (node (lf 15101321435) (lf 1103512764146368586) (lf 15101321435) (lf 15101321435)) (lf 3162407)))) (node (node (node (node (lf 155655) (lf 3260721) (lf 155655) (lf 155655)) (node (lf 123708011454623) (lf 1116994971498381370) (lf 123708011454623) (lf 123708011454623)) (node (lf 125907571876035) (lf 1116998268757737524) (lf 125907571876035) (lf 125907571876035)) (node (lf 1585320401457315920) (lf 747672309095251976) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 109960357789828) (lf 3391835) (lf 109960357789828) (lf 109960357789828)) (node (lf 25841543503907) (lf 1026943869671735392) (lf 25841543503907) (lf 25841543503907)) (node (lf 50033081294923) (lf 9150611981338590085174) (lf 50033081294923) (lf 50033081294923)) (node (lf 8121016361) (lf 675621312126959636) (lf 8121016361) (lf 8121016361))) (node (node (lf 12013756563) (lf 918817896196046872) (lf 12013756563) (lf 12013756563)) (node (lf 1071953480082866342) (lf 8412697165899917639704) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 13893198023) (lf 9150593979034708475980) (lf 13893198023) (lf 13893198023)) (node (lf 111830139851395718072385586) (lf 8781397866791225835556) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404368998033136959498) (lf 1116987274916986924) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 103366643826858) (lf 1026940568519524392) (lf 103366643826858) (lf 103366643826858)) (node (lf 66526426865689) (lf 1103490770289606676) (lf 66526426865689) (lf 66526426865689)) (node (lf 3383707) (lf 7674755358550294872112) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 954873081225707592) (lf 15235080355) (lf 15235080355)) (node (lf 8412634141899923931268) (lf 1008926169741606964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859683) (lf 101164197281800) (lf 1859683) (lf 1859683))) (node (node (lf 9887797105876965343236) (lf 3514795) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 129205167055019) (lf 1117018059967332363) (lf 129205167055019) (lf 129205167055019)) (node (lf 129207314800843) (lf 8634058113476532584506) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407546245323) (lf 81369766543380) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 954846693886673028) (lf 94567328481320) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12886352044) (lf 109955995041832) (lf 12886352044) (lf 12886352044)) (node (lf 123709085556937) (lf 8634112170965712289876) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147495) (lf 7305703377987562766374) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684845205) (lf 119856096297012) (lf 12684845205) (lf 12684845205)) (node (lf 96111964126363120197550110) (lf 1026915279751774252) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 104576584825607806998102042) (lf 134701180977188) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260687) (lf 999913478834339920) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 94569074278532) (lf 1035940071326973963) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 9150422830154240180278) (lf 1646665) (lf 1646665)) (node (lf 1876069) (lf 828743704692031500) (lf 1876069) (lf 1876069))) (node (node (lf 1302667) (lf 3506547) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 1116976278524985368) (lf 97318390292645) (lf 97318390292645)) (node (lf 1495239061920055308) (lf 9150539929242110165056) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906480301) (lf 8781442895090918227990) (lf 15906480301) (lf 15906480301))) (node (node (lf 6715326495144419672198) (lf 119855827861544) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 900822184887795752) (lf 1499191) (lf 1499191)) (node (lf 1794259) (lf 9150639026026098540640) (lf 1794259) (lf 1794259)) (node (lf 2105533) (lf 7231916403891613597738) (lf 2105533) (lf 2105533))) (node (node (lf 990895282853150860) (lf 900819990092513334) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1153027620096901280) (lf 7822338316140471222316) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15101305045) (lf 114361558278224) (lf 15101305045) (lf 15101305045)) (lf 3195163))) (node (node (node (lf 319495) (lf 3539277) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 1117009263874179079) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899512329) (lf 8265096208204882935862) (lf 4899512329) (lf 4899512329)) (node (lf 131407143526599) (lf 6494019602851450667020) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957257) (lf 3539325) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 8486340027006813945880) (lf 3288719403) (lf 3288719403)) (node (lf 8707854109071898083468) (lf 9150539933640156676168) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449747505) (lf 936833390794637338) (lf 7449747505) (lf 7449747505))) (node (node (lf 88520954929289) (lf 837764092583575563) (lf 88520954929289) (lf 88520954929289)) (node (lf 101167352037526) (lf 1008916274136809512) (lf 101167352037526) (lf 101167352037526)) (node (lf 9003002017000365523092) (lf 1103512759717183496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105537) (lf 1071950177185234986) (lf 2105537) (lf 2105537))) (node (node (lf 14966579355) (lf 1116992771199516683) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 9150611975841031946284) (lf 15235375299) (lf 15235375299)) (node (lf 1843423) (lf 828739306377019400) (lf 1843423) (lf 1843423)) (lf 3309863)))) (node (node (node (node (lf 548875) (lf 3424565) (lf 548875) (lf 548875)) (node (lf 123708011454617) (lf 981890277923356683) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111747322053) (lf 1117002666804314164) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025212113) (lf 765686707604766728) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 106507) (lf 3539291) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 1053965465221333003) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 9150449853951027707962) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121000009) (lf 6272631656766815633428) (lf 8121000009) (lf 8121000009))) (node (node (lf 46732801122323) (lf 981868290979348504) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719401) (lf 9150593950447406153752) (lf 3288719401) (lf 3288719401)) (node (lf 16040714439) (lf 9150639015030982262860) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 828759099465662500) (lf 1859795) (lf 1859795))) (node (node (lf 12550627475) (lf 102258474123275) (lf 12550627475) (lf 12550627475)) (node (lf 102816283967642) (lf 1026943867054456872) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526426767385) (lf 1103478676466827296) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260681) (lf 114361557975102) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597579) (lf 3309887) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 1026930675263766600) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1117012562409111604) (lf 1630279) (lf 1630279)) (node (lf 7181459523) (lf 7674737322161552801800) (lf 7181459523) (lf 7181459523))) (node (node (lf 13758472325) (lf 3506533) (lf 13758472325) (lf 13758472325)) (node (lf 8633913991695816810634) (lf 1117019159478976523) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8634058124478226456714) (lf 9150620990736868098106) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962027) (lf 7674755343157132083220) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10256632912558071889926) (lf 100064618266664) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3557187603) (lf 125351036878888) (lf 3557187603) (lf 3557187603)) (node (lf 123159329751240) (lf 8486511200076538052698) (lf 123159329751240) (lf 123159329751240)) (node (lf 1693419988264583256) (lf 909828290939273254) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10805747853) (lf 125351036878859) (lf 10805747853) (lf 10805747853)) (node (lf 35738356162593) (lf 7822239236948668891180) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610245066907) (lf 134701315194918) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195157) (lf 108857557303358) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 1026915284114751620) (lf 1117004865827602443) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 7527172402059630149686) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909316706469) (lf 7453151215494289850380) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1433735) (lf 3449251) (lf 1433735) (lf 1433735)) (node (lf 130303739125901) (lf 900803493190074392) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 9150593972437638709312) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960527) (lf 8781532967083465801750) (lf 7449960527) (lf 7449960527))) (node (node (lf 48929945346069) (lf 125353386082344) (lf 48929945346069) (lf 48929945346069)) (node (lf 65425170161703) (lf 1026922976333217832) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569875) (lf 9150639029324633423974) (lf 14698569875) (lf 14698569875)) (node (lf 1941725) (lf 101166478770218) (lf 1941725) (lf 1941725))) (node (node (lf 4228128799) (lf 918834388870463542) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 8265096202707324796972) (lf 5033730115) (lf 5033730115)) (node (lf 1810645) (lf 134703462531134) (lf 1810645) (lf 1810645)) (lf 3178785))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 26940786663461) (lf 1008926169741606923) (lf 26940786663461) (lf 26940786663461)) (node (lf 5973286921) (lf 9150539923744552026166) (lf 5973286921) (lf 5973286921)) (node (lf 130857387704518) (lf 7231916387398939181068) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 1204243) (lf 83571943735320) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 8265042148516679974936) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 8412724213885960978504) (lf 6376005711) (lf 6376005711)) (node (lf 958547) (lf 7305703374689027883040) (lf 958547) (lf 958547))) (node (node (lf 101715631349909) (lf 954857684640038923) (lf 101715631349909) (lf 101715631349909)) (node (lf 136901614297241) (lf 1117002666804314152) (lf 136901614297241) (lf 136901614297241)) (node (lf 14161600663) (lf 693631316683603980) (lf 14161600663) (lf 14161600663)) (node (lf 3162371) (lf 909828291610361904) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293657) (lf 918836587893719098) (lf 53330676293657) (lf 53330676293657)) (node (lf 46734412128323) (lf 918834384642424884) (lf 46734412128323) (lf 46734412128323)) (node (lf 14967070927) (lf 828743704423596040) (lf 14967070927) (lf 14967070927)) (lf 3195179)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1035933474257109003) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853765) (lf 1053954470104891444) (lf 117111478853765) (lf 117111478853765)) (node (lf 123709890896033) (lf 7231916385199915925512) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1155211) (lf 3277151) (lf 1155211) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 1117015860944044043) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 8265042167208377647162) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 598057) (lf 828755799856988180) (lf 598057) (lf 598057))) (node (node (lf 10182981044251920580612) (lf 1035911484024225803) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 35737416605713) (lf 9150620972045170425880) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 9150566961834990714964) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 909828290805055524) (lf 2007157) (lf 2007157))) (node (node (lf 120409073901723) (lf 109955995041803) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953559213) (lf 1035953265466703912) (lf 12953559213) (lf 12953559213)) (node (lf 103972048137830297449857048) (lf 1103478676735262756) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3195149) (lf 909834889216999492) (lf 3195149) (lf 3195149)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528357437477) (lf 1117002666804314119) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027736546106405347334) (lf 1117015860944044084) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369789635) (lf 936823495189987336) (lf 15369789635) (lf 15369789635))) (node (node (lf 253969) (lf 3506539) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 1117021359777448042) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 9150485886046581620800) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458493610) (lf 828750302432985110) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10268893331) (lf 105562176487464) (lf 10268893331) (lf 10268893331)) (node (lf 12282388627) (lf 837769590141796392) (lf 12282388627) (lf 12282388627)) (node (lf 5704933443) (lf 8634103167064992415834) (lf 5704933443) (lf 5704933443)) (node (lf 140754200461496) (lf 1071957877524906022) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14832377997) (lf 136347495333895) (lf 14832377997) (lf 14832377997)) (node (lf 175926222913568) (lf 9150404810258172526636) (lf 175926222913568) (lf 175926222913568)) (node (lf 999920078253867162) (lf 101166881923120) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162391) (lf 8781587035567761784900) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 1008922873824018516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 8486403093894271664182) (lf 5973286983) (lf 5973286983)) (node (lf 1099004218327990436) (lf 8781316788803793485836) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 130303739076749) (lf 1116976278525083672) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 7822338331533634011208) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411994799) (lf 828752501724708890) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 18143619751945) (lf 126453166161960) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512780695877238806) (lf 954868679756480552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308436063486623812) (lf 747672312786239496) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17248936159) (lf 101166478983210) (lf 17248936159) (lf 17248936159))) (node (node (lf 6375596059) (lf 954863185889493046) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 8265123224305089069100) (lf 13356277955) (lf 13356277955)) (node (lf 1576312652513886286) (lf 134703462678598) (lf 1576312652513886286) (lf 1576312652513886286)) (lf 3326241))) (node (node (node (lf 79790579942186610048679940) (lf 3473749) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670247) (lf 1026940571136852058) (lf 3288670247) (lf 3288670247)) (node (lf 114912455598217) (lf 8634058111277509328950) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071983720075411622) (lf 891813890684928012) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1812127763) (lf 83572212269080) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 9150485864056349065240) (lf 7449468967) (lf 7449468967)) (node (lf 7449731147) (lf 9150611991234194735176) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 936849888300892192) (lf 974931) (lf 974931))) (node (node (lf 828750302635278484) (lf 1008900880973791243) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1116998273120780440) (lf 1117004865827602472) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14094483606) (lf 1103490769752735756) (lf 14094483606) (lf 14094483606)) (node (lf 3252619) (lf 882802288551772208) (lf 3252619) (lf 3252619))) (node (node (lf 10625756967207516225552) (lf 981886979388424203) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 1026920777309929524) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070879) (lf 7305604282303086018568) (lf 14967070879) (lf 14967070879)) (lf 3375405))))) (node (node (node (node (node (lf 155653) (lf 3522861) (lf 155653) (lf 155653)) (node (lf 15100813471) (lf 1053944574500093963) (lf 15100813471) (lf 15100813471)) (node (lf 97926681115943860034904068) (lf 1116994970222805044) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690018337) (lf 8781388844198808289288) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 110511187370117) (lf 3277145) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288670217) (lf 1117012562409111563) (lf 3288670217) (lf 3288670217)) (node (lf 114362699792520) (lf 9150593966940080570422) (lf 114362699792520) (lf 114362699792520)) (node (lf 843849) (lf 5903633724897170210836) (lf 843849) (lf 843849))) (node (node (lf 10403111059) (lf 900803497418096664) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 8486457120597125791768) (lf 11745452199) (lf 11745452199)) (node (lf 14027448519) (lf 8634058123372137234508) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 8781587015776552484896) (lf 811091) (lf 811091))) (node (node (lf 50031738740763) (lf 1053936877918584843) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957909018) (lf 1053958868151468072) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287332377) (lf 1103478675661520916) (lf 53332287332377) (lf 53332287332377)) (node (lf 3416479) (lf 8781532981377116962864) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597573) (lf 3440955) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 1116998270033264704) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1035944469373550644) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746397716005126304) (lf 891813890416492552) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 42334217707533) (lf 3440993) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167038635) (lf 1053967666459263076) (lf 129205167038635) (lf 129205167038635)) (node (lf 129206375243971) (lf 8265096210403906191418) (lf 129206375243971) (lf 129206375243971)) (node (lf 13355992209000575549482) (lf 936849887495585812) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 14295441557) (lf 1116976278524854283) (lf 14295441557) (lf 14295441557)) (node (lf 105564995961004) (lf 1026915279751708712) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912858317001) (lf 8486529211176512684116) (lf 114912858317001) (lf 114912858317001)) (node (lf 2040053) (lf 7453250308979743342630) (lf 2040053) (lf 2040053))) (node (node (lf 12684894363) (lf 116557561364532) (lf 12684894363) (lf 12684894363)) (node (lf 35738356244511) (lf 1117021358502264872) (lf 35738356244511) (lf 35738356244511)) (node (lf 12765696389844703002650) (lf 1103490771363348516) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162383) (lf 1071965575314260038) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 1008918476045942860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503777987) (lf 1117021358502264884) (lf 15503777987) (lf 15503777987)) (node (lf 15772442819) (lf 6124985642184786214924) (lf 15772442819) (lf 15772442819))) (node (node (lf 647199) (lf 3482023) (lf 647199) (lf 647199)) (node (lf 1351106279510458380) (lf 1026904284635398168) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12248998395249496195084) (lf 8265096213702441074752) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15906726061) (lf 7305703369191469744150) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671546515) (lf 112159514787880) (lf 10671546515) (lf 10671546515)) (node (lf 1387172460461703188) (lf 1035927976698888232) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14698586323) (lf 8634103170363527299168) (lf 14698586323) (lf 14698586323)) (node (lf 2105589) (lf 936839987864404006) (lf 2105589) (lf 2105589))) (node (node (lf 990895282853200020) (lf 837769595577647158) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 141300197695649) (lf 7822320301741961707564) (lf 141300197695649) (lf 141300197695649)) (node (lf 14832853205) (lf 1103512762401538096) (lf 14832853205) (lf 14832853205)) (node (lf 3326231) (lf 936859779073704010) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298467) (lf 1035944471588290644) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 8265060179407863906358) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 7231862344203410636812) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435957261) (lf 3441021) (lf 5435957261) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 7822257240352062128152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 8412670170690432434248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1076488969238724782) (lf 792718202718519322) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 88520954929301) (lf 94561490010123) (lf 88520954929301) (lf 88520954929301)) (node (lf 101167352135846) (lf 918844280247222312) (lf 101167352135846) (lf 101167352135846)) (node (lf 1098999269653364932) (lf 1103492968507588616) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1949918) (lf 7674755355251759988778) (lf 1949918) (lf 1949918))) (node (node (lf 10805829783) (lf 1035927976698888203) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 8634085127377715462188) (lf 14161600707) (lf 14161600707)) (node (lf 123710025195727) (lf 134704133767248) (lf 123710025195727) (lf 123710025195727)) (lf 3211559)))) (node (node (node (node (lf 548871) (lf 3309873) (lf 548871) (lf 548871)) (node (lf 12953329817) (lf 900825487650652224) (lf 12953329817) (lf 12953329817)) (node (lf 117111747289283) (lf 954873077803057204) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401457315872) (lf 8781397851398063046664) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 900803497552822404) (lf 3440987) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 32438747504683) (lf 1035951066443415563) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829174317131) (lf 8634112154473037873206) (lf 58829174317131) (lf 58829174317131)) (node (lf 991333) (lf 8781325800401094754324) (lf 991333) (lf 991333))) (node (node (lf 14161240211) (lf 954846692946640920) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 9150566928849641881624) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 8486529206778466173004) (lf 14966972619) (lf 14966972619)) (node (lf 2007267) (lf 828755800930730020) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897410068490) (lf 100064618266676) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103366643826842) (lf 1035947767908483112) (lf 103366643826842) (lf 103366643826842)) (node (lf 66526963769417) (lf 765696607303057434) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 936845485422542896) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3162431) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 1008916274136809479) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 1026940568519524404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913040483) (lf 1071957875511640072) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 1117018061242564708) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314768067) (lf 9150566947541339553850) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407546245291) (lf 1071938082557116436) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1237015) (lf 9060122664) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 116553870114856) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 9150621005030519259220) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147447) (lf 101166210334758) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832328853) (lf 123154362794036) (lf 14832328853) (lf 14832328853)) (node (lf 11732417495893667069982) (lf 1116987273641361452) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610379350219) (lf 101166210785318) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293455) (lf 1071971072872398928) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 125355869642914) (lf 1035940073810214988) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535120453701) (lf 7822284278442500816950) (lf 44535120453701) (lf 44535120453701)) (node (lf 6778560549) (lf 666609714825691148) (lf 6778560549) (lf 6778560549))) (node (node (lf 1433739) (lf 3252619) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 8264916047727113371672) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912724082885) (lf 8634058116775067467840) (lf 114912724082885) (lf 114912724082885)) (node (lf 1067481769849749676) (lf 936849887629803542) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1253401) (lf 119856096297000) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 954865381221548072) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728707) (lf 8634112179761805312100) (lf 1728707) (lf 1728707)) (node (lf 2007277) (lf 7305703380186586021930) (lf 2007277) (lf 2007277))) (node (node (lf 1302559) (lf 900819985864507403) (lf 1302559) (lf 1302559)) (node (lf 1153027620096835744) (lf 8265060173910305767468) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15101305037) (lf 134704134553680) (lf 15101305037) (lf 15101305037)) (lf 3244315))) (node (node (node (lf 581639) (lf 3178833) (lf 581639) (lf 581639)) (node (lf 1035927981061849222) (lf 1117009264881107028) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973352521) (lf 8412670160794827784246) (lf 5973352521) (lf 5973352521)) (node (lf 131407143526567) (lf 828755799320117260) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 9150422813661565763608) (lf 3288719399) (lf 3288719399)) (node (lf 1695823) (lf 8265123239698251857992) (lf 1695823) (lf 1695823)) (node (lf 663601) (lf 828752502127362080) (lf 663601) (lf 663601))) (node (node (lf 101715631349911) (lf 864785690750451723) (lf 101715631349911) (lf 101715631349911)) (node (lf 100617260679318) (lf 1026930672914726952) (lf 100617260679318) (lf 100617260679318)) (node (lf 1098999269653250196) (lf 666609718516678668) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17249018081) (lf 101166881423408) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966579351) (lf 1116992772475125814) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 9150620983040286703660) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101321375) (lf 630578718783406088) (lf 15101321375) (lf 15101321375)) (lf 3326247)))) (node (node (node (node (lf 286739) (lf 3473717) (lf 286739) (lf 286739)) (node (lf 1008911880453079192) (lf 1008911878976176192) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125907840344261) (lf 954875276826345524) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345490641) (lf 7305676339897124077576) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 221195) (lf 3162463) (lf 221195) (lf 221195)) (node (lf 58827831894059) (lf 1053965467436007520) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979607107) (lf 7527172404258653405242) (lf 58829979607107) (lf 58829979607107)) (node (lf 8120999977) (lf 6493992585651732906004) (lf 8120999977) (lf 8120999977))) (node (node (lf 46732801155093) (lf 1008889888475185176) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362477615) (lf 8486529178191163850776) (lf 4362477615) (lf 4362477615)) (node (lf 16040845519) (lf 8265123246295321624660) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 8781442902787499622436) (lf 1859763) (lf 1859763))) (node (node (lf 14698111123) (lf 102263909990452) (lf 14698111123) (lf 14698111123)) (node (lf 12953559227) (lf 1035951066443415592) (lf 12953559227) (lf 12953559227)) (node (lf 12691792317210304249880) (lf 1103490771094913056) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3293449) (lf 12348751934) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 29139809902627) (lf 1026930675532202056) (lf 29139809902627) (lf 29139809902627)) (node (lf 12027628456416746422278) (lf 1026943867054456884) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7181459491) (lf 891787498916200456) (lf 7181459491) (lf 7181459491))) (node (node (lf 112711552835717) (lf 3359083) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913990596238000266) (lf 1117019160754192486) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8634058123378647646346) (lf 9150639005135377612858) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411765419) (lf 8781559987581718446100) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10256632915856673923078) (lf 100059182333963) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 3959873587) (lf 126450682724392) (lf 3959873587) (lf 3959873587)) (node (lf 123159329734856) (lf 8634085152666482901082) (lf 123159329734856) (lf 123159329734856)) (node (lf 17181909236) (lf 936849888703545382) (lf 17181909236) (lf 17181909236))) (node (node (lf 12684894357) (lf 126450682724363) (lf 12684894357) (lf 12684894357)) (node (lf 175926223028272) (lf 8264961094718503436332) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245001371) (lf 909820591069544490) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227925) (lf 114355115524158) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (node (lf 125355869642884) (lf 1117004867103031372) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852103) (lf 7822320307239519846454) (lf 48933703852103) (lf 48933703852103)) (node (lf 130307497435301) (lf 7674512144379207122956) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1695879) (lf 3473785) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 1008889885857579032) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 9150611986836148224064) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449960495) (lf 7674755344256643710998) (lf 7449960495) (lf 7449960495))) (node (node (lf 18143619768329) (lf 125351036780555) (lf 18143619768329) (lf 18143619768329)) (node (lf 65425170161687) (lf 1053944574500093992) (lf 65425170161687) (lf 65425170161687)) (node (lf 1744981) (lf 1103458883646619656) (lf 1744981) (lf 1744981)) (node (lf 1941693) (lf 891813892698193962) (lf 1941693) (lf 1941693))) (node (node (lf 6375612447) (lf 954863182198259719) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 8412670155297269645356) (lf 5033746499) (lf 5033746499)) (node (lf 1810637) (lf 16442392638) (lf 1810637) (lf 1810637)) (lf 3211553))) (node (node (node (lf 1630343) (lf 3375445) (lf 1630343) (lf 1630343)) (node (lf 22542605918217) (lf 1008926172627337306) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 8265123229802647207990) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857387704486) (lf 792710506137124876) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1543675923) (lf 83572212170776) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 8412616101106624823320) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 8634085142770878251080) (lf 7449747535) (lf 7449747535)) (node (lf 958515) (lf 7674638256163890004000) (lf 958515) (lf 958515))) (node (node (lf 101715094446217) (lf 954857688331354156) (lf 101715094446217) (lf 101715094446217)) (node (lf 136352328261814) (lf 954875276826345512) (lf 136352328261814) (lf 136352328261814)) (node (lf 14966907031) (lf 1103472078054785036) (lf 14966907031) (lf 14966907031)) (node (lf 3187075) (lf 936849889374634032) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293649) (lf 954865384644313146) (lf 53330676293649) (lf 53330676293649)) (node (lf 46734412161093) (lf 954863182198259764) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827035) (lf 828744803935240200) (lf 1827035) (lf 1827035)) (lf 3244331)))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 1035933476740448320) (lf 2886000675) (lf 2886000675)) (node (lf 125907571875973) (lf 1117004865827602484) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345375905) (lf 7674638242969750470664) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1269899) (lf 3318163) (lf 1269899) (lf 1269899)) (node (lf 102816082665643) (lf 1117015862219309152) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291233317385788735498) (lf 8412616119798322495546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8120770601) (lf 828759098391920660) (lf 8120770601) (lf 8120770601))) (node (node (lf 10268876947) (lf 1053925884748972056) (lf 10268876947) (lf 10268876947)) (node (lf 4362477613) (lf 9150638986443679940632) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 8412724220483030745172) (lf 5436448841) (lf 5436448841)) (node (lf 991349) (lf 1071957877390688292) (lf 991349) (lf 991349))) (node (node (lf 120409073868947) (lf 112155286732811) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581245) (lf 1053967664244621352) (lf 1581245) (lf 1581245)) (node (lf 1794139) (lf 792723702625468452) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 936856486981271620) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3473729) (lf 1089541) (lf 1089541)) (node (lf 55528894308389) (lf 1117002667811340360) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106338197510) (lf 1035953265466703924) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789603) (lf 5534689831825006821388) (lf 15369789603) (lf 15369789603))) (node (node (lf 385041) (lf 3539307) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 837753097467265048) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 7822338327135587500096) (lf 44535388921869) (lf 44535388921869)) (node (lf 1062978719843958954) (lf 8781370837496880168982) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 100615985504407) (lf 105562444922920) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824099) (lf 900819985864507432) (lf 12550824099) (lf 12550824099)) (node (lf 5704933395) (lf 9150612001129799385178) (lf 5704933395) (lf 5704933395)) (node (lf 1007723) (lf 7453376409769309945894) (lf 1007723) (lf 1007723))) (node (node (lf 12684796045) (lf 136348502523956) (lf 12684796045) (lf 12684796045)) (node (lf 106115557171377) (lf 7379535393577343860780) (lf 106115557171377) (lf 106115557171377)) (node (lf 999920078253801626) (lf 1103490772168654896) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211543) (lf 1071964470836396100) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 1008922871206674443) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166964745) (lf 8633977046484216512566) (lf 48933166964745) (lf 48933166964745)) (node (lf 9003074083391570215076) (lf 6272586616372495335436) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 927837191354269830) (lf 3219847) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 6936768500368374268044) (lf 7379517368183718068248) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301325) (lf 8265060189303468556360) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943823) (lf 828753601236353050) (lf 16040943823) (lf 16040943823))) (node (node (lf 48930482233365) (lf 128652189450280) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717107957927) (lf 1026926274868150312) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544308436063486623764) (lf 1103478674856214536) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17181819102) (lf 1071957877793341482) (lf 17181819102) (lf 17181819102))) (node (node (lf 4228112407) (lf 981884780365135883) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 8634058105779951190060) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756454942) (lf 936859781019861066) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3178789))) (node (node (node (lf 79791760533807327459983364) (lf 3490133) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 2751782921) (lf 1035947767908483083) (lf 2751782921) (lf 2751782921)) (node (lf 114362699792580) (lf 9150566945342316298294) (lf 114362699792580) (lf 114362699792580)) (node (lf 843877) (lf 909828289194442764) (lf 843877) (lf 843877))) (node (node (lf 10134659219) (lf 819738704125280280) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 7822338305145354944536) (lf 7449600047) (lf 7449600047)) (node (lf 6375989319) (lf 9150620998433449492552) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 101165807894560) (lf 974899) (lf 974899))) (node (node (lf 828746454143238280) (lf 1008900883859898412) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136352328261784) (lf 981901273039798312) (lf 136352328261784) (lf 136352328261784)) (node (lf 14899789974) (lf 1103492968776024076) (lf 14899789974) (lf 14899789974)) (node (lf 3260675) (lf 96762929332272) (lf 3260675) (lf 3260675))) (node (node (lf 87046201075363972919787536) (lf 981886982677020730) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734412128261) (lf 1035927976698888244) (lf 46734412128261) (lf 46734412128261)) (node (lf 1827023) (lf 828750301493461000) (lf 1827023) (lf 1827023)) (lf 3391789))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 286725) (lf 286725)) (node (lf 106113677910169) (lf 1116994971229945914) (lf 106113677910169) (lf 106113677910169)) (node (lf 112713432342723) (lf 954868679756480564) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332689952801) (lf 6494001586253917896712) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 83572078723204) (lf 3342681) (lf 83572078723204) (lf 83572078723204)) (node (lf 10920688686960707141640) (lf 1117012563684425818) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 114362699776136) (lf 8486529194683838267446) (lf 114362699776136) (lf 114362699776136)) (node (lf 843817) (lf 6493929535256949604372) (lf 843817) (lf 843817))) (node (node (lf 12013723795) (lf 900803497686532120) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 9150539907251877609496) (lf 16040452267) (lf 16040452267)) (node (lf 14966989007) (lf 9150566957436944203852) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 6494001601647080685604) (lf 811059) (lf 811059))) (node (node (lf 50031738707987) (lf 1116987274648551468) (lf 50031738707987) (lf 50031738707987)) (node (lf 11585104749883086422042) (lf 1117009263874179112) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526426865737) (lf 134702523645972) (lf 66526426865737) (lf 66526426865737)) (node (lf 3482023) (lf 7453376415266868084784) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1138823) (lf 3473723) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 918844284475113544) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167502018) (lf 1053958868151468084) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564843680) (lf 909828288926007304) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 42334217674757) (lf 3473761) (lf 42334217674757) (lf 42334217674757)) (node (lf 102816082649251) (lf 1117018059967332359) (lf 102816082649251) (lf 102816082649251)) (node (lf 129207314784459) (lf 9150539925943575281722) (lf 129207314784459) (lf 129207314784459)) (node (lf 13355992209000575352874) (lf 101165002588180) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 117108257235077) (lf 1116976279800709144) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879694508) (lf 1116987273641295912) (lf 11879694508) (lf 11879694508)) (node (lf 123709085573325) (lf 8634103163766457532500) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007269) (lf 8781415882289246978086) (lf 2007269) (lf 2007269))) (node (node (lf 14832378011) (lf 119855827861556) (lf 14832378011) (lf 14832378011)) (node (lf 35738356211759) (lf 954857684640104492) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765696389844702937114) (lf 1103492970386636836) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211535) (lf 936859785516154954) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565667) (lf 1026932871938015243) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 7527109351664846848054) (lf 15503843527) (lf 15503843527)) (node (lf 15772442787) (lf 6272559594774731063308) (lf 15772442787) (lf 15772442787))) (node (node (lf 647215) (lf 3359091) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 1035911484024356888) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1495239061920104460) (lf 8412670166292385923136) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906676941) (lf 7674638250666331865110) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282159251) (lf 116557292929064) (lf 12282159251) (lf 12282159251)) (node (lf 11363716796102272647188) (lf 1053942375476805672) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14295916739) (lf 9150612004428334268512) (lf 14295916739) (lf 14295916739)) (node (lf 2105581) (lf 828759099868315690) (lf 2105581) (lf 2105581))) (node (node (lf 990895282853200012) (lf 864791188308672523) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 141300197630113) (lf 8265042159511796252716) (lf 141300197630113) (lf 141300197630113)) (node (lf 14832853197) (lf 134703329247300) (lf 14832853197) (lf 14832853197)) (node (lf 3408153) (lf 8781587038866296668234) (lf 3408153) (lf 3408153)))) (node (node (node (lf 73735) (lf 3457357) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 1035944469373550603) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286981) (lf 9150503894947532996662) (lf 5973286981) (lf 5973286981)) (node (lf 6912794663) (lf 828753600296828940) (lf 6912794663) (lf 6912794663))) (node (node (lf 2214731785) (lf 3473789) (lf 2214731785) (lf 2214731785)) (node (lf 8707709976289488437388) (lf 8264979098121896673304) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 8486457146985404858440) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909393) (lf 936849887898239002) (lf 909393) (lf 909393))) (node (node (lf 84122774184073) (lf 94567328546860) (lf 84122774184073) (lf 84122774184073)) (node (lf 101167352135830) (lf 954873077803057192) (lf 101167352135830) (lf 101167352135830)) (node (lf 1098999269653364884) (lf 1103496267042521096) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2105593) (lf 909820589123387434) (lf 2105593) (lf 2105593))) (node (node (lf 14966595743) (lf 1116992771199516679) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 9150593961442522431532) (lf 15235342531) (lf 15235342531)) (node (lf 15101321435) (lf 1103512764549021776) (lf 15101321435) (lf 15101321435)) (lf 3227943)))) (node (node (node (node (lf 155659) (lf 3375413) (lf 155659) (lf 155659)) (node (lf 15100813465) (lf 900825487919087680) (lf 15100813465) (lf 15100813465)) (node (lf 125907840311491) (lf 981894675969933364) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457250336) (lf 6494019600652427411464) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 109961364447366) (lf 3473755) (lf 109961364447366) (lf 109961364447366)) (node (lf 32438613270563) (lf 1035951068926492768) (lf 32438613270563) (lf 32438613270563)) (node (lf 50032947060803) (lf 9150620988537844842550) (lf 50032947060803) (lf 50032947060803)) (node (lf 827465) (lf 6493947549655459119124) (lf 827465) (lf 827465))) (node (node (lf 7748434236364146507923) (lf 954846693215076376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 8412724187497681911832) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040714443) (lf 9150611993433217990732) (lf 16040714443) (lf 16040714443)) (node (lf 2007251) (lf 7453250307880231714852) (lf 2007251) (lf 2007251))) (node (node (lf 12550660251) (lf 100059182432267) (lf 12550660251) (lf 12550660251)) (node (lf 103366643761306) (lf 1053962166686400552) (lf 103366643761306) (lf 103366643761306)) (node (lf 53332287234073) (lf 909811795379175450) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211529) (lf 1071953475720118320) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3244351) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 1008916276754251848) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 1035947767908483124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181475939) (lf 891787497708175368) (lf 7181475939) (lf 7181475939))) (node (node (lf 9887797121270329483274) (lf 3424613) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 6862972516324592599178) (lf 1053968763756265483) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 9150593969139103825978) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130307900137643) (lf 8781532965983954173972) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 84022336846697872777953286) (lf 3489988619) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 119852807651368) (lf 3691421747) (lf 3691421747)) (node (lf 114912791199944) (lf 9150639019429028773972) (lf 114912791199944) (lf 114912791199944)) (node (lf 7986798647) (lf 882806693175001126) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684845197) (lf 123151745187851) (lf 12684845197) (lf 12684845197)) (node (lf 11732412989545260630046) (lf 7379517379178834346028) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 121510733373595) (lf 134702523793446) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326223) (lf 936856480001851454) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 1026915284114751620) (lf 1053954470104891403) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 8412580088802280210486) (lf 48933166964805) (lf 48933166964805)) (node (lf 13134604253569890156580) (lf 7231790286609372577804) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1695883) (lf 3408249) (lf 1695883) (lf 1695883)) (node (lf 130304007577771) (lf 8412490000317058220056) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301387) (lf 9150566950839874437184) (lf 121510062301387) (lf 121510062301387)) (node (lf 1957999) (lf 101165136805910) (lf 1957999) (lf 1957999))) (node (node (lf 18143619768341) (lf 123154362794024) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638307680279) (lf 981886979388424232) (lf 34638307680279) (lf 34638307680279)) (node (lf 1728659) (lf 9150621013826612281444) (lf 1728659) (lf 1728659)) (node (lf 2007261) (lf 7453277332776530870314) (lf 2007261) (lf 2007261))) (node (node (lf 2214846491) (lf 918834384642424839) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 9150503889449974857772) (lf 1597507) (lf 1597507)) (node (lf 1843421) (lf 16443179096) (lf 1843421) (lf 1843421)) (lf 3277083))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (node (lf 1035927981531652230) (lf 1117009263874179083) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852041) (lf 8486457137089800208438) (lf 48933703852041) (lf 48933703852041)) (node (lf 127008828350631) (lf 7453250294686092181516) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436088337) (lf 9060024331) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 9150449835259330035736) (lf 4228259887) (lf 4228259887)) (node (lf 5436465227) (lf 8634058121173113978952) (lf 5436465227) (lf 5436465227)) (node (lf 202317522141232) (lf 828753601639006240) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 101715094462601) (lf 900814492802809900) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719513) (lf 1035937872303685672) (lf 106115288719513) (lf 106115288719513)) (node (lf 14967005383) (lf 1103463281961631756) (lf 14967005383) (lf 14967005383)) (node (lf 17249018049) (lf 882806693846089776) (lf 17249018049) (lf 17249018049))) (node (node (lf 999887088878043286) (lf 864793387331960843) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1613893) (lf 9150638997438796218412) (lf 1613893) (lf 1613893)) (node (lf 15101321423) (lf 7231754255613330292744) (lf 15101321423) (lf 15101321423)) (lf 3457321)))) (node (node (node (node (lf 548883) (lf 3506485) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 1026926274868150283) (lf 1335331) (lf 1335331)) (node (lf 112713432342661) (lf 981896874993221684) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025113761) (lf 828759097586614280) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 352267) (lf 3211615) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 1117015860944044039) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 7822320309438543102010) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991305) (lf 828753600833699860) (lf 991305) (lf 991305))) (node (node (lf 46732801122309) (lf 1008889888743620632) (lf 46732801122309) (lf 46732801122309)) (node (lf 35737416605737) (lf 8634103130781108699160) (lf 35737416605737) (lf 35737416605737)) (node (lf 1712209) (lf 8412697198885266473044) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 101166076117028) (lf 1728691) (lf 1728691))) (node (node (lf 14698373275) (lf 105557411659787) (lf 14698373275) (lf 14698373275)) (node (lf 12685107373) (lf 1053965465221333032) (lf 12685107373) (lf 12685107373)) (node (lf 12691900403601361141784) (lf 1103492970118201376) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326217) (lf 130854232637502) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (node (lf 29140078338083) (lf 1035937874518523976) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217785703672605851654) (lf 1035951066443415604) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504023779) (lf 8781541966586139164680) (lf 15504023779) (lf 15504023779))) (node (node (lf 13758734477) (lf 3441003) (lf 13758734477) (lf 13758734477)) (node (lf 8633913991695749628042) (lf 1117021359509012586) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 7822320312737077985344) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458690250) (lf 8781587009179482718228) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10256632915856606773254) (lf 102258474024971) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550856883) (lf 128649974415400) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 9150593986731289870426) (lf 1728595) (lf 1728595)) (node (lf 140754200461496) (lf 101166210547750) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 14832378005) (lf 128649974415371) (lf 14832378005) (lf 14832378005)) (node (lf 175926223028256) (lf 8412535047308448284716) (lf 175926223028256) (lf 175926223028256)) (node (lf 120410684874907) (lf 936842188833816618) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277077) (lf 1071971067906097214) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 981901273039798283) (lf 1368103) (lf 1368103)) (node (lf 5436416071) (lf 8043681236124437119030) (lf 5436416071) (lf 5436416071)) (node (lf 1099008066820260036) (lf 666609716570521612) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1433759) (lf 3506553) (lf 1433759) (lf 1433759)) (node (lf 130304007577741) (lf 1026904284635496472) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 9150620994035402981440) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943847) (lf 936831191771381782) (lf 16040943847) (lf 16040943847))) (node (node (lf 48930482233367) (lf 125353654517800) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512784544503578662) (lf 1116994970222805032) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 48933972369429) (lf 1103469878763061256) (lf 48933972369429) (lf 48933972369429)) (node (lf 1810621) (lf 909828291207708714) (lf 1810621) (lf 1810621))) (node (node (lf 2080595991) (lf 954863185621057590) (lf 2080595991) (lf 2080595991)) (node (lf 6644359235) (lf 8634031084182186917932) (lf 6644359235) (lf 6644359235)) (node (lf 1826911) (lf 1103492972668338246) (lf 1826911) (lf 1826911)) (lf 3244321))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 2751782949) (lf 1026940570868416602) (lf 2751782949) (lf 2751782949)) (node (lf 110514274869385) (lf 8412697182392592056374) (lf 110514274869385) (lf 110514274869385)) (node (lf 127008761233574) (lf 101164465504268) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1812111379) (lf 774702708119928856) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 8486403077401597247512) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 9150593976835685220424) (lf 5302214727) (lf 5302214727)) (node (lf 1007735) (lf 792721501253402656) (lf 1007735) (lf 1007735))) (node (node (lf 101715631349897) (lf 981879282806915083) (lf 101715631349897) (lf 101715631349897)) (node (lf 1116998273120780440) (lf 1008918473160097832) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14899888326) (lf 765688910319009804) (lf 14899888326) (lf 14899888326)) (node (lf 3195139) (lf 101166881636400) (lf 3195139) (lf 3195139))) (node (node (lf 10625612834976808763408) (lf 954865381221548043) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55530505183301) (lf 981884780365135924) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070879) (lf 675614715057192968) (lf 14967070879) (lf 14967070879)) (lf 3260715)))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 1053947873035026443) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 981901273039798324) (lf 125908377247941) (lf 125908377247941)) (node (lf 1153045214564942032) (lf 792708307113869320) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 1400971) (lf 3342687) (lf 1400971) (lf 1400971)) (node (lf 129204361732267) (lf 1035953265466703883) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410416455883) (lf 8633977048683239768122) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 792714902438805524) (lf 1925227) (lf 1925227))) (node (node (lf 117108257235091) (lf 1053925885017407512) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362477609) (lf 837764092583575592) (lf 4362477609) (lf 4362477609)) (node (lf 6510223437) (lf 8486511196778003169364) (lf 6510223437) (lf 6510223437)) (node (lf 958565) (lf 6494019617145101828134) (lf 958565) (lf 958565))) (node (node (lf 8043618172539877081226) (lf 112159514787892) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548461) (lf 1117018059967332392) (lf 1548461) (lf 1548461)) (node (lf 52232909840411) (lf 134702523777060) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 1071964475802632260) (lf 3260685) (lf 3260685)))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 29140078338053) (lf 1117002666804314123) (lf 29140078338053) (lf 29140078338053)) (node (lf 13490512067) (lf 1053967664244621364) (lf 13490512067) (lf 13490512067)) (node (lf 15772475619) (lf 5682263784414951669772) (lf 15772475619) (lf 15772475619))) (node (node (lf 647185) (lf 3285391) (lf 647185) (lf 647185)) (node (lf 24741897609229) (lf 900803493189976088) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 8265060184905422045248) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071985919098699946) (lf 828753600967917590) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10671562903) (lf 109960223064104) (lf 10671562903) (lf 10671562903)) (node (lf 12550824083) (lf 954863182198259752) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 9150621008329054142554) (lf 6107586627) (lf 6107586627)) (node (lf 1007707) (lf 7674737338654227218470) (lf 1007707) (lf 1007707))) (node (node (lf 14832279693) (lf 136347495333899) (lf 14832279693) (lf 14832279693)) (node (lf 106115557105825) (lf 9150422824656682041388) (lf 106115557105825) (lf 106115557105825)) (node (lf 990912328639266970) (lf 1103492971191943216) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227927) (lf 8781560015069509140550) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 1008922874092453972) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528713) (lf 9150485880549023481910) (lf 4899528713) (lf 4899528713)) (node (lf 1099008066820014244) (lf 7453178237092054122508) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1140957193) (lf 3375485) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488486564) (lf 8412535036313332006936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 9150503904843137646664) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943791) (lf 7305658335394219212826) (lf 16040943791) (lf 16040943791))) (node (node (lf 48929945329673) (lf 136348502523944) (lf 48929945329673) (lf 48929945329673)) (node (lf 101717107957911) (lf 1035933474257109032) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308434414017740820) (lf 134699301715976) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2097390) (lf 909820588183765034) (lf 2097390) (lf 2097390))) (node (node (lf 6375596055) (lf 981884783653765174) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 9150566939844758159404) (lf 14161584323) (lf 14161584323)) (node (lf 1576312652513787934) (lf 1103496271471706186) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3227941))) (node (node (node (lf 79791760605864921497911300) (lf 3539285) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 1053962166686400523) (lf 26940786647049) (lf 26940786647049)) (node (lf 936859236700815496) (lf 8412724203990356328502) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8121016421) (lf 936849886958714892) (lf 8121016421) (lf 8121016421))) (node (node (lf 10403094675) (lf 819738704393715736) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 9150503878454858579992) (lf 11879702699) (lf 11879702699)) (node (lf 7449731143) (lf 9150639012831959007304) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 882793492458749984) (lf 1007715) (lf 1007715))) (node (node (lf 828750302635278472) (lf 1026915279751708683) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 1008922871206674472) (lf 1531963) (lf 1531963)) (node (lf 122059885166742) (lf 1103496267310956556) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293443) (lf 1071953475719905328) (lf 3293443) (lf 3293443))) (node (node (lf 10625756967207516176400) (lf 1008908580441292858) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 97926090784102505085681668) (lf 1053942375476805684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826975) (lf 6125057697579801018376) (lf 1826975) (lf 1826975)) (lf 3440941))))))
set_option maxRecDepth 524288 in
private def p37498 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5bc043512580ae4062891c50501b9448628380dca23f052c01090c8a1fb059c04347bf86060ca23dbc8bf0f6d1ea603380c900ce1ea446687bf21fa04ba88ec3b303ed446e04b90a0a23321343c650dba1b607f288bc2f320e9216e46e885aa22b027c17f80dc8967028425947a580ce03243d288db0f1a01fc003825490a303243d287a911b623343c6885100fa002421a44b7814212da889c07306020372888c4650a4544360ec80952219443e06d83268fd70d443f5510d81f60d44850510b807e02b2884c6010bbd1e0607484f70f014416277806707aa4412883c067220b116421b47af8f5e0322881c2b9064d04c603381550261440606b8326a1ff1a8424e50fd869609a287dc79110e11e06142845f0ef7019c3bd43558f0210ea1a7c355069e3fb287cc7a50191095612a825ca1ef1e4440450f580ce0114235807ca1e7073406b83ad20ff0ec419447eb80ce42b444e87eb04b60054003907ea15b019c3ca87c3215943c60338155026920c645f8830a1df035c19450eda14e1f32844c01b019242243bb47f9913a1fe2423c8cd108d43ae11082e290af20d442b47838f060322874c05d05a2439e110824a8f4f1e9c064508b870203248458188a1cb43040fb50e380ce037c054807d21c31e443ce50df81f604ba14bc381052d230e03988c2a1bb025c14b482391c6208a86dd0a70fad436645f87f6a1af21cc41a87a28f431fe444e87a0a1ab0c0419450d3860209a2470c743119e238c47047ef902a23143f747338e3a14e42c5873291870c044615041a0821832445c8e31115434618f83b491a3234c468487791c621da867c72306620d12410c3b50f171e2c41050cd84220f32865c33106851ece3d988dd0f1d43260b58086a18f142406e50c5843e092a3f9c0c921121fca3f8c8db0fe1430e46687e6a1831f5c3c8c8cd0f2142fe0348130a14301a485050bd91da2082044c05501111e6e46e879a9fdb1c2c3a18fed118d42ee46e87f2a16301ac858509f839e1f8e06480ab0f071e9446d87988f03215c06487830f5d1dd63f187eb0eea1e043c68855213d42e63d480c88ef703243d287a90eea1dec3c68851213f427c03f50b7819210dc3d490b5919a2142859c7eb113a2152858c21d04b942be1ea843ca15b01ec002812e900f02a4190879b11ba201a855c0a12153140c06e50a5a14a0322851d0a30191429e46687bea14b1efc46687a8a1471eac815812ea14303243d4877b0f7e04da406c7811019427e00484368f77236c3dd508580d2421284ec14d010d426e034804301ce055484cc07b20e70324839878ca12f22fc3e75095909a1f4a83dd07b0fc5424e0eb812ea123236c3f147cb91ba1f2a426c8db1099423e06487a90ef6214421a508d8192422e3e5908991ba1e9a843c7d303f1421607d908381921ea43bd87bf0261420607e814a8f831f0445f87e8a0ff04bc03d907d8f7641ee46d878ca0f31f5483bc8dd0f65408605090208f5b1e043f542558fd603243c087ac849b09340118254833f02740cf5075843a096a0cfc105033d41ce46d87a49187087c134408d80de02323c3c787118541c601280390495401602c900491bf237c3a1506f813a067a836c4330af541ae1b7814106720d9a834c729082617442b2505da0ba208239bc7290e6d1e26114822b0e311cd639287348e67157443e87330f12235a833c14106d14196290860a9023238c40850618e86183c83088e086e31c943b783710e6d20de811803a8f171e2c41b5063876e0d6441b881b91da206a830c8e31145417e39485430ba604942b3505d91da203a812c34510271d0c8128812a0b70edc82cc8390f0b1e144708742a0af1c7439948c991921c2a43cc8d310f14156085871890eb21d4444c8ed1111414e1088628a0a30e341c7833d0561413e4698812a09b08bc18382b0a0970e743ac5049860a0ac2823c5d10d8e107c27050458036210c46d8772a087182c820c8d111a6229281fc021006e10a281ec22304420e4281dc5750ade043a81cc06f010d402e1f1900aa06f028428583e3096d3436686867d0d1a3442686cd0f0d06343281ad0351c76115c71a473b8eda1cea81ac46d08b638ca819c397072120b646d882ca0631dac817c39b0eb102260378171011100060048005000213c422a8435026240b6429902b917e1f02814c0cf01aa00ea813c743115e409646988e4a047088c1128718a043143425b501f8a2a037280ec7130af1406e3b7873aa03301bc0bb8086912b236c44a50178b9a13aa80ac7250e6d404e30b90118a0e14ca807c06f011540361e08328a017028428584aea013187430d87588c2b185430987589fff02841ee8ffea00f141403a847507b611227fec5051ff94016037847b0115400e037850508f21122800c06f08f602227ffc4cd0a0612ba7fec4790a653fee3a183b511c2238c41c4ff98e5a16443994ff78baa0e7c3ac4ff58baa1d627f9c73f09223fc62d18fef8e8622247f6c8ed11bd0ace18382b29fd7089c1574fe98e7e12443534fe785863f963a18801118a239a7f1c70f0d963f862e687589fbf1cfc24885a89fbb19c47e74fdb8a5203727ecc7130cee19cc18482689faf1c7439687329fab151c2a4803a9fa71c7439986fd06853f463a0833507420e0a7e7c227060a09c27e6c31d05853f2e28e85211a15) (ReplayFast.packedGroup 6 0x14c28f9c505089147c609585d3038d45de2a1856485af0b5c8bb51ef80a60b5405c85d5038a0e7419551ed8a72168a8f5c4f310b147a6181875ea3cf185c10a51e5877a1d628f1c7690bd61d828f0c03f08ca13048efc07d23bb438405551db83da052a8ecc6c30d79475e36e875ca10f1eec84351d58c72195a8e9c39f0391459e02a9166a3a305bc89e51cf86060c92896c0712259473617b90b8a3971dac3af51c98ba21d628e3c38105ea1f243f891c5002a0a6a8e2c38103b206223fac21b05321fd412251c38c7e1af28e0c54320d146fe3048522a37b0f4421a51bb83f202ac8dcc79b0fa946de1a5825ea36b18e435e51b38f6a1e728d8c477011946be3e4818aa35b0cc41c151ab898202aa8d4c78d234f1eec8b951a58686204441c83b4a34718240fc51a1a04609428cfc5050a59467619a8385233742f446f51998ca61c628cbc3db0851464e42c87af0f1a215c8c9519588de182404187930fb207e28c9c07f001210d28c8c25d231f1fb442b8438a31303bc8c4518d8c9a09128c5c559023540f681e824aa31318248c3c859210d43b685f90ed0315461608d91838f6e1df28c0c89b0bbd45fe8118252a2fb41ec88b517b8a260f6c224517987a210da8bbc4df017145d607e814aa2e7075c07d90bea2e3144c06e42e1808e02a216ec2e10eaa0b728b7c4150cad089612582250d7945b63618758a2d7409c327516982061c628b3c175207145962398082a2c7136c05c516187b610b28afc6c505c5457685390bea2b70f841ef8718a2b301ec8abd07d212544c63b485eb0eb9448e3dd90be8feb1f7c3fa511182e2443602a9038a2172394454860aa20f038c02482c1100d43fe43488e4a1fb14e41fa855aa1f31fa48158136a1c7055484950b3a14e04da857d0b3086d427e07d81368f5301cc3d448078126201a12ac06b04a9426e070909e8f0302643c0477580da1dd2476c1d121351f9e03587e6852f025c14b48eb81d64442474c09921fd239e28085e091c70be488648dd89f242ba46dc09321c5234e03a91228263074409848cd89e2441a464c09322152316030824a80ff019c03f407b80ce01ea040c067010101f6033807c8107019c04146a78e7a1a9a354c73d0d511a9639e86a48d471cf435145ab8e7e16aa2d3c73f0b4d168e39f85a28c9f1c7c3274189812a062212dc06b04b502b604980ac8533025c14c418b812a062a0c6c095031910e60368438886f01b421b40a9812602a224cc099093110d60368434887b01b421e443b80da10ea130c06b04c10976035825c84bf01ac12f413780d204da099c069026504d60348134825f01a409744978132125a24dc099093502ae04980aa815f024c05748bf8a3e130a1a3c723068d0d16391834486931c8c1a445618e4215822afc7210abd1576390855c86871c8c1a1429b812e0a6a24ec09909390e0e3a083828b531cfc2d445a58e7e16921c3c741070d0e163a083848ab71c842ad48b980e243f245ac16d226122be46988c8903f234c40f48ab91a622ba432c8e310c91ff647187fc8ef323343bc4883919a220a3efc8cd0fbd1ed646687b490b3236c87c477391b61dca420c8db10b120fe420883e90572104415481990822062402c841100922a645588a8912322ac448487d915621f2434c8ab10d122c646288b890cf2314433489f918a22c23bfc8ed0efd227647688b4906b20d444f4887906a221a439c83510e5212e41a884a8fc322743f0489b917e226a442c8bf11091f6645f87d88eef23743bb484591ba21123a1c8eb0e85239647487429197239c3a148c791ca1d0a385c8cb0e151dfe463870a80371dfc00d477d8efa006a3bcc77900351dde3bb801a8ee71dcc00d50e581ce019c87243ab8702076417a83aaa22f01ac88b509381f601a48495149839e45228aac0532071434e03990d2a1971c8c86550c980de4322826c09f2099412604f90488e771c9439d501b8e4a406a257c0a1095d02e604d80b88cb31c9c32c4fdd80e63f72134c07304d112c605084b0896b028425a427180e609c2136c07304d909ae039826a84df01cc13742b7813e0ada157c09f055d0ac604f82b09fd7027c7f542b5813e0ad22b3c7290acd112603a8448829701c40a5408f80de023a32bc7270cad197e393865e8cb71c9c32d465d8e4e19722b6c7290ad915a639485688acb1ca42b2456b8e5215aa39cc7250e713f3e0398fcea2a71da43ac51518d8e1d628a7c07100a643228a6c16103f1452e03881e502da052a872d0e500f542060f2807102ca42028a4c09501ee06228a3c6450075451640a8801918a20028a1c4df2011070e03881e502d6052a0e0c1c30eae07028a0c2ef01da0ecc190511f80e207940b5911e810f014c0388086a23b03b488e513f80a64276037909ca1bf0764035835121bd43661cb838e8f9f43643e75075a15a20ce44e8832905f1d243ab83c88fcf0be40ec838120ea0ebc3f388cd105d218641a8860a27b015c81c50fd80aa43f289dc7990f93236c3e451398126038c1608049015144de1b78328a26b00dc2175133813a07ac890513180e607941b0814aa25f0c04193512d83ca0372895c039085d44a610f82508f57110c2bd40c981921eac45f889b0bb91fce3f9829a8567027c159500180b24002045c06f00ae022a2d0c5a11fd9449e3d580c8810f)) (q (ReplayFast.packedGroup 6 0x180c2ef52e7859a02e2972c1e701b94b8e17f8326a5c3141429752df84420aba96ec5390b494b2603892c8a5b718bc32752d9897a12ec72752d78e3a4b564708fd6a5a70c747fd52d187aa13dc22e920fa41e10d2967ce5702b238f2966c6bf0d8612ba965c599110e1e5a964c0750af94b1e2788459243b487421d52c5807e12f405544978b3e125a86ec2bd21b94b0e030812aa1bb02a43d090dca58319c4138449b8d421262006c4fb0d420bdc07284bd01561e643f888410932126c0068019245e061414d52bf8a723fca95ed0e101514aee45488e4a57303ac2779082a317013c8c552b78d861ae295acfff1ca54ace23492b18ab216523d9c4690ab21ecc03e52af81ea03ec71f47b38f66046a956c4df0a614aae085906ea10701a484152a983ae45743e68188a54f019401d52a58ed21d72951c6410e314a86175821b05760a6294fc4ff0cc610da91dc50b247542960e890a502694a76827883a836f0f2c0db8758a5370cdc1c552998baa02dc0e55297a52e2ce43488c40a52f1a6494ac68d16654a4e2e58564a5231c7c472528f8e42232a91dc3e3089113161fb851d246a48ec2624431a4761322213c427004a10c2946c05f09ae0f74214528b865e20641a1528990fa2392943c86709914a162e285450acd4a0e1fd84c8a50315142b5527f8126025c931527d8b8e02dc0cb81c8a4f7107c2b5527991be22743535277828215fa93ac41924e7150c2b45271883215b2937c8cb11621aa2936c7130cb2195c03283df0851499e2a18566a4b7107c32e525182820d9a926c6390d6d492e10883caa493171c25385b8951b1724546523b913a218a559c8a30c152abe0a08578951b065c2dd4a7d8c7a00ea533c87d11ae415a50dc095013248cc29c888d140721e42ae48a59146229443b88d10aba1bec82b491b83e6184237ac6f50ed22a3404c80931236209c433923b0dea246c85e876715661c7446f809501321cfc3a0873d14fa280c55784a7032e363a4f2c1290ad526d631e863b0075246e48d89b50bea29f24dac6f51236175c3b38ab30e3a025404c873f1fde169a48dc6f50ece2acc3b48a8d012a026450d8a7d1236299c9198583111a23444da491b943629f437a876715661da454689e5119e26d42c8905f1235279637a873f0ece2acc38e8784936b286c53e92490dea1cfc3b38ab30e3a1d2c3a28fd713ca26d438c924b14061d941c586cf0d662abc92e926ca497025404b83870dfa415a4dac095012e0cb419b89b4a4931bd439f876715661c7404a80990a6e3fbc2d44a4b83e2145c3084a1b94362abc2a586f50ece2acc38e8769151a1d2404c80930b7216ec2538a4b0a3e131c43388cb0e82499a54fc5450b71286e37a873d0ece2acc38e8749012a026404b88df113a1aa438383871406260e0cb89598a9616ea37ad25b0dea4934449882b111e22c4400889124922abc91a8a9f14361b244ac898294371cfc50d46f58e7e493444886f5151a172c533872111c94926926888f0e7e224c41588011122286c4ac86c51305286e04a8093012e49443ac924913060b1418e924b1435492604a8097072e49224acd24d111e20040498097058a0c644ac526d8132025c353526b872e1d62934c20501b9499e0cb8a02a4cb04942b35263863a0b12926d24d24b7496c53e52618a2e187a92fc86b100a0b1a92ec8b11195496e37a8a8d0bce1d82926c6f5151a493404a80992466169c2d48a670bae14dc2bb861f200e1592926c0950132170c2e58a7d2466299a920c2a50d7126d61c38a028deb490492686f514fa26d450183990eb21c3c0cb85f50b7549563a186f720ad26d692a8741012a025c4da925991be0cc485e8386a4af17d43b052558e4626d237ac73f249a490404a80990dea169c38dc5d70ec11bd604a80971126222441588df0dea1c6c1c387590732280a929c2a50715494638d88e4a49f43fc922524d812a02642e985c90baa299c53e8a4b24664914433888ea4970e54924ca03136a491e1988386a48708841585241a48649049228a4b0d861b1c5579235153d491604c80932471490604c809710ce490454f86c1155e1cf435486f11195490643588050126025c91a8aaf0d8a49044c152358132025c91a52438132024c45d88b110d248ec36186c7155e2a7c39e871f11954906163823b12b148fe46888b6a47b238482b523b949648e628f84c6a46f22344689056a46b18bc35452338a7216a2918c06b10aa42d43d690b900220972917c09909f62162916c09b01b948ae010824aa453171c2df522787020eba912c79b109d488e142922187aa117c90fc437243b446403f521b83ce448246ec06911ba40b409b52198e4e094290bc04501d20a14235807ea42b18fc35b52138b9e072a908c04508a610dc907d11900f9483618185090dc917ce2f9920b8a9616e2313c6cb09d1188631387490c4146e605491b903f148260b4814aa1cb0ecc0e990e4a40f07741a8812ea40b152c2e185e30b71480e0c0814aa403039402584c1015946d636091b4a3f3079c8fc51ff808601fa8fed0231189451e3239146a3f719ac38c51f9860603728fbc5d30eb1422e42b84348fe7025c17a908a8fc3025c17a83810fe5006e3f0801aa0f741ec12e50df86a2437c3e0825aa3eb06ec8fa83c7077e1d628fac1b920120ca419580db016e) (q (ReplayFast.packedGroup 6 0x18ac31f8fed0e5e2ad24f0c0a1013a14dc29c9229150d277e0678531049e1c2c3b7898b153a295453880a10066007c04f851f13b62aec8da8aad085e0fec7ce49db85263d623b7c76f049e40524e9c0cf0a6526460188268922f1c2c127901b13d923ee95d860c8e17093c112935911f61c2a487c68d149123fe3468a7a8e1726ac4f088ff132226ac52f89e1066a1cb438e87410142027c48b858b121e1d4c2ea85c9148a29d429c870b152a271614984911ead1c2e050809f236a1af4545862b07f61c2c43e855a921f0e7404d802f003e027409581c891ff1cb44d5839d0142026c04f809d0e523b042e98a75038e072410681111362433c40c88d9146a46d454a82931eae1244522876b22a123ee127809b013a23fc48788fb073a174c10681c691f71c743a0809b013a0e742e981c902221d0c3c28819119e3fe486788fa89cf13a49ad84e6921f093c47f860113221d0448785830e3a1d0496a49a58baa139a4c8c3350e3a1d0404d809d073a08340e381c10b92044481289a491ff180438e8741013602741ce8991138a276c472887d1152274c47f820d038e07042e481111e49274e04d809d13a607c40e381c10b924d7a4e9c0a10136184430685d726c217542e489d313be14e49ae855aa6c3028404d809d039216f49afc1112676277a4c8c39d013602742e981c7041a26429aec4c1097639f29adc4130a654d6634c892aa6af0d1440c88d920ad4d56452860ca6a71b3c3af53178136027c17182dd0d924bf2531c89f102928d682b868d0d061a5c48c8aa1146a162c9a98a6292cf0cbc1a2424f9cee093c4b3931693570e7404d809d13554d4e2a187aa9e1f172c93349918e821c744c888ff1e1e27fa247d04f2195122e245848f2111259e73b8967049d4d4634c868d12ad4d3e40990ca929b1a644a6534d8d3224c2988c69912b926ae2e78211038d243e38e890f13b6297c4708ff892cf0e7404d809d06f2083441d81c1038e044409285c912ce26963a0871d1362269498889aaa697124435153498e82231a9a3c115068a21fc99d534590321cfc3a1533f8922168a99dc5851ebf14e42ae4f258aba14e44ef4f0f8136027408881150392174c4ed4ec1814202742e293409cef1dbc39a424f844a282c4f680cd006239dc134933f073a0cd43a0809b013e02743a985d314e21c84127898b05c60f040e08111204a2702127c5c9150e175452a80a1003e027c01882b9049e46d455d829309223b047af4e778136027499d898b12c64cfc2e985d50b9229c452a8a870e4239dc7878111267a0702787c5390142027c2af83fb155a46d44e08abb04720a4c2488f0e9d833b041a88f24a68715741a2887f903221fa8f8c09b005e007c04e91f103814d062a285bea67f0e7404d809d038e4cf61068378a6770e7404d809f013a0b7417283c10ea6071a99cc01f266f00c4125533590260d0a999c76b0ec14cc619482dca65f3d6c543532d8e462702995c39b0136007c04f803120624ca690c82e4a64f0a4c1c386a51162209a992c96326471a44556532191621a9298fc2e3263b0334194522189ee4882983c6370e314bf600f803104a1418e92e86a49f2b232c3c386ee9eb7028404e93089ea71d043c24f178e824bf2774c8d71fad285629984e693ff0cc481249958a9616fa4b3c3310e3a1d04812481f807e01f487088c8844b265401780cb029604b404d809d13fe089450a881f0e921d2c4b34e7790fa389e3a088e4903f207c1ce820d0795285604d809d0ea61d544b3c1c72102072240fc71d20be1d0404d809f1c4e207c1cf82e310760c347748ffb12cd27164ed858313c1259e5088583142920ee04d809d0b9e083c0e3481f9c4e417c78b881f1422160c8f18a14903f1cb419a809b013e02741d089c51ea639dc1ac81f1103a207c0e08811107604441da8345057a259a78bd05f13b6160c8f189e09dd33ba42c18a110742276a774ca1507422782713c09f013a3ba47ad83811f29271639683350742418a112c02f0196052c4ff8995138a1d543a5839f073a08924ffc09b013a05b40b481c0844b028404d801f013e40544f68a2513160e847a98e7705260afc55d82251e2d271601780cb0296417c4ca8741013602744e281f1041a42048a581c90e9240544f68a71144a1c844fcc3a120b5271601780cb0296417c0a6809b013a07040e3811102d2059c3a485d50b92405452a8a8714e2270429c80a10136027c867881710fa157c1fa83fb07fa2ab48da8abb092239f47138f570526236a4cac02f0196052c04d809d13fe05a48408995141640543a4874b038d265601780cb029627fc4ca89c5065e044482f89f9068a206446c8fd70b064c1a4ffc02f0196052c82f89f90e42271404d809d0382452c10789ff263a1d2c80a8a0b0b063f5c6e888e0a63b026c04e81c90e9217244fe873f26364054505531b8e42160c96a531994164c5e34c8938a62b0c343775313819a0c9a988c5830a72280e50188c6a61f4a242ad530d84fa3912985c7670e694c262a585f50b814c1e8f189fea60b0c14113826aa60743d483e812ea6030c0497c52ff80be02e297ec29311be42f41c152fb845a08bc38c52f9843e09aa97bc39f01714bd61e08324a5e713ec1ea866908794bc6334843aa5df12c425b85c712b14bb617c81e121714bae0ac8134a5d3) (ReplayFast.packedGroup 6 0x26cc7f486c1136d511e4d480950132511c44785a70bae1d1c2d485370aee110c39a86f50d0626faa23c86711624914a21c99d0d8e1b0c4d99235136d50f604a809907de0fec4d194430ac950ee497943d136e1b04a1d54438a6e15142d489a8a87b24bca21943d12c951162a29292a887024c04b9443117a201416254438e8e510604c8097287f4d4c353543d8d9250ee34889b2a8730c04137520f806a0084128485190a2000c009920ea86f0e341c98397209950d61ae826ca867087c1365431895e46d291fd23f20ad50be38a8676a85b18e43608658a59b4b3435c53c382aa4f0aa15c71706d1431602b90c4a8530f4421c54278576450290fc50f060e1ad43724775a43e1dd29adc21d26b550962a585f50aed508e2fa8958a8431da43b04d4d8d1a1a0c6a6541f87f64b6aa0bc68f282d507634786850d2e353aa0dc6370ce533f667e8b6f8d061a645b74cfd96e61a1c67e5419a82e33ec34c8b6ca82f1a6c34b8b9ea82b34b41fd8d10a82719f4347868d19f933e667d868319f14af601f92bc8b6704342d954118f8204d2a07c5450b75503638c915b2817190c01d54098d6a4bba824c22720914af606f92bd00f5501e19582ff05c9118e02884630c9a1002a02c02507ba4dd2904c0fd06be4822a01c20d28030e743b583caa7ff0c0413553fd865e3fb248ac9150b064c2c49153778cd24dda9fdc5d503954fe629c855aa7ef011c8dd51e5a3ca0df29fad2bb0c214fce125865ca7e307449f7c0f5217d4fb60ef90bea7d713347ff93e9a50a10a29f3c31d07754f960dc8758a7c7179c29953e181c202aa9efc5d324cd4f76023811aa7b71ed43e6513b809e44ea9ecc4bf015546ce02380e123654f5e389856aa7ab17442b653d3858202b29e8c5370e3146068c08852a3cb0f0c8f253cf85263f429e6c81906914f2e2eb92c8a793087412a50b185e642c29e3c54325254e1e0ab81d103f9296e52d90358bd64b227e0c6d70ebd38ee0cb8e35866e0e3252dc06f14b6112c03a93872069296e22f8a5a9c6717448bb4a5b9c7638cc9cf851726162a6403a806f14b6161c71a4e3381aa112c299807500de3f047194e359c6a3f0623884731f811db63b68734a77f214c85a902b2172003c85f4e3b8c024efc22580d50a6638ea9e2c6370cb14f06389857a9c771484985806f278238ea84dc09521354f0e17c87eaa78316342c0939f14d94efe290844b01aa01d422f84730a663f029dec5d124cd114e2298f9ca4f7150c2e8927aa777129c35b53b986a20be485253b78d9602dc275508583ae42129dac8cf10220d0a9d9c23d219546ce05591b302354ec67cc8e24a43f0064003921ea72f0e649cb53af908a1e3a7ccc45908ca3e629d6c78d109a10d2912d22501554eae12893a98d921d621b9c3730e71469619791a4a74f0c7c1dd53a5a0b20eea908c3d124214e8e03a80710af54e865318342a73f01d403885430af54e7642283fea73738ac0ab8df4a1f343e41305399873a085294cc39f25314e5e2e4819703894e561ca83cca72717243ac487f90fe433a9c8c07300e20cdc1b6538f84f209d4789538d8d92197a9c5c07500e64e2631b8676a70f0354299538580e601c41b553298ea24ca29c1d039004609a29c0c79310a6116421a800900f94dfe83e81348eeb1dd412e537d856e0ac419b937b872e0e3289dc0e503b6167c8d5913b26d14de61e8844f08694dde17d825ca6eb04ac9b9c5d30ac94dc6029808ca6df40a4224536d89ae4dae1ee84aea6d303dc0c545b38b6641ba9b3c78904d143761c082bd26ce0624002801521b94d9e3e890970ff21e7c14b800701513fd61cc8ff4a6cb167c0c6536383c20bf41d750dd85d6437284fc1d7213d4d862a683eb0e314d7e2da900aa6b70bcc130535980c61214215534f83ba04da9a1c39f038e484c99ac0ff20dd4cb646588b10d45470e458888ea2df0e5494d513580e201bc1098178a0f701cc135803101b940be2a187189eb31dc48174f5780aa0232792c6fb0dfa4d0a312c5cf0c493c363aa87531db7071c0e2805b0171398e25384e8951718dc32b48b390d222ca53dc639053e1ae253ac8cb10ce132a52fd0ff117d292636886310d4528d61cf86cb016e0b8a4f0c40b083a00ea4efc0212269276e050809f2385271611989318e464d3a48bce091e5e114c798476f9e423ccc3508f3a8e172ad4343896289cf18dc245c4430ced061e0c38741014a0e6c04d809f09161c74346869912ae1b24172893104664d3a245c24f2036061c3a080a50736026c04f89ed12c60cd43488aad0d920b944e0828f84660a363919334814b02940c3c76f2631061620c8482814f41ec03f40a593561c2c12780a1013e1dbc4c589171d822a1c2738a55014a271455d40a58e161dbc127891709ce29547608a87131623c4050809b0122007c04f8031013a46d455689c104a6090476d8e631e363c340c28187014e0294146828f0915139e06780a1013617444ed8abb0d86139a4edc98b265a0a4c2e887290e82232c400876b073a1d641e486c7061a270455682410585245e385876f1316245c19a8741049e29c439089df13c2232c4588a3515760a4c3b5875f0d9e1a94315862f155a1b1c54e80cf13b645bc29949db8142026c04f84e513b610542908a40948b1cbc3188fec946b028404f86c30d7a)))) (q (q (ReplayFast.packedGroup 6 0x21dc976544f8e121572a26d361096d512e382926ea8934a242af54478c6249baa22c14b0afd510e01d833f2883153c38c543f8a9e043aa1ec06504a150ee4b3929da53a0eea450c889114150de0128250a86b110ca125059865e29121dcd0590771502606b8214a0bb491c82e90caa7ef088432e53e1882e13aa9eec423049219729e9d04f06894ede38e872118514e0e0f180dca703108c27550a580d24292937c73d24dd266652d8998a6cb16042c18cfaa68716042c18cfea6530bfc1944a2b94b628aa978c71f258f1cf496352ed8aba4ba63848344a4b31d0492c52c78c5e49ba960c5810b06304a954c5830b0a2b6a93ec5cf2685437617790dca44713dc91151b981c246e2901c1ed24051fce0ec87f2a32b03ac8ca47e183b21f82403c0e3100d49e62879408a4c303849fb525f8e9a4ca2926c0eb270149162a58aaea44f01ac976514d81ce45328f0c4f325d146ae07592c691bb077c46e50ff85ea489a86fc2f921bd41a638a9436a09b03dc9ee4ff980924f4a7f5c30127053d960ed93649cc7171c7314e6f8e5240ba72fc4ff25e1397607291aa9b1f03ec9544d8d873249f26b9c0e523c10a5e17a829691cf078447348db807e236a4dbc5c5136d2a8e114943494ff011c9f04a7b8baa4eda534c6c514f5295e18492c0930717244c148c981be2322527c3950719287e38e8ff894271b0492645b383d616ca502c053201d26be359904c930b1d9c3af497b860a3faa4bbc4b3096215141ee856a92d719a43ba49298e0a16a2453c717072121ae04a8097248d200e28a86af860e0372262c4c51cde1abc4bb8867135e025404c85d7100621ac2d38a7f24c2229c2eb89af125212e4391851f0c1e232c0f8896b12f63c324bbc9af012a02642eb880310d6169c53f8d8f125121ae4d789290ea61d1c04c8093111e219c4c246af898a24a404c8093012e1b143608a050e7e284c4bb8a790d5e09041fd82c710d61322509c4c51cde28144bd8a1e8d5f1b043628093012e25dc53c8a570482497c357486b900a21aa4bdc9af1252065c2f38aa3248a25ea502c4c50e4643fc2628e6f100626bc49487530e8e02640498985a48a131c4bd851720a51abe04c80931252131c28b84c907de26bc922897b0ea61d1c04a80970c5215b40d981a11cbe1abc72e4803935e175c4948723012a026404988030d8a293c4b588cb11be219c44492450992169c4bd83ef07f629fca228a6892d71b1404a8093012e1cfc3a08a7f140a065c6c682d31ae5200e50989af125225ac4c2927f1006200443490691b1f4914930496b942626bc2eb89290e46025404c80931b1e49fc539896b1196237c4338889248a13242d3897b07de0fec4bb944512e525ae360873f0e82287c4bb819712d5363e36089af0bae24a43a3809501321fec401888910d2169c922897b0bce29e434687351509287e04a8099012e363c3578d8c942726bc2eb8929012a026450f86c50d823d943fd8803111221a42d39245142649862f3897a9cdf131473789af12521d4c3a3809901262a8c92284c724c225ea551c86b10ce20145514f658126025c4b68a89142d39be3a98983125212e473789af1eca25ec49487230ea61d1c04c809314fe1cfc465886724c2131a770c7470eb939be3a3875d0d8a024404a80990126025c35586ad0dbe1b747378ee10172063c00e80dc9ecb26bc49484b90e8e180428f924510ce41a43ae86ad1ec941a63918a7f0e7e232a7b2c099012e1aac36e85311ec92a8e7f28aa30d8a28127f2c7230e82232a551c72311961d0450286c112d7024c04b8a01151225aa3b1c763079a1b3c98a4a938422188a544c241058d29ce527897f0d822612527c6c90d8a2a8a4bdc9290ea60264049809715261b14360897b1512090416387ff0ff6200c827888910d213241f783fb14ba293c2b581110691293e04a80990a6e15142d48a728c4b084431249b7832e503a4d7c929135e1c8c3a38099012e26dc91a86a70d521b3c382875d149e175c39e88cb1fe6219c53c92450bce2a22527c7470eba175c39e86c911963fcc4338977248a179c4bd4a47843e09a24dbc73d0e4649724d7c73d0e46026404b92790132024c04b8fe5058a1bac4658867098d24a639187470132025c49486c10d8e293c4cdc73d24ba50fa4a1cfe5058924a649487230e8e291c3618aa30e7a4974a204929933624a436586911285266e04b809304820b1c3ff904f100a1c8c1a187030e8524a634889288b570cdc1b244c5a87650f42d5899b0132024c36486c50d9626cc4db84c5133916aea1d85ab133a1b2ca1e45ab8b56510c4d9943b0132024c2638863113a48d44db86c5287916aea2189b320d2267428f85ab135d41a6a1d86eb0e3e026404b86c3136e1cf493c45ab8a2e16ac3a9874720d1510ea1d86c9287b259418c892ea0d3178c30f45aba87602640498097135216ac4ce943d111e219c26386eb20d222c4a24506993521cfc38f906911c950f64d49447135e510c4d187530e8e025404c85a90b4e14dc2eb92930c3e11d42bb50698b5626743a98099012621a4448943d099116aea2389af1352510c4d187530e8e025404c86c70d8641a429589b3136e14dc30f92350bae22ec44885aaa887025404c9233111e22c4a218095013248cc44788b110ce50ec04980970992131c1fd86eb2893) (q (ReplayFast.packedGroup 6 0x5041b655079a1633dc6a583f52a0d53eea9283991a3634bc68184911c6a53ec94d55698a723f7a9fbd3f70562559e0118039085149b68b783372a364ccc8e585fd0ae20c1c98386e48d3b0a9c1cc951b25361a74391926d0b06495440c8cef119e415c37b956699df21dc3c2873f0e021cf4677855aa4db1c8c9369255103234d491e95678df61bf4987834307de08cc32f865b0e8e26bc3af4d358e7e1cf469a526d8b0e162c0a08af28d3b0e64a8d929b2092283434e87470ec21d7c2ba89af0a2a0c1c33b86e48d3b0cdc93693070d39559668c8d011a2a3484ab0c4910de1555e29b93078e4e4c1a9f9d25510320d0c38186fd24791a7634e86890d162d9a677cd0507ea33ba153c2a7207b17d44c142a78d8e40f420a85d527e6556ca39809b054e195c1cc94c0a07b1754aab94232ab60e6466286c7207a1962aafc40f0cb9555e36385d5142a065caad955f081e5584aab45898b12553aab1c5830b0e162c5794ce799ce163468f556187321c5431e95430715555e0cb955b07321b1caab86588d3b339c34e8b829a331cfc39e8d1898df1cb43958c6eaabf065caad86c70cae197c31e824aaabb40dc2bb53818baa1b1c0599380aab7175436380250166108ca395059aa4a1c8c6428d492aa641646a545898b0a162467b555986320b0aaabd0e704960cf41c55555990a160462f4cc58e2a0e3265bccb71989554e69b85391a454b069608c131876160461452c1aaa64b042c68c0caaa730442c38c20996f163465b555198d6161c62c554f96262bec2c08b06942b026c05080cf1429241652d8904aa9b54c41c55543aa8654d2aa5c09d07190a9e9fb80d3054e54d29f9c039004a18ec9f949b1936226b4a9a55478922146caa355498c621b443524c318e7e1cf461855478c1622842d355458d2e1a14621554381a60ac2a9dcc2b18323f7c61c55398d2e1a6459554df8d2e3042506d53929f2109420c84110732150ca6f8a0d2a6a0274aa04a0d81aa2834a9d91caaa830e341c7809f2a6154fe2eb9332aa7b027404f838eaa77034c9c586e4aa730ec4a7c842508220e6482f95370a86537c9cf9534aa6f032c10a91f0aa6b0e64a98803b2a67064c1c65507aa0e34daa98c33d067e00eaa97c09d0136072295cc099257154b610a81c6aa570e3c04f951ea04b1c8c812546da06e12cca36857eaa531c8c1a29529209e1bdc46355298e460d149ab95251025549e10a81c4aa4b1cfc39e8d40aa471cfc39e8c7aa4ab236492a5473a8e613a2a90c2ff056126de2fa89b6aa3f1dac828838f2a3b0c1c3af551b866e53241b655198e8e1d7aa8bc3370eca54561c589af0e31544e08d907903f1543e38b876507160c1ca87551191be22247ef550f8e2e1d841c5874727ed543628f910aaa170f7425854df8e4e537aa83c7231a16541c67b5509a38214ca57cc5910b1a417c57c550791961244433851d8a3a130aa82c32d06854c5698a83ccaa070d0c11c8b88aa030cbc5bb94ff84720d0a9b7c63d0c6e4dbaa7ec1831fbd520ea41865aa9f7060c14486f0a9f3174c8bb54f788da130aa28c6c728a153d6811824aa9e7060c2d454f18e464e92a77c0a3039153b66488ba529d708e4a4954e98b1a539e396947ca95f1cfca574c8d8e561cb464654e58d0634aaa71c23329c318dc32d54df867a18f438c54dd87ba12d2a6dc5430aed536618e824123494f4e9e986f70e064d5aa6bc11124cd52f612094bca9ab403c0bf54d397be525463e54d186f20f2aa67c6430e31533612094cb847a2c9aa64d0490715530e38994c2a7a71c749e954c78e3a48f2a62cf3504f238a2590c2411641530e132867aa9831c541c55041a082415aa5fc32f297b231c82788ab068e52f432753d3a8fa231c37e93d282c707cc0b154bd87de04442b554bb8b8a1514a5cc06500c215aaa5bc723251552d68279492a7ef4fdc15854b3866e0e4aa33d4670aed526e186949aa7ef18f49fb54b184d219daa57c539261d52b608a8f24a9570cb41c854a984722e02a53c23917091cbe197872f0efd529638386a294fb197c32c842314f9528e1198658a94316dc38c530f8e424c3aa4fc0a305915276642949517cd4ed69da8fd6a93707c41dd5499888615da459c4c91166193aa4bc58328f952561209493865e0d0a963c3fb0e42239446392c710d222ac26482bf283d4f369e68742a9231b3c339548f8e1e1d62945d28b0e85523628780dca9170e5471a548982223c92a43c32f2905298e5318346a90b0c3416f52ed8b063c9679292eca90708cc1a154818a0612c2a3fc817103221f43a187010abd4ba6974855ea8fb1c8c91e5289a5121582a3dc3e30a1612c2a3cc47d00b21212a3bc6cf26594ed619793b4a65b1cf4317932ca8eb140c2995473896e140c2754af58b1a164457a49e58ba210844f254718e3a1c7c6204a3d94b628f2506ca5b141951be38e8723137951b606c814aa8d70bfc15b545b81ae0364a2d4ab391162aca923c183248d51a601b80250255519e38986728e670454399546584020372a31c76b0eb924a63a0872313fd1bc649486f10de61aa48e185a89253237c9378889125151867f79232a8bf0faca2ec3dd0cad516e15b8039096d48fe395923f149151662a7803aa8af05042be54558b06161c67a5453a1a22e92a28c41515154bb682b88cf1022) (ReplayFast.packedGroup 6 0x504584858b2959146e63a832f2a050b1615383f10a360b142c185390e7e1c8c225839912e2239446394e7295e21f4448904f11a20fbc2ae8113022e1dcc4b98183198a1a24196948292e7160c29c8fdf20ae3f4ca718c8c8ee70fbc2c183990c962ec43b98183198a27347e94773939e27442c1923307a610044218773046e3f4a4b8c73f07321c9c71a818311ca52bc44883ef25ba175ca8795168d130e641c64561873249b2162c2c50a721cfc391839911ca237c448889d0d1212447f98fdf0bae060c6628e350efe1a742b088a717c51dfe37c872d0e561a8c4e48c808c6b110c33945618e461cfc47288910a723f7c04a81831fe6175c24888c7209e237c40d839906fe1ccc6c7869d0efe0cbc7f68343204a0d6c31a823f00d615823bfc8a719011a7631894470efe0a24a5546898e461cfc463904f119620045e6869d179a0e6494d828924da32fc3448fcc858b14e439f87230732342447288cb118e22444008787209e0b14641832f0e5a3fb41a190250c5608cc088865b0cb210743a387532ada060c38d85a4858b2f9429c83991c6a4a6c0c182892466169493685d719a20c743b282c50d9e12f437748e18bae15f2453ccc5088619dc2bb9049114d22be19783588d3b5404632468984722dda28dc73f141a0e6428d8689115e1a74248873f0e46239446f8891113a23843b588990e0a4d4c35148e1892228c42c887230e7e231c827837f11c225cc4b88bb3065e1cb4a499025009a2754382853f0a8249bc08d821b23052756391873f118e413ca49804d065e239444893fd0c6a1582470c49114621c8c39f88c7209e237c44e88e5112221a4470832f068608cca2583ef0cb6197c3158cc50e8e1a8c0c186cf0b4e175c3ae48e1892228c4391873f11ca224443489d513b2313452c85910e7e1c8c3c28839118e413c47288910e0a1c24937902506860a4411f82bb11c2297630283ba94b312447f98fdf0bae180c0c184c3198a0fbc32b8a3b8e8e1d82518c73f0e46237c44e947d0df231bc3518a2d8c6e2726221949091c3169c2d180f70a7e4612457ca0d0e7e0e6471a929b03060a24824956109ce539234ec72317ae31c419788c7209e529c1a146898a36283439f87231796231c827868918c20cbc1a1823916e91a26506873f0e462f2c3c288390732546c9368cbd02820c7457e863383e60eea28dca0d0e7e1c8c22583990c960dfc52e8a5917a63484680849111ca231c4348891209e146c635832f0e5a0d141a1823f046e1584382853f0a8249bc3b982bf1086100c26445618e7e3fcc4578fdf03b618cc07b90fc8a3738d494d8183051255921f8c2a707e2283496086890ac21a7460e8c13185230cc62285390922146a34ec3f1054e28343448561258230c49db869d11c24b545fb48e198624edc47089c925aa2fc24e4c53907ea146c9fc849110fa3ba45ff48e1a5aa2fca44cd53f0b451a761f88a0d0d124b0461893b711c23f5c5fa4561a58230646088bf9187630845168c2a87e31a2415383f08a7b14e424885810a370fd428d855b098614ee433887a87e30dfc50683f10d3a1c8c4e495250f0a23943a188a310d221f440c8a3119e231f46a08a81150a2f7c683858107ea146c987856127ea182c261853b0a7a045c0ea848d0bc22ebc44c4a318e461d0c40c88e5112221f43c288390a7228c451d93430b023fcc5e485d70c0a4ccc9f38cba947714e4391837f0aba52bc089811707ea0fcc62f8a3f14762f2467f8ff31fbe17640c487cd175f1de411b9492946314e439187431032344c66f8c670b020cbca578a4507de344431b9493139b08cc32d49c98e46160c51889c919de233c7eb85830e46548c62b88e507ea21f42ad86fb28f9272651885390e7e160c391837f19de52bc472874329ce233c1fe83f507e621f44488819139a272462e8baf0aba3f7c7f981130bb206243e68fd314cf08dc3bc4a318b0628c46828c630e7a539a518c73f0b06539c34b8c52945b0fd43968a668d3b34d4a838d350e461d0c40c88e51122410c2c394552aa233746768bc7145a28c4248832f0e5a14e4919902506863fcc7f680f7022e08dc0ed863321f90fe6a9f860a87e3283434e8d190e4623944348cdb18e6346c6758d2f14d62f645378d03065e146c24884c3098e0fe41f88ce10b1e1c8c3a18819204a0d0c11b82bf0de203dc8c1904c99c3346c3918d1911ca340c697849110d2131c0518c73065e1d0c40c93f503e2524ca9482bf02221bc40c181c099b7346466d8ce718d253a46704ce78e46237c44e874310322394448886927ee163462a8bc519d20cbc24883430466512c1f7865b0c6e2924673544b8922130c2648603057e512c2d153f7a9ce1a5c62a4cdb98c253a466d469d9a321c8c6808d2318d6338c68a8d210e5a124491e88e510d21a72533ca6727f143f60c490970ef9410e39188e510fa539c6328c5921fa31d2606d04320ad1a7623394f68d130a9c34e8a0d258230c49db8337073238d494d818327ee175c60695470d1230caaa3cc31181f3fbc96e4c0d982a303460f8c272a8e3082344cc17181e0fd4344930f2aae30ba34ec2a70d3a2834a7d95250e460e6471a929b0306239444888a92ade4fdc2eb92dd1a0e33c428d85810c154fde3b087650e8e0c1c9fb556f9a16554c69b8fdf1a9555b605c81c8aad7))) (q (ReplayFast.packedGroup 6 0x333c5ee878507e6546c3e38b0d025a04542c28162976740f46a0862f2a4a1c7c1cc876b2666472c2eb86cf1766231c4658a2d265a145c37688ab1002341c24482c9189a193a635d4cb29252f7638f8c331026534a2aec55d03e2272444885390c0a182496e85a30dfa060c3508bdd038d15762ae855b02221934a4f93fa98d33074a4a8c6698cb21043cc4c63a46e4b7261cc68d1871318699985fd073254ac0c7809d22de4e444cf80dc98bb1a5459f4c538bae1b3c3b24c39a07a346438f930b07322f646978d1b1852090461c876b26661d7c2eb86cf118e232c9968bb31156200424484910a2e1bb496d8d03059231361f785d50146138a61cc2410e3e0e6466588c71196413c400949318e64a6c617c2891f9930ae3408d3e984f0cbc463904f29fe2e4a612c32f1843535c8124bfd8e7a2ff260fc337299216aa60dc73d0e3e2e9c9964c19873254ca60bc0b327f530560889024964308f45904c09848252d2603c18303892ff624892c697ef147c9fa4bf598462c0c0f994f097e7161408a88c7204a21e4a274be3822a4f325d3c489063a1c7c3a188050592028c7e688cb113e4b6c35083ef174e1bf2319c31d0c652f760518bca97630c745d84bdb87de193a5ebc3992a4e035c8284bd18c5e1a925e6c123016607225e5c31d12852ece3c29061118207c498a4bb183e64e9224ac493092a42225d7c73f0e7a2f725d4c73f0e7a34ea5d3c51709c52cb6465862f26412c2628a876095fb17f4220857c9567149406e4ab1a3861a8a54bc07522e129ae82f8ad694cf0fbc8bb4a598ba6065c9a04a318922130a516c73d0e42409ca0f4a0da50e223a4f3c1c5038e275602d812a93a30c249b349cf865e4d1a4e6c65700ca092a4e4c73d11c926e62c78cea933f0c1c8e549738d322cf24b8c0d90a6123562a6843f07d9229e55985a291431434259477f8a9a1c623bcc50309651d8e44481832ad11c1683b884e8dfb0c747ca4189a6160622305d56d0bb3017c0e445618a3e1bba18dc9e10cad0c3e18d830f224d150610f867687f3152c38c43f18a1a12c20c4d03d03110a9e39e878483130a9c506839907e206249db83f9182e307c6158c330b0615043b5856117ee3f5c46a88d70a3e1e1c454860b0c22175c0f887628a8330ac5d48c311812232c3c3851f063a1a0c3778a2d185d0fe6506818907f230a429c8c45054e30742488c3b18624edc1f883990a82302c7f788988a8331142488bad11ca237c4658891113a1e1c9198183198a147c524831d1886272437743f9854e062450693b707e215042ec85610dfa1c1429c85830ef2124444c888b1146147c1fc47798b060e644cf8bf32a3e1cb40c19057119e222c3b9d53f25b91c1634c8b2c8dfb0e6461389b9183614e42c1951f0306147c99985d70c1622842d245d98a8230c450685d90dfa1c147f78399186212442c185392466168c0c185d71c6a48fc45392d517f91c162c18c3125aa25c45f946fd982a2e9c603849111be232c44e87870a3e0c7452486ef145a309234ec6370c6917666188a0d184e160c96a897117fd15065068399184214e461c8c19092230c447288df1fe6224444e85d72a76060c6628e350efe1a744538c36858b045499d4189854e0fc416281890e4654945ef88c7209e150463e853f29251506391952517be232c40083990ac24a6c66782891f9a14fe11c8b908a3719cc1fec30904d10a46221848483135494391839911ca21a4448851b0a72062429f85410b0a176437e8fdf09223fcc0c185d70c06130c2638559114e0ccc1488bba86670cbc812429187fa12443919525118e413c1488c8f0666511c15f83468dfb1c8c463904f179e319c19794ff16f5176671a81831fbe0fcc57f4541941a549428d81890a7e14e439188e511220e64685956f1fe6060c2eb8e35114e416229fc723118e413c1cc8d4b17de161458e94ed07e70504a8d41898a3614e4391952511ca224443e8399295e157408981170a7e15044b886fd03122f3c5dd8fdf1fe629140c185d7114e2fb20c4c7232a4a2394448853907de1bf4463904f06fe0a4452287051fbe0fcc7f980950bae17640c487cd0ee628ec545477395622eba382cd110c6e520a148c5392a4a2394448839906fe319c4f389eb1fbe0fcc2488ff30306175c2ec88a70312323c3e6944705221de237ec32d065e1a24a7e8c668a8314e43918a0d2a4a231c82788e511220dfc6858a9b152e2f9cab783f31fe6060c0ed868903120cb41a18a670f9914fe28d87232a4a231c8278bef12e253b228dca0d2a4a1c8c472886908960e6432594fb1a4631cc6978a6b17b229bc681832f0922147c26184c70096146c382853f0a8249bc20182912089146e69788e511223f7c7f98a450306175c4538d2c858b0fc4162851b0e461dcc2c186fd139a1cf44b994e7261e0fbca3e872b18f218dc221865b0cee431424149cd8e4631ec5ee832f24aa20644e683428dfb160c3918399253615841449255100a20644e7873d11be48f444e86f90df61bf4352930f06861b3c1f782330ebe1d1c32f49cf97ba33347e689cd84722e3a4b9c6fb2479234611095208ee728343918d1917a2232c4638801209e23445068bd107324a6c2b0828919861dcc7e648d198d20cbc1a1877384722df228dc7231a6a2f6c463904f0a36283468a83992a36) (q (ReplayFast.packedGroup 6 0x51f41dd81830df21bec48f47738e3a2f4496a8bfa8d27044c11786930312044c394903d0ba60fcc1bb83990a86417c38c838d0c56060c38e873d0f0a20e44678773123a313c56f859103e648f49f983bb0df62edc48fc73d0576272248ec32f17b91dce63b8a1f16151a4e089822f02260fcc38e873d06ee06245fd92d50b2229aa1f9c18906ee4c2c62081130ba61cf45f083772616062439e8c410226174c2a1822f0ace322c088833286ef4c2c1f98717067a0cfc1bb87731a96044c2e98a9515221a4c2b38565176a33d23b9c37707e60cfc19e832d0e2e044c2e98773123a159c2b28111024a04a41f7891f14c625e44be8acd0076164c2048bc6923f044c1f987170ba624742b38129024a15943b98377067a2b544d885930812304248ec91d0226174c5f283f2923b0fcc1bb8773066e2fe43968bb08ee74c2c1bb83f318761c5c08985d317ce0cb44d6437787e60cfc19e871726161dcc08985d306ee159c2b28125025225dc57c85910812247448f953092ef2aec55b8b1d0076163c2048cfe86ef0fcc3b98be906ee40f419b832d0e3e495440c834304822ebc5d3437797d21dcc9858bef07e6044c2e9871706ee549455343778ee64c2c5f782410226174c1f98337067a1c5c0c48399032e2a342df952b0bf225dc092812906ee094c6d08aa697d31dcc1f9930b188a0cdc5ff871f207a30c496a4a638482298c96d48a1914251b23b9c68d0ee52f9639e8be1865a1c5c5eecc150acd2f4682f85d30b1a16449cf85670aca2b4c5dac129081200ea590c6a32386169a3b9cb210ee6044c1f9832d0e2e2ed498581130ba60fcc388818907321dac3ac86cd23821a3c5e44bb58ba626b2590c77307e64c2c08985d30e2206241cc876b0eb21b343478b20935b18bc39e871f29791dce08985d30e7a0fcc1968c210226417c39e871f26161dca4bbc5d30ad6072426b897687e7044c2e989ad07e626dc5da8d3517a22f925edc73d2a212ed6089873d135a0fcc2e98bdb045e30945da4bdb8226150c39e89ad0ba62a9a5e8c543154d2ee638c8bb38c82502a5d8c73d0e3e48f24d6cbb107e630641cc954b02261ca42e989ad0a86499c2b28129281a19fc61b4bb187e62eae9858c3a974f539c5dc4b0f83e223ea2aec71f0ab90fce34683f2892b150c24a422fa72239bc2a185d30e520e64aa5929b27be08bc094856522b654d2567d3a125b50fce1cc81130e52150c24a83f2954f1c7c1208aa7118d0fce089854320be0fcc39f85d326160e645878ace964347046094b0f8e3e1dcc394871f118e1d0c3c288cb107e228c4588aa704822fbc5e18ad12536545c0f982890bae183c1dd86eb17a12b3e089905f07e61cfc2e9930b0e3e1dcc2a1871f118e413c553824117760cbca6b8344954f22ac8278349068604443838bdb0ad51dce5d68c0b17622b6a1f9c1130ba61ca498583f30a860e9c619952517be3504120877318fa45bc5c892fb24ce1ca41cc954b0252550c9518c2a8ee718bc2a185d30e3e52fa24ad51523950fce1f993df02250fce089930b07e626dc5908c3287e74c2c089812506fa06241268399071a06840cb8eed199e07cc58643a980ca45fa1d3c399032e0e320b1c44308f9044e0b18189074e044c68e8c351a8a1cf438e8399207a34c429c83a918fe38d494d83f303060a2458789c90df21cca1d4c1891a8a1cf438e8c2717c10e9e089816303120e641d4952b0306065c5d483a7092a31841d444958e3a4ccc2eb84950e5a303c63b44958b06318ca3e8c2c874f06240b18399075254ac0cb8ba902261c745ea8c23118e413c63083a718d90ea6089816303120e641d48583092a2eac7928115159e2fa439e94e707e62eda24ac1130312058c1d48583073240f45d48495187e3c9408a8b1726360fcc64444959752160c38e88df113a125471a951b2536307c0c18361051248f437c86fb0e561a944e486cf1a721d942ba8678892b1c742c192d517f64fcc11c8b4287532f54693873d198e0e6461183a918da0fcc18e8bf487531c74693873d17aa231c82783a7a952524a089c163261606241cc8d291aa21c8439e81132a56060c0cb8d3d1fde1dca089c189261631046a8873d1a8e1c841cc88e510fa40f469e82c516320fcc5f58d510e4240f469e873d0f0a20e4463904f11ca224466a8aab154e2ab4645832f2926409411f82370222044c18e92d307760e9c1d481f103ea2e9c0c1849524652e9e1cc81c520a20e3c3a4951c82c71a3481e81631a6a4c2c69b95532616352c1cc8c3b0c5e1c7c463904f293a38d494d8183051227264e488df112222742d28c530d49058e34681628f8f1c54339455d84824fca0b1cc39207a1c7c98583992a4a058c5d68bdf118e413c43c82c515a20fcc6358bba82c74c2c81e952518721c7c1cc816317661f1c463904f10f2157462282c5292a2c741f98c908abb1c7c81e952511962004463904f0a720e645fe855d04823f34144929b18d217545d3455d97fa0c7438f878510720e6460e83bb0baa0c7438f88cb1002231c43c853903e215725d3c71f11ca224460d8ba70d9e168c2eb8764976730e40b18539261640f4a9283992a564ccc0c185d70b4a224494847c782c64c2c81e95250732302c120871f118e413c43c82c515de0fcca498c5082c74c2c81e95250e3e0e6461982411766) (ReplayFast.packedGroup 6 0x3dc073818b1a0a01f2231c4bb08c54d060ef93eea67713f49bc532d89e24de2990c09f060a037298dc4f707aa10d298ac0f7039e062a8efc469097e477a96ac60503aa45323d9c0410f654b1e0ef8136a53b15641ff52918c721ae2944c36f27094a1e28f9060a47f48fc41c526d8b8a503a932c71b0c19496e0889396a4b303a403f525387460ed2926c79300f9490631f9184a47f208c91ec331070948de34f86e4a457174c82550418b06410254cc07500e2152c2fa857e929f2a644a74357866a0e841ab51db80ea01cc03886770e2a0db254cd30b0d322a628e1c39724a546568c282a5298146163629240a30710645455171860e4bec9be51698ce230528b1c4f1249943fe0ec90fea2bb053c9f84b0f816e2c3a4c1c5c9130543f62e992648c4b1dc431250f38d964f7286ec6c724b53fe60718ff89cc71b0c73142e181c20b82668c5c319a12b7e2e48ade99eb1b2467a50c58e4651c2857c3e92809291639e8a448b431cfc2d050a382a64572844c2fd21e5421603593b8a0b301a485141b7873a06da272c069277d138e272875309c54146026845b07a219342ac8402a08b19a48579376a0871194022807ca04f02548424feda53a433a7efc72125113f4e19180dc9f2b17ac3104f258dc61d7a690c063085133a6a2a8ce90b1a3482753cea71c5605447674eed85960e3a774c059011932f665e83269cbb026c05084e89b43051c2bd8c710af1363e0a383689a8b307ca204af9813a026c0658af89a771c5c1b34ce7aa6200ec08e81930a9e339a68cc63b0822195a68ac0e321b917ce2e485f29a131c541b34d058f961e3a62ac39d0422484a585c5390abd17ce58585bf0be607ac06e4bd798aa2f5a680c5d32a5e0494a9b4cf58c7a091c32c4cef83c641ba676c33b20dd339e09d810e99c30a4c92c4cdd85263fa2517ca2b14b6160c5174cdb8b223402161c293058506962f18cd1034a188a668c5e312b133362a189e4998f0a248d64cc58e96072a641c0a11905330e1b2956b06f932fe60f83f895bf065456f4cbd85fe0c0c35c4c318c7219646188cb980ca195a65bc04b1cb9273638a8223139932360f481050295322601a922a99070f7401d4c4d989a326c2c38ca4989b160c6264c81801e2162572c58315c930de61b8bac98ff1a8414c4c7b87d212ba62ad5510b1a31521f6c7170e2a0fb263ac723276d31c6288844898df0e0455e4c6b86a21f9a634c5c90aa6065463483f10b7d31a62e48b0b0b7612c40ca9028832306442dd4c5994b609cc49f4c5598aa31642c18c5e98c7307c38c4c61808201f2139c2731c064e3c7844c4f86623c5a626c58d192d30fe11c90ca98730d7c2bd4c37980a0a4c6224c3588ae11c47124bc5978e160c5e24c318c721af48738658983f0ce460f4c2d80be458a615cbc917ce16045ec4c27827205e25dbc54b161509ce1398bb6983f0cec01d4c1b8a0e14b260cca5b127d3056184826a98233044578859119c530462c5858315e52c5e58b9526937305848ca45898b12553c4dc8d2284e709fc1398e0897ff486c2be4bfd93c22fee2a7833b0e312fe62e98fd5007604842b3420183960724100906e97eb02dc4d24be982820daa5f2c57717c31c5c1b24bdd8e4649625ebd55518e52f465e88cbb199616046694bd1996e161c2c18cb8976f3ca49c78e16976b0d048ad485180da21425d8c063025504060809168975f036410a4ba7959a3ca413e8e16962f079c0e24b0f8baa189a585c5c90b712be610a81c095eb1c64083857a8fc308743f04adf8aa616ea56ac1490afd2b3613d82851c11298e1cf82a514c6065c1c74a638c721b1415286b90d7a143c531945d095d2ade605831f1671298e53186390d8a0a9435c87bf14692a562e7915295231fc43e94a6b8bda1882531c6c50e4e29ac54882a50c721b1435e86b90a1e0e7c05084af005a298a548c7270d8a17548184a6b8b9240c2531c6df01ba063c1c749c9803a00b40378075085e11fa4dbc4d10eb126c62bd91db0aed26b624294792071260e0cb85be92fb0b0495e49799a22124469f497797da0904621491f8c3e18a42f7926887db0fb4a9849198c5e1a8a3b9d1e302251be636791308aaf1244293c71f28ee44c224ac5e313050fce0f893a486ef0e640c7838c845f54741c541898a4e0372089c49506ee06241f98d450e7a4c2c6a381130e2e0cb438a8337186a31fc8128111045e34741adc5d30acd08be396873d0e3a1e1440e85870aae33cc5228d43088619dc2bd8257025a0d6a089c37707e606240898d45186a08bc39e85d318491a4e8e18fde892b0ddc0c483f31a8a1cf49858d47092a044c1bb818907e6351439e930b1a8e30d4a73822f845e31fa24ac337186a539c63f43f386ee4c2c0c483f31aa212542c185911a4e417c58b449583124c2c1bb83f31aa2044c4db8ba9187e1a4c19b84948d270fcc1bb8189187e044c4db8ba9261635441178495a9ce32221f9c4950e2e0fcc1bb81890226174c82f86930b222bd49338565273e246409484092a611a4e1f98495066e044c82f86930e3a1cf498583990ed64ccc2eb8b0f29a11256349811307321ca424a469387321a4c089818906ee0fcc81e905f2a6e0cdc19f833d065a1c5c2e9871d0e7a1dcc3c28743123a409441c8819189e2edc63b8adf02220d0c2c881f317ae))))) (q (q (q (ReplayFast.packedGroup 6 0xc641498e0e91e3569cacb809b013e1b2416e82e304661d2c39a8abb1416270439e89308427565c04d801f013e403cad494511576258c52a873d0426569c50588f113160b744e289c091e3028404d809f06320a4c7358f4f097e12f47a590051ea1084ead4801f201e514452a90392b2e2aec39e80cd064e0ca41cd933306de1dac4e085d707961c8c0f88213250e2a72057c0af262623c486c818691e34c74057d5a12b2e028404d8091013e0274a6b8f911ac223c44f68abb144a356c7058225141637ec1d08df91c2637b47188e191bee0a5414980e309ee075c07d80af224e124484b818a9c17565c066809f013a0e3c83487552b59356ead0959715761cf451289ed019a027c018809d156a09c46ad8e0b14160e4c1c789c10e2a1d5432c82332515382e6fd83a10cce382a6b0d5a1019a00c46b08637296135864c29597019e03343724d5b9ac2199c6ad4dfb813e027470a8e2f1bf556b652393c49f234c2ca6b8f911449535e04d809f2b4a0294364839b05c53e464b189ed0e4e0ec4a6b8a0b07423e42a6bc0270196033c0668991013e02741c990d906ea1c5ca6b8f429f230ec401380cb019e03344c895ad156a0dd47c855ad804e032c06780cd13224e22834c679013a41a433b55ab9c86193472755a9803e0dcc81c55a7813e0274a5955a5813e0274ad150d9813e027486c55a3872a0e3aad0d30b264954a631f95289c5f0e0471746818d02258a53ec6c714f9567e01c8037068156763638656ab3718dc33d53d78ba2107c9eb90dcab330e5cacc82a12a99566601d819d2a81127e24f85e50b71565e04f80a1236952d639e94c683ff52d40ff55959626147c57f5593ab2630a261ec68d0d0630f2ac9c3fb1839497e38887510062027c00f809b2a96497c0525591888215eaac7c0eb01d23702ac6c0f50265562e2ba847e96631a645985119a23210eaa53d4a700f9562623b857aab0f21344405585a2324c6aac1c4d30a0614baac0c2a522dd55fe0a48578aafb1e6c53f526183aa4982abdc6010a6155e64268842aaef135c217522581ca4c6c25e9224aaeb07749f7504381d6410a104c2092ae717b431153659a524d946a355718b0e55c2679ccf326ca3392ab8c58d1a3955be02c91609a3f1c3c0f381e50af12c1668f85911609558656d824116312c462c1858b1621554e694867d1a593496341868d1a49554638793a299f71c9caa88cfb2ac2161c2c595532acb1a345625553aaca1c9c392955329a55596393868d16d9558667d87270e4a534c39295511672045456587272aa6505c5b955538e1a1c3c221857b0aee19cc33b813f2aa533ee3488cfaaabb2c6c08a8c4299f71c9c39294170e4e1c34392870f0d3233ecaab857b0aee07b4aaa86730cee554e28a83092aa5555e22195558e4e1c94a69555380e204443a787512a5e0372aa8c7270e4a1ca4aa886910d3234a2aa8c7270e4a1ca45c0868d170d2c862488b20aa9f0cc41498386aa8f18fc35c55438c7e54ee36b86b8a90b0e847e883b5051252128fbc729073e47da33dd4550cf554ce1f485b1096d54ae1509032aa531b5c33955238d9e472aa90c7530ac95406a809266aa3f1b24838551d8dae472aa8dc73f118d545e3648658aa27174420f85649a8b351401d51f98a2a47e27a0c5ff0ec13cfe28a850d24293cae36b86749cd3152c63d400d9e7e3d04795800d1cd10bae03380e905d6449aa55c039006200ac01183992a990c86a55827f064154462a1950f828215eaa85c0f503a2544a9fec5d327f9541e02980b8aa07017405c550180c61592a50d4a1072153f6363865ea9f7179c99954f7813e0c1c8634f919f22199c79654f185f2097a4b5c4ff12d51efe1e087bea9db037c03f4b0996121b927dfc307056d20867e883a110413d0e7a1828104ee3ca27a1cf1304f63c22378c73d0de13cf67df8f3d0cc63d0a7dfc6670cca3efaa74c025201d41167278e451ca213fc10c83d1089e4112a69cb9b29a62e7c33e8ba2a9cb2e7c59c8241164d538e11c823b18812e6e34c868d0d062e6aa6bc05729e9534e34886871a9d26464c880dca957010ca55539b850a020a405c04300f907ee0fd87d910153b3e9cd816102aa3b3aa68c0330855532e07d818aa9930e740e354bfa5f60abaa5ec50d0b6a4daa87bc50d26d50c8687b8320a96b430403d54ab84fe01eaa53c793110a1652a4fc3d509ee10daa4ec03f00f9524606c852ea907140ca854385866a0e12a0fc06500761044a0f4bb5807200dc5da50db83a2436c097547790961e8aa38c05704a2092ca36c6c90cad501e39a87470e96501c194545d83ca08521f6c3ed0715468e07791a2a8ab089c1828268a89f0154095544ba46210dc12ac013003209528dfc455237d0fae1f585bf0b76196c1ee83f0a5231b049485229894e48a2a23c30904dd44ae032912b04a5507e032825287d71c4c2dd85bf07d60fc2a07c50d095d502e38b8578a80b17740c587cb112d4ff67ea8564a7ef12b42dc53f18a9e15ea11fc23f21954f96810955ca7bb019464153bf89a614c25dbc5f5176d2cb638f8b2ca77301dc5d353b7a43614142bb53a185560a7408950a983c60274854485f83764f92057c4f700da02640eb87a70f3602ba006c6a105e213ec25e800d057a0024003849905321fe442f538f87a601443be53438082) (ReplayFast.packedGroup 6 0x8ac23b865b2b5644bc701ce471c86392416e82bb05022c92700c3c11c9537fe3768e489bfb03ac03f4dfb9c961efc6fcc6e71cb537b621985171bda11f40478df782ee392a6f6c0592032392a6eec4551cad362e1b08e4a9ac3020413e82831c8a291c7214d5b8a1a54ca68ec3d507a639447278ce588ee1352655c097279131ae07882fb04f211644b54c11899a520a3d2c5b5206d029e33280a70f492c0671e85751cb1029e0018011014d1fae71e92cf0fd52ac61cc93fa951f2a3c7254aa59bd22a8622e8e56951f28e4720914b14cf041471f81d91c9928e60e98e4c944b09dc72191d11c9528760b78e4a943319a41e884ff087907ee8a083b303a607ea508c2d51859260639e89808b13162460895630b2616345804a0f8b16164468e49fd8c0a3fca4e9c56f0f11271677e8dfd02b23aea4c8cc1f06cd06462e4819093031cfc3a08caa89c31754270497592ea3acc25f8e5492eb130425d8e5292df0e0414d495d87a24a7a4adc8b9128b25146e749578e4e44a24a8c1d10269207e06f881e929b017c393872907ba55da3d2c2fb04fa1e924a4c5831725251667d8d86928333ec6c5493d8e1a18d249cc37d06cd24ae269947a921f420c272890b802e10d2481c90304fa09dc70149039e120a0c704483b939a093226ec4dd183516b613b827d1c09009e41d80270b5a20ec0138e0091f715642278af091ef1934672483b85020a0c13b8e068b5b09ec6ff44d580b2403a057c4d50b5a43da006c00d26a2240c47b9597015e0e6441d48f791ee1cfc006890312161c7446f889d11f61a640668939064e003434c890f052624aa487c8f70922028404f8fe90dd23d3a41dc83b0225242e481800d003e00c434b86831216092c36394fd278a105451c490392061b24066809b013e0ca41cf82e2921725140064903815e1b2404d809f07360b8c1729403049f0e6c04e836f1dda093a47dc00d0d3223ea47fc33507423c5a47dd59712b923de7ad894c815f0034057934c90430c7441046818d8e1a0247ac09b013a174ca64421388322a2c3a99176815f084c00680af27a6026c04e81110381084e0068699042623d42c5894884273b0410946818ba2107c72e4213801a1a64057809b013a07048f88111073223ec8128331127102be057800d0d1a1a6434b895712821b1c20a85d51cb902be006934d0d023d6c0f8800d12a2173c10981112a5e0e641cf88fb0d1a1a5c05788ff12062864507811512162842057c11111ee02bc4b78115121625d247fc31d050d084e4a88f5b03e224f410988ff0e7e243c006871d12b6260247fc8ff0019243e487873f09222606006868d0d062a945508287138a0c74057490f921e003249ec00d1eb624f44a689452b2e00342489310929b2534006493d9eb6003449e894c928b1a644a2493d8e7e565c4a8800d262200340f8869913020a1c49e4981801a1c7437488cb204a22c4a52495b9196409414388b10e0e1ba4351495184221a02485c5cb24e11a0606582152b4a3d6c00680cb042a07c447d86810d32254247dc73f0e8227f2340c71d0d02242c28f953f20c11a0638e85912a7e23ea143c71d2749084e006868d143102be006868d1301003605785d3261602bc006828704261a0452a8ec1150e1cfc54e895b092226424adc0a10a3e37745338a5e8e1710648bb4681a33e11d48bb4213850e02bc06795092616028404d84e3208e104c556868f148102be9858287001a29c4057870b12b64c2c4e98213261600345128443155a1a0455a49d3850e274c057930b050e003406780cd08862ad4372867d0eba2ab43a487ee92b72aec06780cd143a1b9452a8a9d12b64cba50eca55153a028404e8a1d0eba1d242de8a8712b714f44ad4a1d94aa2a7406780a1156a3d6c54384910a621b4428f8fc68e174c2c50e870a949b124455885a2944b028404d841509c5287698580af157629c41438a9d001a033c04f809d143a19c42218a410a66160434d85210aea3b5c7b48eeb1f6a31ac7a24a1d88862a7406780a1013e290429985810a423da47e486a11f8902be98580ae942b0afc15e8e94850f1db414349ed872a552a4e2c6c513b526460578aba92b7110c52043258d963fda057c0af12c50a1e385800d0886084e520869b12c50036985800c804f09f414282831e0d003606780cd0196009c04f809d12c602bc10989ab073a0034505811311e240cc4c8942f0e1500364b180af15761cf4006828312622702109c00d12c6084c5128963015e2aec006828504fa019c06680a10136024404f8031013a52cc5058287064a262c1498f1f1e9e3d347358f4904d6117c27b83d501be0e941d18661216d0a1e0668329073e026c04f82e30d924c92109c0cf019a032c013899106ea0ca49dc40afab2e4c8a006c213050e02bcad0870b0eda56a41b880cf019a565c372800d0baa1fbe36389c4801b00c4066826b019e14c4006895b143a2a3c526831f0a3e3872006c00d0fde38324e2ca15082a3972478c3372a95003604f88f101423cf404d809d0cca198c0068ede91e323c433286631e4523c67b186671e4d1fbe3338e36850f084c05780cd06520dc43854213815e5684066809d0c6e19dc12b8213061a0c9c19486c906e2522c9e289631382282c11982870fde432a109c2132b2e027cad388f126162aec4b18a0b1316)) (q (ReplayFast.packedGroup 6 0xf5c1a743bd83de035c1348023207203643ee813f0af907be06b83bd1c7a3c9c0f78fc704d2008c50eca1d20713f1e1de8e0e9e4f0ef471e80d7029a23b46f490390046362c13443bd877a3c9c6f488ed03dd0ef606b826900460ef40a6903911da37a21dec0d704d2008c13781ef201e0ef433884791e7a396a1dec0d704d2008c0f7900f08962ffc72094551c8e025c10f8e43039a39441408e4b1c920ef472a80ef09e2243c17a8e4c877b035c134802304de403c22594551c8e025c10f8e43042e198403480d9200a393c194912f07a20144a1483bd109e0b943bb86cb255e14c40f594209e4f3f1c7934fcf82ae395a7e3c265025a3c5c72482811c86015c128863728e240147834f2781ae4be4135826f1c86008c81c82811c963c9c7244a47864e39220f7cde901ae0a0c1428e431c96392452383611c7a07bc7c8d00d1c8104f606b826b22d23944134834b0cc2073472b845b1f2204f471e81350f8a40ac42b8793087250a421d80091c9e13c40408e55200a37a27c8d1691ca2035c1358e5708b609a41a586611f2239640f681e71c7a39040f7895120721f1402c88572852393a7c8d1691ca2035c13484fd1f22052471e4c6f9c9a37a410f8fc7044e391c1148fcf1c82078c71f839318dd3f3e6f4821f1f8e3f3c72c81ed03de38f27e7c60523c62b0a7e3c2831c853e460e680d704d609a48b486610696394409a845b0f8a215c21d4e959cae23b46f48bff1c82055c71e81e9038132068c0933a93a7226c42948ed9cae4b3c0b081e51c8123368448e488cdf0d2c06b8269045609bc36780d903de1f743394321839a0bf427f84e5214a025c0098e47087a198498241ef9bd2039c72681cd01ae03440658d6f03de396c190866f0506390c725821f148e4c047c8835d069619843368e510e32117c4e98e5903d638fc95790e326061f148158e4f10ae1e4c709807d0aa6002446684371caa13dc95a466f864207bc72d8de901ce39340e680d901ae019c6b7866f0696230c7218043288e09a4a2a807b0cc219c410b8e470f1a1e443c48e5105ea38643f8922109fa394c72c953303d61a7c4b78e3e8cdf37a407381cd0cde390c0218e9500f519be0f78e5b1bd2039c7268f911ca2117c4e980831cb21e340f587bb21c638fa190c1ef1cb637a472681cd01ae3924177832106963f1a190cde9050a39341d982ef01ce291c721804306420ae415d8e47044e3f747e782b11ca2198435a92211ca507be78f8de901ce07bc71f81eb1cb214047e28e4d039a035c06880cb00ce35bc47682831c86392c10f8a4713a64c041a5835d1ca219bc38c810d1c26393c87a930319021e32476ce590a023fac1a588c31c8623b4a2a80971c8d3fae72680e7039a42b441990889f8f039c1d9828520ea0eb27c8c0d70ce24be24e9c0e7039a035c22f84fd10a20bbc17a8e491c8e1dee165832683df3f140e68de9012a07bc728866309fe117c3bd87a90506087c72141ef83e204b40c181ef1ade274c07d8fc501ae37a43d484f509f639547298f9107c6073406b80d1001a37a46b78a4706964c0c7278065200e320c60f866f28811ea607d8095039a035c3d44fc585fa39327c8ce4300860a0c8ac8f69869609a27a7c00d1e9e39327b1c22728aa362c78b4f4f85de0bf47248e5b0a12444a78bcbff060209ac78b903902f640e4793c301226d3c5e71e830100b2392c78b9137011e395423e86711bf13c5e02c8e4f0cc22ffc720834b1cae119c0ab9137011e11e47288951205a50a26f6c4ef07a612625ffcf171ca237dc006806f1bda395472590190046008445a8f2717fe09ac60a83011e973c7c72d4bff84ce2ffa793ce4b2032008c78b8e511bda395480291252b5605dc6fb94551fd609b4a708e029e2f3c5c7258177224a390c1408e490782501c1be4f179e2e37dc6c5911e9e2f37dc0378f171cb2079c006851101ba0c247918e5a9e2f175c78b8f269e9311e4a7490029e4f3d2472d8f451bee3d247938e5a9e9337dc28987dd22d13d162828f3d8dce3952793c00d1e47444c78fc6e91c913c5e6fb80d701b21f7413582690886502c047817706cd3bb63f68857285137de7228eed1cb637dc89e808f2072390c02c82771cae1b9c8228efd88f23952776ce451dda392477e8e511bee023c23c8f078dda395277ecdf704f6395c6f68e55200a393c1e8845b0cce0bb489e8e4304324642776c3031c020ca2775c44b08d611241ed8e4e9dbf0e040c64ed783ba01a41a8801121724284861801504c10046007801121f10d56330844b0886394403683549d830ba41808e451c9a08741a882610f82427a75dce5b01b613d427f850109f639547288e591ca611142218ebb0c7e4f8c9664ebb888640dc2f190109d2b41f48784e6b88be10ea72ec66f0e3138de1a88e4c8033005c00c90bf0f820972718c85310aa40ac3d690bf002a0972717d00f00ae09dc7214e1d80de037270cc09705ea42e270ac16d1c95384e8ad92a69c1f392c1b08e3c9c1741fc0fe4e078dd639226fdc227043e0b7472a8dfb1c0e0e6c17287530395381e113821f21aa0b72535c4f51cb51f76018821f1c86089c011900f045611dc32d95ab1c06444c727805108f2391c10b8e07057209143ee87f114d6078c72682971c7d29ae72a8e571c8218245358b929c0f087c1138023201e) (q (ReplayFast.packedGroup 6 0x784726486d8672530ca67480d89ea13fc27d8e551ca2394c05088d28fe30c0c06e83290a2a4cca3eec2f51c8d1efe27a82fd21711ea613c92588cdf144c0538303001a38722efc303218d1396073816100f9118e45a8e4a87af0bdc63f434f89ca10d209ed4e90a2231c409e8e450ce2396c373834f1ca9089e0538226869f003403780a7200a022c990911329c256ac701422785d2387209ecbff1c8215d471e81d118e219847178e4d01970d44a0894f081831eb49ad40a7819637a4060844b014e395472b84d508c2393a065c0c1014e39542378e568183395c09e8e45014e395406084f31cb239340f68e3d06a2079c72081eb255e0864304815707ae436a060ce4d014e395410c80cb0182089c720813d1c8a01ac0e682f9224e1f641a78e3d03da396430383d71d2a07f21ebc0d707620ecc1948e48869f04f472280a71caa086417c8ed68183029c72a8219027a391404a80c11c7e07a471e82f39dae3932113c0a71caa086409e8e45039a37dc0f281e31bd238f471f92af1c9a025417c835111da416210cc0eb01de089a065c661019639440538e55027a39141a78de917fe39042ef84771c9e395c33286091cb608640658e51014e395409e8e4500d6073417983d7224e216444d886d0a4612e4805859d0bee177472c42f3814e395409e8e4500d6073406b8e5312ea0f4c291887110de21b4423885b10b2118c24c82f305da390c34f8e471c92088416582b08bbf2ffc72080cb1ca204f472280d9089248ec0128e53011a02640a6813f1c7a4214726434f869e0f5e09e83bd87ae39121a7c13d1c8a395c476827d069e000c1de4219812e0264723921f1ca5032e09e8e45019638f472682f9039a07a471f8095014e39540f28e4101de07b472c806b09e2449c44d81ef8c0e177a0a1c44d2379032e72b80a71caa13c409e8e45019639046fb81e31bd238fc72680eb11c5032e0538e5508aa13c4304815704321f1442b888708761a0c2cc40a7827a39140538de917fe390406582771c96390c04591d11cae07bc71e885320560862065c0a71bd22ffc7208e5701961f140a18e3d0433055c09e8e451c6e25420a1c0a71bd2392c337813d1c8a47440b78e4d1c8640e417c8219004a050c12e466f8fda032e42b80cb03df029c6f4813d1c8a112c23c847b1ca2393c33394288287198433390031ca1032e0538de9201e0094010808b200a56ac72780d10196524453e8b6d08ce395a063c3b10759029e09e8e4504fa029c0738e4103ca078c71e8e3f1c9a0d44476814321be1f0c81580070f5a1e4c0f7866129e1029e063813d1c8a09f40e680a71ca2199c22f944b07af0be472640a791da029c7298099018e395c1a7c13d1c8a09f41a78e5908e6020c3c8819ba44e3932053c13d1c8a09f406381cd0336112c23a8e4f008a029c72d83bd05e60bb47238e490d6a110c90643bd91da04f4722806b039a426404a8e3f03d20ef2053c27d05f6029a0cdc3e3027a391413e834f01b2035c6b7923b0cc20f5c727804508d601fc3c690912162391c337903725de152c0cd8795a5f60ada337c63f0d6a19d21ebc0d90641031e09e8e4504fa036405f834f1cb213e472980c7089611ac7278321899a14ba063c0c71cb602fc1a78e5909fa3944190878d11da020a1a7c13d1c8a07340f681e71c7a0d3c72640c7817e031c09e8e45039a140472c81ed077b1fac72643218fe202fc09e8e45039a39341908e5903da079c71e834fa7863902190c0bf018e04f472281cd01b2175c27c8e5307c61fac0f48e3f25de49e434f8e47043a25ba114c0ed01d2089e7208bff1bd107be03d808101d611ac22f8e551c9e401c728414383ca078c71e90931c7d04f609e81431bd2362c1a7414391da050c09e81e51c82039c0f48e3f1c9a07bc06b807b0f1a1e543f8880d044e09a4a2a8217043e391c7219427052e440c72442279b1604f20a1c13d01ae03440658d6f008601147218e4f043e09a41b181431c2504f60f78e3d027a396c1148de9044e23b433787a884530c8472883bd04510c861a7813d1cb607bc06c87dd07ad08a61a7834b17fe390409e8e5b1c7a08a478b8e4901da0c847264229804608a2113ce3d03de07346f488ed0f52039c72b92eb20561e4c8b2413d9c7a07bc06b822704d204f41a583bd1bd205547208e4b03c6079c71f92af1cb2393446692c6877b38f415dcbff1f9e3902113c023044e08a61de9038844f089c6f48e3d03e2055472b817918dd089e10f82271c8e08a40f78e4103c638fc1c98e4d1c960e043df8e471c86392416e82bb163d23363de87c52176215c4668217043e089c7218e47052e0ae415d92f51c91233613591690cc2394427e8e6a8f53390472681e71cb2078c71f81ef01ae2af4134813d0696396c849850105fa1f0c3d4883301d2233255ece411c9a078c71f81ef01b2035c06880cb0452089c72383930702519455e43bd829a0d3c0f780d9077a1f7409e8e5b07af3c5c78f43bd97fe053471e834f069639044a887bd0f9615f41a781ef01ae07ac95783bd044e4c149be813d0c7e19ca1dec1eb1c7e39348e28e46869f07bc0e680d901ae35b46b88d6f04de09a4a2a8661004608ac11487dd1c8e40e48078e51029a112c09f8e3d077a07ac7268e3f255e0e4c1c090bf16761f1481785f710ae2d345a784390a72) (ReplayFast.packedGroup 6 0x3d2a008c0791c7a00bc05387d0800701e471e80f3006e004422482bb1caa11e46f492cf0006031405f90bf20fa2332001c011000e01e471e802f014e000c72487d19c9a444c1a88e44800700dc00884490576395423c8de900f238f411485a100050aee03c8e3d057616860ee8e4c857700dc0088079057637a496782190892112c71e83bd01e642fc00192b92056394c3c987dd261a020a15dc6e71cb619bc6ff413d8a9e01e42eb8578800700dc0088449089601e471e83bd01e604f485f90832056000c926413d80f24b3a008c0791c7a0ef407984ed0a22142c2828e591ca639540ef80990432420c71e82bb259e37a2003c0791c7a0ef4079800709da144428585051cb2394c72a81df01320864850400780421f84003900f1bd1001e0038e49045201e472b92cf0fee40ac3c984732735001e0038e55006e1f842248029005e029c3e888d30bbe445475d4007806e1f84224866100f238f41de82190022396472b813d1bd221843fb92cf08de39243e1902b0b421eb43c98e4500fa001c130413d97fe04f40ab8e4090c3395c03c87f720564b3c237879311d9004610c80370fc21124330854f00f238f41de80f31ade077c27990a1012a004471f8e45021639723f0c07908961f848158793116a37a44308e450b42392496788ed84524e6a466c475259e43d472747dd80f200d46b784f509e6396c72c8a570fba0cec3d29533021d168601a80a70fa20c042d04861916a37a43f0902b0f261f0c3d6844b077a20344308e49017e1f4245ac4791caa1bb472487d10cde29aa430c44b077a09f43fcc7f900fd203613c87a90ff3001c12d47e180f238f43f081d11c822ffc6f487f780f238f407992cf02651f8603c8e3d01e604da3e8c0791c7a01a41de80f3006e23b4181830105fe396c7228e4d1c8e077404b90b32172086472a87d10cca4d6c3d684790f8637a496792068fa31124330934f0f824d6a2d0c80d1cb619c413543ab806a3da21c9c3bd01e600d4850834d869609b214dc33b287d04263e888330ff21f34861821d06a20a5c12d8317075501e61de80f3006e35bc0828107021238fc04a834d14ce01e472d8303060e0c247248e4d1c8e3914114838100d60a6c72885751cb222d47298f6509f2423214dc34d00f2396c1848e4505360c1c723821d077a00841818e490726199c12e439384f228746f4429b869a01e472d83091c8a01ac0828e3f1c9a0c1c7238381043a0c0c724822914ce036c04a83bd01e600dc3f290c321761f2c85c829b031a13dc34f85a080f30d343748e4905fe0c047238e450fc21f9403c86612162289413e8de880f31f843f2834d0dd239241808e4500d6041471f8e4d05fe391c1c0821d020e0e4c5338095077a2af43d387f71ca219a49bb8a251c9637a407380791c8205b457547f7820a041c367903b0ec91f860828e3f069a1ba47248e4d05fe391c1c083011c8a087453380db077a03cc01b90bb0f960a6c0c6869f0d4216862ce84b71ca512762398e56869b39344a88e4500d6041471f8095020e0ef4079803503b21fdc4e98b3b212e0d3427685130a2a143c3d78e511cb2394c430859f1eca0f541c08a1909390d3659d90970fee274c0828e3f12a239140848107005e00d46b7834d0cc247ec7288353119a07641de80f3006e08741c08cab2162063427b87e50b3a394c85d84b70d3e0a6a1a9c0a704fa38746f4434d9676425c3fb89d3020a38fc0ec89511c8a042408380f3006e00d45528b6d069a394c5a689752042391c2ce8ede869b00dc3fb89d3020a38fc0ec89511c8a041c0848aa5167620c484b80f3006a35b46b787e112ea391c1c090ff0e3206341a9834d0c5616823f0c06b1ade1a7c38c86b30fc12db63fb89d3020a38fc4a88e45006e041c0848aa51676425c07980351ade39645b68e531eca0e04466ce47119a25d25b6ce3f169a12dc25885c70b752d36035869f0d6a1f863f08e46954b35bc5528e5909f2394c45ac8b50e312a966b785751ca22a9427b8e5296771fdc4e981051c7e07644a88e4500d602541de8029005e029c8938b1f89da0372552c6e50d631ac438c49d3805200bc053821901ba142472a47f7820a38fc4a88e45005200bc0538e5b0fee086406e8e550a0a141c2818e511cb2394c2cf89d294331a7c4ba8e4693a74bcc4e988e68fef396c0828e3f03b22544722806b012a0ef43fb8abd224e42e444d90b502762c7c7288a191cbe393c2258ee915492c7e0828e3f03b200dc014802f014e15d472c8e5711ce47842ce859f1caa394c8f98ab320151fde72d81051c7e07644a88e4500d602540848107077a03cc01b80351ade1c6431f89751c8e08741c087f705361a847298abd224e425c0c6859d20421d9255ec107020a140427f8e59207639423fbc095077a03cc3fb90bb212e1e9c0c684ff09f6167472890371ca525d615b937b056125466c5895092df00d413547dd806a295c3588bfa877b0ef4726833b0fba35bc17e82f51cb6391c3599440877b0ef41748951806a09a23eec7dd1f8a396a3eec3bd05d203cc01a89510a12144c28a850f1caa394472c8e5312de09c41a58ddd0fba38f4963902d26351f7601a83bd05d225bc1388d6f020a042472691710fb925be370895185d223b6014802f014e0372471c66d0e3123363598718916b143c35892ee90df)))) (q (q (ReplayFast.packedGroup 6 0x15c873422780d6396c3378e490a2600345ff8e4100de029c06e82e906120c1c7228e471c9a09ec10e82270cc209748618809284e390c3768efd0115089e0358e5b0cde39247a48f0680d701ac33086631ca23d2479e406b80d61b9c72a90051cae089c722825f1c8609dc822425f8dce39540358e5109fe4014727845107a210dc42a87ad044e391417d825f0dd239241308e472162289471b8e3c84bf097c9ad827b04ee391c7248e4304c30bfc3bd422784c21bd40358e5109fe1b9c72a90051c9e11441e8843710ae01b45ff8e41260a391c17b8a390f5e08a47248301260209ac1138cf5064d098603586cf001a01bc001867904c2015c10f803b0c8219ca130c6cf00d619e43738e55200a53841138f631e3d089e3738e55200a56ac721806b1ca213fc727845107a210dc42790bb001a029c7238e030436444c18085031ca60c9c15c83d680d73d14006806f00060d340358e4904f60a047228e4300ae087c01d83db07ce51c2035c34d001a089c5ff8e4100de029c88a91131c8e391404b821d144a39340358e2f1c7a074c23c83511caa098410c90c30f7d0d3600680a7069a3c8c722434d9e3e0d3472c8bff1c820754280800d044e01bc05391151c8e42c465587e90432226c72a8479221214ca1a6cbff1c8228e478f800d044e01bc05391151c8e42c472687e91062226c1a683511c9638f40b780c0869b42c43f488310fca216c00180a70fce0ebc71f837f20de16742da8e5309f63474474401389e207440ab8455069a004c487434d82ae11541a6434f8a1e0c0c70e434d83a20d3a182c4f1089a45e2138ce511c8a0bb4036821909da1bac72d850f0a2a394c72c809907aa37748478003014e07540ef8e411c7a2ffc6f4931b10aa215c3d6879701061fe40a6827085e70bcc2898df885e7029c83d42bb814e444a0aac1551c1d0ade13c82ed0452000c05387912186020c406814d259e09c61a5814a833b38f40ee87ea827b18e432e40c7818e393209bc0e71c82385400682291c92086472a80a700ee032c4698e5108be01c42ef8e5b0cc644840738e41225a04dc5d785771fb61c4c3398af680334b3c71e800d0432395405380770196234c728845f017e02ec05e813d1cb2448428380731c8a0d4c33380191c6210da09ed2cf1c7a003410c8e55014e01dc06588d31ca2117c05f80bb027a04c421d80730cce391209ec45f10a6215c8158797026a4fb41a580051ac104de1148e4901ce380472040cb9bd208a4724830306020bfc72d8e451c8e199413e90b10fda215c0658e5108be397a065cde9045239241808e4504fa0c0c72d866505fe391c85887e9113620c472680e71c82032c70a80c18006029c0a58575069639649b188e70fce0dfc2ce80c0819738f496782291c920c047228e4d04fa0c0c72d86650176032a098c0a70432395400682291c92177c72d88d301ba3944281807907aa394a084c84d263503068378e3e80f3117c94f40118c0a0ecc0fe40039ade00dc0018e51021238fc085810d002213b427f84fd09ee396c72c8e530b6a1ac425b4011805200bc053813d1cb2004403c901f1cb501e6008813d1cb201e471e81311c8a0aec1de8003033a3942008c1311c8a000c72880791c7a0ef40088271033a396a008c0db026239140018e5100f238f407980bb04523924008830305fe04dc72d8e470f8619a406042718262391403c8e3d077a03cc1838e4d1c8e07741a8911a833b19a41794131826239045ff8de904e2198403c8e3d00d206741808e4904520ef41828e47012e39340ee90b9216a000c7358e508263067413883051c8e025c1de83011c9208a403c8e3d00d239340ee90b9214e03cc0109083026205346f48355011909c60ce83011c9208a403c8e3d1c9a07741828e47012e0e4a0cec13d1cb2042471f810d021601e471e83bd01e600d46b782bb056e396c471819d04e20d2c2d090a0856f0adc0018e5100f238f40798035069a37a422c896f0cc210ec429902b04d20d2c9a78e4c869b01e401a82691e2e381a15bc13d1cb200a401780a7056d0aee014802f014e086415bc0dd0a0e39520cec1091c7e00dc01a80970132391c0ce8e5285371ad47df42558cd209ec0c6419d8a1e1ad415b819d096d063691882550879042608482bb1cb600a401780a70606274c06e82bb1cb601e471e81d7012a000c7288069077a13b428785090f5e394c72a885707aa377421a410980f238f414d8e451c6e39240848029005e029c58f8e4904520eaa084c2290576396c14d8e4500f238f40eb80031ca20ef4079803701b60c1c7268e4706a20e0408483ab031a13dc2ce8e530dbe12da15dcf1f0576000c728829b1c8a19a403c8e3d05fe3b0472342bb8006394414d8e450cd201e471e834d1c6e0aea1a6c0791c7a0a6c7228e3700061f4472842bb8006394403c8e3d01e600a401780a70432037472a85070a06396446e8e52853700d415d829b04524ffc724429b83060aec14d8035069a0eaa14dc0031ca201e401a84ff1cb60c2414d82708fa313fc1d5c0791c7a02540eb80f3077a428215dc183000601e4014802f014e0aec1848b1f00f2000c0c182bb0612274c71e81d7012a01a41de912720560eac84f42bb8f8e19cc389810e800f141472a4003800e01e471e80031c6e3912001c003000e0d2c01a867121a6) (q (ReplayFast.packedGroup 6 0x561c2ca47a9909e1e3c21a80bf00f91e0613f90e48ef70a0c3268081275e100a3bac503095d1ac625d910a8cf311a4337d2d521821392320c15d234641e48c545e981ee1eca24bc4f9092d16b60e3805b03891686030805d03911406149954889db195c8ea863b28e5029ea0e80a6893b17a40c8449b8d864eea231c9b50cb5111e36282a5072e0b9221ec7231ff510de2d68e0d05063c2a1f5c1090d322e22084c10922610f9e1cf81c4877b0f7425b43938a2e18821aec39907150426395869906ba2e24346839302120eae2f8942087274e2c53b41098dc21b8c084435da3c634ca1aac0a100e60c24a4643538a06134c259435196222c121a6c0a10a1a4b92182c7470eaa0f2217dc52b202d0bce0f5906e85e30cdc67642ed9d4e0bb4744815f1be90bb60ac81531be50aee3918ce0856f1dc41ce924a84fb0bc4883427b8c8a1dfa13cc6cb0a5d001e039800684ef3b3c4e242718a86544a12fd1450685096e20993d484ab1b2432e4229a85a0faa113c81329d5087607d90ec843308cc96d419d8d8a0a9435e419b8e7e1c84607418d8d962fd20b6c4f303c221620aac4d729b904de1ce83cc82631d2466240cb81de47aa063c3d30935029ea098cf880d7017c641401189ae4bfa003c21f1c25000e00180c71ca9000e00181371ca201d400380cb1c8a0bb40358de904f208a403380a70a0a04c400680dd060e391c04b8011217232ac3c88661242e401c7274011826e394472681dd03c22c02001c00701963914176806b1bd209e41148003033a3932001c1371ca201d40358de9000e032c72282790006029c6b7801102960d2c2b985751cae3964279850109f2395472d8e53001a0f8c8558473060e391c88b90910f1a1ea490b803d1c9e307ca0690068023031409b8e5100d637a400380cb1c8a08a40a685751cae396423982b71c9a1f5c725816d0022390209bc155018a04da0aac0cb1c8a199c00382ed00d637a413c822915421dd209bc15500e2063427b81371ca5063600380cb1c8a0bb40358de904f208a4333818c826f04dc72a806b1bd2029c8558aa1000e032c72282ed00d637a413c822912d6396c18386671c8e42c43f6909110ae1e3421c80090f51055600380cb1c8a01ac6f48e3d02aa198422f8e4d04f20d44a7887e9212240ac3c6934f000a1ea20aac00701963914176822902aa396c27f825482ab001c0658e4505da01ac6f482790452199c22f87811ca6487c72390b121221e349678082826f10cc00380cb1c8a0bb40358de904f208a40538c6b04e211642788e5b026e391c04f830701ba01c471e85a111de055209bc1371c9905560339192826f032c722821d012e13c40358de908b2001c17682790452019c8c984f100d637a422c8007019639141768279026e096c3f690910f1a1ea4004908a826f077471e834b151d032e06583090263396c3748006819701cc05380c71caa42ac729813101963942098c0c71caa01cc05385050211032e0638e5500e6029c0658e590a0e042600680dc8197031c72a8073000e01ac6f480a7001a03742848e5b0cc60bc44378780818f001c1868dfe800f001c724407f80860066ac2807e800f01ac6f4800d0032198411380c71c8a0aec98082771c86010c0038e510cc6117c72d807f0a1e1e340848e52800f0c041798006818f006400680a70cca199c72d8e5101830c0c54b4019818201ac6f480731c8a09f403880191c9a0be40ce40c1801a01ac6f48003014e35bc0cd80c104fa0a0c7228e431c96444c18088c3043e0d84276835d0032384c72780c71ca248440aa8f90818f14443b240c18336396c006806b1bd2029c09b80c71c8a19e4098911501ba391c06590b11c9a1fa4848883111361e34060806b093a37a2063c1370336396c006806b1bd2000c0539113088e39443e3845f0432395428185071e9e394c72c83d500f2215c3cb80c71186390c021825f010200640a6814a818f01ac6f483d500f2214c4188301069621bc0638328843301ac6f4845f001a000c6b7821904be390c10f8e131c9e0c1402288570f2e37f209bc00d014e04dc72282bb06024c04721827704be394446982f31ca909de0358de90006039c00c84631c81097e0358de908be010c276921c826f066c72d800d00d637a405382fb0262445406e8e47019642c472687e9212220c444d878d04be394427f813684bf01ac6f48eeb00d637a4060c083029a0304967413185f600340358de9014e036c2768131026e39444698f3c826f117c3ba413180d637a400180a7003204c409b8855029a1eb48db814a833700340358de9014e177c1818e5501ba086427685130a1e14547288e531cb2441404c90b50dc2089c91080431c864c040cd8e44844f01ac6f4827d050639149808e4280d7097c330806b04ee3922035c25f0cc2089c728806b1cb6003403780a70dda3954284900501ba393c184830708a20f447228e4704f6463c858425f844e394412f8e450cce01ac72d800d00de029c13b8e490dda09ec72a8509200a0374727830708a2391c77690b084ef089c728806b1cb600345ff8e4100de029c2ef8303069e0ca472a80dd1ca60ec410c84f108ae14541ea8e59086e07543038853216a1f6443881fd0a46053496c826180b240e212fc06b1cb6003403780a70612305406e85091caa37ec3768a4684bb) (ReplayFast.packedGroup 6 0x39ae7be86eb1f69397e7c48fb303ba04bc3e18833075a0ecc7d191251e0534ce0378d328867087c724943300ae09ac201812d019a255c037843319d93976ac6813503ba3aaa72dc44b00de46f4429902b026634ce0798d32921f0e5c1c540f19cba396c7d88f851ec23eec0ee80f1012e13c44874e5dab1a04d40ee8eac9cb70f443de87c5108a215c72a932d1d6d35163508a9699db15ec9e0871716c12a3e724821f182a4ffc7c78a8f08f21bb47e44a8f843e39249ff930500ae094412586c9073e0b8c201812d0cda4f045474aa1982a4c147e48f8f1f723ae47b58fc309e203c40ee80f5012e2a82200c7bd108a1002664c71f0e4234a2056c4ef097a148c86b80ac97fb172c2b64b618efe3512201c66d043e44f42018ced043e015c037943304d604e412880cd136a51c2201d13d0cda087c7249433080605d472c4403a27a3924a198373043e30549ff866d00ae09445f48e59224a0dbca3887130ad233245b084031d0e3a2c1d98e84880719b4724821f27fe44f4a19837300ae094472c836f28e21c4c2b48c15224a332432586e908963b247618559009e396c7628bfd07a2213c42284029cb711e43738ec696c32d8466b869916bd2d865b086991ae31b4466c4b618da22d82664ced91da63af47688ecb1d1a0ecc2ac8cc91ae2332a72ccd0928e1395e2ac87ac9cab156402784029ca71da479245518aa61542727c7ab0a9a51622a8c55100753926336821f19db015c128863728e12ff67658ec508a23b0a17dc6cb05f519b689e800d00ae255c10f806f0cda50cc1b98bfd29a519b602b821f00de003467684771c9e39244f0866d12ae2fea727c21f28360942676c47719da087c0378e4e9c9b025c04c8f6699db003423b821f00ae01bc729826928660c24726912899b733b466d83b31eea1b9c7bc4e5384a204e44f04e51964e0c745b14e4f9fb215ea5fec65317f9393632986729c970f7420a92910961392602b9128949b18c43688a4c9c8f067428791849c8b01741284d05a62a34140ad4e438d8a191c15186b89c830e5c152915e9007027c4014e3f8e524722638cc7120392f1e2c38583178d38f602c842e9c6f152c2bc4a15942a000a718c75f23f21d82717d02d22e5056e02080e702b601ea70acb4d06892d065a08b490b062cfa707c76b2729383605b86cb28e5381e287936a9c07544c38990dc9bd3060c6f44c218e823082637c41517d115962a192672a2231bc1ed85649c03160c7af4dff891237f636b92149bf71d7c60a956a9bf3307c01d86471cdd37de00f94d09beb18ac6ee4df38e8224c212ac63704a937a691f83b69bbb0fbc12a4d8b87de08cc12a4b5b8d322d6a6b8c68b16b535be1ba817a9adb122435d45ed8bda55fa699cd330cad3586346941898e331c49e04d33936a092432f431b99ea0c6a67cccf90fad34768058c7b0af5264606689909a2b02542cf84f9019133e6853917290ff21fc7af49f98e8227e21c2c3a1070933b66708ef50dd23c12670c6ed0dce3be266dcf931eda1bac7cb4cc58e2a0cec18d4cab8b16336a63fc13b27810be617c82f51e411f0638887170f290e0e1c2838322e61f048584c6f823e049c01d4aa5839e2a92466c63f11992a3eace8a8e94cf20c453347e1839e1f8233cc0450cf1004e077801285d7025c1754c6b83ce479a59dc035167506962e781a498d3076468a4a97897637b24b7c471152d184e3b8896e828713c40a141098c02042226ec61309b90d3e050834e893f170c24f4c458c7e3caa607c0df2939301e01f94ec97ff05aca2e4bf58a064efa5f9c153268117be3b485ee953f171454f4be98d8247520cfc1e9033d2f8e07a90a28be7152c2f94bcd8e464fca5b6c71d24a92d36390947e9677008463441a58e96069259bc0e924452c7e2ea8bcc962318ec9b74b058672533a1f2c3db07ca15aa357c6b70d7a144c3574b018e3a1c8c6194af788ea467a55ed36927b6413241bc061106d2a9607081f8954309b4135834b05d24162224c67508910c862818320952f010c1418dfc92bb16d481046b5860e1ad4921445188a22572549d3b11f412a3e32d865705b6540a1dcc741077129de38e85830d6314e447294af11221ac42d14a6b8bea1714a12947b153d299e08986cb1fe9295e2a290fc948f4c141c54a398b9a454a512c6cb23ed28762e79052943314e47af85a51407044460349d38886519a4e2c44329b525d61f78a8a92df173c549496b8d9649aa4a8c727275123be9858c450d322cda30fc52f0c3d23b62e386c70946103c27448e98a1214ca473c3650295238e0bb808e91bb17cc25580dd11a717dc0c848cd8dae485435f86c512f5230e2e88564916b15ec07e89b084630ab4118489b86620d1a437c5cf0c51218679083811e591a4e24886930d45216e3908a0287c3150c933856500c610ac1f083db0aee15ec0f692091cdd21563c48c1490631b0c7fa47b38f664cca09ec6c10279204e2fa9332901b17d492248098bea152c92447f986de472c5f4906b18291fde02583ff28ee02aa3f6c72317c51fae3918bf28fd307440fc47e782ba468a3f2c15d23151f860ad93428bdf17bc3eec6e10eb91f4620a94fc8f671dac1e583c923f21d7a1dec50d0779031e27d80c684bb0b2c12e47af8b2a2204441884d0fae10d406280bf03f11eb627e8605086a))) (q (ReplayFast.packedGroup 6 0x4d14014827700560dbc34c89e9065e00743a980d501a653fc4c3802d219e0d1c5038233047a2aa48e58a63278a1b92016c27700560834038806f127d00ae0158029206a00744a7837912464e7c9c88a99121a240448887410baa242413b93330bae29da015c02b0d3226f2015d035029a00a41bc8a9927224e7c4a7802b14da476c3458a648057161408a92ed140e21fc541402985da40d400e874f0eae1d243a9827701aa00b49cf8029121a248c2ea85c9121212bc1e58911129e07c442f802b270a23f2015c5831fae233c46b887711524fe49ae8610805309dc1068904803b4e7c00e802927221a644f4402984ee09d410681f1206a253c0148923121a1cb4015402984ea07c481a894f0052287c2c888d7115224c2015d53f208100a6536802904ed007600e9035129e29b413b82750053083449185850ed607c454c87611506175c30688a310ee0b144de401d84ee09d410681f1206a23e41e089c9129e160c13b876b073a0354068807500e601bc014801d00562a643b0906f0bae410430686fb1146229443b81110ab607241f7802709024864956875893931c744a7890d13ea16443a092bb126309dc3b5926491f309dc3b5807300de28dc481427584ee0e743b58275137a23e4503874113922aa411e893093931d044a88987047224c247cc277206a1dac1ce80d501a6383caa88a670a620c9c4a889c884eb09dc81a876b073a034c47c8e0f04ea25441934275929e09d42c1868d14c123e613b90350ed60e7406a80d100ea01bc0148a992aa241bc3ac94c9255a121213ac277073a035406982750eb20f3419386c9064a23e251bc01d005628dc125427580e601bc00e802b243235a46d982751b55292e3b58758946f09dc1cd801d005648649d54a338b8a4a02517c3991c7528ae27884349443167425749d78b3a062a4ccc6c923ed24fe088817884ef09dc48ac07300e24e8c38b836c8d2b28f452d893f0d2a1a2c51b469594b64e2c34a8a32830b01d403781848cdb0e7c33646ff8e861bfc32748f98a622722336c0b70d960b9a23fc179149611fa13bd30b06ea0bb447c8277273e243213bc93b122a253c47c827700ea01cc038806f0afa241433685d703e204444d0857b2856275c4b388171152121428b860e922b049433648f98e7224544de891505da23e44cc893b129d266648a82ed1332245417688f90b0601d4038857d0cda175c0889354933307c448288f8922b0bb439c807100de2664088903502fa01cc0388923122a2884396836b11f9288654c89110e7e531a4e5c1d503f124ee038806f1275266639c807500e601c44cc857b153250ac54189e90e7e0cca4ccd2c925da17ac4a7493b841e05fa176c14d00e201bc014801d273e04ac1764277927609da482c07100de05fa13bc07100de09dc0bf890484ef01c4037827692771ce451e893b133224149cf81f114b628ac2c59385151e272a4ccc739147a01c40378aa1145628845178999291205f2510ca2114b6272c81a8739147a2a840f8893b145e2a3e4cc8fd711b220fc9da83bb04660c345474aa183e2296c55189cb154219b2551c0752a212a86088893b00e601bc4cc943b159a3062547c07300de3162510c07100e650ac03a85eb24ed24ee49d930b0d3228824e8c2ad0721176603185d8930b0a941c748338e320e24a5f47c7872a54f43d947c38d1e33da3dfc7150e2e19dc4e887c68cdb01bc038817c8b63148428f8c9488671054ace442d969a0d143818709289110ae31e821f0cb1100e02a900e880302749c143ad9ac2505ca0c869116e50bc60e0811320dd04d609a9267277a1d4c9e2842a826b10b421486c72789031e02b80c7201d04be2da812e826716c42868c7a825f0bc4078c35d20dd031e063913d02ea04d2063ce492866015c10f826b2072053417480cd069630549ff84030cda255c063813301e211e4547812f1d461bb475b40f18806087c02b89570cda39249ff9433182a09ac066875f0ed2031c09981dd260a1d1c81c824b0e960b8c128864b029a0ba41a5844b080204bc7578eb101e22fd472d84f71d6904be0ee80f5025e1ef43e1907710660eb48c58f8507663e7c8928f00880309ac06d8c1515423f0c7de8eb90a620f4407a804f0972100409741339efe04b402b806f19da11e43768fb6818f19b47249433043e100c0968e59018e1efc10f8e492866015c1359039080619b40a680cd12ae44941a5812d00de33b421f8479007603cc09987bd214e41dc3eb843303a2468c7d787e51d5110ce77f918b1d21031e37480c6826b087c7249433080604b43368e58818f100c0ee821f1c9250cc096866d1cb210cc724821f182a1d94982805704d6094494880cd27fe100c096895700de44945518cc5018e3bcc23c8ce11de9031e3df8433043e39249ff9305182a1d7c02b826b207219b43a4856d0ed226141289291029a036c09a90a7018d33166ad87190c7626d44ae810e826b015c7249039029a50cc1a581350805031e42e8cc508f214c47a68f811f0e12e40634cc58fae468c7c18f8b1d423d4435085591a561a0c69747bf8866087c72493ff260a50cc60a875f0e8e015c1359039080604b4125876504a24a440a682e901b603341a580690cda255c0378d331cbe11e472c8cc50bea449472e944d214e393473581dd0dd23e3477b80ef0f7d) (q (ReplayFast.packedGroup 6 0xc6e364831a958f1a0c5634b5f8d062d7a718c94b20cd374601b802520e21b246e8430184d60c0416f4e1581b614c25b7c69716dd15ae393800d0cae1d4c2b54e138c6e109464b4e01804210946998d190e4e003432b87130ad537e6393863917f537460068931136a195a6b0c727001a18e45f48bfb06361c6420e8c3121ce39a428786b8984f04746134d5b88ee031c9c44d43929639ba699c00d0cbe196421289b4939b1c544e64d2b801a197c2078932939b273432c4c718c7631c2676c0c70905339e204894e99c30cdc523956a998b417c5c04cbf8b062e0a345cb930d16350a64fc54b11a50d461a8868b0cfe283c56243cb84060f2a0bfc17b02fe048c8074c9baa0200ea64bc729120a296a5c5d35909012de625a8417016a51ca554c39f05c9200e16f8e4505c515ae41b856a84cf1a3413345e58a2a0c0c06e44ab86de500a133d1e304cd12a60a38aa284131da42e788030412242224fc5e50b72127c31284a909565202133c267192d2a7e132867691fb145406e48e18dc623f2133c6990e621c74470826715520eb45a99297158a1d0419885912666175c2fa8b8b2a1a4d1c54f4aa984ce1cc41b783ad1736050469d87aa84cf238434c87310e3a0eb45cd8b53252e2d743a08267158a16440f987eb17ee2a7e5c091c116f1099e34c800d0886417c0a0945717024f0497686770ce6044413382650a2a2a7c4c3808502f1238600688e1291645bc0c793a11736472c47ec6e101b923861cc86990e621c7447e83ad17360df464d8e35145e060c5c5873f298e237c37d88890282110c47085a491fb1a6438e8b5d11fa2b142c881f3145e2e2c39f8aa89937160c64d8b80993b3744a3e4c9b8886544264bc69917252e7639e8b9c992b1a645c04c83872e465263dc54d14f9318e186802c919b17544664c59829e542a626c3ef278d22ae25686b690bf0e7c413c0b70baa071a36dc5d510bd1b6636c86db01b9209697d82b48c9f18bc412882711562004458864f151212fc3544c1f8e5248aa60cc3ef022249ca601c36f0e652fe6584875e977b1bb41dd4bb98dae1d925d9c18f13c12d862fe80dc8acf174c94285670a9201ca547c76b151d2d365a68b61097a12ec73c4b619f36130473e4b4d9cfe3e9c25f8f9c8fbb17f43ee407380e60722571cf4120dd2b36a49896704662ace08888f295530a1c37693f491e74a64a4d866c84030e7c05b820087070e7c1c148038b9e23ca00ec01d1005100600e8400954700746764551803a15423e3c01d0f8d2a8600e8b60953f00747274565803a159254cc01d1bf120de00e8836951f00747184991803a2642357c01d0d5d0c6e00e831a91bb007446e4463803a118a1a6c01d06992a0e00e8bb294fb00745dc4a77803a42aa035c01d00d529b600e8e1294cb00749ee45df803a177a3f8c01d0fe1298600e959894b7007463149b5803a26d251ec01d288528de00e941e940f00749fe49f5803a53da4f4c01d2a990fb600e83ec93c300747e949c9803a431a4dec01d2151269e00e93b6934300748fc498d803a339a4c3c01d28c917ce00e85f292bf00746414953803a32fa4a7c01d17f1062600e81889297007460f4947803a2aca49fc01d2a6124ee00e95409267007453e4931803a2782496c01d2229248e00e92e4923f00749164915803a49a2488c01d2435243600e913281bb007406e4909803a3f6a01dc01d0075241600e8fd4920300747ec48fd866e49421f9c8c7209e524c4b38233022219b494c830d07e523e613b918491e700743b4891e91af1b2c81848cd803a02dc94c8a7b161e42a40e443b5876a0a241868a3491874c3c37d94c6914b3134650487f9f7e1d7a42fc39f016e2c3c0e4848929e51ece361953a8f434c2c1d643838d9602dc1724359866a0e8439683571fae0d642c583828e6700743d947018146070235fd529188a402c466469598f604cc8eb45e78c7e1b5c35f45b1872e26122aec2a5298206722adc01d0732065c52c84ad2a8111fe38b898287bf00742a893f700750d1e38c8277803a451a0c2c185207a09da176c5f51c6d0b1636b9240852f179c95242778e7e4c2c678869916d106163a08185180509d63628758830b1d040c2930b1941061639f874119321c0c37b8297192e09dc2a28ae3030a326c2c8935720ae0444467856910ca0fbc2fa8274852f1d0439e8c9f0e7e326438086f70aaa478c6268bcd20ae08cc46788770ab60fbc09e8c9d07f6157464a8bbd016e398a13bc73f0e82326452b8c9684eb1cfc3a08c990a8a1cf464f8a9f2492122464a85b10985061639f8741193203562f3942081a70a842ea80b701a20f7c1f4862681a30074a9a40758c7e1b5c77086b880e733bc0e540718e7e3fc2037c40d118500ae02482bf043602a43d08296803b4c2c00e402987a20ffa00ec01d005200ac4af851704ee01d40378071127644d41b78c19125a24cc241832f00e60614346895280e70fbc49681111c2a251a038c277129e4a249cf8933128e1cb42c193cb181900ae00e895f125a23cc9cf8a99122a251c4a5802b0e6500b61ce8771219900ae396893280531a5403a806f0909007600e86991479007654c9035005600a413b836f129e4e7c00e89bd134226344d385831fae233c46b8877115238049fc811107de01d4038806f08fd0076a3786991506) (ReplayFast.packedGroup 6 0x25462e4895096eb26d46a14a839e1e4f1c9028cd10bc630445ba4a5ba5462a0c52d47958cda0e0c17f879489473924a1184a3032a00ea624d0cb189138de04f8d4d81364c7a693c7270d922a521accf5f27f204441ac4cdd813e026c1724cc9940a382265fcbb728f65092640c3a121a131c6075807c98bb08f4a494c598cda4ca41c14c3185ca51ac1734c2ba7ae4374612c129024226d25e9ca7b12be06325b0c5ff16c12f1e0778c58934f036c4d34b7781be2dda0ccc02f03312f1631b8c7083df13cc0f74b4581de2d12499cb83126528763b88a1c8abb0e5c2ae4ba98e7a23ba59dc03716752e0e31d8b8297431c746644b9d8e463d4a5cbc73d20c52e3e0339098970b00dc857477b80861dea0ffc0e703fd0fb6a9e83ec934f033c4d34b778096477a5aac1db280923762a588dc8f03010c3c044ed8d8e13b2596c73d165917a60af85e88197075406541ef83aa07ba5a3c4fd190107ee07681fa8e5f1c8c3974b4589e246fa5a0c099271d2cfe3608c3096532ca46154a61a1b229824f4d53d13d12ca65e28bc70b1a2f4a591c063085d230e48a81c48df7110c2a189b08db708442e78c5501fe53221acc3ef0db5084e8f186830d32084c0878b4506b21a645918213021e1cc459f8b29168e2d04461435996461bec1ac4b2384261a643468a57821e2d0a109c68d04262c8c5aa8ba914ae1a345aa873d042635345918ba90b8a0d640878c5c96ab2c8c2e98213021e0d646368b5496eb06843104b55984a30f2591c2130d321a345ce8213164625268f1894896472c8c109868d16aa38dc6934b5584261a6434687311726396494b4b2384261a643988b8f252d084e591835904262e82591cba10d32478c5918359021e2d5428d811296470d645d094510d32478c393810f001a1c7446f889d25ae139c221869d0a360c243df86cf022609a40118035043e538453e83ef0a962c8c2c18b8516ea38fc5be4b2396ee2c8c5cb8b5119ba2e221fec4e707fa1a725d0c3590d061a648f1810f17421cf42b58cbf1ca539662c194e69ca71cb45ca94c69c9f1d1c3a582de9c9b0b5405c4b8f8e5a539ca5a873f01aa2e3a71fc49114bd32fe20c8b4517421cf465f48c38e7a230a65fc71d0e860cbc40c8cbf068538de39694b49c274ccc2f88e53121138062208530992b044412d49498d321a344a48c949bf7141c298451b888633d431b851b09cd35860c9803a990f1cb43958c8683330e5c01b802113d224ec14e819901b91efe38887be866b0cd49934b558e821cf45aa4ce98a724cfa636c5d320be31762218543116a499a62dcc9f0a962b7ca2249018bae274a2a0c541120130d60c18bda97e3043c62e8c6c8a7714ec264435986b22dba50fc13b18e125ce087868318b5247600685d30f421b2467a8e011a32253a467c3790f8d0d668f1897306b2174c34b81850e3a1e14467854320be24745698a1f29bd25ce34b897297a31b2c71f4b718c6e2dc25decc351c52117c7d04359977a18dc1ac95390d2e0614a8b8233021e1c7434c8b69a5162cf21acc3590d2e1a645b348a58e4e1b1c51c435997e22da434b810f030a198438e87850e862074467882b0d32478c3988bd717a2044c1ac88a497e354e45de8697030a230e4618bcc96d32ef43988b690b0e25cc5f88587030a1c74463904f19d12fc68f192c096d31a5c5b4810f17e21cb4a5a88ee96d31a5c5de810f0d32358456394e107de53eca578b689ac3044c56381850c6e1c9ca7093c507de1b1cab3903f261e0d049e848c38466230c1f794e09a6b2ed42144ce9a90e33a24b9c10f12e533a6a7093c50e8e1d4c36383ef073a161c0c2871d0e86231c40c882b10f24ba4088860b030634ac6748bc49a5728746168c5499d31cc467481132a9e2292676c72d065e04542c59356981b08440894bbd8e620eb25c1c40f2b392db694891b516bf1b742574301a60a0c0217dcced27110b663648727082a28e416c82fa958f08cc5e647f9930e072a37bc0b723a5099e01d89b50efd043e08782670ad71a6471b43eb97f20fac3af42678dee54e4087c2670ad6043c37dc5d30e15043e8f1810f158d0fae184836c821f099c2b58b83082a003420e840b12960fac8f1810e87d71b046b0410f84ce15ac5c186fb0ff22d7c5ca93d302222f341198b6d107e30342eb880d0282003420e840b129655ac6958713136a4f040878477030605e41f581f1177934ae393800d0cb22a843a3826317f130360a0901d147619625c1d1e3181a2b1e37d8b950d322e0ca568ac6981b478c60682330df62e545e64c0d8df630325afc69916bd3036133865b0cbe1c5431e87471bf51bee2b586f784ce1c9c006863708862fec9c4826512625384a38848287d70fac37b8c0d1a690fae38e94c711ca442c37d88910b4a0faa5b2c6c71a5515ae5b782670e4e003431b8bfb16ca150c582856b0822384a2b5c63729c2195ca8f856a96e3107cace4b6596ca1a5c34c8b6723c62dac34b818507de160c98786fb292d2d9613386370e3a2fa4a7086572b3a1d1c3a986c90fba41c42588e490d2e1a645b88b6716d22d9429c84910e3601c2724c5f5241532fe1198cbe9c8b173c3b8904a9c771b247ac4d619ac250b25c1c6831705001eab58bfb000d38de3418b349ba300e46e84cbf8cb6197c3899520972b1a643418cbf1729)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb927fac0db06513fce87782149fe35154a1c82dc9fd72ebc2994905920a15a27f0c6c71fc13eb63768fac9fbb55845684fdb9e6213f479c4a0b94162aea627c723189d3f6698082e2964b0c7c18e8b2493231074205899112613f5e172932905cd3f5601b80b711da08027e9cfc70d9204f46184fcf8c763dfa499ccf5007609244994f7f92963dfc01d4991828e34ec4c8826a9f971b241248fc9884a197a7e3c6c90c7a091c32e4fc59aa23c2c524426589ce0994221872702c651e425489309f871b047224fc1991224c27dfc631172d3ef61ce87328d5f142c3574aa18cae19640328aa09f7717548a84ead846638aa74cc4890d790ee618683b89b1f3ab429a4a15800628541608e989a770cec6c7457f8292079c69d857e9f733ed45034fb78ba604a42ec85689f6b04a420d856887970e741e544a5894a2c3a7d9c14715311086037894f084204a42b64fb18cfa310a7d7c33723853e9636c92b68c9f0a4c327954e805355e40144fa3813e026c1714ce7854252aa503cce7140d3e6e05b839f0baa4a647cd81c68167175405993e09f430a8c1c14e81894a00ea715c3830cda0a7c1944ca5a1c2301a40fce81103e38aa24dc6c30baa0e6424d948f1949126e0cb849a87bf172456f83de9f3b1294203864511a923f60c9811d0389138636184a10a121382117c76b073a0ddc117933311fa1d7a7cdc0ff1761390657388368abb15747204f99a8d22ec4a394c178246305a652c4a713052b9e01c943695cb2b945738ca49907316c6414a03a19e280c91e4f919f2203422adc5d3032e156c09485d914650cfe646814b067e1a227cbc71f1f2709047f340b5872e0a9422380b50e5f151c4f4462d8c5a1cba7c8c2ad13d13e3e36b897a9f1b18fc33dc6d72a86110c33d4231867a08c21d5c7690756316c3af4ea987f6157a2fbc74922ed04fe09f85f68463191c1184e85ab2e3a12466c39f11991ece31f87b29d47191475445478c8a3a8a037c54700dd34ae1cd87329187173c46147f9aa5e1fe25bcc02516f108062ea82009a2b076c68a4a1f8c6e287a3bdc7711a55193e120864e81a7027c06943df9f060f7a235c46b0ef53e2e7ac8eb18ed61cc41098fc129a5391e4d585cf093e3ac25d9c19d1c8e12ba2aec2a50aba568c641850f17653e2622187bf1cf93e1e346869916490f261ce8137267a0f222fbc5f70af93e16acf93609f07027405085bc944f0e749c94951873e2542226c44d144d3e061cc929a9eff051c1b340ad81ca02b26fcd597027a37e443641338d6e04cc3b245eb8bd6184a612c713184a15a27bed10f1ef7350c8e54da18a8610446d0886d884a10445ba44458ba600840948072856731ec01d8717088a15fa116d049056a0acc412822d10da15cc1b64f6d883a102c0684f6b8b923da6364872720613d96156894e9ec30e7c7b04f63873e349a7b0c72715293d7e3608c1f8ed6307a7adc6c927890a5e2f786d71bfa0a5c9b54f238d920b9a103c2071e452bd62a78af49eb350b41094f518b8616ea776c1311e2e3adca8a4e519dda39427a7cb99159616145c34f458c7e1ecc7a24f4d845626d4066826a9d6f3adc1b64f4b994612446564f49a22212127a2c63f00ea1c6279ec6cf16593cae04f809b019a4cc2324c0310066192234ac0d717f1179e34a91b480eb01d409985e69e4f1b5c9484f23ab2e316a78fcb0d09222bfa78bc1310ebd3bb618f8eec9e17343c69e84911aa13c1e6608cd90922333a782c69117d53c0e2d0956c98b71b7c36e80dc976f2edc2fa8c5a9e032d849994eff85264d4c5cb4efd8d222dea77cc69117493bde5c386911a51393602e8e4c95cb16445724ef58ed63c92573c58b15cd3bce6858d030b0a2bfa776c31917853bae5ab86911961126e25385c7245216f4389875b09353b8628185309dbf2fa4109499f933e4b7a706c5d51c193aae75580729db31b5c8984ed78da22e5a274d36109d13b4e45889189da314e40384ecf863a3f9a765c71f22d51bc624886f09d5f3abc6a84ec799624f3c5f54ec58d7a1adc36f92de96bf2d7c35e4c5ba8f6316a760c3a1177d3af669485851a8d3aee3a0873d19693ae6159875e8d771ae435d8645095d3ade2b887609c0338042434e93942a3a4a455ca93013e09dc455803a89473d6c2514eab80be3aaa75accff19be12446784eb1893a037274fcf7b0ab23a7a4bdc63f256e25ec33a4e899d12188a757ccb105262faa756d47509d13aae05c80729c4734bc7118ca699e733ccab893649d530aac7514a0b93160a4c5054e6b9f9639aa731c6971cc53a9e39f8741195932a639f874119513a8e25291d89d43351c58c85851a513a561fd8b069d2314c423e4e8d8ae60da2513c0a101362d345134e8b888a1efa744c5070a5d26c681b89b1006e4f92450c8a1006e12d2742c6390d821aba73fc63f18f7510463d803a9cfb18fc73745938b262b2c2c68ac28b27164c2c78b989cf305ec9b84e6b99be147c67b445988b23822731c68f1631397e79b81591d7d397672e86650cce3e9272ecf310cc63cea72dc7150d71116679884591e692a4e35c86bb014209da468cf091cce0afc79042cb859623422a0c5050a65114e3898540889b2a4c22684531c51396620f85349ca72dec2488b909c7f0a4c5cb4e2385262f62226cf99089a388a6a1c3030dc9) (ReplayFast.packedGroup 6 0x1c9c46b431f832e16c209bd06923c6352409b8d110a3e0c7c1d58cb3068a044c2ad82890a92354c2b0903d1a7d158639e88e510d212445188df524dd04de18f83ab1966478c1a281130a92354c39e813719ae2ad462187850e86229441c8819159a323a18fc13719ae0eac65991e3068a044c5d1831f188608cc2ad82890a92354c39e87850e86237c41c8819113a0eeca498349068607c464781110e0e28bc94c89790d51156e1d58cb323c60d1408985491aa61cf4621855b070608cc7c0928b191d156e8f18d11075632cc1a281130a92354c39e8d4907320e2c1c78c430e2a0cdc0cb88e50e86323c69f88691032524c2488d8b117d0d1609b91e31a920eac659839919ae298c360863917da0c741a291b525221224367855b1a22147c37788c11022219445f83ef0cba0e2c11995051885156e1a292910d9e0eac6598a6317da0e6409b8cd70936151c69f8c430e7e1c8c37e89e90a2e4e021a2c28918861c8c09b8cd7075632cc5318bed0c721b041cc83451a5a1584465873f0ab50d161448c43075632cc5318bed026e335c31c86c10ac2205441e928f27ce1cfc38181f11a7e496c1a2456190024072216c2a1055a1dca0a8c7230e82237c82d8743217a07c40a843ab885a310c1988723026e335c3a083ab1be61d0c8128233107e2aca1d5c13719ae10b41cf8c430e461d046f987430466206441583ab20b610f48d681f1061a0a24501875305bd0eae8f183ab1aa634446218741026e335c3918f5311821d0c41f8d490a3e230c2d9856091871d843af85d70d9e41841d986ee8ac3310c1988741204a04447f28867085a1d1c3a4813107ce028c0c1923917ba1a8414485608b6707c49d38ba2876b16cc08890cf101e204485e8839076a46b22d9c5d5016e0e7c94c81c903e237a21d5c3ab0ebe1da46a487650bae1d2c3a4813719ae10b462183310e461d041bf8df30e864094119883f022223cc688851f2a1a41840f883e7039616cc051835b14ea156469643ab875610b41cf86df0dba1b3c09b8cd70d8a310c19887230e822ad46f9874317ba3d4c8128233107e060c460811111e6230c6888d490a3e158437786b3061a545c1738d4f0146193453a43ab85121b3c21686c5156a15841d58d488ac310b41cf8c430e4637cc7a9823311820e0c16f8d11092b0c342b0442d97da416462142dd8e4210b20a8c819140504de09b8cb3092a0e6c4ff8c5d01b60a74191838f146a00b40cb8d110a62352469f851f128e08340d081a3163632348af82dd05c6354c259830509223b548928eb302a238e24a3c49518ba0c8c09b8e0f196502ce365894701662f4a62ec1371966125455a876b18ba1dac0c795a3054a2fe262ecc8317f1273e4a3818c8dff41146f941379886125437f86c90e4e0e6c4ff8c8f0ed6307c54a89511a5a352469f89cf1636083409b83231be608cca168bf88dff353c37f871f26911bfe8278c4313fe323c62e8ba28a931c8c621449598862fb44ff8c8f0dfe353c6048723092a4d2465944958a921c8c24a951b1a7d1bfe5f686ff0a92227c6a9873d12ef1c8c463489f8e4e3f0a37fc9ff20ea323a2a4cbed13fe323c62187230a92354c39e90788a932fb4621872313fe323c2a48d4f0e4e1b04835904f2a3640bc69f45498a922fb46218723209627fc6478977282a525440a8819113e1bfa2a4cbed18861c8c4ff8c8f0a9241ec6598f5f1a9e52541ce904f2a36156e2ad8d3e9ebf3d7c2a4507b97da310c39189ff191e1d0483cc8c720eb413c835d4eb17451526621904b073a27fc6478d5302261cf419981110a91412e5f6904b13fe323c62187231f76353c4bb94951be62064659874309361cfc69f504b97da354c621872313fe323c39e88c7209e3eeca4a8d4e93ff12ac8258cb30e82310c39189ff022255749ef8d2ca0b341646f950699a9e1a445d150638472556282cc2391745412e19b8ab5045d3ece2a18fb30af1276e07391868db3276c36c4fb196f6307411c8bce861f014c16b861525ee14ac502428b8b6a503a11bc79f09f2026407082e1224e07dc11b828b061e3f9a632c3d3097e125c63280aa9d273ec46204a15942a3a4a7cfc09723993c764da959c9ddb06c40894669a37a10ec7cf86691e5d3a0e2cf8b5494973c747bc82c11d0506c6a8e837103621c9ca694a47948e5392356c423209506c68b781b10e8e1ab43af41b1872a06c45254a47a0a6538ca668bac83635604a8e948b035a0e540d381b10e9e0cdc5238eeca0a72e7ca718bea9d1700cc7458c7a9f770e74393876b1f7522961cc88a51c6a4a6c51781930846412c15682a10225099e39382668847108c09e955aa0971b1c4da955f01a1411e7fa8d42862f0c5c5e05045846650b2820c319178308e41619145187d2c965928b5d06322f0281dc01f011940d61248247007540ce07380829ab7072c0e380ff289d308e6ad8a8a97ab2f54a548c229d57019402f8c308a93174c942835b24e61524755502f8ed6289a810c4190279407e35086eea03b528c7e6423b84762d227f0c7711fc1405ea518fe69fc31c9c7f04ac38e464f32560cad105262bb245ac4431169162e56085910b162dfa560cac10b062b0a806c56f20450b6e02e92f72a060b6c30a5007846637ca4dbc4ef097623aa485c7bb109a13f448593ec899f133c4db4ff7853e)) (q (ReplayFast.packedGroup 6 0x4940da94f908320efc148873929a50efe13094f886e319f43418b18859f192c3d041bfa08612ec1e9939d0f1d06d60da8535059e0dc4799844b1e5e0f4c2aa802b22ee06fc733804b097e0ffc421884b109a1e5c98d8c0f1e620e0623c8e0886e306d477042cf836a3b84167847b1c12112c0da8af71e623cdc2aa8f3306e237ec79c437187aa00ac3d6814b1dde0cfe0d98e66859f14d40dac1b51c6509f60b39000836b107c20987a082a745cc76e414fa04e3afa0a5c45d025f0f5427b93ad181d00ae0a6814f1dde04bc79a81531c123cdc72f815f03ca3a5c840802b029608541b885890a86269c299414b829e3bbc0978f3502a6382472f8f3702be3a5c015814d01fa06d46d7900904fa068466886171e72187476e814b1cce00fc06f946917623cbc6328f33099e1dd213ec61b0c3a185c9e3854309b2269c30f402b825e3cd40a78eef04fa185c79c852b0c0200ac79481531c12397c79b815f1d2e42040a58e6701be019c7968be117ca0bbc167427d829a053c777812f1e6a052c73381531c12397c0f28f3702be3a5c0158f29210203f410a81a107623b747968be118d2269c790853113ea470479d92c31e1209cc13e402b829e3bbc0a98e091cbe07940978f35005614ac294892d025e3cd40a78eef0c2e3ce430081531c12397c79b815f1d2e42040a58e6701be019c7968be117ca0be4167c9471ea2402c76e8d151e6500ae0a78eef02a6382472f8f3702be3a5c84080fd03ca052c73380df025e3cd40a681a11e5a2f8476e89a7125a14c479091c100564b0c7844153825e3cd40a78eef02a6185c79c8f37029a400479784f508f23cc499d884f108a444489e8e9720a23c2214dd1111ddd054e0a78eef02a6444474b41539e6e04bc79a814d20023cbc0a78eef0222054c75f81e524e60a6c3a485d5059e3ccc70a8a76859f3cdc0a58e67029a12fc65590151de50a6e0a68111029e3bbc79b81531d7e07949cc8bff2a5e1cca0a5c14f1dde44fc0a5412f825e05348aa812f029e3bbc0a5c2cf03663a5a097c12f0296397c704412f825e3cbc0a68260836f1b9c79d414b829e3bbc0f2812f1e5e05340db814b22ea008474b829b1e6e057c8d88e088537399c0a78eef03ca05340db91751d2e011c469814b005e057401080e50a2e3cc4036829b1e664894225808d08b10a6e0a78eef03ca05348ba8e97008e323476e814b01e600d479681d90fe63c8417f833f053506de0068e67025e3cbc46981b71d2e011c69d814f1dde07940a688e706720e041ed83651e6e01640af8e08870300347988457244a3ccc4af8a6500b2240c70491ab1cba0c1e181850f22590b3e4ff8e088563382401f851707ba0f6c7998f3108b248920dbc12f1e5e018c69d8e67029a003408781a700720f741ed8f331e622ec425e84570e72281c2068cde834f018c1b2416d970a0f6c79992251e61058697e8e40815b0ae4056412f829a04bc2258465011e3822097ce6709820fbc28b8161056204bc0668307065104be0a78eef02ba382403384c1029a04bc15c92010f4621cc47586011fe60c8c0a78eef077e0f1c15c92010f323cb40ae8daf040627840b682f905fa0b3c79d8759036e268428781a71d2e3ce4799913b1db905b679680e50126053c777814d10b205b40ee81d91e723afc76e850d020a32342f988e7066e33ba097c14d029e3bbc796815d1c12019c0728093196e1e64420832722020ba417f830310b205b47908f3b03ba076479c8d451d7e3b747998105025e3232183cf2d013a027c05095a51dba3c84271838113e50ac60b08e091e52399c3fb84c10f3a21744648ff90dd60ae415e8f091e763c8411086b5060e0ac4799869f1bd91fde70483ef029a42d43c88c0704e627fc74b80610fee050c7988e5f0ae64dd23fbce9701fa397a0b0ce67213a015c02a8f091d2e1934260804b02c2211c20285591e6d13d60a6808e82c31e7465b415d89ea13cc79d89a11e71053e0a681611c12057475f814f221a3a5a3c1c4c10fed05763c18e9702ba3cda3c1c161055f22e4704429b81260abc14d82b91e7602a417e878293ff057c79b497981f63afa4a3cf3702be068474b493389de3cca488c5751d7d23b676e94bd1e65234e3768f28919b22540f7483da10e4572413c4731e6d05860b08f368b671c7c46f448f8586123c3ff4561869a24440c6455b83920a249234553a19e203c85e8331073e0e0c3368289061a0e1c7f6818303e2209a1dac3a1076906560ca85532451126e24d81128aa308cc7ac44a5886e411c01343ab8c623b5a1b2c94b06c90d161d59299073e209c07f809d068a0e0c5c19034868b0eac94c839f104e03fc252809d016e1c9c1a29035081e23b458793610712516c95543458cda0bfc1a2832887570eac2a884a50e4e18e408044a5894a18e48799597206a3e8401d44a5881e12922a8cf630756298c2a88fd50ab515461cf85d5016e07241d595970e4e18e4499810d20a90eae5c183ab041e17543f780b7073e1b243938cf5126604740e481950326042c0868e0d233230c22a4c21319b232441d08cb487571b247b083450baa1fbc5d783ab0ab612dc2a4938119ea154446982148a930d142ea87ef18d62b7c2a4455b868a2ebc1d58037004a103c1f4821501ae4dd44664549a06a31621d5c18d161e105429943458baa) (q (ReplayFast.packedGroup 6 0x12e4055879f0fb207e40ea814280130684777804b00021804015800901561e7c05fc7d903f2004e0e98f2c8013130425f8f3500263cca002c001056e012c015800910a61e7c0028cb701563cc479a84b9097e3ccc805859d00263b740eb821c802714149af81a11e723bbc33c83810a5d00260008601005640ac3ec91730fd23b740d08eee800b0f44227804b0c0200ac996933b087210d498d8f351e72198406284ff1e66185c79d8eef23720ae48e78f29057a487c7904001805636bc004844b00020014797801302c612e42698e67009605c4704847911723cc475f83d1017e02ac3ce8799216a429c485929f22e63ce479d8edd03561d6c26740bf80120004015844b02c612e400984d31cce0014797804b02e2382423c8f311e6e22e475f80bf01c24de47778853034240ac0a94171981e037c8ee416380023b84009408389fe4de2009cf37002622e400280090906020c7338e091e5e06cc7778679028715d479c4083802622e40028e091e5e3ccc0158b7680530ba406e40139e6e3afc79980051e5e0004004844b0056004c23c8f312636213c429879b205645cc76e81a103523bbc733804b01c24f62009cebf1e6638240028f2f008a0024225802b16ee399c0d981a91dde3b748d484e4800b0004004844b005611ec23a8e091e62001475f80131e6604bc98d8e6710a640ac0d48152802738247988f37036a3b82002c001000a133477040058012000423a8f3108f63824225802b1e6600140d4812f1ccd00160148009000200340b18eef1dba073c23a8f311e6613dc23d8e0901ce3cdc225802b000a3ce428381ed01ba0ba4428400582fe4b52000c0291e6a3cdc0a18f2f00c600043048eef01063afc79b800500123cd400086091e923bba002cf3500023cdc3048eef0a320012000c1431e5e3cd4014801302c63afc00084ef1e6602840ae88d282c7018c041c0fd02c5000600980051e6200040eb84e2800b001479c81e702863cbc79a8009005611dc2888e09001a03ac06e82e9204e138a000cf371e6a0024225802b000205b43c6808318e23822041d1110027050c7978f371e6a0024225802b1dde03bc041847711723cc475f84f100260744174816d0fa64e1c37683b1023905b642687bb086a005c85f40839c123cd477780051e72050c7978f370012112c01581651cce06a476e81cf23461f5c853808308ad0596077802b007e303c3c787930f361f6405592c5154a12e447640839c12001479c8f371e6a00ac0d48edd039e468c3ec857522c63cc2002cf371e6a00240028ebf117238240b280831ddd059601480051d7e03f40a18f2f00c6058e0b2812a8107180c225802b03aa4b544dc87d7110605c2002cf351e6e0024225802b03be058c70480830f7605b485f8eef000a19ba0b1c12d0bae050c79781630011020e225802b010505b6015816c810703ac301878d1102020c0b8c6990b31058e23b857c82873cdc79a833f1e72050c77781631d7e22e433c8e0882c7180c0f780ef005620d43ed87e88287138c19f8f391e6e3cd40d38ebf09e6180c1f78009089600a401581db22e6050c3e2902b1e62221c41a87930b321774821859d0b3e38247998171206e058c5f48350834f22e40d38e08867f0cfc777911100120fbc19f8eef08063afc79a802b1c12410c0b6878c867f0fbc004833f1d7e100e45c958a867f074479a8f370056468c3ea879b196e399c0d48cf91db9050e7178142834f00ac0d98d731ccd04761948f28801300a40048f372582044401480091e6e36c42c4902506660cb48338bd6801304743988f3700123cbc01590111e6a11842018e0920861e343c9884d0f7622140a185991e6218242ba8eef09ea3afa08ec731202a1d1c3a4811d0806382208ecf391e6e0024797802b008a11a408e8eef034e180c79a81b31b1d069e0158f371e720024797804508d204747778af30b3205944408ebf02db1eec27a411d8c0a4b2c2724009823a3cc40158f3702da382422e81a7097206d479a84f1082603ac777800910ae1e5c19f400989720474798802900564c6c21a8f3300124a3403e91dd1ccd104e278845d168a21c485a8791086a002427241b58056136c2668e6702963cca0d3c11d1e621174014802b1a420f74799814b2636399c42981b303521f647778edd25aa073c79c91a318363cd20bfd09526350476014806307b610a48b085d50fde00a4031916107b610a41a2817f191204747ab80350052018c8b083db08520d1401581a70c7218dc4818113056a48ec8bd876f1591069e6d7810082ff00a4031916107b610a44da83451e6e0f6c26a8e0908e605fc5d38b6716d6160c39c8b7282ff0c9c06d8303089103fe03180ff02fe04aa014c02b036a3cd479b8413034e00a40928af2805306d479a84651c123cdc20980291d7e069c01586091dde068476e917320561e4c19fcc0f067d11962098402834f11842378f2f1c1205b6031900e80533cdc0da8f3508da3cdc0da8f3500523cc42098555005615d479c860315e616540b28881119a3bba014c4131e6e06d479a85550056115429484650c123bbc04481b302ca42047048e67120e00a401f8f2f02da069a294c54320d913d68b984e383423b72232cf37036a3cd422a84130aaa00ac579859502ce22148b18e0888af45cc75f40298286012c26080288827) (ReplayFast.packedGroup 6 0x5c79a80011d2e011c0158f33097a0b6c70482eb08961352175c0170056000474b80471e6a3cdc79984bd05b638249128ce51e610b6e2378170802f3cd4797801708c23cda00bcf351e5e00ac0008e971e6e32dc3ce87b501ca15648c580170f050b4e2ba817a84e7000474b80470056303c0b884b920160a2c2ce829b1db905567048f0900563ca4139897c80d700049ef84d707ba4bfc02f842f0d9201ac2e481551c0e18e494890e90cb101ae02f84d707ba10bc6d780a125fe0b4c16d81552016381c31c8e4315ea01aa16dc6c915be40d416ac9b50cb10b4e26b83dd0516508c87b414b8c0e052a158c4551e6d0abe22582b109aa0aba158c44b07ba0ac480585af05a60c8479a42d38a2e112c000816324ce016421442b18896133426a8162855f3824157844b056213340b142b1a4760f74805926d12b210a4213875300ca4f12157c44b1e6e11bc79a8fff099a16d46688c1a8537000474b80f70f1a1f2413ec18b046f0764796421d9562067a0f7cebf03a307440008e9701ea01a40708047013200ac6d68db122ba20f43de90a7205618043cd90770fae29fc08d8119097212fc2aa8f2f00b211ec2148c1b079e3ce411b877c837b457475f41a980023a5c07b802b1e6e06a48c58e0903563cba041c50300023a5c3e6914901063ca449688608107000474b80f7039e1f340c5859d14ee06d479d802b01da07e479b8fff1e5e000474b80f7005606848c586050f623ce4426857501063cc20dac02b06063ca488e8f2c83570f7402c847b27d506a60008e97039e1f9c79a81a101ce4b542f48f391e5e15d47ff8f310b3a11743f041a1839e000474b80f71d7e068470480e717c617a43e68f2f0316069e2ce8ffe834307c4000817b1d7e3a5c07b802b20023cbc8c58165a34e1ec2064c5030c02059477781e308020ba4064816d83c23cb2064cf370126140c05080010192037c0718e091e52177c4968b471e5e0f747ff8c11099a4a149488e3c819313f403690b9019242d42ce933b1ffe3cba0b2c09309fa01b40008e9700560754070918703f20ba43eb8a77214e07a49f78ebe82a7180479b80fb80023a5c07b84fd00562d542ce8fff1e5e030699d87052315016e00686ed0dce3ca40608f3a809700ac0f681e71d7e1fa47774045a08643ec4db4009808a1392002c4d51c11000600080051cce00240d98f948013002479780051cce06cc77781a91dba073c00086010056012c704804501ce07e43eb879100fa01462348f368097001473381a91dba06f402d80010096141423c808d02ce3afc29780fb0c0236bc26984df1e66185479c859f09f22d52025c0051cce06f402d80011b5e3cc4025852b09be023430a81670af9012e0048f2f07a23cdc03680051cce06cc77781a91dba073c04a81bd00b600046d780b900960b5c16a92e70c2a3c247908f3900a2086c99d884f0eee22e44bc404b857218040158daf1e5203b40fc87d7216a1f7c99d8f3905b6185478482d300a23c847a1821b231900260028e6703663bbc0d48edd039e000400484db02fe012c07fd0051c11012e79886010056039c0fc87d70fb21e440258f09101602fe22e8f36809730b426d8daf14220b4416d8f291e423f6c1754009800a399c0d98eef03523b740e78095000218040158f3501de07e43eb87db0f2221cc0048f3100da13c48c380bf1c121164819880b00960c4c7848e4d1e5102fe79a80091e6213c40028e6703663bbc0008601005603bc79b845502a500260048ce51c1100260028e6703663bbc0d48edd039e0004300802b1e6a03bc0fc87db10e61f5c3c88077001240cc4058f09009639345d3404b8972135c49985228013012c79a4005800218040028f2f0012382407f8eef017e3cd4025814b81be00ac60781650f263ce43ec89ca817f052c76e81ab01fe3bbc0048e09000a3cbc0008f3701be1804015816d02fe3cc422e8c0f017e1e4a0bfc47525c105b601f80df1b5e12e426c80ab0c2a1e7c79c87d925a9052e07f8eef0012382401f80df014600042e786010056060c55281c70fae1f543a587910f36303c055844b09723a2443740ff8012382401f80051e5e018c000802b041e068476e80ff1d7e03f48408cd102963cd4158816302e212e425e8f33014212d487b8fb30255058e79a804b1c11052e10780df00ce180401586171ffe3ce479b8f33029634542cf8f3105d2244c282891481ff00ac0eb80ff0c2e3ce48b987bd0f96532c2ce859f1ffe3cca07fc0fb03ae00ac8918f351c1200ac3c68c0f009711bc79b40098536012c79a8001000a3cbc0048f370146173c300802b03e21884314874b038e03fc798845509e2054e0a188b91d7d050e0e887e902da1f4a07fc06308ee15d407f81250119012e00080051e5e0024300802b08f609f480080891d7e049477787e90fae429c07f8152801303940708f351dde083c8004005800a037c070829b1c11001679b80051d7e00241578edd00960004300802b08d205c46b98b77181e12e479a8f330f26140c3ec8aa51dde185c7348cd1201615da004c0051d7e0fbc0008601005636bc0d081ab1dde0024798844f028612e426084bf1e6a3ccc45c8e090cf2303c79c878d0f2618542da884d0fb21de40fc86ab018a19a20a1c04b005605c4157400983423bbc0028ebf00960004300802b0012)))) (q (q (ReplayFast.packedGroup 6 0x3afc0d18eef0c122f1a065c00f1e7216d40628e67000204140cf81a3019616ac90140cb818a399c0078f3903463bbc0d785b5033e14349b68f2f014200dc79a8f3700a6032c25c80e51f222572072c46100023a5c2ac804f079e0f8c1ff8f31108e21c45a240cb818a399c79b80371e6a003c79c81a31dde18242da850d26da3cbc23080011d2e1564015940f26be0f3c3d78f30801f00dc79a80c51cce3cdc24480011d2e00ac301810d03463bbc0ea813f01de07e43eb90a717e63afc0f48105001e3cbc26b80e5014203740a584b0801f03bc301802b03aa07e43eb87b50fa6028424480011d2e1f94005800f01ca00a4065410d9c1203ac03d4037821a16dc0628e67006e064453b810d018a399c01b8f3909a6140c79b80a10912068c56f8eef03aa04fc258814b1c12039c03d414b8d3e0ba4029950700760ae414f82171c863c8414c8a91036904fe30280011d2e00ac1e783dd07c63cbc7988559089e1eba086c0c51cce00dc79c84d30a063cdc0008e9700564db480584af03463cbc79883cf1dde156422787ac806f134c05085b503d60a2c1a98037004a191483780b918b64612062cf3700023a5c01580a3018a3bbc0aa80131e72140c0868edd0b6a07ac7ff8a771e5e156409f8ebf01ea46cc25c8d1c827f16d410e819f0732484c70a410d818a3bbc0aa8f3900023a5c0098f3701ee073c0d081ed01061ed43f281a91e5e1f547ff87cb13ad020e3eb8082818b3cdc0008e970056031470480df021a3cc422e8c0f027e3b742f4829b0026069c797413f818a38240158f37021a3cc422e8c0f0f2622143c788450f1a213424481531e72000474b85b500263ffc797855907a20694a14410d891203140a98f391c123cdc000810d1dba004c3d281e7014215d462d817d239631aa086c3e301be000474b85e904e60abc79740c59e6e000474b802b1b5e03141f18ce51e5e15640098479200604fc0a581631d7e043476e81652099043681b863f0142078c4de810d1f4a0aac677410da476028401a8021021a042c2bc8e7f0f49031600080c51e5e06ac00940c59e623cdc06281711d7e000474b816d0026404c79c41719e6e000474b802b02d6023402c8f2f24e623ea062cf311e6e000474b802b0896004c28b81ab1e5e15640628ebf02d605c479c933b109e214c83b8885209a165c76e810f191905c60b58c6b203649cc58382130d1a2fa458140c59e620f440008e970ab207c40158dad1b6205b40b89379285203149f787bd0f8a211444381a59caa19fc2cb41718ab2214c44290610b2905b65f9902d2675058e0b5808e82ab12240a980011d2e011c79b802b01c2075430291bb002607e425c81ab0fae3cbc85a933b1e6211e409f414b80023a5c79b8daf027e1334797855909a212e4285802b02963ce4299860102aa49847774155834a40220a9ce0901be01ea0a5c59d00023a5c01585750b6a3afc76e81d7157904fe285852e81933cdc0008e9709a624ac80592852b0611d423c8f2f17d238242ac80e91e52393478489030c9a2e0203dcf371e66000474b8e09008200ac03d8f3508de180c03e8793110a039406492b11e5d0396799850f036d032679b807b1e6a180c704846f09e600ac0008e97008201f43cb88730a4612e49b5859d015b382479b8f3508de000474b802b008201f43c688950c0613cc2ed407b9e6e3824281807b0a62000474b8041005612e426984cd1cce3cbc234817080f73cdc0008e971c120104015860100f612e42668f2f08d2156403e878f0f26211444284050d1a166a03dc6011e6e000474b8e09008200ac056807b0f1a1e4c44a888501924acc79740c98c023ffc2ce85d7064211d47ed816d0bb902b670480ad06422e9c48184751c9a3cc473380c902a63b72056c6011e6e000474b804100563cbc2348559294d005e0008e97008200ac28185051e664b4479840138056005c0098065015a38240728f29174e4af415c833e81cb02b40b180ad1c12005c009806500023a5c09f80f71dba027407a8ebf001603cc79a80e5008e00ac0b88c0f097212f43c88f3307ba257c14582211e723c84279814b1dde0c1c79d8f2d03c23e7a056c017002601940008e97027e03d475f80f71dba07a479a8047201e43242258eef1e6e182437386ed1e763ca41a783031e6602b4193401381463c2400982b911a20b049718f2880273cd40008e97008e005c0aa8059027e03d475f802b21923bbc79b8609002646e20aac1551c1200ac0b188da827f005c79a80011d2e011c0158f3705b60f74175813f1c1205c460788db09721e3c83b811b0aaa0c4c0aa8065090a10a2189c0011d2e011c0158f35002e3cdc16d82eb027e3824607878f20ee046c2aa88db057205c425c947b02aa0194895865306263ca419fc2bd21ce3c82189c6c11979055615c80a302aa4b8c468413f802e339409f423787ba4fa4805413f9e6a005c79b82db05d6000474b804700560c4c25c813f02361ec43dc87c9110e08dc79c86030b2908de1ee80011d2e0a2c87b8edd0b3a08dc9b4413f9e6a0b6c00b83dd062612e42aa8e3d0dce1bb479d8f290a1e381c1a784b1285a04fc89e43139e6a3cc427880171e6e0b6c17580e500023a5c02380ab0f3a1e8c85a88730a462d143018eef1e7210ec1a686ed1cba0c0c79442eb88aa0abc79842db9e6e) (q (ReplayFast.packedGroup 6 0x86c79d8b4111d21f6430081f8803b005c75f801d1e52027c014800f1e66002c27c85df11d207a43008e831db900761778f2c802f003c79980051e5e000474b800b22ba005c70481d11cce28140008e9701ea003c79984f90056112c23c80251e61005e8158793214e1f5c05e82e900023a5c0028f2f009e002c0ea802b00ee01f40ad891708961414299860100a607f2002c00b03aa000474b802b002e3afc8ae90a720561f5c3c9800505d202f40fb83b1200a3824025815a800b002c00b8ebf00023a5c07a801d0896003c79984f903aa0264015908301ce001200bd0051c12016476e809d03d2005c79b4069813a0ba406e850900533cec17e8f2c802f039c033800f1e66002c27c81d5013200ac30280170052276a02cce0901ce000474b8067001e3ccc00584f903aa0264015859f1a0a4c5484b87c9224e1f4c17481f700a70ec4025c3110239007679b800b03aa000474b860501fe005602084e521824532005c1f1001e3ccc0008e971e723cdc00584f709de3cc479a801d002a382402084e50f1a1eec2ba81bc802b07c479c800f1e66002c27b8f3109de3cd40008479002a3cbc2ba804780023a5c79b855903e2003c799802b1d7e05ec07a93710182399a00ecf37000211cc704801508ce3cba00ac2d32001002e79b8f3903e2002c2398e09002a3cd4009807b1ccd005679b800b08e6382400a90051e5d005679b800b08e6382479c800f1e66113c79880bb1cce15d40f7400b80163cec79681d31e6e3ce40078f330132000474b80151c12010407384e5011a1e3c3c982ef05f21e6c3ec8f29003a011c02581eb1cce182476e82cd1e6a17a46168f2e802b002c79d8f2d1e6e3ce40f8800f1e66000474b805300d2016417782f91e52007412e81eb03da3c2476e817b01ee00548008f2f0c9a0f4c3f28e5510961ee200ac0011d2e3ce40058f3b1e5a014c034805905f200740f58edd01ee07b475f81d31e6e07c40158f35002618243208e6702863cbc00a8f3080d33ce40368f3100d22442029cf390a2a3cdc0f880011d2e00ac6d780ef01c203b479a8e671e52026c02985df05ae07ac0f691ef02f640141878f090cbe4dc479785310c9a096c2ac8b0280b3002c79d8f2d1e6e074c0078f3301321e9c3cd88590fa6011c73390b9108e00ac8c3911d234618047948f3511d211ec05c8f2e808f074c0008e9700560b8488e81f705723ca41d891ce80173cb40e98f37001e3ccc04c80011d2e0bf40058f2f018a399c02380e10026016407f808d80ce032a02cc0011d2e031473380e11e5a0bf40e98f371e72003c799809900b23824033845d21723cc45f1891080b3112c000800b1e5e3cdc79c81f100b202340bd857508b63cc2062c00b1e5e3cdc79c81f11b5e031422580e51c1201ec79a8507185a136c06440e588de117479a8f3109b605fa062cf2d05fa074c79b800f1e6602640008e97018a3824033804101ce032e83984e4818b002c7978f2d05fa3cdc79c81f1000236bc00a8f3100da031479a8507185a136c23d80c9873e09e430a852c818b074c0078f33013200ac8c4401588ee15d473c400b9e5a0bf40e98f37001e3ccc04c80011d2e00ac1f785590012382400a800b00da3cc40608e670176031425d8f3524e611e451440c5801e3ccc1e980011d2e013c01583ff10921edc08d40c1897e46ca00ac00f1e66026479b8f2d03a60bf40048e0900023a5c00a80bb1cce038425f957d0f4d02ee2258a04802b003c79980991e6e3cb40e982fd001238240008e970ab20fbc79c801501de03840768f351cce3ca402982d70172210c42684511e6211e404584dd1e12197c2b688f68173003c79983d300023a5c2ac804f1caa0ffc32684b91c9a3c2200ac00f1e6602640e982fd001238241e980011d2e1564027802b21721e9c91787b5108e42ec3e983ff097212fc73380532a0e0ae488e918b1e52005497383d71e410026033846901ce41cc004408381ee3b7203dcf370002112c22a937105a63cc2035c00d0dda1b9c79485e51e7500de06b8f351c1203ac0338f2d03ba00dc0ae892d1c323c8201bc8d31e6900969f687c510ae46f2007c001018a399c03d805300d6003c79784d708ee08da007c06b07c6142c03d800f1dba009479c81db00023a5c07b80c51cce3cdc015918b0f621eec3e48bf303163afc2ce84af09a63cd4320803680d7009479c8f371e62000474b800f1dba03dc0628e67005603040358f2e80f7009479c800f1dba03147338f37091201ec0868f350a06134c0648f312af603ea01bd14f1ddd009601280c51cce02dc0008e971e6e0314733802509ae3cbc2ac804f09a63cd423084b9001e3b7407b802b23161ee442584050c96093400080c51cce009426b8f2f1d2e003c76e80f70972134c79a802b1e6e462c02784610ab21ee442584050c9a3c22012c50d00023a5c0078edd01ee03147338f37005600dc79780830172541c0128e09231617a425787b1017616748d74083806e3cbc28680011d2e003c76e80f7018a399c79b802b23161ec43e480831dde06ec06584b30b3a09f2041c0011d2e3cdc0078edd01ee00ac8c587b5039e190479a808303da0682065c69f1dba00041f3834d053e3c848e38f2c806f03140358e66801f00dc79a8f37018a399c0078f390a1a16d49b68f2f00023a5c2ac804f0196) (ReplayFast.packedGroup 6 0x36c1828e4b005739447898f731ce23dd425e8fb08053264413640258cb6538431e8024802b002c00a82610cb6197ca70863d0e8e30543af40259f9e09b200ec39f1e4500568aa800b1eb250b498584e7026e40e4130865b0cbe4e343a987550e16015400a8f4315962e945c38b2716721b4408a8a4b135e285200ac7330655002e06384e700ae005432a800b013e565c99b839f1a9a033400bc76b17f1002e00a86550ca6102c23b913d0016031c273930b126240d411080170d72472c195801328ae0c2c5b04017802e005489e84150816002c81a92ff12620884111865308ee007489281750e4e1daca12871923c63d042f382f0803b005ca01913c802f031c00a913d082a102c00590351262088c23b84e72616005c59f94251c0d005eab580138656084c1ba81371ca2004c3338f70802b44f400580570e4e005c4da8f1d002a0c6c32b874723c6092c00e853108fa40343b0401d8a26142423e401780ae031c018809f266e0e7c36493171a9a51c4127871520ce27b40c340158016015c39389b51e3a0c6c32b874723c61d7412585fd201a3a42005c727001611dc3298af4801f00bc01a84a88017031c5f4913d0276139c119930b15fa3224109813703321a1c59c8df316ad00263438b7a800b38dc4a540018002005c79c4001802a3cbc005800908ea3cd40078f33000212f473380051dde068c76e80131c1203ac2cf80ac802f00147778001002a3cbc005800908ea3cd40078f33097a399c01580131c1203ac0d18edd001a13bc0f3851101ba15d4174814e800300ac0098e090012112c0008e970082002c00a8f2f08ea3cd4075807d0f2e21cc0078f3309de3cdc0028eef0a46180c79c81e700d5005679b80090896000474b80131c12010400580051dde003c799802b1b5e0f4c2ac81bf1e6a14142358f09002a1e3c60780811cce2e9c0dc91f51c9a450c956401580023a5c79b85590056004c704800f1e660f4c004804108960014777884520ee0ffc25f8e670346020c8c54009802638240048f2f00a20024797800b000a3bbc0078f3300023a5c0158f3724e6156457880150972083c25d919f1e690056015800100123a5c7978f370ab2004c0078f33002a3ce41e98e090082001477783ff1086212c4208797092e303c76e81a31ccd00560048f2f0026382400580011d2e00ac2ba856f02fa3cdc2b4855908d22bc2004c0131c12002c00a8f35002e3afc00e8e67104e000474b80131c1200ac607878d0f76002200ec4db25c1005e0058505001a000474b80131c1201040028eef001e3ccc04c802b03ca15d48968f3905d213e479681e10eca177c7948ba701d22e3a00ac00b000a3bbc00a8ebf03ca016a00ac02b0026382423880011d2e0104075807d0f1a1eec3c88517001a002c0028eef27de45cc0ef8edd1e72144401b84008027002c6728f3700263cd40078f3300023a5c0158f2f009e0f4c23084bb0ab20ffc42188491082221454b869f0426165a009c00b000a3bbc009820f1ff9004e0058479011d002e0028eef001e3ccc0008e9700563cc427b800b002600540b590011e5e3cdc939855926f2213c39c9077160e462c08780f3038500567988e09017e000474b80410026003c7998f3107aa01b40028eef013200ac6d7812f26361ea4733885720ee068c3cb8edd0102318407b80e90eee0464794823523ea3c2402e82d68027004c0028eef00163cc4225817108b1004e0028eef0026399c79a800b002e03ac00a4017801e3ccc798931b10ae1e5c0028eef0026399c00580011d2e00ac6308015a29e3822005cebf001e3ccc798800b2636116c79b400b80023a5c015885320560026aba8f2c800b00140098e670012002c0338cc88017002c0028f350c0e03bc0078f3309f2075404c802b230e00140098e67002a3cbc02f80090136002c2eb80011b5e0ba400b8ebf003a01140128028808b001479a8f310562003c79983d5216a00145158f34804b0f6c8bd85130cd603742b987192afe051409a893f04460d0200ec00500163cd430380ef03aa00ac3eb81f8802f0ba4002800b1e6a181c07781d50056005c794801d214e1f5c705401d8002457474b401780023a5c07a800b000a3cd430380ef03aa00ac18a81fd0fae429c9f64015801200140098e6700163cd4303800f1e6600ac0228cc88013002c0028f350c0e03bc0078f3309f2000474b844b00123cbc02783d30976148c4388847253a3cda004c0091e62112c002800b1e6a181c0ea80011d2e11dc79b80151c110026225800500163cd40ea800f1e6600ac1ea8f371456214c3ec91a2800b3cdc0028f2f001e3ccc1e980011d2e1564005801d1dba009404c84f903aa005c0048e09008e07a4939846700163cdc302800f00561eb46718f310e7633ac1098e850f4100960078f3301320014797800b09f2075400b80091c12000474b855907a600ac22584790f5a3cc200ec0f70b3e1f949ed9314802f02f400280171c1200747048f2f001607c40008e9700563cdc0c086050ab211a45798bfd15e100760008e97000a3cbc027800b0056112c03e8793110a3cdc30292b0802f003c79980051e5e0f4c00580011d2e00ac00b844b08f23cc472b8f36802f005c75f80011d2e007407b8edd03d201a200ec08b1e12030c05e80051e5e002c0ea800f1e6600ac00e8f2105ee))) (q (ReplayFast.packedGroup 6 0xcc414990cb20ba2b3c40a880f009e200445890bd15120b0c35286a9235a038c25f82fd09f607643f140eb80522cfc39386390d823b7c7ac945f013a20ec87383f916da3d1420a8b6e81cb03949858cae81cb1a645a8406381d6039403140eba80203963b5875f2382039415b839d0e6614c400f85430f56110c864848481cb018c1e08203073a174c60f86d711c21c2c98b86cc80c723d42e9872929f2150c933905f0f5622d403181210292482452d40cb97763b045e140c995a22eb408a8bd880db01b47098628818b316c47c407b80f62eea061c39b04e9030658c80bf847a2b2a05ec4191dbd02e605c80bf15ad02e605c80bc817f1a3405ed30b15b502ee2e6896a81733b7c7ac86550ca61a5c1098683021e2b4c33d8ad8815b3c7c58e409d99721962046c5cb0c4502167a58cb4810718ec32e4081a0e2439ca18407d948e367a03dc23b191501be0378c9a80ef11fc1c8406d84163bd42f780dc80d7110c9f886fa80d3202463e405ba6e2356a02cc7271c750156360829717d1000612c800080a714e41ac40518baa0e7c05b855b0705012e018809f003e028412986c50d79011e61e8e92808b09241334037a00e3d6201ad30b1a461a645bf402b8e46089a014c02929a60eb494b810f06ea043c109824d06561a643468b5d16862c94789802b158a33b47c48bd4805736ec346810f0d322d0c1978213050e40940f881112a521b5c0c0847919b500a60148f05164d00a61958e51049a291c78983751b3a4a5c8628fe71be60a247c08eea804f2e646698d4b17ce32bc18b8c3a80271dac0094015802a139c005800926161c9c225834b1a760004006802b021e374409b8667006e00a459c80271cda37ac73d9117006a424401d878d007a01840409275000604545c34037802a34ec005800d09ce374481a822113222fa42d582b4804f005469d800b001a00242738dd1206a043c9858b27000204dc33386650e4e009c7128e111c5a110401a82bd1322385c5f48d42804f0054000930b09ce043c09b86670cca34ec005800d1ba240d41a587270896009c7ae8f55088200d44c88be91a863d1c7de8e50806b088c74690228057002400a800b001a34ec393805d136a0c6c838824b1296408c1b48573090a30b42414029802a0034014802300720d92014c00d002a34ec005802904923f3c18d4029802a139c006899117d2002401a8ba6804f45f46034015801a1c9c00a86370016087c1fe8bfb088624c417d40158016087c9859301260a50cc97c80cd004e00a41b181470282099c02e8061049249d40878b39164e2e1c00a8aca8053002ca1992f9019a087c4c88c151a12546432b4027801650cc985810f004b1a1c09b4015822a000c74d82bd1d39002e3e88f59285a4c2c0058ba50e7a009c09b80250cbe1d4c3858b87002a394c52488b1251d00567ac930b0016009432f87530e162e1c390865b0e2a50b45d28027026e1b443188015164e0e9c71f8b56804b4c2c3e88f59285a002c5d28027026e1b443188015164e003420e841908162e1c012854b1eb250b45d28727167617244da822912a6060c0cb8b49066a2d5a012cb7b07de2e943688631164e2e440128e530a72293434980a31492175c0c188b7117a22ec43c883f10d2157c45f81111732070430981f127ce2d8a005c00b004f1f4434e80090dc2478c00ec5310521002e00a8009005250b439380370a9617d400e832b001600aca31401d804e215400e40378d9e17d43b24029802a00dc367802923960caa014c0370d9e0024013875f285a4c2c7ac9525026e005400680090e8e1d243b5865f0cb210ac3858e51083a3d34136802918ea1d0c1be883f184e07c41dd8d70806f50b40048037004e00741848c150dca10ac28a8a3a806f50b400a80359efa0caa00ec01d050a0a04702402b8ed60c24584401d9c420a0c78a4015a6161f447ac800d285a002467a839f271a545c36483ef083224c431587150c6e04dc18080150146007416f8b3b004a240c00586cf23960df4ab583748017240c21b84a50606002a012cba516f6394c36884310d4500760518289059a009c5d28b7b2a9222ec43484c909961224729851f240a2e6200ac6c919ea0e7ca8b863706023d64315942d003a0b9414482ff002a2e1c3908ba51dae04da00ac0150d9e1d7c3b58328802b240c252800b87862fe2004c00d00161f44004801508ee107480c802502de05d49e086592a2e1d4c3aa950703950096130801580124c2c00a837d00164c2c00a865f29c21d1c32d8715001250b40b7817702ea0fac6b740158016197ca7087550e8e196c3898009285a00540b781772b223dec1e640158016197c3a987d1271a541c3aa87470cb618f438a8009285a40e48b38021002a00941c5881300e5009660682b4802b0f34009d1e9064d00260058015010a002432f865908ee31fc4da4009802a021400587d11eb250b498586c92a0e009427381370026196c23187130c7604ecac893f1096211e45a6800880274c2c005802509ce1b243aa8015010a50b423b840b1c621ccc009402580161f443649507002a02147ac942d26161c9c897802508f611dc2058651006a19cc132830926ce152c25a8305005500d60058015010a009423b847b0d9244bca1690490fa2541c9858029006a515c1318b60806b1b247ac826f288e) (q (ReplayFast.packedGroup 6 0x4b200bc14b00960cdc19c833b029200141cf8df723e20334025839f0a8605043d59317002e0ca20a5c33b001a21b20a4c39f0a861744365806f0d024bf46184005800a018e2a185d32a0100168f18339001a018c0a487530aca5024002876102920ce4031800d0ea615945d78922829300148fb4063801a34ac0318339001a0e7c0028bd123ee1d4c07783e080c700144cc405d8ea6094466e4033a396018c3724005873e150c3a38033278e1dc430c857707b60012019c747073e00cc4a58fa3078e3402019c7290e921d1c8188749067200cc2b2805d0e8e0cec19b871500960e7c394814b02c206cc10a80d70292079c3e0836b05663f620b0c749067200cc2b2805d07ca15fc10a414b8e920ce401985650e8e0cdc025839f0a86052a02ec33b06720e7c1e28d0100ba00ea0a5cc310366068c1f281f680bb0ce4019874901de0cec2fb840d10da0f82025c54300ba0ce419d804b02960584050895f00760f8ca88937482c3017438a83390676012c0a586c5073e150c39486b70d7a027c01d81610ac60f6c13a875b0aed058602e833b0d8a1c5402585430e52079432b816083cb1b1402e87150d7a027c0a58339067600ec46a8df90f41061e0508e8082db2d7c35c404b8096052e02e8337003e0e7c0588445297605b446e404b9e1e017419d83390e2a1b141cf8543009637e466e803b03ca052c4af83db0d6e1af4a88829f030e174c2f981ef07ce07dc10186d9014d07de58b8ad52a4d07be19d833705e62b5483741878a8630e40c3414b80ba0ce41cf86c500963374482404b80ba1c54025814a83cb1024939404bab2e012a0a5c05d0672241402e8339067621b4128405d80ba4f7a078d537007501760908e6f0c721b141cf85430e52058466e8129068d00760d48df30171003e0a3833b12710026731819e8007003400140078e86409440c833106922d5c11c8bbe8007002c003872700061c4c38a86370c7618e4004917724ea1d2441b814707d5002600780030c7218dc38a8007261600743b5933307d615d40048482803b31d431c8233003a017405c80f317521e1441c810f181618cc5d6405d822601746f98ae51799017675d81f71be61fb4576401d8c7a09241be8fce801f000c31c863b0c6e18f438a8007028255ac17692f9182a031c3af84870e923854276805d1c1a092a001c007003a008c030927300061dac8e58813261608cc393800f182a052c38c832d066e043c09b80f10686206475381e481e31a1c59c400380c249cc124872717f64c2c225800f021e0cac030805700ba008c1198e5103de2034001956b25f24c1460a80d701e21d7c0ecc7490e961682001c141029a0d2c38b8337155e0bcc0fb80031c3e39d476481f91dc9000e0018e9f0ab20762001c0031d0e3a3c6f881f9a2ae303a0eccee31c3639cc76181d926fe303a0fbcc291be6329a0f7c37d1eee3dbc74e8e170ab2057c583401da61600743938bfb063641c200ec72717f6252c01d8719043e330c1b685712665001e9858727081610744a5800b0ca6001c00e41ed99ce044a09fc41d0816252c39384430c6e055463d401d883a102c4a587270caa194c5508719043e00541be876b0295003e3938443027e5144007840b083a05540049029003907860f081ed0ed63bd43ee8f4101b907b62c4844306fa3d3c3488ea10e4e139c34e800b002a0c24229936683cb31d43a141e386f21cca0f0c92714e2161454e41dfa666472c0eec6df16c1076e29885092395075e6c3875883a337cc0d441cfa2aa44446ad41c39dd23d5c2b641bf820e51020dec67d026d06ee692955283730dc458a81b78d1a04da0dac51f0e424a3c7fd8787118501de0cb8076835f0fbca5741ab873e09d20d4d30b034f2bb40d3868d15d1069e0d38aed04261b0431c82130d2e1a0c0cf867b15d5069e0878aec834b3d640d0d04f290d067e05c87a126162bec38e8185033e08cc463904f021e524c56e419fa6163d6457d4199847237ca0c8c723087a37cc3a1830d046620ac66382de831728741088c2d2991061e93387490e6d06069858acb2aca478c9858acb0302061c2c980bd0259061e56580b9158e3d620c0cacb0b163d641198acb179a02e20bfc9990d924b0c5d8865c82f70e642e9854514b22a340cb817b07ba0fc42d8860a82fb1d1c7eb417b9b1a126a010c1d32239003e010800e82e3308c9e2416d8d8a3fda0b5d4331fe105962e9842082c70e6447e415d8b86127a0adcdd115cd05563218a9e80eb1ecc03a4153813e3d920a7c4191b41052e38b8eb6828b283c75e41438b8e128a09fc2fb29c104d636586c7005104be31b87270d9233d404e8a3d18f60cdc745412da616043208ec7490e69046e6179290821b04341098b72821b2dcc08682331eb21e82086cb2b16e6043c59e9493276a203c408881b10720eb45b9810f021a2d2c7ac86390d82027467e8119858a439c793410d96e62cf4396810d06ea2d641d087a1115e0edc31c86c1025a07c40ab809d29aa2afa086cb2b16e63e2c119810d1be62d2a086cb7304262dcc5958f8b04661c740c281b116d103ae0758fbb0f4103ae5b987a1068a03ac10941058732552c6b0838c81ff32ec18e8bc881f70cf440140f78c624d2a07ac8771116014a079cb31175503be2a18fb881db1c8c1f940e38e462392027c2410c5e) (ReplayFast.packedGroup 6 0x281c0dd40b5816a05b20a4c0990466208c0a18f5902c102660a18149102202640a581a3007607ba0d1c9a3292627620a5c1ef1f5e05b20a4c10f104620440a3809504160e14435898e8133068c04c8095111648cc2aa81ef102205b40a581491f5e524c4ee41a383b605b40f786c503461c9c31c8249048e0e7c4a885c907be1d6c9488a1311560b442da81010391068e4088143021e068a0edc1f701320254445923303de2194411816d03ca076c0fc41f783ee07be10a87fd028607bc346897e842b1ff40a381430126025c7ac823324c620440a189652926043c4b4420b9326524c4e141a382861a340d142038d86128427086b683fb1a344f141618d1a05820fcca43063e27c4435899c83ef05b40a383b11c5507be93f814683cb05b40a18f5914f20c7c0b0416d8426050a0a3c1430d1a1a644aa81430d321a5c34186f5125e084c0a38095012e0794a16823320ba050c109863f013a50b4096815b126e51440b68bb321cd07960a186c10425051e409814683b7026404992828347278ca4989b282c326cc4358a008297222c4118095013205240b0886b02950586445882313ee21ac0a4414ba46627ea0a4c0950132268c91989a8828f050c0878997138e050c0498097029225b40a38a17034a1ffc2a882c68293050c109814b142e050c04a809714c627bc0a48f5882971a340a141478126025c0a34149846641720a1d30b02922a140a18a23029626240b087fb11121cfc04a809903461bcc2d4414981aa05220b0d30b029626240a1927f1445052e0a480d52616076c529814b012202640498a8502c2223c43388b103de2ae453182a500662aac0f280b109920fdc1fd8a3f140e29ba0f7d30b073e052491a8d27155507960b088890e7e024c04b8d7711bd076e985834515561a444b0414ba6160524504814b105222440b080d51509058698581da82934c2c4df8149150a1cfc391816113123fbc0edc095013248cc01d8a6e82934c2c0a489eb03b628bc50441dba61626fc3918741233621aa0b0d30b137e4c2c0b08a850e7e050c5118723034505869858095012e26fc0b08a0920ba08e44b04161a616052451789ea82934c2c4df930b153605244c4930b0e46026404b816115721cf49788aab068a493c5294161a61605845048a6315560b1433e86f482c34c2c0a18a230e4602543a083a12339052698581431446024c04b814902c220520d1c093012e2f2a0b0c80124c5051e5448c090ffd050e8f18091012a02644098e77150a050c492814714de48cc446904f02c228241ca8c03137e27ac1068e0f12c253ac4c4817b86463c020b0c099012a204c73b8a85028e29bc91988931056052e43589be829353ac4b041439026050c73b8a85137e05240a38a6e829304542c28a1a828f131460f41439cee2a6a08ecf8d0d8a00a2078c17b1465023e398802880c70d2402ecdf315da0454653404b8172433c0d4403b802e247200fc01f007500c610980050a861ca482f8031176e40f44f287952046050a018d05f0ba6478c00b80050a86012c1bd8031175e3fac02e8e6b1142018c1ad9081011202167668e2902b23ea202ec6cb016e269453d840d096d00c68f18017006214d41a2805c8063417c002804b06f6174c8f180170a86021473588a10062018c7d38f0703e6352c69b84911a1501768f180170a86017480885410aed0176025905f23c6005c0028543010a39ac1bd805d1df5021682f80050a861b2c05b89b113490176004837b11423e9c7838f0b03e61f0a025c5d3002e3da41d640318a6a39ac77d4017800a31b4006803120be001400b83791a5500e687582e68063478c018868d0062005c0de4031802e417c01c8419218a106c20480050a8600c46208cd51632322c6a381f3065e27e4658804b204a1cfc5308d3c809704441ad4031808e1a2c643837b193a16440dc402f806200bc0784039a382417c93993c7221a38042414033807200ca01dc0312b2e0172019c6c50c8e0a8c0b64015807624fca954005800a0054032806124e500562a18729002a4684002d05f002a005c002804b0a861ca404791c100664f7c08885d302423ed4a7c83ef081204740a3803b23c629ac97d8f810292028c4c090c5021e343402388cb204a219c1988085099105267c0839f15521d1c34a8ae32a59051e3248718823b023c2a18fb527be0484002872914fa3cac019c04b006600540028e6f0c92023c077822b06da023c08e8575266504768e089ad23c6076a019c08f0a861ca458280ef011e012c06680cf0065023e00a8017075900560028e6f00b2023c00a86c9073e337408e814710da197a08ec0051cde01645e2408f82822f1200ac0051cde005400b839f0ca61b2439485d3184a47947d140598a8610649498002802b00540028e6f0c7618f41cf836724a2051c02c85cb0ba2023c7e58f7e811f1b2400f80cf20763374588852d0ca6113202cc39f000a39bc31e863b0d923f2c0478f7f00b238da047c00506ce051c737863d24a218ec364839f1f963dfc99580f080c739240568fa6802f005c3a38734802f0e7c08e87290ece1d62002c54326e6018c19c833b000a026c01d886d08121e82002c005066e012c2a180170bda2a0c93e40178a86018c19c833b002e00ec1ed857b06be0d8c02583370292102429a951102962b9c0478bbd1206))))) (q (q (q (ReplayFast.packedGroup 6 0x7c40e289e7143203f408187ab0b1101de05c802d00ba2c74025811303522b045898bdd007a1c8c39e8489030601b42ea8995161a167c46588b12a9204dc71388a903c21832036c0b9005a017458e804b022606a45608bdd030600f424493090159012e00e8aef007a017402583451ed602b2027cdf3173a230414086ee8097012c05b85d5007a12243138f9b03e2063428b802d1626017458e873d01721c8c9fa81e10371012e0168b1905720074577839d007a1224583805d163a02e457f9595015a0fec2e4804b009e069c2a58982809f00f424480b917ba060c4ca404b8c5e122439e872305121a8403b81a9052a2e747658a751182090c11e88070ddd00f6025803d03021a4458c83450302017458e8289005a2c4c57f8687026e013c35388bb0d2221a458c88bf0d9225d2027c01d2a462bba025c0b9009603040168b13003a2bbc01e804b0466017458e839b160e1cf436482e501460d1457f923910ce4a3a025c01d15de02e46f981a722de233a01ecad10172025405c81d100ba044c016c0d5005a013c57f804b00ba2c7400e8aef161a00f4583806d011a538409b408d8a7229342eb861280db2c3401e8b070a72017402780ad003a2bbc10885cf073a2bfc3b88b1d124e023430985d7149a01b409b408d87de067c81f851d13ce1d8c431403d80ba013c056802d003a2bbc10885cf073a2bfc3b88b1d278e0fbc20c819f0a3a218c444889d011a29240c18137038a18dc090817f031500b601e8c4d007a2c6400e8aef009e2bfc02e8b1d0172249c049854502ba127404b8183032e06a43278ad113c200b204bccd1012700f402e8b1d163218bc00e8aef0422173c1ce804f15fe02b404981c7014622cc01d8fdc8127017402780ad161a00f458c801d15de084457f8b1d030602344478867116228c43738918811b017402780ad161a007457787710b4e175c046403d8126044458c801d15de08442e7804f15fe017458e8b0707f600f405194c90306025c5868b0b10ea55a204bc01d15de013c049946900ba178c90294810c4900f6049804f28d22c8c58c8aff160e0fec088801d15de0844025860100ba02e404b8b3b13aa513c0958e611bde399401e823d03fd025e57f805d161a02b429d8b0a8127017458e8b19003a2bbc10885cf073a013c57f8c55038a028c0c1809300762c1c05a8b0d015a025a05ac01d29f62bba04bc3fb141a55a2049c01d15de0e742e78211038a060c62a80a300ba2c7458c862f009e2bfc05c8ad11fba193c0d39397015a22cc3bd92731d29013e048804b003a2bbc02e8b1d017224840498ad1016a2c6404b8773009d02d600e8aef073a3f8204bc0b9003a2bbc02e804b01262b4458e8fdd0ee60d240d488151002318c161409384220e742e687710cda1b2c7f180b725320c8c36d8e47144a3e62027c04f0351012e025904f00ba2c7439e89770171012e11980b9009602e4119805d003a2bbca498ae122de0b2c0164063861a383a02ec05d026e1a1c565405d803a5474577404ba19606a200ec01d01262c6200ec05d068a0174364801d163a012c586873f01721c8c49380ad2a36237c827889d149204dc0c0869b15f64f148c18a8b0466091c7b6806280bb007458e80b915a201740d4904115950176568831d00962c3439f80b90e4601743a18fe7103201d614480750685017604a80b8803b012c586873f01721c8c02e81a72a361d0c8278805003a06e4a16823306860cb45318ad11f9a0a241ae401d8096007402e81a701721c8c586873f0e8620140498b19012e546c8278927285a2fa4119818129261a6c5708afb14c605547e040978c7e402ca1691b5033a08cc1448fcd15a101d6196835c80bb02e402e8b19017e37ca00ec3b1012e3ab403a801c812f01d40d480b9012e3f746f9409780ea01740d4407587321b0c0258b0d017201d458380970e7e038c448838f0716060c38a8e992465025e0258b0d07321cfc05c8723124e0a241528ad1063a3f9c1198fdd027a108c2078f9080eb01d41388b1880eb17540258b0d0e7e02e401d8ad1063a3e5c33e8aa7051201d409b40938d222b2a025c04b207a069a025c04b163202e4049834515a2025c58e83171595025e1a286c706fe18e425381951d8a2d92049ccbf00962c6402ec6ff0171012e05c864b00962bfc04b8b0707f60b740888093017e0172049c5c9076202e40498a2f0732065c18f837b1fba3c0c3058f18812f192c05c803b207a3f740e8404b8172171c0258545207a06a43a08aa700762b42025c04b10122c72025c64b01721c8c34f873d0e8620fc40c882b012e06a4031804b04663f7404cc11100a1025e06a80b9145e044c5668ae0812b08e4565409395fe2c6458e809501262c1a04acb190e3e2c7439e8743103218bc01d8fdd069230647654093817e28b2048c143021e05b434f814301221a3434186f50c7e024c53980951eb2027408c40958126050c34186f50d1a02440b682c512fd024e0a181470d061bd40b683b10e62024c08e87a08127050c0a380990126025c93187ff012a06944974099926a025634c81428123050c0488699126d0246048881d02da050c0a380950e5a0d5c12b8c450d061bd204ac98f012e025482e823302863d640fe409182da026411981ef0292111c53181db02861cc404880b5063e02c401982c5014e) (q (ReplayFast.packedGroup 6 0x61446588b100961b241cf872700e6337c5318cff207a3ad452481370c6e01d454a8cf680eb297c1f7946c8097012c07f8bc9018a1c8c0c287431be63f9c40c8075194101ce0258cbb0e4629040c2807319421d0c41f88050f420d145e480ff27ce07c406081111586031611c810c81830e642ea81cb038a4e5c051819324c60b24144823329561ab2039c7a1068a2f240cc810c80971e840398ca118261c8c0c2804b19fe06c40128c5e809701cc65091e319ee1a7c08983450d9239ac40980c111161dac3b0875f0bae1b3c02540c18d3e33c475a8c1f113214e46754073a3c633dc609812d00e61e841a28cdf2a46013a039c199179101b6008930b1a51018619e89d080230044030821301021cc401486c10c721c9c1cc8be9285a02744e68b3f1912439c54994a10dba1cbc9b540618426298c1628b9a80670e6404d80b1130a064c0c780c48023084c00880330b923e0c3b286df11b900ce2fa801180da043c1098061068a00cc0088269188a478c5ca8f5904662f342b5406d80c2043c34682130e3a32a44a488df11ca531c444887d0e5a321c5f88c7700a61afa030c731010200a48f180610182043c10986390e4e00445f4942d176a4b7c5b6843301d5018608782130c721c9c0088f591dbe046411992df176a2db4219868302064ed434b89728023043c10980db0dbe018403980d70e4e18e49488a13055201b43af85d527021d2c0c381010a9e1c6408581c90022439c09e40d78102084c36f8061011e01ce06d86c51c860a7c53486bb14f650f41c1406184261b7c06d80d723c6020470a85330baa05b43a58073068a390c14f8383016e04fc1289409241e018410040738896006c2ea821323c625ec0b0929114263d641108bf5118a32240394161a3c61a34345810f0d1a321c39f94c70e6205820b6c2130dbe1d7a0b0c5830375057631c87271f020ab41cc8e3503260cdc1bb95a7114a29b410180dc8183161c060415b8d2e006a0aac5cf0355052e01b8e0e82932d240128ba480d301a464840378ed656945478e77006d0516a628f748103043c75880811ed21dac1cd87310ebe051441783cd06f2081c109414581020c8c3b58761001a2d82040c2131d62547431c8145010103ae398869901d5020640980811d623d644cf907116da084a0a3c72719124ce42a1902323fa28dc2b440818ed63ac47ac91e3022618e4360812b10260274040414588662dba0a1cf85096904fe0e39335039504ae3b085150ebd04764d581891439046e8ad84e882333e3c35f4109a926432c62341038d322cd207cc3991f21038e5ad930b19950246812870910b500860e982ef00421f6404840c18b1a00d205fc18329dd02d609f8a8a815b030461480ad185231d40608743103202d446588011f020a2405f40b5816a30a2060c73f0e82329c81e8d1a817f418c5c340b5994e30fc5c340ad98e600ac5c340978e2a545a048c091224d024e04887a6811b1bb46e6404f8a3e013a03bc51f00c5015628f86fd119650b436788010466046a012c8c7034250b200dc025003602b402a8a63042501561a2807700aa4c2c0498f590466025c08780b51032236434c9057011a2e2205ad4931891025e39680970d7e084a02ad30b01263d6416c82130d321a0c02a8b8c815b009400d80ad0d1a084c76c80b4815b01dc34680ad04260b1405ac6831a7102b601d8ca91a62345c2c194e7021e31da046c58300762df201bc0370791012e45188c10096183a031c78520c22304025c1f100c61bba01bc337045d006e985802500ee006c5c886911a7a00dc1198df314c632b201bd42d011900b6028878b11e5006e9858cf1004a01dc04680911a82549454082b91602192c01681370e86237c1d58819051200dc44e8cad14920e5c94d8c7d065e524c3438333148a013410d824501f20f6400d4037960200b409b8d4107560a2436886c90e4e37cc5ce823311820d14683839f152a0b7c24a8d36805b1b2454393c5151633d41198df31eda32b2012c077261600dc012804b199e02b401680b52262044a05acbdf063a2c049488289017e50b41198fe6805b02d40168136817f1c0c29f80b984be3f3205ac6d70ee502b69858028809700dc9858093065600a408782131eb23b7c0ad8b3f06ea10543ba8e070095025e3958109000631e2012d30b00ee00a40128f5917be32b429f8df2804b08cc04b8bdf195a333c865831d102a123c4008d411f9a0a245c88f270049025e8038699169d024e34c810c806f01dc985809319e21e8404b80371931025e03b87a1261633c40c28b01012a315c0d288c68127024c10986990d0654745c6409397be2e440498095195a41046a0951d004902568f18eec81272e445ef8319150e00b409b951d1dea35045e08cad0f8e044c1048378811b2e443488d3c80ef4c2c6198699165d01b67c284ae80bb06e41a881bd0289012e0258fad1ef1012e37386e91ee900f6477823d1aa100b63438b90803b1a1c5ab4009803a2bbc409802d1626002457f805d163a00f439e80b90e4602b452f83ef29f1002601e8271003a2bbc01e85d10e52235c7ee80b900ba2c7439e8723118e413c0048c95069100f6025805d163a00b40898ac1035202e400e8aef073a00f42448b070e7a1c8c71388cb17ba21f444888b10306552409b806d0baa2654586859f00ee) (ReplayFast.packedGroup 6 0x335462090c5065e01b415388c70e8620e4827882b159a044c763406d8e7a3104812811102f64f7c036417b9a1e1cf486288cb1162239444888690a3e180434f8aad197e006c7e28ce9146204dc2eb83ef0886274c23e86e312e227220bbc00500d905b60b695671d55026686590cf046602620bac0d50035050e39e80908027004c0a1416f802653d20b6c0131a690556009815482c3004c1d4415b802606fa061c01301850536009822c827f004c513412d802645b208dc013152904660098e44821f004c412410b802628e2082c01304f5040e00988d68203004c55140ff802620ca074c0131061039e0098a6681bf004c53e40d7802629b2063c0130649031600995148183004ca2640bb80261dfa049c0131609023e0098788811b004c818408780261d6203fc0130e3101f69d08251070501ce0098337022602dc517807280f3004ca5c917e8033006402540758d0a012a033c58f009501963cd8092805b00b42a9401b82b64c2c00d405f8c96023a02ec0130175016e34d804a8037006c34d8b9080af1a5c05e804a80871a5c02540418146498a01ccc250c7618f4212810480331a1434b813680271c9c39294d3002624f406b4013803201043a6875100b61c9c1268057243244f40ba80130072021c89280c70e220db4021405b80be0304020801900261c9c3a887250e521d3402d80671b8636ac0328281170e2ce4523811505be0024a2a817706de01745b1406799f6017a02dc05f00b6006423c8cfb0026370c3768de480cb36cc38687251bb619dc087405f80321d3c3a8872900be073c3a680130ea2019417380c10e4e1c9403a406580be455400c405f80b60304020801900261c9c392870f02de05d46c18d8505022e7c32695891b11016e00c8a050032010402d817500be1d3c3a881ca80b7017c00c874f0ea21ca402d405f8082238c00c405d802637546e183b31b31010e00c804102de004c3a887450e4a0f346b740418082010c02e80190e4e1c9408094d280bb373c00c87270e4a1ca43878945289e03f43d5805c8087012c0218dc908b6373a021c04b0086371c2338dce8087006439387292add01060098db9011a0064393870d0e4a035c23c807d01ae003418480c512110066aaa80ff0e4e1c94a6980130082357400c8dc108e2012c33086e71b8a19c46de848108e2004c02f8d9b12de13c488c40418cc2006402086e90dda379c3388dd908be012c240804300bf01944ab4043850a004cac787270ea21c943a68da9008648846ef894d1afe0b9c1608f87148d010600c86ed1acd006606b80192aae120a01fc67d036d00862ac89288033035c23a816102da006401f80211bc100fe4a684cd0215008606b80191ad2004c6e181031b56010c23a807f1bb5006606b8475002604b402f801900f2039c08d8d928033040c01f80d708ea1c9c394801913be017c0968021008601fc4a08729176206cc0a68d950f02374a010c0e900ce11d43948da509ee01fc0208d83176206cc0a68d910042368a01fc05f025a040c06b847501be01e408c8da51aea00fc03f41198896010c09f878f0f3601fc89c8d7a80ff1c9c392810d166d01e608180130e4e1c946de8d9b0506010c08692208033017c096810301ae11d40b0816d0896004c25c852509b6037c00c8dbd1b360a0c03f401981be0a1403c8da51aea00fc00c4079808604fc3c6878f10821e6c7fc8d7b166e13dc1ea86610cc6126491b8d8080bf04b406b844b0206004c02f84b9099a136c6d38dbf023235f202fc12d0206035c23a816102da112c00680130e4e1ca40bd894d00be375c6d38dbf085e010c09f83cf0f1a1e4c42687d900f2378c284853101ba180448a81cd229a365a0bdc12d0206035c23a816102da112c06f80130216369c6df8d7d050247fc870913882171d3c39387510e520f74085412d81ae11d40b0816d0e9e1c9c3a88729025a35941ee894d099a042e0858b230bb226f40e5416d8e1a0c243399554825b05b40098d5d0206356414080d708ea04b4006817b185a14c415c8601122a355c0fd8d5e82f7035c23a8d63020635640098d5d08961c9c3928d5522721e7485a810d293d05b606b84751ac60f5427b812d020635640098d5d02c2112c25c84db1aaa3fe43ce8799216a210494f949f093235ac330869f06121b920b0c7270e1a1c9403e413f84fe4962096c70f0a0e15da08dc01301d2037c0d98cfb1b09046613f8ca51ff1037e00980e901be35e2081c1030e4e1c94a6980d70886120a087c667026d043633094d282171c9c39483dd099a10ba081c06500261c9c3a887290e9a09345739219085e136c01c40eba96e2d2203ec67729a5004e00980ff2aa9004e392801300fa0d84aaa87270e1e1eac1d6407daaaa004c075874f0e4e1c343a887450e4a1ca43a6870f001a043c03e9297075a3bdc22186352a1e002408a81d728d20f2c1aa85df031a073c5c5407d8e4e1c94126807c82031c3c3d5816f12b503fe393870d0e4a122c1d6401381d6497c0bd801301d755543a28f250651035e3928727075903163a787451a3e55ca060c729002101d65238d82805b0444016407382363832025d30b021a1a6460987a100e61c8c0c2872700960e7c36488cb10ce22c403a8ca11be608cc54a8e6b0dfe32fc67f8cdf19e23ad45188a4907de095409b40758e46))) (q (ReplayFast.packedGroup 6 0x258a0c0c01117b105fe0088be682f700445e141778022262a0b9c011190905ae0088ca282cb00445df41638022312a09fc011194d04b60088bba824b00445ab412380222dea078c011175903a60088b2681cf004459c40bd80222d8a047c011169102060088b8680c7231c46f904f217a0262029c115125100ce008808f19b223bc0318cb506623aec040828d0a92014c019408f80222e9400891e31a96023c689876b11de018c0c48cb4811f00443b58063196a23bc7dd80c717de004c12090cb209e004447780631d7625da031d1e30022023c81e80e71a26352c28f952511de1c8c05e8cd926661d7c2eb86cf00c502f600888ef0e4640f46a595250f0a230441c808f01ce344c28f88c328a5023e008903d0036352c089952511de1c8c55d876b011e336402983451922344c3c2832f0a3e20e4812828d022208cc01d8d2f268e002405e81f1274e2e9205ec7490262058c05180b114ea26d46ee408f8022004c0088ef880a7023c00d80bd00a5023e00888ef145e32d40748011196a03546a588ef068a344c2fa87650d9e013c5d24053802203c41a28d13073e0ae465a8ebb23c6023c1d18d4b0c9623bc19887230a3e0a344948785009a04444608053023a2f743fa869b0006012a08ec8e510d20e7c0c181c907ce028c0f892390b3e4a1a078c011196a23bc074cbef03322e9205ec011145e549400d83991c6a060c19b837711de2aec8f18d4b0226001469787eb033600242eb8ce111c21d92047c37f11de02060088cb51d761c8c969905b023a1d0c5f781f1217a20641cf81910ea6280a03fcadf003501e62a2801a80cb0cdc03f405f8ba6150c0778079011e08c202bc0650155004634c8010808700140144011808602f4040805f00ae1804074801116664f4c08880f100361cfca738a5681d3020402f85910b06331456240578022048c02f805716a60cc407440bd817a0042091c05725290206040812300af015c00841238426017c3988b9300521da40aa405f802200ec02f410587060a840b240f982462f4a05fc5d50326065c7cc40b3873a1754096405f8102017a03bc48900db16e400d405d862a494a020c1290ad100f61fa804a806700f45d2402d876200a2009c041027e006c39f8013001231040168d470fd605ea016c02d196200cc09f801b0ed2017401d8f0b0e3605aa016d1e30026351c620813f01f2006a009d05f1a5200b468791e31a8e004c09f801b00ee32c40198d510a7a01b402540778026478c0168d0f1a52310466a813f00361cfc9478787218a351c47288690a7201041cf851f1252044402980bf02fe060c1f381c903e2028c5fb802114e9014e3a9874911860642020d1e3030d00b68f1813f0026310466a90c5155a006c39f802d006601dc1cc951b11be03b443c8889191607b47c081771c6a00149d08053031e064c0598cf2805b32c400d80131a8e310466a8aad0baa01043618105073e00b41da80b70466322c865880f102e222443e81251a520614029818319e6217c58f81c902823e744a5817306cd049605b839f024a159a082c1051a8d0106658801b0e7e004c6208cd51aa20104198828f005901060c58bea802706340c0818d07620104009418d827e006c3b580c7031a3c2c01d953f02d5063655681de802700cc009413f993e31042e48aad207a17d4a118cb1030604fc6f98bdd04660a2492b87650fe2393a0c5c317173d041682f810483134d4c027418780ee060609f8cb0817f343c2ce8d511e162f6c05f84c682f700ec694416b9a522e84768413f9882414c6f9401399aa0e7400980ff8d9a046a009c0771d5e351c862876b073a35446878aad1d721b3460f813f1a5203fc00d8f0b163214e4601820d00263d9c4fe8ef0823b1c8c46f410597d631043008ba100ee32c43a08331118e413ca7f8b9e81ff18046948c41022a01dc4948cb081f32c6419893471a5203a62e98c2080ef00cc08940418ed6039c03b93331dea17c408e4033806601045f54033955a0b140198faf0aba04dc0b58c8b06ea00045cf4077826e1a1c5cf4041a18a40f400d873f0082478c3b593331a8e1d7c07485d70d9e01dc687404199aa40f400d873f0732310486280f91c6a322c3c28743066620e4402811127ce0e3c0f882890082070207cccd502f631048628aad030603fc687851f0f0a231c3a188391182413c402817f1962060414482a507122fac08293e70dfa498c07c81f103e61b3c0518b1902463c5a0c0c3991882431494d8c8b292608cc0c08beb25a61bf446186cf07161d1c72d41818066111a0bfc7851182237c85e88e510d2147c34f8df317ba24a491e804d05120bd446187472a8604dc0bf86870fe905fe14482bf0dfa131c3678d6c81ff335462090c50f0a20e407f8cb1066205fa07fd0c502f61e1441c8aad0732064c0c08beb27ce07c40f98b19182e03e413b8ea30a9a03fc2a34181988203b40c04185816e00b411990cb20ba203c40b88110512222443e883905c64b74029830d14b906067d78c8a80db01b40bdd1e31a8d01b662090c502f6322c0c08d0f00da1c241968331196228bc3448c350035060639e8c4119aa470469487eb163205ec645814115fa20348628601054e20e434f8aad02fe0cb419880c119620ddc0898f81053a273a0bfd025051a044411988f3005105ee300873d0d3e) (q (ReplayFast.packedGroup 6 0x3e405f401b80360a7486c803716c21d9201bc001002600c4317801b05121b3c01b403f8002004c5968030806f1c7c5cb401b8002004c018862f07320e3c1c5818302d200dc51a801b0e8e03ea00dc7610ebe175c3678b21003500dea5590d307320e2c38a800106520c0c33a94d28063000401f8032803700ec0cd81b0802b143c10d40018d920004046816700364cca000c6c90062298c00a801b000200dc7c08765051201149e28136808b1b3c3918fbf006500de1ba800107321b240188a63006600dc7fa82df05123d6c09b8723075500de00083990d9200dc02b82e6806f1b2400a801b00020114531834504360e6401b811b016214c406e818f1276020c20581cf044e3e9a02bc001002a006c53186c90eca4f146a140458732046c9d082df06061d92000c01507321b2408d834514c600cc018800101b64e8494d821b04661cf41ba94b7035605cc28f84910a623e9a000c24704660e6400a801b006e1b241a28a6300661cf40188057026e09ac03f837501d6011400081aa80ff0cdc66140578732046c02b83370eca0ddc4704057865208cc1ba80eb04d2015c0b88ba680af14d40e7808b0289011607b8136806f1b240668fa326660ca200dc3990d92046c018872314c600cc1a285d700360fbc01b80451a0201fc0de404587321b2400d83ef0bae046c018872314c600cc1a2804500ae04dc03f81a3036252bc05a821c80ff1cf424892bf14be00d202bca6300661cf402b8491149222c4104404587321b2408d8a63084a10440f6894e806f0e64531876b029600dc86c812b13c203540f580968037298c1cc801b0ed6052c01b90d902561d7c4f08d4303d6095200dc01b019e036c5b0401b94c600cc02b8491068a08ac1cc86c902361cf400d80a3013602c402281cf098e219c01d8208808b0e6408d8b6127420fb421f89e88037015c531834504560e64364811b00363f1c1cc86c91c6e0dd403f83371c6a09540c9804480ff0dd4670837c803714c45a64015873205a400a8197035e43641c7829d01b900560b38169073208ec03f801b01421c4c1f4801481ef1c8c39e86d124ba03da02bc34502460d140de8056802b1b2400a90350bb2197211dc16902ce08620f5c1eb272a0b2c1c740d981b2033c35742378d22004a11acce9006508c69e2822f8d0e04da116c03d261d08ae286821a845306340c082390101089e7d5859f1dcd088e34881868443106472c421f81ea07f400d404b8a42012a10ec5810095086e2ce84b2803716ec00d42198b7a006a10bc5bf003508562e0801a841b129c00d41f5895a006a0d7c5fb0035065e2fc801a82d3065c00d41678b92006a099c5c5003503d62a5801a8047008c755401f8736007a037c5d100dd03564f6822e81a71c4c09940c18e82467203ec0092552246a018d03d072e00c408580f30d9607d401981bb041a063406a92c125520d142ea80b70026059c5bc807d14f60fbc20383bd27ca03d406988ad04322aa203ec5d50d962de481b8345072e042c29280c10e2e0cf42bb807d16c1059e5878407082e263449f842d121d03d6444801b091240dc919857703061c5c9bd40d5803608340c683970062042c07981f50baa040c0cf80d5035e2c3a06ac01b0a7200cc1a280130d1e03d445180b70baa1b2c25c82b9091240dc06a88a7123618442eb800903e215f494c816902ce207a06ac51709d60fbc9fc887b0dce3b4a018c1f5042a004c06a80f3042e086c367903d0062069c019801b0922147c0c681db0a7214f4518804b10c6222448085a28437069c06a80f303ea00cc10a80130d1e012c10d8919117621a445f803103b5086e10b81a703ea00cc24894350035085e10a804681ab069c0fa803301aa006c24882150a4e004a10ac0e70376015a106c03103eb0b141088136816b1b2405a851a825f18dc03240578d0e04bc09b404980ae01220dcc809003501260249545009501260248c6f008d015e02482b91f1d012610a86cf2396085401986d50da60ae40f0819d0e8203cc25c81b9033e0c741068c750e863f9c4a1883f00924b4c9f383a503ea015a10ac2b903c200cc0ce87410436067c5968217002631d4363821484371d04079876b165a004c10b8c7511ca3efc45481370ec251442eb804b2582419210bcb2d002647040258b712a89085618e8b970c56405a109c51f034d084634380e6841b47040258271282d00fe00982c5007d082e11c8186841331d4465420783ee3b2a101c195033a03c447f819e8403006c404803283ff3bfc07441fd8bea006a0fdc0ad0301042608481a683f309340fb837d1e35042e365810a81f70e5c07d401180223bf2009c011002503ae00880ea80d30044034401d802200720a4c011029102b600880ac8013004400440078022001a03dc01100f5032e00880ca8193004406440278022009a09bc011026d07de0088a4683df00447d841e58022282a0f0c011186d076e008959283af004477b41d180223baa0e7c0111cd507360088eba838f004471141bf80222ada0dec01114a906ee00889c0837300444dd41b7802229c20d9c011192506c60088d028357004463341a980222f3a0d3c011183906960088cc08347004468541a1802229420cfc011181506760088c04832b0044600418d802230a20c5c01118a106260088c72830f00445cc41858022) (ReplayFast.packedGroup 6 0x3ea40ac81571c52022477d40418012070c1bc8084802f00ec3b9400fa616001400782710076417c00d805722ea01e4089400f802e003c3aa8fc8802f00140078755044a03f416a400fa9f2107c00285d3001e417c8ba400f800a42040f4803b1db5003600780050a86005c45a811f024e110c00687bf01bd005e98594d3261604dc0078111002e0014385813304221c8c9a2834912ce00be09680198472023a007d26702661d5c2a1927324ea005c8e0930b000a003ca69806b0df62714646816102b6041c057863f06f207dc019838d1e361244039400fa61649d400694d324e6106c002854308861eac3df813b01bd0016021800f1cee00142a1876d06e61cd43a387490e96273468c91772a0200bc983814e801f010c002854300820164a7c8019008653e40078f0f024226ac4364019883e104420c8221039e006409786370126053464b824b037605dc0f2818504723c4202cc043000a150c0b78df88083010c2a184250081003e0078129001e010c2129272801f010c2a1905f00b23c3c2b48af9001e21b202cc05920be003a02cc04304e2010c00280592b2e37e48388a9880b300143b98043022201649e3841100c22dd202cc0330e7a001482f800900b2150c0378535039e022c019873d033e03cc0f081f300ce043c6db8bf681171c8c494874302ca03940d9883f0c6501860dd89292631016602c80438ba64c2c030804280df06a40d3816b034606940f9831d1fd90186a7c806124ce0484002812900260fbc006806f08122a6401981cd0c5e081a037c06f001a0f847de406fa4ce04840068543238201bc04980a6805b192c016407f81e20dfc8f1804880fb03cc0c68c7511ca22a41d884b903fa025403e802100fe065407a8aae810f0634960822c80eb021c0ca818d18ea015c0ce8741076200841cf86c5023603cc29c808b02220474a3084891bfa04dc33e801300064b0403a408b831a31d446388791d52216c00980032581021e63a8057033a1d043a1883f006901fe63a88df217a087c0c18169070a067202bc05700c100d664080e6806341148d240218b9e059c39f85d318ea1d0c41f88cb0f0e1d24018802101c600d404088c321a100863a485cf0ba6059c39f8087011600c463a88df111201fc3a9801b23da33a424480331bfa04dc01f819b03061cfc358906103e20074494802102221c0453a408b831a03cc0cf81bf036900c62e781670e7e174c63a88df111201fc043808d23da122467480330ea637f4018800d0e92022c3b04095842603ca046c51f0069022e67481dd0065021e0b3873f0ba631d43a188190ea6006c2ea81a702d637cc1198123276608c4009408383de37ca03fc5d70e921d82022c03d008901d601e94ae80e706a409181a7208205aa030c061000201cc03a811280f308140c78f0c80e700041cc807300be03fc0148075aa3a534a039c11900c10196316813680bf0004361877280af1b0400d403780aa004a00dc057006e006a023c21d015a2ca201bc03729a600044e6401b80be01cc0a5839900360e32018c065026d006e1cc8001003600c463a811b006e00e402f828902260ab439f88e51122060c2d285d70eca011c35983992a9602ec04e80d080bf017c2448001006e04dc1cc811b022646d4086407380020e6408d93a106560ddc1cc954b003600043b591cb2666293c547812b010e03140d68e1d0ae205e40f1405f80be000401880390e7e0e6463a88e5112216a40c1838e80bf000401880390732046c63a811300e2175c999805f0c8a0184838865880c30004014405f806231d400080390732046c03885d70e7e239444885a90306017c99993a1013e044c0308715127e1adc3b081d90dba1d242d685d9130e04f40fc406594260432030c3990062000401c873f18ea239444885a903060e32023c73f11be04dc00980470c5a04b403d8ecf0315017e01b921f0ec900e629c81fa806f00041cc811b0226547401480010732046c08995432742006cad68c448063006c00083990236044c60f80390062550c31f8dfd0dae00dcacd80d907c6054c6668a20806f004c63682ce80630e6408d80010226307c01c873f003604dc0188037025a04343918024806f00c43918399023600040898c1f00721cfc00d8037002600fc138805f031601540d5405f8732046c60f8031006e004c000811300721cfc09b94b70466408403a403f826e1a1c0c340378002044c1cc8d010c9600da01cc3991a02174c0b48079042e01847db81f5129d00de000805f014d00c609b85d3008e1c2c03a401b80020e6408d8113066e006c73e80010732046c7c0801b02260ab41cc88f1066e03bc7378039014d006e1cc811b0002006c3b28113073223c419b837718b5006e1cc811b18ea000404a801b010e38d40b4873f1f024e8414481830226175c3ad803102ba004c0cd818101c6063418e8f928063034c03286390c7e534a00dc001073238d40b481830e92174c3b085d7033607ea000c03100360e6471a818302d23e041448001007e1b3c3b285d7007600da000c01b1f020a8414e8289073238d40c9833711e200c434f86cb016e1754085807301ae000202bc16902ce087a022c21d295d006e00d933302960c8c86c8b60806f066c37881b080034364000801300621a7c08280371e7a1d9201bc0c70ac2217c0988193121a)))) (q (q (ReplayFast.packedGroup 6 0x3f94433800307f628c40114027800600b40de8027005a000c1cd81bd000e001401281b100a6002460186c90e8231d4463904f06fe1a7c09181090d0e08cc09b80b502da0952016c003004a548c008851f0d92000c0038b9d11820e6c3b5837f0dde0c3467a86ff10fe401c16f4025800a31d40dd81a70022000c1cd876b000e1d0401285d70bfa17fc94389e103e20f32012d3330005002e00580030376069c002818d004a009e0ef8032804b001463a80070e82239444880030ed61d842eb8ce903f9008e0fe93328017001c0418011000e001463a874111be2224001800b0302014c00484ab025a03a402786910d9e004ca3180250bae08d40fe400b8006001c00280ad00a600242558007002200140cc80ad0a3e1d0463a88c7209e432c11981f70292002c01c4003800a000a00ac7230e82231c46f93f5209e42f40f883b31405000e003874118ea00443008023034a00543a1883f02461a446408013000606aa011c02d000e1d0463a837f0022231c8278023219608cc013851f1196219c0568181073e00d40198a3109220fbc91c80a31fa6075a01ac02d000e008c37f81d6805b00b4003874118ea0044463904f0046432c11980270a3e232c3c388b110ce00d401986ff0026012c3a387530eaa230c0a8402d800e1d0463a8011118e413c01190cb0466009c28f88cb1162219c071802d006600d6518849107de0fec5248041002500b607180070e8231d400888c7209e008c86580270dfe004c02582410d8a05ea013c00700460cc400a8741002231d44658867004e038c010902500a6044400480f503fa15dc03687610eca1104244947b0e961b7c02b9238804f07f401080110a3e001c01183310e8231d43a1883f11961e1c4338027204a044401681830432122491c80a3038207240f8874b11860eda016c0070e8231d400888c7209e008c865823311be42f44658787247a2f7446182890eca1b3c37e86ef03020c347274027800e1d0401180110fd60024010801518ea237c85e88cb10ce03d410f8aaf293215dc036818328f612245ee83850ec2015491c8289025a1d1c3a580a3200e0b92011c02303b6004c00387410022180463a819f002a1d0c41f8003006a0652011c0070e8200443008c75033e02540d388cb10ce008c518803300ea03c401680368047001c3a080110c02067c03e81a6802b001c3a080110c0231d400a81a7031a021c0108045007a14dc0fe807714bd00561d680070e8231d41bf80110c02231c82781cf002a00cc0138039219608cc0db80e30e8620fc46f90bd007e011c2c4839f0d9252140c48141178a1974ab38023232e040201fc7410662409408880e318ea232c3c3886717ee07c4010803f03020e7c36483e7039606440c180a307662f7480f9238807f1d0463a88c7209e432c15c822880731d0446f90bd1196219c022821d007a2fdca868fdf14be132c98781d501c2175c08b8489091a178429b8897042a1e6c0c1954f0151009e02d8122802b001c3a08c75118e413c8658233285a0eb2008c01500ce00cc01381751ec6004c2ab8010804f001c00a80f31be608cc11180130d924f1401f401580ce001c1bf806f004e001c019801500e206a47f2892910ce0014088817509221c8c01c80c917b6083c0c181c101460162038c01502ea1da4019800705261c8c3a08fe5173a2f746278743100222c441c881926a63fa435381a1034a124c1d1926327ce08fc84d401582ea00cc0d38491000e0dfc0f087691d72266c6da801504561d72037c0670066001c2f580f302fe41040c3402d805a067a033c06700de01c4003874101e61c8c46f90bd125204446f98233007e001c07983310d8a1b5caa38289053e0e1c0c1839f17721d7c01083e703ce3cfc48f817c80e31da40aa806680df019c3b5801f8186007c0ef406780ce01c42f5806e80e303cc44f8ed929a5019e03391e301e501be0bf820b1be6001a035c1990179019e01486ff000d015602a94d280b301c426385d70725001e02c803b000d01863438040800f01640b58125045e06740b2812504720c6439180070dae0744948951d051206cc05c87031fcd001e0928237033a05940928723039a1d0c40c94ff0e0e0c64465823910020b2445880330c6e001c25e851f0d461be40724007839a06740b2812504720c6403083ef033a0594092823906321c8c4658743000e019c400883f022206cc01082c927ce195c05181f10eaa072a033c319033a1c8c46587872a461bba030c1cd0066067439188e511963f9c4348787203e130a02cc001003a000498c812503a202d402d405781461fe200ec01d026d012e39f83fb0cfa297c6ff81368093060c10f404380ae00040894041a9c204da01dc0570ee5003639f873d040100169858005001a0eb200bc04b02fd003e1208048800b001401d8146800b003c00292670ea6003432c8a1f1a650016985800506f24c2c004800d001e3c3c93d81cf0a6a3a941df8e2902be3ea2007c03b0ba6003c8bb86550ca62734737400f801e174c006930b000a417c70180170086227c29a81cf0081010e9858009001a00141bd91e30a6a073c02140179c064c2c82f8009001a00ec0028033002e478c02c837b0a6a380c0e781111b961cf4045820280b34c2c00691e3002e00ec00280a51856073c29a905f001e174c02040439d9a) (q (ReplayFast.packedGroup 4 0x7c013828917ba060c015802d025a01ec31c901c805b1c8c3a087431032237c85e8099000500ae44d8fcd02221bdc0964027800637cc1198383005d007e00180330d861c8c3a087431032237c85e878510720e84a5b8c811fa2259c02e92d3009a0a243fa954300c90076003872300221d043a1881911be42f4001801d00d20e8406094b71fa2259c7fd905b262a1f3c950401d80221d0400387231196200446f90bd0f0a20e4001801f026e007400983450d8e18dc012812d05264072012cc81279e03a200ec00700221c8c0108023003a1d0418e82931f2d008e003869100060ed4047401f8e461d0446f889d00060084280801d068a043200ec12d019601240604011800e06cc0b1801102ca00740e6801e803b059400181630d8600746fe820d0e7e007e01581248023000c00580ec800f00440ce80110036017c0034011833e06541d08c750e82237c06090bd03063f4414480110006217c51a81f1077100460cf819518ea1d041d092d301e1003e11c8124801b135c09e400b801a000a004d1e30012002c02181151252045400180e50b0a050c04880330e7e06e2005c0ad0302000c1a280130006010c09f8741125237cc2d981110466003c85e80510301000e00580030ed6007c0128005004e004c3488123010200cc008851f000e) (ReplayFast.packedGroup 3 0x441198021023600640068015002f00a420a806101d100560bf8c75002e2ca43a087851182442c00a8c530ddd00364948111046609049f3801303e207140e5818317ba0aec1448033001a46d200ccc75002201ac0bd40118e82018a003c05f0035000600380010075001e0018011000e0064071818907420ed40c0831d104253640e3803100250066003800300221d0439188df0e8642f440c8019003a02640bd401d8032004403580068033001c39180110e82232c40088df217a1e1441c801d003e008c012812d052600647e6402380060d140118012803f14e400387230e821d0c40c88cb1002000c01080330d86))) (q (ReplayFast.packedGroup 2 0x6cc005834503a1002e09f8c7502ca002c18e819d09721e14969883927ce003c0e988cb10022b0c7f382c9022e0bd407080ab075e20b43cc4009826a002403f8345252d00266f9800d0e9608cc0048001002209040098b65285a4f1409c833b07d5004663a80110466005c02d80e8801b31d43a087851072) (q (ReplayFast.packedGroup 1 0xc2ea8102800f1c8c00080030ed63eec05980c7002600cc31780070d2207fa003c00100063eec00381d0801300ec0ce40018006001c000834b0012) (ReplayFast.packedGroup 0 0x261600140008007000601fc00440018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37498 : (runProg 6 (evenMask 217) (s37498,get4 s37498 0) p37498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h54 h56 h64 h72 h78 h84 h90 h95 h107 h108 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37498 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u78 Z785 78),Z4399,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1735,(R Z5325 u90 90),Z1735,Z1735⟩,⟨Z2454,Z6795,Z2454,Z2454⟩⟩,⟨⟨Z165,Z3725,Z165,Z165⟩,⟨(R u52 Z983 52),Z4641,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z1867 u116 116),Z5489,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u52 Z2670 52),(R (R Z6997 u28 28) u108 108),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u65 Z421 65),Z3994,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1161 71),Z4861,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1997 7),Z5710,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2943 57),Z7467,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z598 u108 108),Z4232,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1461,(R Z5151 u84 84),Z1461,Z1461⟩,⟨Z2253,Z6098,Z2253,Z2253⟩,⟨Z3326,Z7705,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4462,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R Z5375 u90 90),Z1756,Z1756⟩,⟨(R Z2502 u108 108),Z6838,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3758,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,Z4676,Z1054,Z1054⟩,⟨Z1900,Z5530,Z1900,Z1900⟩,⟨Z2735,Z7123,Z2735,Z2735⟩⟩,⟨⟨(R u78 Z473 78),Z4041,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1203,(R Z5065 u84 84),Z1203,Z1203⟩,⟨(R u56 Z2047 56),Z5770,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7568 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4274 u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1554,(R Z5183 u84 84),Z1554,Z1554⟩,⟨Z2313,(R Z6363 u28 28),Z2313,Z2313⟩,⟨Z3378,(R Z7749 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,Z4508,Z882,Z882⟩,⟨(R u107 Z1796 107),(R Z5406 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2547 121),Z6886,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3827,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,(R Z4758 u84 84),Z1088,Z1088⟩,⟨Z1937,Z5606,Z1937,Z1937⟩,⟨(R u126 Z2803 126),Z7232,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4144 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1282 u90 90),(R Z5095 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u57 Z2102 57),Z5833,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7617,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4308 u90 90),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1649,Z5241,Z1649,Z1649⟩,⟨(R Z2347 u125 125),Z6514,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3427,(R Z7823 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,Z4566,Z943,Z943⟩,⟨Z1829,Z5454,Z1829,Z1829⟩,⟨Z2613,Z6938,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z336 7),Z3874,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1125,Z4811,Z1125,Z1125⟩,⟨Z1971,Z5664,Z1971,Z1971⟩,⟨(R u127 Z2868 127),Z7337,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z564,(R Z4183 u84 84),Z564,Z564⟩,⟨Z1375,(R Z5123 u84 84),Z1375,Z1375⟩,⟨(R Z2162 u46 46),Z6001,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),Z7666,(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4344,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),Z5292,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6658 u108 108),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z791,Z4415,Z791,Z791⟩,⟨Z1740,(R Z5344 u90 90),Z1740,Z1740⟩,⟨Z2472,(R Z6808 u28 28),Z2472,Z2472⟩⟩,⟨⟨(R Z189 u72 72),Z3733,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1023,Z4651,Z1023,Z1023⟩,⟨Z1871,Z5495,Z1871,Z1871⟩,⟨(R u52 Z2674 52),(R Z7043 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u65 Z428 65),Z4006,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z4876,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z5734,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R Z7491 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4247,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1490,(R Z5165 u84 84),Z1490,Z1490⟩,⟨Z2257,Z6138,Z2257,Z2257⟩,⟨Z3337,(R Z7714 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z4473,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,(R Z5380 u90 90),Z1760,Z1760⟩,⟨(R Z2506 u108 108),(R Z6843 u28 28),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R Z268 u14 14),Z3762,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1062,Z4686,Z1062,Z1062⟩,⟨Z1908,Z5560,Z1908,Z1908⟩,⟨(R Z2744 u54 54),(R Z7140 u95 95),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4123 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R Z5073 u84 84) u90 90),(R (R (R Z1233 u72 72) u84 84) u120 120),(R (R (R Z1233 u72 72) u84 84) u120 120)⟩,⟨Z2061,Z5777,Z2061,Z2061⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7578 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4283 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1559,(R Z5200 u90 90),Z1559,Z1559⟩,⟨(R Z2320 u46 46),Z6382,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3385,(R (R Z7759 u28 28) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,Z4532,Z909,Z909⟩,⟨Z1814,Z5423,Z1814,Z1814⟩,⟨Z2556,Z6890,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z317 7),Z3837,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4764 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5612,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),(R Z7244 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4152 u84 84),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5100 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u121 Z2119 121),Z5845,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),(R Z7634 u95 95),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z703 78),Z4321,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1654 u95 95),Z5256,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6542 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3441,(R Z7845 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3677,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z964 u84 84),Z4575,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1833,Z5465,Z1833,Z1833⟩,⟨Z2632,Z6964,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z340 7),Z3878,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z4820,Z1129,Z1129⟩,⟨Z1975,Z5668,Z1975,Z1975⟩,⟨(R u56 (R u52 Z2885 52) 56),(R (R Z7358 u28 28) u108 108),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨Z575,Z4195,Z575,Z575⟩,⟨(R Z1391 u123 123),(R Z5130 u84 84),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R Z2186 u108 108),(R Z6014 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7678 u108 108),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4362,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z5299,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2431,Z6713,Z2431,Z2431⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3564,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z800 78),Z4432,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1746,(R Z5356 u90 90),Z1746,Z1746⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6819 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z194,Z3739,Z194,Z194⟩,⟨Z1030,Z4658,Z1030,Z1030⟩,⟨Z1879,Z5504,Z1879,Z1879⟩,⟨(R u56 (R u52 Z2679 52) 56),(R Z7073 u95 95),(R u56 (R u52 Z2679 52) 56),(R u56 (R u52 Z2679 52) 56)⟩⟩,⟨⟨Z440,Z4018,Z440,Z440⟩,⟨Z1187,Z4884,Z1187,Z1187⟩,⟨(R u71 Z2021 71),Z5745,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),Z7507,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4256 u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1498 u125 125),(R Z5170 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2261,Z6294,Z2261,Z2261⟩,⟨Z3353,(R (R Z7734 u28 28) u95 95),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3610,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,Z4487,Z859,Z859⟩,⟨Z1764,(R Z5393 u90 90),Z1764,Z1764⟩,⟨(R u57 Z2518 57),(R Z6850 u95 95),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u78 Z290 78),Z3780,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1072,Z4701,Z1072,Z1072⟩,⟨Z1920,Z5575,Z1920,Z1920⟩,⟨Z2757,Z7157,Z2757,Z2757⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4128 u84 84) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u57 Z1242 57),(R (R Z5081 u84 84) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2080 u72 72) u120 120),Z5817,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨Z3071,(R Z7590 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u78 Z687 78),(R Z4288 u90 90),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1606,Z5211,Z1606,Z1606⟩,⟨Z2332,(R Z6411 u28 28),Z2332,Z2332⟩,⟨Z3412,(R Z7775 u95 95),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4545,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u52 Z1821 52),Z5441,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2592,Z6894,Z2592,Z2592⟩⟩,⟨⟨(R u71 Z327 71),Z3860,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,Z4782,Z1108,Z1108⟩,⟨Z1953,Z5634,Z1953,Z1953⟩,⟨(R u56 Z2826 56),(R Z7264 u95 95),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z548,(R Z4164 u84 84),Z548,Z548⟩,⟨Z1358,(R Z5108 u84 84),Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z5858,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),Z7638,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4327,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),Z5269,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2391 126),(R (R Z6555 u28 28) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3447⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z4584,Z969,Z969⟩,⟨(R u52 Z1837 52),Z5469,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2658,(R Z6982 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z344 7),Z3966,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),Z4839,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),Z5685,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2935 57),Z7428,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z583,Z4213,Z583,Z583⟩,⟨Z1427,(R Z5134 u84 84),Z1427,Z1427⟩,⟨(R u107 Z2228 107),Z6031,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3306 126),(R Z7690 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z758,Z4379,Z758,Z758⟩,⟨Z1713,(R Z5315 u90 90),Z1713,Z1713⟩,⟨(R u127 Z2437 127),Z6737,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4448,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1752,(R Z5366 u90 90),Z1752,Z1752⟩,⟨Z2490,(R Z6830 u95 95),Z2490,Z2490⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3753,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z4666,Z1046,Z1046⟩,⟨Z1894,Z5524,Z1894,Z1894⟩,⟨(R u56 (R u52 Z2684 52) 56),Z7107,(R u56 (R u52 Z2684 52) 56),(R u56 (R u52 Z2684 52) 56)⟩⟩,⟨⟨(R Z461 u14 14),Z4028,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u56 Z1195 56),Z4892,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u56 Z2038 56),Z5764,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7523 u28 28),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z637,(R Z4266 u90 90),Z637,Z637⟩,⟨(R u126 (R u78 Z1536 78) 126),(R Z5176 u84 84),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R Z2267 u43 43),(R Z6334 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3372,(R Z7741 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3615,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z4496,Z875,Z875⟩,⟨(R Z1789 u43 43),(R Z5399 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2538 121),Z6869,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z296 u72 72),Z3806,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1076,Z4715,Z1076,Z1076⟩,⟨Z1924,Z5591,Z1924,Z1924⟩,⟨(R Z2767 u125 125),(R Z7169 u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z522,(R Z4136 u84 84),Z522,Z522⟩,⟨(R u121 Z1276 121),(R (R Z5086 u84 84) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2089 57),Z5823,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),(R Z7594 u28 28),(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4300 u90 90),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5218,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2342 u125 125),(R Z6494 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3420,(R (R Z7793 u95 95) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,Z4561,Z926,Z926⟩,⟨Z1825,Z5447,Z1825,Z1825⟩,⟨(R Z2608 u116 116),Z6898,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3864,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1119,(R Z4794 u90 90),Z1119,Z1119⟩,⟨Z1962,Z5648,Z1962,Z1962⟩,⟨Z2863,(R Z7289 u108 108),Z2863,Z2863⟩⟩,⟨⟨Z555,(R Z4171 u84 84),Z555,Z555⟩,⟨(R Z1364 u28 28),(R Z5115 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2151,Z5974,Z2151,Z2151⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7647 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4331,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1677 1),Z5275,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2405,Z6634,Z2405,Z2405⟩,Z3472⟩⟩,⟨⟨⟨Z158,Z3710,Z158,Z158⟩,⟨Z976,Z4627,Z976,Z976⟩,⟨Z1851,Z5483,Z1851,Z1851⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z6993 u28 28),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u1 Z396 1),(R Z3986 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1146 7),Z4845,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1992 7),Z5693,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7443,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z594 u108 108),Z4226,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5142 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6058,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3321,(R Z7696 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z780 u14 14),Z4384,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1725,(R Z5320 u90 90),Z1725,Z1725⟩,⟨(R u127 Z2441 127),(R Z6770 u95 95),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3533,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u78 Z787 78),Z4403,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1736,(R Z5328 u90 90),Z1736,Z1736⟩,⟨Z2459,(R Z6796 u28 28),Z2459,Z2459⟩⟩,⟨⟨Z166,Z3727,Z166,Z166⟩,⟨(R u52 Z986 52),Z4642,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5490,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u56 (R u52 Z2671 52) 56),(R Z7000 u28 28),(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4000,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z4862,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2007 71),Z5715,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2944 57),(R Z7470 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z599,Z4235,Z599,Z599⟩,⟨(R Z1469 u30 30),(R Z5152 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2254,Z6114,Z2254,Z2254⟩,⟨Z3328,Z7707,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4463,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R Z5376 u90 90),Z1757,Z1757⟩,⟨(R Z2503 u108 108),(R Z6840 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z247,Z3759,Z247,Z247⟩,⟨Z1056,Z4679,Z1056,Z1056⟩,⟨Z1902,Z5540,Z1902,Z1902⟩,⟨(R Z2740 u54 54),Z7127,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u78 Z477 78),Z4042,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1210,(R Z5066 u84 84),Z1210,Z1210⟩,⟨Z2052,Z5772,Z2052,Z2052⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7571,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4275 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1555,(R Z5185 u84 84),Z1555,Z1555⟩,⟨(R Z2316 u46 46),(R Z6366 u95 95),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3380,(R (R Z7750 u28 28) u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z884,Z4523,Z884,Z884⟩,⟨(R u107 Z1799 107),(R Z5410 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2548 121),Z6887,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3829,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4761 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5609,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z7240,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z531,(R Z4147 u84 84),Z531,Z531⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5096 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5838,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),Z7622,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4315,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1650,Z5245,Z1650,Z1650⟩,⟨(R u126 Z2377 126),(R Z6518 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3428,(R Z7829 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3671,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z954,Z4568,Z954,Z954⟩,⟨(R u52 Z1830 52),Z5456,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2619 52),(R Z6949 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z337 7),Z3875,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1126,Z4814,Z1126,Z1126⟩,⟨Z1972,Z5665,Z1972,Z1972⟩,⟨(R u127 Z2869 127),Z7345,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4184 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1381,(R Z5125 u84 84),Z1381,Z1381⟩,⟨Z2180,Z6002,Z2180,Z2180⟩,⟨(R u127 (R (R Z3261 u95 95) u125 125) 127),Z7672,(R u127 (R (R Z3261 u95 95) u125 125) 127),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩⟩,⟨⟨(R u71 Z733 71),Z4347,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),Z5293,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u107 Z2428 107),Z6670,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3548,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z794,Z4416,Z794,Z794⟩,⟨Z1741,(R Z5350 u90 90),Z1741,Z1741⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6809 u95 95),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3735,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1024,Z4652,Z1024,Z1024⟩,⟨Z1873,Z5497,Z1873,Z1873⟩,⟨(R u52 Z2675 52),(R Z7044 u95 95),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R u65 Z430 65),Z4008,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1177 u95 95),Z4877,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u71 Z2016 71),Z5736,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2948 57),Z7500,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4248,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z5166 u84 84),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2258,Z6142,Z2258,Z2258⟩,⟨Z3341,Z7718,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z4474,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1761,(R Z5390 u90 90),Z1761,Z1761⟩,⟨Z2507,(R (R Z6844 u28 28) u108 108),Z2507,Z2507⟩⟩,⟨⟨(R Z269 u14 14),Z3763,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1064,Z4687,Z1064,Z1064⟩,⟨Z1911,Z5562,Z1911,Z1911⟩,⟨Z2748,(R (R Z7141 u95 95) u108 108),Z2748,Z2748⟩⟩,⟨⟨(R Z490 u90 90),(R Z4124 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5076 u84 84) u90 90),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨Z2067,Z5779,Z2067,Z2067⟩,⟨(R u57 Z3020 57),Z7581,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4284 u90 90),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1574,(R Z5202 u90 90),Z1574,Z1574⟩,⟨Z2321,(R Z6386 u108 108),Z2321,Z2321⟩,⟨Z3386,(R Z7760 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4535,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,Z5429,Z1818,Z1818⟩,⟨Z2560,(R Z6891 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z324 71),Z3840,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,(R Z4766 u84 84),Z1103,Z1103⟩,⟨(R (R Z1950 u46 46) u54 54),Z5615,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z7247,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z540,(R Z4158 u84 84),Z540,Z540⟩,⟨Z1341,(R Z5103 u84 84),Z1341,Z1341⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5848,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3203 126),Z7635,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z704 78),Z4322,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1655 u95 95),Z5258,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u126 Z2386 126),(R Z6549 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3679,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),Z4581,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u52 Z1834 52),Z5466,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2651,Z6971,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z341 7),Z3879,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z4821,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1976,Z5670,Z1976,Z1976⟩,⟨(R u56 Z2888 56),(R Z7388 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z577,Z4199,Z577,Z577⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z5131 u84 84),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z2187,Z6026,Z2187,Z2187⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7684 u108 108),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z746 71),Z4363,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z5301,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 (R u107 Z2433 107) 127),(R Z6721 u28 28),(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z803,Z4439,Z803,Z803⟩,⟨Z1749,(R Z5361 u90 90),Z1749,Z1749⟩,⟨Z2482,(R Z6820 u95 95),Z2482,Z2482⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3741,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z4659,Z1032,Z1032⟩,⟨Z1885,Z5519,Z1885,Z1885⟩,⟨(R u52 Z2680 52),Z7083,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z450,Z4020,Z450,Z450⟩,⟨(R u56 Z1189 56),Z4887,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u71 Z2022 71),Z5748,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z7512 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4259 u90 90),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z5172 u84 84),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2262,Z6306,Z2262,Z2262⟩,⟨Z3355,(R (R Z7736 u28 28) u95 95),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3611,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,Z4490,Z864,Z864⟩,⟨Z1765,(R Z5395 u90 90),Z1765,Z1765⟩,⟨(R u57 Z2524 57),Z6864,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u78 Z291 78),Z3782,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1073,Z4703,Z1073,Z1073⟩,⟨Z1921,Z5579,Z1921,Z1921⟩,⟨Z2758,Z7158,Z2758,Z2758⟩⟩,⟨⟨(R Z517 u43 43),(R Z4130 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u57 Z1245 57),(R (R Z5082 u84 84) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2081 u72 72) u120 120),Z5818,(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7591 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4291 u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1614,Z5212,Z1614,Z1614⟩,⟨Z2334,(R Z6434 u108 108),Z2334,Z2334⟩,⟨Z3413,(R (R Z7778 u95 95) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z915 u90 90),Z4547,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1822,Z5443,Z1822,Z1822⟩,⟨Z2596,Z6895,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z328 71),Z3861,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1112,(R Z4787 u90 90),Z1112,Z1112⟩,⟨Z1954,Z5636,Z1954,Z1954⟩,⟨(R u56 Z2828 56),Z7271,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z550,(R Z4166 u84 84),Z550,Z550⟩,⟨Z1359,(R Z5109 u84 84),Z1359,Z1359⟩,⟨(R u121 Z2128 121),Z5864,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3207 126),(R (R Z7643 u28 28) u95 95),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4328,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),Z5270,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6574 u95 95),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,Z4623,Z971,Z971⟩,⟨(R u52 Z1838 52),Z5471,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R (R Z2660 u116 116) u123 123),Z6984,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z387,(R Z3978 u84 84),Z387,Z387⟩,⟨(R u7 Z1141 7),Z4842,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),Z5687,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2936 57),Z7437,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z584,Z4215,Z584,Z584⟩,⟨Z1430,(R Z5136 u84 84),Z1430,Z1430⟩,⟨(R u107 Z2230 107),Z6039,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3317,(R Z7691 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z777,Z4380,Z777,Z777⟩,⟨Z1717,(R Z5316 u90 90),Z1717,Z1717⟩,⟨(R u107 Z2438 107),(R Z6738 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4451,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1753,(R Z5369 u90 90),Z1753,Z1753⟩,⟨Z2495,Z6831,Z2495,Z2495⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3754,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,Z4667,Z1049,Z1049⟩,⟨Z1895,Z5525,Z1895,Z1895⟩,⟨(R u56 (R u52 Z2685 52) 56),(R Z7108 u28 28),(R u56 (R u52 Z2685 52) 56),(R u56 (R u52 Z2685 52) 56)⟩⟩,⟨⟨(R Z462 u14 14),Z4031,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1196,Z4896,Z1196,Z1196⟩,⟨Z2041,Z5766,Z2041,Z2041⟩,⟨Z2965,(R Z7525 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z641,(R Z4267 u90 90),Z641,Z641⟩,⟨(R u126 Z1541 126),(R Z5178 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2268,Z6358,Z2268,Z2268⟩,⟨Z3373,(R Z7742 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z877,Z4505,Z877,Z877⟩,⟨(R Z1790 u43 43),(R Z5401 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2541 121),(R Z6874 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3808,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,Z4716,Z1077,Z1077⟩,⟨Z1925,Z5596,Z1925,Z1925⟩,⟨(R Z2769 u125 125),(R Z7192 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4138 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1277 121),(R Z5088 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2091 57),Z5824,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7596 u28 28),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4305 u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5220,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2344 u125 125),(R Z6495 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3422,Z7811,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z938,Z4562,Z938,Z938⟩,⟨(R u52 Z1826 52),Z5449,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R Z2610 u116 116),Z6900,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3866,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1121,(R Z4797 u90 90),Z1121,Z1121⟩,⟨Z1963,Z5653,Z1963,Z1963⟩,⟨Z2864,(R Z7310 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z557,(R Z4172 u84 84),Z557,Z557⟩,⟨(R Z1365 u28 28),(R Z5117 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2157 u46 46),Z5977,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u127 Z3245 127),(R (R Z7648 u28 28) u108 108),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4332,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),Z5285,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2422 u43 43) u63 63),(R Z6638 u108 108),(R (R Z2422 u43 43) u63 63),(R (R Z2422 u43 43) u63 63)⟩,Z3475⟩⟩,⟨⟨⟨Z162,Z3712,Z162,Z162⟩,⟨(R u52 Z977 52),Z4628,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1857,Z5484,Z1857,Z1857⟩,⟨(R Z2665 u123 123),(R Z6994 u28 28),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u1 Z398 1),(R Z3988 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),Z4847,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1993 7),Z5696,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R Z7448 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z595 u108 108),Z4227,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1445 u84 84),(R Z5146 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6074,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3322,(R Z7697 u95 95),Z3322,Z3322⟩⟩,⟨⟨(R Z782 u14 14),Z4391,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1729,(R Z5321 u90 90),Z1729,Z1729⟩,⟨(R u127 Z2443 127),Z6772,(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3534,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z788 78),Z4407,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1738,(R Z5338 u90 90),Z1738,Z1738⟩,⟨Z2461,Z6805,Z2461,Z2461⟩⟩,⟨⟨Z182,Z3729,Z182,Z182⟩,⟨(R u52 Z989 52),Z4643,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5492,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z7038,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4002,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z4863,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2010 71),Z5728,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z7482,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z615,Z4239,Z615,Z615⟩,⟨(R Z1470 u30 30),(R Z5153 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2255,Z6126,Z2255,Z2255⟩,⟨Z3331,Z7711,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3593,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z4464,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R Z5377 u90 90),Z1758,Z1758⟩,⟨Z2504,(R Z6841 u28 28),Z2504,Z2504⟩⟩,⟨⟨Z263,Z3760,Z263,Z263⟩,⟨Z1058,Z4680,Z1058,Z1058⟩,⟨Z1903,Z5544,Z1903,Z1903⟩,⟨(R Z2741 u54 54),(R Z7132 u28 28),(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u78 Z479 78),Z4043,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5067 u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2057,Z5774,Z2057,Z2057⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7572,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4276 u90 90),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1556,(R Z5188 u84 84),Z1556,Z1556⟩,⟨(R Z2318 u46 46),Z6374,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3382,(R Z7753 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z887,Z4528,Z887,Z887⟩,⟨(R u107 Z1805 107),(R Z5413 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2550 121),Z6888,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3830,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4762 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1947 u54 54),Z5610,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u126 Z2807 126),Z7241,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4148 u84 84),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5097 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 Z2115 121),Z5839,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3200 126),(R Z7623 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z701 78),Z4316,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1651,Z5248,Z1651,Z1651⟩,⟨(R u126 Z2380 126),Z6530,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3430,(R Z7833 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z958,Z4570,Z958,Z958⟩,⟨Z1831,Z5457,Z1831,Z1831⟩,⟨(R u52 Z2620 52),Z6951,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z338 7),Z3876,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1127,Z4816,Z1127,Z1127⟩,⟨Z1973,Z5666,Z1973,Z1973⟩,⟨(R Z2874 u120 120),(R Z7349 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z573,(R Z4191 u90 90),Z573,Z573⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z5127 u84 84),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R Z2183 u108 108),Z6006,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),Z7673,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u71 Z736 71),Z4351,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),Z5294,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2429,(R Z6674 u108 108),Z2429,Z2429⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3550,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u78 Z796 78),Z4422,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1743,(R Z5353 u90 90),Z1743,Z1743⟩,⟨(R (R Z2477 u46 46) u64 64),Z6817,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R Z191 u84 84),Z3737,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1025,Z4655,Z1025,Z1025⟩,⟨Z1874,Z5499,Z1874,Z1874⟩,⟨(R u56 (R u52 Z2677 52) 56),Z7052,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4010,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z4881,Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z5738,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2951 121),(R Z7502 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z625,(R Z4254 u90 90),Z625,Z625⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z5167 u84 84),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2259,Z6247,Z2259,Z2259⟩,⟨Z3351,(R Z7723 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3606,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z4485,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,(R Z5391 u90 90),Z1762,Z1762⟩,⟨(R u57 Z2509 57),(R Z6847 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z270,Z3775,Z270,Z270⟩,⟨Z1067,Z4688,Z1067,Z1067⟩,⟨Z1914,Z5564,Z1914,Z1914⟩,⟨Z2749,(R Z7144 u95 95),Z2749,Z2749⟩⟩,⟨⟨Z493,(R (R Z4126 u84 84) u90 90),Z493,Z493⟩,⟨Z1235,(R (R Z5078 u84 84) u90 90),Z1235,Z1235⟩,⟨(R Z2078 u72 72),Z5781,(R Z2078 u72 72),(R Z2078 u72 72)⟩,⟨(R u57 Z3022 57),(R (R Z7588 u28 28) u95 95),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4286 u90 90),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1578 u63 63),(R Z5206 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2323,(R Z6409 u28 28),Z2323,Z2323⟩,⟨Z3388,(R Z7762 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4536,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1819,Z5433,Z1819,Z1819⟩,⟨(R u52 Z2576 52),(R Z6892 u95 95),(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3854,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,Z4777,Z1105,Z1105⟩,⟨Z1951,Z5628,Z1951,Z1951⟩,⟨(R Z2821 u120 120),(R Z7252 u28 28),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z546,(R Z4160 u84 84),Z546,Z546⟩,⟨Z1352,(R Z5105 u84 84),Z1352,Z1352⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5853,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3204 126),Z7636,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z705,Z4323,Z705,Z705⟩,⟨(R Z1656 u95 95),Z5261,(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R u126 Z2388 126),(R Z6550 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z967 u84 84),Z4582,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u52 Z1835 52),Z5467,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2652,(R Z6972 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z342 7),Z3881,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),Z4824,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1977,Z5680,Z1977,Z1977⟩,⟨(R u56 (R u52 Z2897 52) 56),(R Z7401 u28 28),(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨Z578,Z4203,Z578,Z578⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z5132 u84 84),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R Z2188 u108 108),Z6029,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3302 126),(R (R Z7688 u28 28) u95 95),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z749 71),Z4364,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z5305,Z1706,Z1706⟩,⟨(R u107 Z2434 107),(R Z6722 u95 95),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z809 u72 72),Z4444,(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1750,(R Z5363 u90 90),Z1750,Z1750⟩,⟨Z2488,Z6822,Z2488,Z2488⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3750,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,Z4660,Z1038,Z1038⟩,⟨Z1888,Z5521,Z1888,Z1888⟩,⟨(R u52 Z2681 52),Z7084,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨Z456,Z4022,Z456,Z456⟩,⟨(R u56 Z1191 56),Z4889,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2023 71),Z5761,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z7521,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4260 u90 90),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 Z1530 126),(R Z5173 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2264 u43 43),Z6322,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3357,(R (R (R Z7737 u28 28) u95 95) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z4492,Z866,Z866⟩,⟨(R Z1787 u43 43),(R Z5397 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2525 57),(R Z6865 u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z292,Z3801,Z292,Z292⟩,⟨Z1074,Z4704,Z1074,Z1074⟩,⟨Z1922,Z5582,Z1922,Z1922⟩,⟨Z2761,Z7162,Z2761,Z2761⟩⟩,⟨⟨(R Z518 u43 43),(R Z4131 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u57 Z1248 57),(R (R Z5083 u84 84) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2082 u72 72) u120 120),Z5819,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),(R Z7592 u28 28),(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4295 u90 90),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5215,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2336,Z6469,Z2336,Z2336⟩,⟨Z3415,(R (R Z7787 u95 95) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4548,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1823,Z5444,Z1823,Z1823⟩,⟨Z2605,Z6896,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z329 71),Z3862,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,(R Z4792 u90 90),Z1114,Z1114⟩,⟨Z1955,Z5641,Z1955,Z1955⟩,⟨(R u56 Z2829 56),Z7278,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z551,(R Z4167 u84 84),Z551,Z551⟩,⟨Z1360,(R Z5111 u84 84),Z1360,Z1360⟩,⟨Z2136,Z5954,Z2136,Z2136⟩,⟨(R u126 Z3208 126),(R Z7645 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4329,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z5271,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z6586 u95 95) u108 108),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3707,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,Z4624,Z973,Z973⟩,⟨Z1845,Z5481,Z1845,Z1845⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6988 u108 108),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3980 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),Z4843,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),Z5689,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2937 57),Z7439,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z586,Z4216,Z586,Z586⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5138 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u107 Z2233 107),Z6046,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3318,(R Z7692 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z778,Z4382,Z778,Z778⟩,⟨Z1723,(R Z5317 u90 90),Z1723,Z1723⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z6754 u28 28),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4452,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1754,(R Z5371 u90 90),Z1754,Z1754⟩,⟨Z2500,Z6834,Z2500,Z2500⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3756,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,Z4668,Z1051,Z1051⟩,⟨Z1897,Z5526,Z1897,Z1897⟩,⟨(R u52 Z2686 52),(R Z7118 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u78 Z467 78),Z4034,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u56 Z1197 56),Z4899,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2042 56),Z5768,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7530 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z644,(R Z4271 u90 90),Z644,Z644⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5179 u84 84),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2295,Z6359,Z2295,Z2295⟩,⟨Z3375,(R Z7743 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3617,Z35,Z35⟩,⟨Z879,Z4506,Z879,Z879⟩,⟨(R Z1791 u43 43),(R Z5403 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2542 121),Z6884,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3809,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,(R Z4754 u84 84),Z1079,Z1079⟩,⟨Z1928,Z5598,Z1928,Z1928⟩,⟨(R Z2770 u125 125),Z7201,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z525,(R Z4140 u84 84),Z525,Z525⟩,⟨(R u121 Z1279 121),(R Z5090 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2093 57),Z5826,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7612,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4306 u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1643,Z5223,Z1643,Z1643⟩,⟨(R Z2345 u125 125),Z6506,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3424,(R Z7814 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z940,Z4563,Z940,Z940⟩,⟨Z1827,Z5450,Z1827,Z1827⟩,⟨Z2611,Z6920,Z2611,Z2611⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z3868,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨Z1123,Z4801,Z1123,Z1123⟩,⟨Z1965,Z5656,Z1965,Z1965⟩,⟨(R u127 Z2865 127),(R Z7322 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z559,(R Z4176 u84 84),Z559,Z559⟩,⟨Z1369,(R Z5121 u84 84),Z1369,Z1369⟩,⟨(R Z2159 u46 46),Z5986,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),(R Z7651 u28 28),(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4339,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z5288,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2423 u43 43),Z6653,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3488⟩⟩,⟨⟨⟨Z163,Z3713,Z163,Z163⟩,⟨(R u52 Z980 52),Z4631,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5486,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u56 (R u52 Z2667 52) 56),(R Z6995 u28 28),(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R u65 Z415 65),Z3990,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1149 7),Z4849,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1995 7),Z5700,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),(R (R Z7449 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z596 u108 108),Z4228,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5149 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6078,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨Z3323,(R (R Z7701 u95 95) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z783,Z4392,Z783,Z783⟩,⟨Z1730,(R Z5322 u90 90),Z1730,Z1730⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z6783 u28 28),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z790,Z4414,Z790,Z790⟩,⟨Z1739,(R Z5342 u90 90),Z1739,Z1739⟩,⟨Z2463,Z6807,Z2463,Z2463⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3732,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R Z991 u28 28),Z4644,(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5494,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u56 (R u52 Z2673 52) 56),Z7042,(R u56 (R u52 Z2673 52) 56),(R u56 (R u52 Z2673 52) 56)⟩⟩,⟨⟨(R u65 Z427 65),Z4004,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z4866,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2012 71),Z5730,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z7490,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z618,Z4246,Z618,Z618⟩,⟨(R Z1472 u30 30),(R Z5155 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2256,(R Z6130 u28 28),Z2256,Z2256⟩,⟨Z3335,Z7712,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3594,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),Z4472,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1759,(R Z5378 u90 90),Z1759,Z1759⟩,⟨(R Z2505 u108 108),(R Z6842 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z266,Z3761,Z266,Z266⟩,⟨Z1060,Z4685,Z1060,Z1060⟩,⟨Z1905,Z5549,Z1905,Z1905⟩,⟨(R Z2743 u54 54),(R (R Z7133 u28 28) u108 108),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨Z481,Z4044,Z481,Z481⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R Z5071 u84 84),(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨Z2058,Z5775,Z2058,Z2058⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7577,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4282 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1558,(R Z5198 u90 90),Z1558,Z1558⟩,⟨(R Z2319 u46 46),Z6378,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3384,(R Z7754 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,Z4531,Z897,Z897⟩,⟨(R u107 Z1808 107),Z5420,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2551 121),Z6889,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3833,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4763 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5611,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),Z7243,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4150 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1312 u28 28),(R Z5098 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u121 Z2117 121),Z5841,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3201 126),(R Z7633 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z702 78),Z4319,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1652,Z5251,Z1652,Z1652⟩,⟨(R u126 Z2382 126),(R Z6538 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3433,Z7836,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3675,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,Z4571,Z961,Z961⟩,⟨(R u52 Z1832 52),Z5462,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2623 52),(R Z6961 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z339 7),Z3877,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1128,Z4819,Z1128,Z1128⟩,⟨Z1974,Z5667,Z1974,Z1974⟩,⟨(R u56 (R u52 Z2884 52) 56),(R Z7357 u28 28),(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨Z574,(R Z4192 u90 90),Z574,Z574⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z5128 u84 84),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R Z2185 u108 108),Z6010,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7674 u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z740 71),Z4361,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z5296,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2430 127),Z6686,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3563,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z797 78),Z4424,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1744,(R Z5355 u90 90),Z1744,Z1744⟩,⟨(R (R Z2478 u46 46) u64 64),Z6818,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3738,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1028,Z4656,Z1028,Z1028⟩,⟨Z1876,Z5501,Z1876,Z1876⟩,⟨(R u56 (R u52 Z2678 52) 56),Z7057,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨Z436,Z4012,Z436,Z436⟩,⟨Z1184,Z4883,Z1184,Z1184⟩,⟨(R u71 Z2019 71),Z5741,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2952 121),Z7506,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4255 u90 90),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5168 u84 84),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2260,Z6271,Z2260,Z2260⟩,⟨Z3352,(R Z7729 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3609,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z4486,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,(R Z5392 u90 90),Z1763,Z1763⟩,⟨(R u57 Z2512 57),(R Z6849 u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z271 u14 14),Z3778,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1070,Z4695,Z1070,Z1070⟩,⟨Z1919,Z5570,Z1919,Z1919⟩,⟨Z2755,Z7151,Z2755,Z2755⟩⟩,⟨⟨Z514,(R (R Z4127 u84 84) u90 90),Z514,Z514⟩,⟨(R u57 Z1239 57),(R (R Z5080 u84 84) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2079 u72 72) u120 120),Z5784,(R (R Z2079 u72 72) u120 120),(R (R Z2079 u72 72) u120 120)⟩,⟨(R u57 Z3033 57),(R Z7589 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4287 u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1579 u63 63),Z5210,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2330,(R Z6410 u28 28),Z2330,Z2330⟩,⟨Z3390,(R Z7771 u95 95),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z913 u84 84),Z4539,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,Z5437,Z1820,Z1820⟩,⟨(R Z2585 u54 54),Z6893,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨(R u71 Z326 71),Z3859,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1106,Z4778,Z1106,Z1106⟩,⟨Z1952,Z5630,Z1952,Z1952⟩,⟨Z2825,(R (R Z7253 u28 28) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z547,(R Z4162 u84 84),Z547,Z547⟩,⟨Z1353,(R Z5107 u84 84),Z1353,Z1353⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5855,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3205 126),Z7637,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4325,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,Z5266,Z1659,Z1659⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6554 u28 28) u108 108),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z968 u84 84),Z4583,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1836,Z5468,Z1836,Z1836⟩,⟨Z2655,Z6976,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z343 7),(R Z3903 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z4836,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1981 7),Z5683,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),(R Z7413 u28 28),(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z580,Z4208,Z580,Z580⟩,⟨Z1426,(R Z5133 u84 84),Z1426,Z1426⟩,⟨(R u107 Z2226 107),Z6030,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3303 126),(R Z7689 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z754 u95 95),Z4371,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1712,Z5308,Z1712,Z1712⟩,⟨(R u127 Z2435 127),Z6723,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z4447,Z811,Z811⟩,⟨Z1751,(R Z5365 u90 90),Z1751,Z1751⟩,⟨Z2489,(R Z6829 u28 28),Z2489,Z2489⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3752,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,Z4665,Z1044,Z1044⟩,⟨Z1893,Z5522,Z1893,Z1893⟩,⟨(R u56 (R u52 Z2683 52) 56),(R Z7097 u28 28),(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨Z460,Z4024,Z460,Z460⟩,⟨Z1193,Z4890,Z1193,Z1193⟩,⟨Z2030,Z5762,Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R (R Z7522 u28 28) u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4263 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u126 Z1535 126),(R Z5174 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2266 u43 43),Z6326,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3359,(R (R Z7740 u28 28) u95 95),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z869,Z4494,Z869,Z869⟩,⟨Z1788,(R Z5398 u90 90),Z1788,Z1788⟩,⟨(R u121 Z2535 121),Z6868,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u78 Z293 78),Z3805,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1075,Z4714,Z1075,Z1075⟩,⟨Z1923,Z5588,Z1923,Z1923⟩,⟨(R Z2766 u125 125),Z7166,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4135 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u121 Z1274 121),(R (R Z5084 u84 84) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z5821,Z2083,Z2083⟩,⟨(R (R Z3120 u108 108) u123 123),(R (R Z7593 u28 28) u108 108),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u78 Z691 78),(R Z4299 u90 90),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5216,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2339,Z6473,Z2339,Z2339⟩,⟨Z3417,(R Z7790 u95 95),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,Z4559,Z917,Z917⟩,⟨(R u52 Z1824 52),Z5446,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2607 u116 116),(R Z6897 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3863,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1118,(R Z4793 u90 90),Z1118,Z1118⟩,⟨Z1957,Z5645,Z1957,Z1957⟩,⟨(R u127 Z2862 127),(R Z7283 u108 108),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z553,(R Z4168 u84 84),Z553,Z553⟩,⟨(R Z1363 u28 28),(R Z5113 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2140,Z5970,Z2140,Z2140⟩,⟨(R u126 Z3209 126),(R Z7646 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4330,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1675 1),Z5273,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2401,Z6630,Z2401,Z2401⟩,Z3471⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨(R u52 Z974 52),Z4626,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1848,Z5482,Z1848,Z1848⟩,⟨(R (R Z2663 u116 116) u123 123),(R (R Z6992 u28 28) u95 95),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u1 Z392 1),Z3984,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1145 7),Z4844,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),Z5691,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2938 57),(R Z7440 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z589,Z4223,Z589,Z589⟩,⟨(R Z1443 u90 90),(R Z5141 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6053,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨Z3319,(R (R Z7693 u28 28) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z779 u14 14),Z4383,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1724,(R Z5319 u90 90),Z1724,Z1724⟩,⟨(R u107 Z2440 107),(R Z6755 u95 95),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4455,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R Z5374 u90 90),Z1755,Z1755⟩,⟨(R Z2501 u108 108),(R Z6835 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3757,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1053,Z4675,Z1053,Z1053⟩,⟨Z1899,Z5528,Z1899,Z1899⟩,⟨Z2719,(R Z7119 u95 95),Z2719,Z2719⟩⟩,⟨⟨Z470,Z4036,Z470,Z470⟩,⟨(R u56 Z1200 56),(R Z5059 u84 84),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u56 Z2044 56),Z5769,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7567,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z651,(R Z4272 u90 90),Z651,Z651⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5181 u84 84),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2310,(R Z6362 u28 28),Z2310,Z2310⟩,⟨Z3376,(R Z7747 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z881,Z4507,Z881,Z881⟩,⟨(R u107 Z1793 107),(R Z5404 u90 90),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2544 121),Z6885,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3823,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1082,(R Z4756 u84 84),Z1082,Z1082⟩,⟨Z1931,Z5601,Z1931,Z1931⟩,⟨(R Z2771 u125 125),(R Z7217 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4142 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 Z1280 121),(R Z5092 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),Z5830,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7613,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4307 u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1646,Z5233,Z1646,Z1646⟩,⟨(R Z2346 u125 125),Z6510,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3425,Z7822,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z942,Z4564,Z942,Z942⟩,⟨(R u52 Z1828 52),Z5452,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2612 u116 116),Z6926,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3873,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1124,Z4807,Z1124,Z1124⟩,⟨Z1966,Z5661,Z1966,Z1966⟩,⟨(R u127 Z2866 127),Z7325,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z561,(R Z4182 u84 84),Z561,Z561⟩,⟨Z1370,(R Z5122 u84 84),Z1370,Z1370⟩,⟨(R Z2161 u46 46),(R Z5994 u95 95),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R Z7654 u95 95),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4340,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),Z5290,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2426 u43 43) u63 63),Z6654,(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3491⟩⟩,⟨⟨⟨Z164,Z3715,Z164,Z164⟩,⟨Z982,Z4635,Z982,Z982⟩,⟨(R Z1866 u108 108),Z5488,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u52 Z2668 52),(R Z6996 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u65 Z418 65),Z3992,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z4857,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1996 7),Z5703,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2942 57),(R Z7453 u95 95),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z597 u108 108),Z4231,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1447,(R Z5150 u84 84),Z1447,Z1447⟩,⟨(R (R u107 Z2241 107) u123 123),Z6082,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3325,(R Z7704 u95 95),Z3325,Z3325⟩⟩,⟨⟨(R Z784 u14 14),Z4396,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1734,(R Z5323 u90 90),Z1734,Z1734⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6793,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3530⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37498 ok37498)
