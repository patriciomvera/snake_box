import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s27808 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053952273028038728) (lf 90117) (lf 90117)) (node (lf 55528894308389) (lf 136352327729216) (lf 55528894308389) (lf 55528894308389)) (node (lf 12249052438445024641036) (lf 7305586274501646270484) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 2040055)) (node (node (lf 1400971) (lf 819749693805658152) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 128658162139236) (lf 1433647) (lf 1433647)) (node (lf 1108007568620961942) (lf 7969903249436533407766) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3293455)) (node (node (lf 1220629) (lf 1116987273641361452) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 134702523695130) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9371954918371161129118) (lf 891803990382477350) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3162439)) (node (node (lf 14832328845) (lf 15033172020) (lf 14832328845) (lf 14832328845)) (node (lf 15235375299) (lf 1103492972668338246) (lf 15235375299) (lf 15235375299)) (lf 61030211084363) (lf 3449251))) (node (node (node (lf 1138823) (lf 16644104312) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 119860189937736) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731143) (lf 747678909386244116) (lf 7449731143) (lf 7449731143)) (lf 1121531563521802424)) (node (node (lf 385041) (lf 125351036878888) (lf 385041) (lf 385041)) (node (lf 35737416622121) (lf 9150639022727563657306) (lf 35737416622121) (lf 35737416622121)) (node (lf 1117015867454455960) (lf 882806692369694746) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3178785)) (node (node (lf 100615985504407) (lf 8412634126500250615852) (lf 100615985504407) (lf 100615985504407)) (node (lf 12752076954) (lf 1103489671851704356) (lf 12752076954) (lf 12752076954)) (node (lf 15101272225) (lf 8191327237512327004198) (lf 15101272225) (lf 15101272225)) (lf 3342675)) (node (node (lf 4228112411) (lf 1035953265466703924) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 666609713886167052) (lf 1630279) (lf 1630279)) (lf 7315693613) (lf 3441023))) (node (node (node (lf 1409392645) (lf 774702702281457688) (lf 1409392645) (lf 1409392645)) (node (lf 3288670247) (lf 125358016593996) (lf 3288670247) (lf 3288670247)) (node (lf 1843401) (lf 7969903248337021779988) (lf 1843401) (lf 1843401)) (lf 17114775774)) (node (node (lf 1433735) (lf 13690830888) (lf 1433735) (lf 1433735)) (node (lf 1466531) (lf 1103466580496564236) (lf 1466531) (lf 1466531)) (node (lf 999920078253801626) (lf 882793492458635296) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309867)) (node (node (lf 5972893717) (lf 8412724198492798189612) (lf 5972893717) (lf 5972893717)) (node (lf 140200686117023) (lf 855777395943653418) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 972885277557686320) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 1318945) (lf 8633995060882726027318) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 720652909414711308) (lf 4899528773) (lf 4899528773)) (lf 974899) (lf 109960223064104))) (node (node (node (lf 2751668229) (lf 8265042148516679974936) (lf 2751668229) (lf 2751668229)) (node (lf 1417261) (lf 9371972922318135263308) (lf 1417261) (lf 1417261)) (node (lf 16577716441) (lf 7305658333195195957270) (lf 16577716441) (lf 16577716441)) (lf 3547567)) (node (node (lf 1204243) (lf 1026943867054456872) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 1103490770289606676) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701855) (lf 101166076002340) (lf 69825498701855) (lf 69825498701855)) (lf 3359031)) (node (node (lf 972878685320454294) (lf 12885426228) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 106115624272032) (lf 8255291440) (lf 106115624272032) (lf 106115624272032)) (node (lf 15504007335) (lf 107764488454212) (lf 15504007335) (lf 15504007335)) (lf 3162479)) (node (node (lf 2886000675) (lf 8634103147273783115830) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 882782497342357516) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1728691) (lf 900819990092513334)))) (node (node (node (node (lf 155659) (lf 1144026463994478603) (lf 155659) (lf 155659)) (node (lf 88253503491431971867082756) (lf 8486484164185122619456) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14832738507) (lf 693635709696950292) (lf 14832738507) (lf 14832738507)) (lf 17114783927)) (node (node (lf 9887797105876965343236) (lf 11543085096) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449485359) (lf 136354877866086) (lf 7449485359) (lf 7449485359)) (node (lf 53332287234073) (lf 6051252716781923729434) (lf 53332287234073) (lf 53332287234073)) (lf 3227925)) (node (node (lf 1243022086067363844) (lf 8412535047308448284716) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 136902151184537) (lf 134700912214048) (lf 136902151184537) (lf 136902151184537)) (node (lf 53332690018337) (lf 882806693175001126) (lf 53332690018337) (lf 53332690018337)) (lf 3293511)) (node (node (lf 14832279693) (lf 16643981364) (lf 14832279693) (lf 14832279693)) (node (lf 55530505183301) (lf 1103500669518282826) (lf 55530505183301) (lf 55530505183301)) (lf 109412288167125515646877738) (lf 3187075))) (node (node (node (lf 1204363) (lf 17046683659) (lf 1204363) (lf 1204363)) (node (lf 10847144907794660253730) (lf 128656283091016) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1827023) (lf 855785094202769428) (lf 1827023) (lf 1827023)) (lf 1007725)) (node (node (lf 647199) (lf 139646432870440) (lf 647199) (lf 647199)) (node (lf 91880723694654925561987088) (lf 9150612004428334268512) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232909840411) (lf 7453340374375221149722) (lf 52232909840411) (lf 52232909840411)) (lf 3178789)) (node (node (lf 12282159251) (lf 9371864818334892130348) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956087) (lf 1103475378334548006) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181475939) (lf 909828291207708714) (lf 7181475939) (lf 7181475939)) (lf 3391835)) (node (node (lf 6375858207) (lf 1144040757645852724) (lf 6375858207) (lf 6375858207)) (node (lf 12027736546106405347394) (lf 7305577262904345001996) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 69826438324303) (lf 819738704125280280))) (node (node (node (lf 4630683653) (lf 819738698689445912) (lf 4630683653) (lf 4630683653)) (node (lf 10994466657705893576714) (lf 139651667968076) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1728595) (lf 8191048005539336503318) (lf 1728595) (lf 1728595)) (lf 140204243140798)) (node (node (lf 1695919) (lf 1117004865827602472) (lf 1695919) (lf 1695919)) (node (lf 1387172460461703188) (lf 134699570036748) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869901) (lf 972878685319921696) (lf 6241869901) (lf 6241869901)) (lf 3457325)) (node (node (lf 119307280507029) (lf 9371972904725949218860) (lf 119307280507029) (lf 119307280507029)) (node (lf 17114325167) (lf 134701583810602) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076771388835266596) (lf 972888576092618800) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457381)) (node (node (lf 87046201075363972919787536) (lf 123157516910646) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490512069) (lf 738667307924226060) (lf 13490512069) (lf 13490512069)) (lf 811059) (lf 125351036780555))) (node (node (node (lf 4899282969) (lf 9150485864056349065240) (lf 4899282969) (lf 4899282969)) (node (lf 26941055082509) (lf 123159932829786) (lf 26941055082509) (lf 26941055082509)) (node (lf 16577667223) (lf 972859988790083606) (lf 16577667223) (lf 16577667223)) (lf 3227913)) (node (node (lf 5570207763) (lf 1117018059967332392) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 1103473178237517846) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321435) (lf 855785095276511268) (lf 15101321435) (lf 15101321435)) (lf 3522871)) (node (node (lf 1270064574753816586) (lf 918844280247222324) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4765294659) (lf 134704671424600) (lf 4765294659) (lf 4765294659)) (node (lf 1108012517094375590) (lf 108864000081990) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3285391)) (node (node (lf 15235063971) (lf 109964048269376) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 972878683977744396) (lf 120410282221763) (lf 120410282221763)) (lf 958565) (lf 1116992772475125814)))) (node (node (node (node (lf 548883) (lf 15033171979) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 9371972915721065496640) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758931085) (lf 7305631310497920057364) (lf 13758931085) (lf 13758931085)) (lf 2039929)) (node (node (lf 13758505101) (lf 1053936877918584872) (lf 13758505101) (lf 13758505101)) (node (lf 4228243495) (lf 139654620758136) (lf 4228243495) (lf 4228243495)) (node (lf 1549304248486395928) (lf 7969732114849716273178) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3227927)) (node (node (lf 1237015) (lf 7527172396562072010796) (lf 1237015) (lf 1237015)) (node (lf 136351858475160) (lf 1103500666699710496) (lf 136351858475160) (lf 136351858475160)) (node (lf 1585320401457348640) (lf 999900283486847014) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3162443)) (node (node (lf 120956615032972) (lf 1053962166686400564) (lf 120956615032972) (lf 120956615032972)) (node (lf 11953940559313576148996) (lf 134704670818392) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 15772434602) (lf 3416479))) (node (node (node (lf 1597587) (lf 1117019160485757030) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 8412697192288196706376) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695949) (lf 999900282278887444) (lf 1695949) (lf 1695949)) (lf 1999068)) (node (node (lf 1187975) (lf 1026920777309929512) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 9371999954911015813216) (lf 1466419) (lf 1466419)) (node (lf 104576584816600607743361050) (lf 738678303040503840) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3227943)) (node (node (lf 18143619768341) (lf 126455380754476) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953575607) (lf 101166210834470) (lf 12953575607) (lf 12953575607)) (node (lf 15369789635) (lf 108863999754288) (lf 15369789635) (lf 15369789635)) (lf 3162463)) (node (node (lf 14966595743) (lf 8043645207327418089526) (lf 14966595743) (lf 14966595743)) (node (lf 13893181639) (lf 666609718046916620) (lf 13893181639) (lf 13893181639)) (lf 13503516619794991923246) (lf 10201653272))) (node (node (node (lf 13221601413) (lf 7527091320773662916632) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 9371927886321861476428) (lf 11745468587) (lf 11745468587)) (node (lf 1728707) (lf 7969714098252183502870) (lf 1728707) (lf 1728707)) (lf 3227907)) (node (node (lf 2214731789) (lf 15301640232) (lf 2214731789) (lf 2214731789)) (node (lf 30239992635415) (lf 1103503963892465676) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810651) (lf 8191237162221244547104) (lf 1810651) (lf 1810651)) (lf 3244337)) (node (node (lf 101715631349909) (lf 918834384642424884) (lf 101715631349909) (lf 101715631349909)) (node (lf 9371810785588483047582) (lf 104461859536944) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369543845) (lf 891817192172601406) (lf 15369543845) (lf 15369543845)) (lf 3408231)) (node (node (lf 12953329817) (lf 136351656640566) (lf 12953329817) (lf 12953329817)) (node (lf 14564270279) (lf 7305658327697637818380) (lf 14564270279) (lf 14564270279)) (lf 2007267) (lf 139646432772107))) (node (node (node (lf 1188989886728962064) (lf 123155503644696) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 11068532857727317475340) (lf 136354072559706) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16577716423) (lf 891813891356016662) (lf 16577716423) (lf 16577716423)) (lf 3178765)) (node (node (lf 10134659219) (lf 819749693805723692) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 134702523662358) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101321375) (lf 101166076510244) (lf 15101321375) (lf 15101321375)) (lf 3375425)) (node (node (lf 1269907) (lf 1053952271081603124) (lf 1269907) (lf 1269907)) (node (lf 13356277955) (lf 1103489673596534846) (lf 13356277955) (lf 13356277955)) (node (lf 2040039) (lf 118759604731992) (lf 2040039) (lf 2040039)) (lf 3359091)) (node (node (lf 12013887651) (lf 8265060184905422045248) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 909804097925365772) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2023543) (lf 12885426187)))) (node (node (node (node (lf 1138821) (lf 15436177510) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 8412634141893413404744) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 7969732111551181389844) (lf 5302214727) (lf 5302214727)) (lf 206716307144792)) (node (node (lf 13758734477) (lf 105557411659816) (lf 13758734477) (lf 13758734477)) (node (lf 12819226795) (lf 8634103167064992415834) (lf 12819226795) (lf 12819226795)) (node (lf 16711885001) (lf 101165404913690) (lf 16711885001) (lf 16711885001)) (lf 3162395)) (node (node (lf 1252030385236410391) (lf 8633977040986658373676) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819194011) (lf 1103475378200330276) (lf 12819194011) (lf 12819194011)) (node (lf 15101321433) (lf 7969876236634862157862) (lf 15101321433) (lf 15101321433)) (lf 3375437)) (node (node (lf 2214846487) (lf 1035951066443415604) (lf 2214846487) (lf 2214846487)) (node (lf 8412634141899923931268) (lf 5903624713299868942348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315742821) (lf 3539325))) (node (node (node (lf 106501) (lf 819738698689347608) (lf 106501) (lf 106501)) (node (lf 1035927981531652230) (lf 9150639012831959007304) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679561) (lf 8191237155624174780436) (lf 1679561) (lf 1679561)) (lf 14093884496544902529086)) (node (node (lf 1302667) (lf 1116998268757737512) (lf 1302667) (lf 1302667)) (node (lf 3691405331) (lf 9150639029324633423974) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066955) (lf 7231871362397781671968) (lf 122610245066955) (lf 122610245066955)) (lf 3457321)) (node (node (lf 48930482233367) (lf 8412697176895033917484) (lf 48930482233367) (lf 48930482233367)) (node (lf 106115691372719) (lf 1103500667102363686) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 12348932144) (lf 15504007331) (lf 15504007331)) (lf 3375457)) (node (node (lf 12819095703) (lf 8633977046484216512566) (lf 12819095703) (lf 12819095703)) (node (lf 15503843527) (lf 7453178237092054122508) (lf 15503843527) (lf 15503843527)) (lf 958547) (lf 94560953106443))) (node (node (node (lf 882795696851353733) (lf 105563317338136) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11745452195) (lf 9371954907919625748556) (lf 11745452195) (lf 11745452195)) (node (lf 14967054547) (lf 828752501456273430) (lf 14967054547) (lf 14967054547)) (lf 3318163)) (node (node (lf 3288604689) (lf 17046683688) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 1103473178103300116) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 828753601907441700) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 828750302635278484) (lf 1053942375476805684) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 175926223028256) (lf 134704670638128) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 891820490707484740) (lf 61029808136231) (lf 61029808136231)) (lf 3359083)) (node (node (lf 8265006124671624741008) (lf 8634058111277509328950) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1777865) (lf 7453250294686092181516) (lf 1777865) (lf 1777865)) (lf 2023635) (lf 109960223064116))) (node (node (node (lf 352267) (lf 136349643374616) (lf 352267) (lf 352267)) (node (lf 95119165653132) (lf 128657893703776) (lf 95119165653132) (lf 95119165653132)) (node (lf 1108007568621060294) (lf 7969876227838769135638) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3162383)) (node (node (lf 10403111059) (lf 981879282806980652) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 1103503964563554326) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967070879) (lf 7969885242734605287460) (lf 14967070879) (lf 14967070879)) (lf 3547567)) (node (node (lf 10805797005) (lf 1053954470104891444) (lf 10805797005) (lf 10805797005)) (node (lf 13624729795) (lf 1103492972534120516) (lf 13624729795) (lf 13624729795)) (node (lf 16711983305) (lf 8191327254005001420868) (lf 16711983305) (lf 16711983305)) (lf 3252619)) (node (node (lf 29140078338083) (lf 123158187999296) (lf 29140078338083) (lf 29140078338083)) (node (lf 8634058124478159274122) (lf 6124994653782087483412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 8523800679) (lf 981894678989979720))))) (node (node (node (node (node (lf 155653) (lf 1117002667811340360) (lf 155653) (lf 155653)) (node (lf 55528088969221) (lf 139650862661696) (lf 55528088969221) (lf 55528088969221)) (node (lf 12249124504285601153036) (lf 7453160227091591118868) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16712130743)) (node (node (lf 1663115) (lf 864785690750451752) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 136354743648356) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568218308758) (lf 909809595483504662) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3326223)) (node (node (lf 29138736029715) (lf 1144008871808237612) (lf 29138736029715) (lf 29138736029715)) (node (lf 106115288719513) (lf 1103492969715548186) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843297) (lf 972868784883105830) (lf 1843297) (lf 1843297)) (lf 3211591)) (node (node (lf 10805747853) (lf 15301640244) (lf 10805747853) (lf 10805747853)) (node (lf 8338874188302428700867) (lf 1103500669249847366) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61030076604459) (lf 3473785))) (node (node (node (lf 1204359) (lf 16643981323) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 123158724870216) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449862223) (lf 101165002260500) (lf 7449862223) (lf 7449862223)) (lf 1040507)) (node (node (lf 253963) (lf 126450682724392) (lf 253963) (lf 253963)) (node (lf 35737416605737) (lf 9371999951612480929882) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 891813891624452122) (lf 1794139) (lf 1794139)) (lf 3211553)) (node (node (lf 10671562903) (lf 8486421102795223040044) (lf 10671562903) (lf 10671562903)) (node (lf 11946770586) (lf 1103490771363348516) (lf 11946770586) (lf 11946770586)) (node (lf 1013431976714764448) (lf 972868786359828518) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3211609)) (node (node (lf 6375596059) (lf 1053967664244621364) (lf 6375596059) (lf 6375596059)) (node (lf 56629748359235) (lf 828743704692031500) (lf 56629748359235) (lf 56629748359235)) (lf 7315497005) (lf 3506559))) (node (node (node (lf 2483134469) (lf 7379472332187444281368) (lf 2483134469) (lf 2483134469)) (node (lf 3288670245) (lf 126457528238156) (lf 3288670245) (lf 3288670245)) (node (lf 1646737) (lf 8191327227616722354196) (lf 1646737) (lf 1646737)) (lf 17114775742)) (node (node (lf 1695879) (lf 981896874993221672) (lf 1695879) (lf 1695879)) (node (lf 1466515) (lf 1103472078054785036) (lf 1466515) (lf 1466515)) (node (lf 990912328639266970) (lf 891800691847594016) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326251)) (node (node (lf 5972959257) (lf 8634085127377715462188) (lf 5972959257) (lf 5972959257)) (node (lf 12819292335) (lf 1103489672254357546) (lf 12819292335) (lf 12819292335)) (node (lf 13134604257418382426180) (lf 999906875724562480) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3375461)) (node (node (lf 53330676293657) (lf 9150503894947532996662) (lf 53330676293657) (lf 53330676293657)) (node (lf 5973286983) (lf 828750301761896460) (lf 5973286983) (lf 5973286983)) (lf 1007715) (lf 1105960))) (node (node (node (lf 4899151877) (lf 8412616101106624823320) (lf 4899151877) (lf 4899151877)) (node (lf 26941055131685) (lf 9371981929517390020684) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967054487) (lf 7969741119849947774998) (lf 14967054487) (lf 14967054487)) (lf 3383707)) (node (node (lf 1543675923) (lf 1053965465221333032) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 1103500665894404116) (lf 105015777091751) (lf 105015777091751)) (node (lf 12913153249393756454942) (lf 882795691481890852) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3408183)) (node (node (lf 972878685320454292) (lf 981890277923356724) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 12953567392) (lf 134703329247300) (lf 12953567392) (lf 12953567392)) (node (lf 16577781959) (lf 909835988728627270) (lf 16577781959) (lf 16577781959)) (lf 3211631)) (node (node (lf 11208532131) (lf 9371972910223507357750) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 882806691430170636) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1108019663920054450) (lf 12214919222)))) (node (node (node (node (lf 286731) (lf 14630838362) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 8634058116775067467840) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758980237) (lf 7453178241490100633620) (lf 13758980237) (lf 13758980237)) (lf 2023655)) (node (node (lf 81000834017446539126980612) (lf 981879282806915112) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 139653412798566) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769369) (lf 7453205266386399789082) (lf 66526963769369) (lf 66526963769369)) (lf 3277077)) (node (node (lf 10268876947) (lf 7527136367765052981292) (lf 10268876947) (lf 10268876947)) (node (lf 105565532897432) (lf 134702523744288) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332555800609) (lf 891813892429758502) (lf 53332555800609) (lf 53332555800609)) (lf 3342663)) (node (node (lf 87971266199692) (lf 17046683700) (lf 87971266199692) (lf 87971266199692)) (node (lf 42336097181701) (lf 1103503968053215306) (lf 42336097181701) (lf 42336097181701)) (lf 109412288176132714901618730) (lf 3219847))) (node (node (node (lf 1335435) (lf 1053965467436007520) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109426215) (lf 136352864600136) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 13893198023) (lf 882806691967041556) (lf 13893198023) (lf 13893198023)) (lf 893021)) (node (node (lf 647215) (lf 12214255656) (lf 647215) (lf 647215)) (node (lf 11215841098488869093392) (lf 9371972933313251541088) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 104576584825608357357961290) (lf 8191264180520473935898) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195173)) (node (node (lf 12282224791) (lf 119858310889516) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956063) (lf 134701314867238) (lf 69823350956063) (lf 69823350956063)) (node (lf 6778806339) (lf 7969849217236121141290) (lf 6778806339) (lf 6778806339)) (lf 3440987)) (node (node (lf 10805829787) (lf 1144042956669141044) (lf 10805829787) (lf 10805829787)) (node (lf 1468229558448218178) (lf 7453151215494289850380) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 69826438291535) (lf 864774700399067160))) (node (node (node (lf 4630814725) (lf 10200973336) (lf 4630814725) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 8412697194487219961932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107586627) (lf 6051252714582900473878) (lf 6107586627) (lf 6107586627)) (lf 3162371)) (node (node (lf 7600842271574581133446) (lf 1144026463994478632) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11363716796102272647188) (lf 134702523580428) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321741) (lf 999900283084193824) (lf 6510321741) (lf 6510321741)) (lf 3522861)) (node (node (lf 101715631349911) (lf 9150638997438796218412) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114325151) (lf 12348989488) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418382180388) (lf 999917870841004080) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3506533)) (node (node (lf 10805829785) (lf 125356540198966) (lf 10805829785) (lf 10805829785)) (node (lf 13490512069) (lf 7453223273088327909388) (lf 13490512069) (lf 13490512069)) (lf 679987) (lf 128652189450280))) (node (node (node (lf 1188972293469110276) (lf 9371846792941266337816) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 59926672416805) (lf 125358956118106) (lf 59926672416805) (lf 59926672416805)) (node (lf 14967005383) (lf 999881586956959766) (lf 14967005383) (lf 14967005383)) (lf 3260681)) (node (node (lf 1812127763) (lf 1144039658134208552) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 765694408279801878) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862875) (lf 882806693040783396) (lf 140202833862875) (lf 140202833862875)) (lf 3162431)) (node (node (lf 10404368998033136959498) (lf 13422362676) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033730115) (lf 134705074077790) (lf 5033730115) (lf 5033730115)) (node (lf 1892581) (lf 972888582535184458) (lf 1892581) (lf 1892581)) (lf 3309935)) (node (node (lf 11476983971) (lf 8043681241621995257920) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 999900281742016524) (lf 129206375243971) (lf 129206375243971)) (lf 958517) (lf 1144014369366392843)))) (node (node (node (node (lf 548899) (lf 15033524320) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 112163608428616) (lf 94569074278532) (lf 94569074278532)) (node (lf 14832738445) (lf 7969714097152671875092) (lf 14832738445) (lf 14832738445)) (lf 1693419988264583256)) (node (node (lf 112711552868493) (lf 1116987273641295912) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 9150593986731289870426) (lf 7449468967) (lf 7449468967)) (node (lf 15101272265) (lf 828753601236353050) (lf 15101272265) (lf 15101272265)) (lf 3277079)) (node (node (lf 30238650343447) (lf 109962706092076) (lf 30238650343447) (lf 30238650343447)) (node (lf 1116998273120780440) (lf 1103503965234642976) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1585320401457315872) (lf 101166210727974) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195211)) (node (node (lf 120957017686156) (lf 1117012562409111604) (lf 120957017686156) (lf 120957017686156)) (node (lf 125907840311429) (lf 134705073471582) (lf 125907840311429) (lf 125907840311429)) (lf 15772237994) (lf 3441021))) (node (node (node (lf 1597603) (lf 1144042956669141003) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 8634058121173113978952) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1695945) (lf 101165002768404) (lf 1695945) (lf 1695945)) (lf 2089087)) (node (node (lf 1302673) (lf 1116992771199516712) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 9371981942711529554020) (lf 3691421747) (lf 3691421747)) (node (lf 122610379350219) (lf 7969732118148251156512) (lf 122610379350219) (lf 122610379350219)) (lf 3260711)) (node (node (lf 1677910037) (lf 128654404042796) (lf 1677910037) (lf 1677910037)) (node (lf 12953575599) (lf 1103489671985922086) (lf 12953575599) (lf 12953575599)) (node (lf 15369789603) (lf 111063023042608) (lf 15369789603) (lf 15369789603)) (lf 3277151)) (node (node (lf 10671579287) (lf 7527172402059630149686) (lf 10671579287) (lf 10671579287)) (node (lf 15503794375) (lf 6272568601973985820684) (lf 15503794375) (lf 15503794375)) (lf 13503584176538449985582) (lf 981868290710913048))) (node (node (node (lf 11074183301) (lf 100065759117336) (lf 11074183301) (lf 11074183301)) (node (lf 11611234467) (lf 8412724216084984234060) (lf 11611234467) (lf 11611234467)) (node (lf 1728659) (lf 8191075027137100775446) (lf 1728659) (lf 1728659)) (lf 3252619)) (node (node (lf 3288473613) (lf 15435874344) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1103464382010146836) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305037) (lf 882793495277371424) (lf 15101305037) (lf 15101305037)) (lf 3309873)) (node (node (lf 119307817394325) (lf 12214255668) (lf 119307817394325) (lf 119307817394325)) (node (lf 1581121) (lf 134703328297008) (lf 1581121) (lf 1581121)) (node (lf 1099004218327990436) (lf 972881985465417790) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424615)) (node (node (lf 15100813465) (lf 139650191573046) (lf 15100813465) (lf 15100813465)) (node (lf 14564270277) (lf 7453232280287582666764) (lf 14564270277) (lf 14564270277)) (lf 2007251) (lf 900814492534374444))) (node (node (node (lf 1138699) (lf 125354526933016) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786243596) (lf 139652607492186) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966907031) (lf 972878684648833046) (lf 14966907031) (lf 14966907031)) (lf 3195149)) (node (node (lf 10403094675) (lf 864785690750517292) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 1103489670912180246) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202833862815) (lf 7969849213937586257956) (lf 140202833862815) (lf 140202833862815)) (lf 3408193)) (node (node (lf 14698111123) (lf 13690830900) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 1103500668712976446) (lf 13624713411) (lf 13624713411)) (node (lf 1892553) (lf 7969885257028256448574) (lf 1892553) (lf 1892553)) (lf 3391859)) (node (node (lf 15235113123) (lf 8412634137495366893632) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 5682272796012252938260) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8523817079) (lf 12886040640)))) (node (node (node (node (lf 1204357) (lf 15704580202) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 8486421118188385828936) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 828753600833699860) (lf 6375989323) (lf 6375989323)) (lf 16712130777)) (node (node (lf 7527046280383705464964) (lf 426024) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 9150612001129799385178) (lf 12819226791) (lf 12819226791)) (node (lf 14564270233) (lf 909811792090628122) (lf 14564270233) (lf 14564270233)) (lf 3195163)) (node (node (lf 1252030385236402194) (lf 112161729380396) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 12013887643) (lf 134701180649508) (lf 12013887643) (lf 12013887643)) (node (lf 15101321377) (lf 882796793812254758) (lf 15101321377) (lf 15101321377)) (lf 3457357)) (node (node (lf 4228128799) (lf 1053965465221333044) (lf 4228128799) (lf 4228128799)) (node (lf 1026930679425286276) (lf 6051198665889813790732) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7315742797) (lf 3359103))) (node (node (node (lf 172037) (lf 900803493189976088) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 9371999941716876279880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758963857) (lf 7453376399873705295892) (lf 13758963857) (lf 13758963857)) (lf 14093884496544902398014)) (node (node (lf 1433739) (lf 13422362664) (lf 1433739) (lf 1433739)) (node (lf 1499315) (lf 9372063010803357253738) (lf 1499315) (lf 1499315)) (node (lf 122610245001371) (lf 7305658338692754096160) (lf 122610245001371) (lf 122610245001371)) (lf 3522857)) (node (node (lf 5972893719) (lf 8486484153190006341676) (lf 5972893719) (lf 5972893719)) (node (lf 106115691372703) (lf 1103503965637296166) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442819) (lf 972881979022753840) (lf 15772442819) (lf 15772442819)) (lf 3408225)) (node (node (lf 14966579351) (lf 112162400469046) (lf 14966579351) (lf 14966579351)) (node (lf 8486430125394151096454) (lf 6051252709085342334988) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1007735) (lf 3489988619))) (node (node (node (lf 1237127) (lf 7527172385566955733016) (lf 1237127) (lf 1237127)) (node (lf 15772016811) (lf 8486529206778466173004) (lf 15772016811) (lf 15772016811)) (node (lf 14564352199) (lf 7969732112650693017622) (lf 14564352199) (lf 14564352199)) (lf 3326211)) (node (node (lf 10805715085) (lf 1026940568519524392) (lf 10805715085) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 134700106907668) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690034767) (lf 7305658340891777351716) (lf 53332690034767) (lf 53332690034767)) (lf 3473717)) (node (node (lf 972865490711134356) (lf 1116992771199516724) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 175926222913568) (lf 118755510911024) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219110) (lf 909834889216999492) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391851)) (node (node (lf 1335331) (lf 9150566945342316298294) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 7969759128750899150860) (lf 1663051) (lf 1663051)) (lf 2023603) (lf 1105972))) (node (node (node (lf 614411) (lf 139648178307096) (lf 614411) (lf 614411)) (node (lf 11611226252) (lf 136354475212896) (lf 11611226252) (lf 11611226252)) (node (lf 999917878626533526) (lf 7969885235038023893014) (lf 999917878626533526) (lf 999917878626533526)) (lf 3211535)) (node (node (lf 12013723795) (lf 1008900880973856812) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 134700241633302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699612367) (lf 828755801064947750) (lf 140202699612367) (lf 140202699612367)) (lf 3178821)) (node (node (lf 14832378011) (lf 1117004865827602484) (lf 14832378011) (lf 14832378011)) (node (lf 14161600707) (lf 1103500669115629636) (lf 14161600707) (lf 14161600707)) (node (lf 2040009) (lf 972885279034245188) (lf 2040009) (lf 2040009)) (lf 3375481)) (node (node (lf 55528894275619) (lf 125357211287616) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 675621311187435540) (lf 1679437) (lf 1679437)) (lf 8523800631) (lf 1008916276754251848))))) (node (node (node (node (node (lf 286725) (lf 1144024265575612488) (lf 286725) (lf 286725)) (node (lf 29140078338053) (lf 8265123235300205346880) (lf 29140078338053) (lf 29140078338053)) (node (lf 100344827939107644646129676) (lf 7969669061156398088212) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17114783975)) (node (node (lf 1155085) (lf 900814488306286632) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 139653278580836) (lf 3288719399) (lf 3288719399)) (node (lf 1777753) (lf 8191327228716233981974) (lf 1777753) (lf 1777753)) (lf 3178773)) (node (node (lf 10182836929063844724740) (lf 7527091331768779194412) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136902151184567) (lf 84670650630170) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690051161) (lf 91266847473702) (lf 53332690051161) (lf 53332690051161)) (lf 3227975)) (node (node (lf 14832378005) (lf 15435874356) (lf 14832378005) (lf 14832378005)) (node (lf 1613893) (lf 1103503967784779846) (lf 1613893) (lf 1613893)) (lf 109412288176133265261609034) (lf 3506553))) (node (node (node (lf 1335431) (lf 16644137080) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 125357748158536) (lf 56628540137507) (lf 56628540137507)) (node (lf 1695947) (lf 891794094777827348) (lf 1695947) (lf 1695947)) (lf 1007723)) (node (node (lf 385035) (lf 128649974415400) (lf 385035) (lf 385035)) (node (lf 35737416605713) (lf 9372063002007264231514) (lf 35737416605713) (lf 35737416605713)) (node (lf 52233044189267) (lf 909828290133966874) (lf 52233044189267) (lf 52233044189267)) (lf 3244321)) (node (node (lf 12282175639) (lf 8633995055385167888428) (lf 12282175639) (lf 12282175639)) (node (lf 104465551409306) (lf 1103500666968145956) (lf 104465551409306) (lf 104465551409306)) (node (lf 1859683) (lf 101166478655530) (lf 1859683) (lf 1859683)) (lf 3277145)) (node (node (lf 4228112407) (lf 1117018059967332404) (lf 4228112407) (lf 4228112407)) (node (lf 56630151028807) (lf 7010429357724455305228) (lf 56630151028807) (lf 56630151028807)) (lf 69826438324327) (lf 3539327))) (node (node (node (lf 4630618117) (lf 94568200896536) (lf 4630618117) (lf 4630618117)) (node (lf 1333091880732508196) (lf 128656551526476) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1843345) (lf 6051225692985136201750) (lf 1843345) (lf 1843345)) (lf 140204243140798)) (node (node (lf 1433759) (lf 1026932871938015272) (lf 1433759) (lf 1433759)) (node (lf 29140480991253) (lf 1103473177566429196) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 882806692772347936) (lf 1810525) (lf 1810525)) (lf 3391789)) (node (node (lf 88520954929301) (lf 8634103141776224976940) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819292319) (lf 1103500667370799146) (lf 12819292319) (lf 12819292319)) (node (lf 13134604257418382426148) (lf 107759522054192) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3391845)) (node (node (lf 10625612834976808763408) (lf 9371864823832450269238) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5973286981) (lf 7453205258689818394636) (lf 5973286981) (lf 5973286981)) (lf 1007667) (lf 327691))) (node (node (node (lf 4899151889) (lf 8486403077401597247512) (lf 4899151889) (lf 4899151889)) (node (lf 26941055131661) (lf 9150639015030982262860) (lf 26941055131661) (lf 26941055131661)) (node (lf 16577667271) (lf 8191102048734865047574) (lf 16577667271) (lf 16577667271)) (lf 3178761)) (node (node (lf 1812111379) (lf 1117015860944044072) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 134700107415572) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913288357932668928030) (lf 891802890870849572) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3424567)) (node (node (lf 1269787) (lf 1026926274868150324) (lf 1269787) (lf 1269787)) (node (lf 12953518240) (lf 134703463465030) (lf 12953518240) (lf 12953518240)) (node (lf 16577781927) (lf 972886383511928902) (lf 16577781927) (lf 16577781927)) (lf 3244399)) (node (node (lf 11476967587) (lf 9371981917422762115126) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 891813890684928012) (lf 120410416455883) (lf 120410416455883)) (lf 2007157) (lf 12214255627)))) (node (node (node (node (lf 548875) (lf 14630469643) (lf 548875) (lf 548875)) (node (lf 88255274414891845003001860) (lf 8486529200181396406336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 112713566560397) (lf 828750302298767380) (lf 112713566560397) (lf 112713566560397)) (lf 16577781943)) (node (node (lf 112709673787525) (lf 1008900880973791272) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243499) (lf 136355146301546) (lf 4228243499) (lf 4228243499)) (node (lf 66526426767385) (lf 8191075029336124031002) (lf 66526426767385) (lf 66526426767385)) (lf 3162391)) (node (node (lf 10268876933) (lf 105564659515436) (lf 10268876933) (lf 10268876933)) (node (lf 136352328261814) (lf 1103489671583268896) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457348696) (lf 909828290939273254) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408201)) (node (node (lf 120957017735316) (lf 1026940568519524404) (lf 120957017735316) (lf 120957017735316)) (node (lf 55530236715013) (lf 134703731294282) (lf 55530236715013) (lf 55530236715013)) (lf 129207851638955) (lf 3375485))) (node (node (node (lf 1597579) (lf 1053967664244621323) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109418018) (lf 139651399532616) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14966972619) (lf 891813891221798932) (lf 14966972619) (lf 14966972619)) (lf 1711434936395595868)) (node (node (lf 9961593105864873607178) (lf 981884780365135912) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11215908654132681342992) (lf 8634112177562782056544) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 104576584825608357357961242) (lf 8191327230915257237530) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162407)) (node (node (lf 6715326495144419672198) (lf 123156845821996) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11732696719620923834398) (lf 101166210785318) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 7181492323) (lf 104465953177648) (lf 7181492323) (lf 7181492323)) (lf 3473755)) (node (node (lf 10805829783) (lf 7527136373262611120182) (lf 10805829783) (lf 10805829783)) (node (lf 1468229558850879559) (lf 7969660049559096819724) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 69826438291503) (lf 900803497418096664))) (node (node (node (lf 10000375941) (lf 1026904284635496472) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783114616842) (lf 8634058123372137234508) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1522266157645053970) (lf 828750302432985110) (lf 1522266157645053970) (lf 1522266157645053970)) (lf 3187075)) (node (node (lf 1187857) (lf 14630469672) (lf 1187857) (lf 1187857)) (node (lf 1387172460461588500) (lf 1103489670241091596) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101305051) (lf 101165808074784) (lf 15101305051) (lf 15101305051)) (lf 3178801)) (node (node (lf 119307817394327) (lf 9371999926323713490988) (lf 119307817394327) (lf 119307817394327)) (node (lf 140200551833775) (lf 16443179056) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789637) (lf 118754638495792) (lf 15369789637) (lf 15369789637)) (lf 3539301)) (node (node (lf 12953329823) (lf 126456051843126) (lf 12953329823) (lf 12953329823)) (node (lf 14564270279) (lf 828753600296828940) (lf 14564270279) (lf 14564270279)) (lf 111830139851395718072385586) (lf 136348502523944))) (node (node (node (lf 1188989885655154692) (lf 112160387203096) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 11068262641749675245580) (lf 126458467762266) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14967005335) (lf 82470754451478) (lf 14967005335) (lf 14967005335)) (lf 3293449)) (node (node (lf 3422740499) (lf 1117019159478976552) (lf 3422740499) (lf 3422740499)) (node (lf 105015642841255) (lf 134700241125398) (lf 105015642841255) (lf 105015642841255)) (node (lf 123710025195679) (lf 891813892295540772) (lf 123710025195679) (lf 123710025195679)) (lf 3277119)) (node (node (lf 1302683) (lf 981894675969933364) (lf 1302683) (lf 1302683)) (node (lf 5570601027) (lf 16443179118) (lf 5570601027) (lf 5570601027)) (node (lf 16711999717) (lf 111063023337546) (lf 16711999717) (lf 16711999717)) (lf 3342703)) (node (node (lf 12013854883) (lf 112163071557696) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 7453340366678639755276) (lf 129207314784459) (lf 129207314784459)) (lf 2040053) (lf 900825487650652224)))) (node (node (node (node (lf 9518817198302440800260) (lf 15301640203) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 125355869642914) (lf 8043699260418551283784) (lf 125355869642914) (lf 125355869642914)) (node (lf 990904631520952460) (lf 828752501322055700) (lf 990904631520952460) (lf 990904631520952460)) (lf 206716307161204)) (node (node (lf 11610988677) (lf 1144008871808172072) (lf 11610988677) (lf 11610988677)) (node (lf 7449600047) (lf 9371954915616207143002) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 7453232287984164061210) (lf 16711950553) (lf 16711950553)) (lf 3293463)) (node (node (lf 10256632915856673923090) (lf 8043681230626878980140) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 136352328261784) (lf 134700912721952) (lf 136352328261784) (lf 136352328261784)) (node (lf 1585320401323098144) (lf 7969849215037097885734) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3244363)) (node (node (lf 1302559) (lf 1144034160575987764) (lf 1302559) (lf 1302559)) (node (lf 1026932878649893058) (lf 5534689831825006821388) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 129207784521898) (lf 3473789))) (node (node (node (lf 7158066364012550996100) (lf 774702701744554008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 9150566955237920948296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1843407) (lf 7305793440084505690132) (lf 1843407) (lf 1843407)) (lf 69826438225983)) (node (node (lf 1433745) (lf 12885426216) (lf 1433745) (lf 1433745)) (node (lf 3557187603) (lf 9150639028225121796196) (lf 3557187603) (lf 3557187603)) (node (lf 122610379350171) (lf 747685502295261216) (lf 122610379350171) (lf 122610379350171)) (lf 3309863)) (node (node (lf 48929945346069) (lf 136350985551916) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575583) (lf 1103490771497566246) (lf 12953575583) (lf 12953575583)) (node (lf 15772475619) (lf 118759604551728) (lf 15772475619) (lf 15772475619)) (lf 3318163)) (node (node (lf 12819095707) (lf 109963377180726) (lf 12819095707) (lf 12819095707)) (node (lf 13893165251) (lf 7969669056758351577100) (lf 13893165251) (lf 13893165251)) (lf 13503584176538181550126) (lf 1116976279532273688))) (node (node (node (lf 13221666949) (lf 8412535036313332006936) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498147) (lf 8634085144969901506636) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569923) (lf 6125057705276382412822) (lf 14698569923) (lf 14698569923)) (lf 3260675)) (node (node (lf 270353) (lf 15704342568) (lf 270353) (lf 270353)) (node (lf 11437260579116744491030) (lf 1103469879568367636) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843421) (lf 7969885240535582031904) (lf 1843421) (lf 1843421)) (lf 3375413)) (node (node (lf 119309428007061) (lf 981884780365135924) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356162593) (lf 134703462531120) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 999903583229689918) (lf 1892455) (lf 1892455)) (lf 3457383)) (node (node (lf 12953329809) (lf 8265123229802647207990) (lf 12953329809) (lf 12953329809)) (node (lf 1646789) (lf 765688905688498188) (lf 1646789) (lf 1646789)) (lf 2007219) (lf 11543830572))) (node (node (node (lf 106507) (lf 126454038577176) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 125359358771296) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577716375) (lf 999900282413105174) (lf 16577716375) (lf 16577716375)) (lf 3244301)) (node (node (lf 12013707411) (lf 918828887084269612) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 1103490770423824406) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967070927) (lf 7305793448880598712356) (lf 14967070927) (lf 14967070927)) (lf 3440961)) (node (node (lf 1794203) (lf 981896874993221684) (lf 1794203) (lf 1794203)) (node (lf 14161584323) (lf 104461859930174) (lf 14161584323) (lf 14161584323)) (node (lf 2040037) (lf 7969885260326791331908) (lf 2040037) (lf 2040037)) (lf 3424627)) (node (node (lf 8338730055520019054755) (lf 9150503900445091135552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478226456714) (lf 5903633724897170210836) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8121147495) (lf 13422878792)))) (node (node (node (node (lf 1335429) (lf 15704342539) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 8633995070778330677320) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 7305658332095684329492) (lf 7449731147) (lf 7449731147)) (lf 16712130745)) (node (node (lf 139275) (lf 119852807651368) (lf 139275) (lf 139275)) (node (lf 104465350082726) (lf 9371972930014716657754) (lf 104465350082726) (lf 104465350082726)) (node (lf 16711884953) (lf 999883785980215322) (lf 16711884953) (lf 16711884953)) (lf 3244315)) (node (node (lf 100615582834835) (lf 8043699245025388494892) (lf 100615582834835) (lf 100615582834835)) (node (lf 12752142506) (lf 134702523777060) (lf 12752142506) (lf 12752142506)) (node (lf 15101305049) (lf 7969885243834116915238) (lf 15101305049) (lf 15101305049)) (lf 3490125)) (node (node (lf 6375612447) (lf 1117015860944044084) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878448541828) (lf 6124985642184786214924) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7315742765) (lf 3383707))) (node (node (node (lf 303109) (lf 10200875032) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 119860458373196) (lf 26940786663461) (lf 26940786663461)) (node (lf 1843405) (lf 8191246162823429537812) (lf 1843405) (lf 1843405)) (lf 14093884496544365527102)) (node (node (lf 1695883) (lf 1026930672914726952) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 134703328747588) (lf 12282388643) (lf 12282388643)) (node (lf 999920078253867210) (lf 7969741125347505913888) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162411)) (node (node (lf 2214797333) (lf 8634058105779951190060) (lf 2214797333) (lf 2214797333)) (node (lf 140200686117047) (lf 134701315375142) (lf 140200686117047) (lf 140200686117047)) (node (lf 15772442787) (lf 891820483057057840) (lf 15772442787) (lf 15772442787)) (lf 3440993)) (node (node (lf 14966841503) (lf 8043699250522946633782) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 6125039685380314759180) (lf 1646665) (lf 1646665)) (lf 974947) (lf 100064618266664))) (node (node (node (lf 1368199) (lf 109961363914776) (lf 1368199) (lf 1368199)) (node (lf 15771984035) (lf 8634103159368411021388) (lf 15771984035) (lf 15771984035)) (node (lf 14564352151) (lf 747680004737122326) (lf 14564352151) (lf 14564352151)) (lf 3350935)) (node (node (lf 1187981) (lf 1035947767908483112) (lf 1187981) (lf 1187981)) (node (lf 11437512784544503480342) (lf 134702523645972) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701915) (lf 7969741127546529169444) (lf 69825498701915) (lf 69825498701915)) (lf 3506485)) (node (node (lf 7969822190145161576596) (lf 1144014369366392884) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115691389089) (lf 134705073340464) (lf 106115691389089) (lf 106115691389089)) (node (lf 13208400238163494748198) (lf 972885284000301124) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3441003)) (node (node (lf 2617548835) (lf 8634085132875273601078) (lf 2617548835) (lf 2617548835)) (node (lf 58829979623499) (lf 8191120057635816423436) (lf 58829979623499) (lf 58829979623499)) (lf 1859795) (lf 425995))) (node (node (node (lf 1155211) (lf 8412697165899917639704) (lf 1155211) (lf 1155211)) (node (lf 95119165653132) (lf 139653010145376) (lf 95119165653132) (lf 95119165653132)) (node (lf 1108007568621060246) (lf 8191246163922941165590) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3244303)) (node (node (lf 14161207443) (lf 1026915279751774252) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 765696607303057434) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 17114587343) (lf 101166210220070) (lf 17114587343) (lf 17114587343)) (lf 3195205)) (node (node (lf 10403094669) (lf 1144026463994478644) (lf 10403094669) (lf 10403094669)) (node (lf 15235342531) (lf 1103503967650562116) (lf 15235342531) (lf 15235342531)) (node (lf 136354878750920) (lf 8191327255104513048646) (lf 136354878750920) (lf 136354878750920)) (lf 3408249)) (node (node (lf 29140078370853) (lf 126456722931776) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 828744804740546580) (lf 42336231399437) (lf 42336231399437)) (lf 7986798647) (lf 1026930675263766600))))) (node (node (node (node (node (lf 548869) (lf 13690830859) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 8412697187890150195264) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980293) (lf 6125012668180596998164) (lf 13758980293) (lf 13758980293)) (lf 2089207)) (node (node (lf 9887652990688889487364) (lf 918828887084204072) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 128658296356966) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769417) (lf 972859990266806294) (lf 66526963769417) (lf 66526963769417)) (lf 3195157)) (node (node (lf 1243006692703223812) (lf 100067101294636) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136901614297241) (lf 1103473178908606496) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690051105) (lf 855785095410728998) (lf 53332690051105) (lf 53332690051105)) (lf 3260743)) (node (node (lf 14832377997) (lf 15704342580) (lf 14832377997) (lf 14832377997)) (node (lf 42336097181763) (lf 134703462858822) (lf 42336097181763) (lf 42336097181763)) (lf 109412288176133265261609002) (lf 3539321))) (node (node (node (lf 1597575) (lf 17046757502) (lf 1597575) (lf 1597575)) (node (lf 10846928735012546469922) (lf 126457259802696) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1695943) (lf 972858889278455828) (lf 1695943) (lf 1695943)) (lf 1007707)) (node (node (lf 385055) (lf 136347495333928) (lf 385055) (lf 385055)) (node (lf 35737416572945) (lf 8634103170363527299168) (lf 35737416572945) (lf 35737416572945)) (node (lf 51133398278219) (lf 972878684917268506) (lf 51133398278219) (lf 51133398278219)) (lf 3277089)) (node (node (lf 100615985488019) (lf 9150503889449974857772) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 1103503965503078436) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 882806693443436586) (lf 6913040483) (lf 6913040483)) (lf 3359067)) (node (node (lf 6375596055) (lf 1144039658134208564) (lf 6375596055) (lf 6375596055)) (node (lf 1468216364308684866) (lf 7231790286609372577804) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 61030076833839) (lf 83571943735320))) (node (node (node (lf 2483200005) (lf 8412490000317058220056) (lf 2483200005) (lf 2483200005)) (node (lf 1400875) (lf 136353133035596) (lf 1400875) (lf 1400875)) (node (lf 1008919579920498832) (lf 7453178242589612261398) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 17114579134)) (node (node (lf 1695903) (lf 1053954470104891432) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703204) (lf 1103475376589717516) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510321755) (lf 891813892027105312) (lf 6510321755) (lf 6510321755)) (lf 3440941)) (node (node (lf 101715094462613) (lf 9150611975841031946284) (lf 101715094462613) (lf 101715094462613)) (node (lf 17114325175) (lf 972870986255499306) (lf 17114325175) (lf 17114325175)) (node (lf 13134604253569890156580) (lf 972886377069330480) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3424613)) (node (node (lf 10625756950164884619280) (lf 119858981978166) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1477229061188665412) (lf 6272631652368769122316) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 811091) (lf 123154362794024))) (node (node (node (lf 4899282961) (lf 8633977029991542095896) (lf 4899282961) (lf 4899282961)) (node (lf 24741897609229) (lf 9371999943915899535436) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564253847) (lf 101165136478230) (lf 14564253847) (lf 14564253847)) (lf 3211529)) (node (node (lf 3422724115) (lf 1053967664244621352) (lf 3422724115) (lf 3422724115)) (node (lf 135802505339063) (lf 1103469879702585366) (lf 135802505339063) (lf 135802505339063)) (node (lf 12913288357382577569822) (lf 972867685371478052) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3473719)) (node (node (lf 1270031589404983306) (lf 1035933474257109044) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1597507) (lf 134703731900490) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 999907981276201030) (lf 15503777959) (lf 15503777959)) (lf 3260783)) (node (node (lf 12013838499) (lf 9371999931821271629878) (lf 12013838499) (lf 12013838499)) (node (lf 129206509478091) (lf 909828289194442764) (lf 129206509478091) (lf 129206509478091)) (lf 991349) (lf 1026920777309929483)))) (node (node (node (node (lf 286739) (lf 15033491552) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 8634103152771341254720) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738501) (lf 7231844334202947633172) (lf 14832738501) (lf 14832738501)) (lf 2023607)) (node (node (lf 11611021453) (lf 1026915279751708712) (lf 11611021453) (lf 11611021453)) (node (lf 7449468971) (lf 139653681234026) (lf 7449468971) (lf 7449468971)) (node (lf 1549291054346862616) (lf 7453223280784909303834) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3211543)) (node (node (lf 83572884127876) (lf 8412580083304722071596) (lf 83572884127876) (lf 83572884127876)) (node (lf 1116998273120780440) (lf 1103490771094913056) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 12986944728738600517664) (lf 972878685722574886) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457353)) (node (node (lf 120957017735308) (lf 1035947767908483124) (lf 120957017735308) (lf 120957017735308)) (node (lf 11953832472922519257092) (lf 1103503968992739416) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 15772434634) (lf 3391869))) (node (node (node (lf 1335443) (lf 1144039658134208523) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 8265123239698251857992) (lf 127005338427555) (lf 127005338427555)) (node (lf 14966972615) (lf 972878684514615316) (lf 14966972615) (lf 14966972615)) (lf 2007261)) (node (node (lf 1187979) (lf 1008906378532012072) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681310224) (lf 9150639026026098540640) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 104576584825608357357895706) (lf 6125057710773940551712) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211559)) (node (node (lf 1253401) (lf 125355869110316) (lf 1253401) (lf 1253401)) (node (lf 11732696719070564040734) (lf 134702523793446) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15772459235) (lf 107764488110128) (lf 15772459235) (lf 15772459235)) (lf 3490139)) (node (node (lf 12819112095) (lf 105565330604086) (lf 12819112095) (lf 12819112095)) (node (lf 1468229558850871362) (lf 8191020978444014092300) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 13503584176538450182190) (lf 900803497686532120))) (node (node (node (lf 11074117765) (lf 7379517368183718068248) (lf 11074117765) (lf 11074117765)) (node (lf 10994736874783047434250) (lf 9150566957436944203852) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1794259) (lf 7305631311597431685142) (lf 1794259) (lf 1794259)) (lf 3195139)) (node (node (lf 139277) (lf 15033172008) (lf 139277) (lf 139277)) (node (lf 1499191) (lf 1103500665357533196) (lf 1499191) (lf 1499191)) (node (lf 14832853197) (lf 7305793446681575456800) (lf 14832853197) (lf 14832853197)) (lf 3211569)) (node (node (lf 119309428007063) (lf 864791188308672564) (lf 119309428007063) (lf 119309428007063)) (node (lf 140200551833759) (lf 12349038640) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789605) (lf 882809992917844030) (lf 15369789605) (lf 15369789605)) (lf 3359079)) (node (node (lf 10805780625) (lf 128655075131446) (lf 10805780625) (lf 10805780625)) (node (lf 1646791) (lf 7231871351402665394188) (lf 1646791) (lf 1646791)) (lf 2023669) (lf 136348770959400))) (node (node (node (lf 1188989886728896516) (lf 119856968712216) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 11068532859376786292772) (lf 128657491050586) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14161600663) (lf 882806692101259286) (lf 14161600663) (lf 14161600663)) (lf 3326217)) (node (node (lf 5570224147) (lf 1144050653250650152) (lf 5570224147) (lf 5570224147)) (node (lf 105015642841239) (lf 82471626866710) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114603743) (lf 999900283352629284) (lf 17114603743) (lf 17114603743)) (lf 3350935)) (node (node (lf 14698143899) (lf 1026930672914726964) (lf 14698143899) (lf 14698143899)) (node (lf 5033746499) (lf 12349038702) (lf 5033746499) (lf 5033746499)) (node (lf 15504023753) (lf 999917876880851032) (lf 15504023753) (lf 15504023753)) (lf 3482023)) (node (node (lf 15235080355) (lf 8043699256020504772672) (lf 15235080355) (lf 15235080355)) (node (lf 129207314768067) (lf 8191264172823892541452) (lf 129207314768067) (lf 129207314768067)) (lf 2007269) (lf 12886007872)))) (node (node (node (node (lf 1106053) (lf 15435874315) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 8265060189303468556360) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 7305649324896429572116) (lf 1695823) (lf 1695823)) (lf 1693419988264583256)) (node (node (lf 13758472325) (lf 100059182432296) (lf 13758472325) (lf 13758472325)) (node (lf 11745452199) (lf 8486529214475047567450) (lf 11745452199) (lf 11745452199)) (node (lf 15101272217) (lf 8191102050933888303130) (lf 15101272217) (lf 15101272217)) (lf 3326231)) (node (node (lf 1252017190694215698) (lf 8412616112101741101100) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12819259563) (lf 1103473179177041956) (lf 12819259563) (lf 12819259563)) (node (lf 15101321437) (lf 7453367402570055188518) (lf 15101321437) (lf 15101321437)) (lf 3293515)) (node (node (lf 2214846491) (lf 1026943867054456884) (lf 2214846491) (lf 2214846491)) (node (lf 918844288368394372) (lf 5682263784414951669772) (lf 918844288368394372) (lf 918844288368394372)) (lf 129207784521898) (lf 3506557))) (node (node (node (lf 1089541) (lf 83566373699608) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 8634103157169387765832) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15101173961) (lf 7969876226739257507860) (lf 15101173961) (lf 15101173961)) (lf 14093884496544902529118)) (node (node (lf 1695889) (lf 1026926274868150312) (lf 1695889) (lf 1695889)) (node (lf 3691405347) (lf 9371999957110039068772) (lf 3691405347) (lf 3691405347)) (node (lf 121510733373595) (lf 828753601639006240) (lf 121510733373595) (lf 121510733373595)) (lf 3326247)) (node (node (lf 2214797335) (lf 139649520484396) (lf 2214797335) (lf 2214797335)) (node (lf 17114341567) (lf 1103492970520854566) (lf 17114341567) (lf 17114341567)) (node (lf 15504007363) (lf 122058139484208) (lf 15504007363) (lf 15504007363)) (lf 3342687)) (node (node (lf 14966579355) (lf 8412616117599299239990) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 828747003226963980) (lf 15503777987) (lf 15503777987)) (lf 958563) (lf 1143997877296545816))) (node (node (node (lf 13221798021) (lf 7379562404179991855128) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 9150593979034708475980) (lf 15772000427) (lf 15772000427)) (node (lf 14698569875) (lf 738672805482364950) (lf 14698569875) (lf 14698569875)) (lf 3293443)) (node (node (lf 401425) (lf 16643981352) (lf 401425) (lf 401425)) (node (lf 11437512784544503578662) (lf 1103472078591655956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810637) (lf 8191327234213792120864) (lf 1810637) (lf 1810637)) (lf 3391797)) (node (node (lf 119309428072601) (lf 1026920777309929524) (lf 119309428072601) (lf 119309428072601)) (node (lf 175926223028272) (lf 134703730999344) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365607) (lf 104465953570878) (lf 61029808365607) (lf 61029808365607)) (lf 3539303)) (node (node (lf 15101075617) (lf 8412697182392592056374) (lf 15101075617) (lf 15101075617)) (node (lf 14564270277) (lf 828755799320117260) (lf 14564270277) (lf 14564270277)) (lf 2023651) (lf 11543085067))) (node (node (node (lf 221195) (lf 128653061865496) (lf 221195) (lf 221195)) (node (lf 11611226276) (lf 126458870415456) (lf 11611226276) (lf 11611226276)) (node (lf 16577519767) (lf 7305793441184017317910) (lf 16577519767) (lf 16577519767)) (lf 3293453)) (node (node (lf 14161191059) (lf 11543150636) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1103500666028621846) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587355) (lf 7969876235535350530084) (lf 17114587355) (lf 17114587355)) (lf 3522881)) (node (node (lf 10805797013) (lf 1026932871938015284) (lf 10805797013) (lf 10805797013)) (node (lf 15235326147) (lf 1103490773510832196) (lf 15235326147) (lf 15235326147)) (node (lf 1876169) (lf 8191246189211708604484) (lf 1876169) (lf 1876169)) (lf 3473779)) (node (node (lf 1351717) (lf 119859653066816) (lf 1351717) (lf 1351717)) (node (lf 8634058123378647646346) (lf 6051207677487115059220) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 8121147447) (lf 13422362635)))) (node (node (node (node (lf 1597573) (lf 15704612970) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 9371864833728054919240) (lf 30239321546787) (lf 30239321546787)) (node (lf 6375989319) (lf 7969741118750436147220) (lf 6375989319) (lf 6375989319)) (lf 16711884985)) (node (node (lf 253969) (lf 123151745187880) (lf 253969) (lf 253969)) (node (lf 35737416622125) (lf 9150621008329054142554) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709622395033) (lf 84669777707034) (lf 123709622395033) (lf 123709622395033)) (lf 3277083)) (node (node (lf 10268893331) (lf 8265060173910305767468) (lf 10268893331) (lf 10268893331)) (node (lf 12752142490) (lf 101166076616740) (lf 12752142490) (lf 12752142490)) (node (lf 15101304993) (lf 7969903258232626429990) (lf 15101304993) (lf 15101304993)) (lf 3277139)) (node (node (lf 2080595991) (lf 1144037459110920244) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878649892996) (lf 6272559594774731063308) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7315693645) (lf 3408255))) (node (node (node (lf 565253) (lf 1026904284635398168) (lf 565253) (lf 565253)) (node (lf 2751782949) (lf 123158993305676) (lf 2751782949) (lf 2751782949)) (node (lf 1679505) (lf 891794097462362132) (lf 1679505) (lf 1679505)) (lf 140204310257855)) (node (node (lf 1302663) (lf 1053952271081603112) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 1103463281961631756) (lf 12282388627) (lf 12282388627)) (node (lf 999920078253867162) (lf 101165807566880) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195179)) (node (node (lf 48930482233365) (lf 9371927868729675431980) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200686117039) (lf 134701583302698) (lf 140200686117039) (lf 140200686117039)) (node (lf 8634112179769926238370) (lf 909834881834975280) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490145)) (node (node (lf 8191210140627843104918) (lf 8412634131997808754742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933166964805) (lf 6272613637970259607564) (lf 48933166964805) (lf 48933166964805)) (lf 974931) (lf 100059182333963))) (node (node (node (lf 1630343) (lf 8043681219631762702360) (lf 1630343) (lf 1630343)) (node (lf 8633859947400709554314) (lf 9150611993433217990732) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14967054535) (lf 828753600967917590) (lf 14967054535) (lf 14967054535)) (lf 3449251)) (node (node (lf 1319057) (lf 1117012562409111592) (lf 1319057) (lf 1319057)) (node (lf 101717107957927) (lf 1103489670777962516) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701903) (lf 828755800930730020) (lf 69825498701903) (lf 69825498701903)) (lf 3522869)) (node (node (lf 972878684850667668) (lf 918839882200645684) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953567416) (lf 16442572848) (lf 12953567416) (lf 12953567416)) (node (lf 15504007367) (lf 999906881764573252) (lf 15504007367) (lf 15504007367)) (lf 3457387)) (node (node (lf 2885984291) (lf 8486529194683838267446) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 101164465389580) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859763) (lf 139646432870411))) (node (node (node (lf 1269899) (lf 94561490010152) (lf 1269899) (lf 1269899)) (node (lf 11611177100) (lf 126459138850916) (lf 11611177100) (lf 11611177100)) (node (lf 1108004269683425430) (lf 891795196973989910) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3260687)) (node (node (lf 7748434236364146507923) (lf 1053936877918650412) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 84670650122266) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587295) (lf 882796790993518630) (lf 17114587295) (lf 17114587295)) (lf 3342661)) (node (node (lf 14832328853) (lf 14630469684) (lf 14832328853) (lf 14832328853)) (node (lf 14161633475) (lf 134703328641092) (lf 14161633475) (lf 14161633475)) (lf 1925227) (lf 3424633)) (node (node (lf 55528357437477) (lf 128655746220096) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124504285601153092) (lf 7231799298206673846292) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 17114800375) (lf 1035937874518523976))))))
set_option maxRecDepth 524288 in
private def p27808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a0a714c0eb1c513abe0cb8eae9b9302046e443f181060fc204dc07d013508ce02e823287e7020c1f943f781060fda11dc05d047508de02e8236846b017411a423980ba08e212fc08104bd0eee02f83ba825b016c09645538bde154a310c5ed0c413a260a38e889aff01746bf4ec580b606b40a5812c9d073a0c0354ec384c2084a757c0771d5d3b0629d80348d931dbc3644e0781ae381a154c28701b20d541544ebf8a023af622784c28d331e2434c4ebb80ea034c1348043010d3ae61008d8e9d6f15ec1864eb580ba06b4174812c9d67078c10c411d823a03fa33fc3b308fd02b6056867f0ed21ccc2714eb18cfe02b2757c0e502cd3ab621480ca8d5b1ab4045468b8ed21a2a755c0dd03253aa638086649c6b38d40564e098516382270fc143038d1c4e3c5871287eb020c1fa4679815a19e43c4866500de001410d468d9c3e1a321fcc08307f13a9e0d080771d4d385e1698e169d4f03ac1698e389d4b00e40454681815a1a0439a876b0b693a8e047827e8cfb19f40564ea1887e032a33ec67d0cd201ba341c68301593a7e31a832e9d3b05242504e9b826e045a1f1c58307c539ce33c80ac8437086c11447738f221dcc2e646b59ce61ad274cc23f007a01aa368c6690da13a5e09b80d504820a1470b4e9586aa0aba749c6350b69391e04c827c9c2f391c39a86b5044e003c0028e169c8f19b434a8e469c6b38d41154e91826e0462376c7690dd93a3e348869c9c4300540568e210c9d1b0639a86c09d1b085410c8e8b83ca09ea744c0f11cb51c2e377870a8d5b1ab40564e87809e09d4742c1e5042519ee33d80ac9c4702b471181669d07395c0e24e2d83c638b273cc1371cf13a060a883149cff033c043806d1cfb19a433a424980f20922732c5e71cc939ee151835a9cf303540cc81c5022a39de34886a49ceb187c18a4e738e6a19da738c101031939be3bf86f49cdb013c0c84e6b8c2a39a6316877d0f221e3a733c6db0d731dbc35c4e658be61852394c7910e51398e26c847c8eff1e043bf4e618d0202b272fc5eb02620b2272ec5271b1d1e6e3ce879b1be11a1e343878b0ccd396e02d81b905ca04b235ec7890d79390e2f385f71c8539661a982ae8d631de43584e578d4a19a63bc86689c0f09047034e55826e0712729c0df0a420762728c5eb1c870b1c6f786148d7f1afc72182aa9c0f00ec03546738f1619ca6c8ce070555198e2e6862d1b221dc231dc6630c75393e2f386631be138f63c586be9c6b38f435846ad8cf21e24338465d81a609a415546598e1602b432e86828c9b1ab435a864d0cb219943848e348e0b19f40564653815a19e433e864d0ca619943828e359c6a01ba726c7790e09392e35a87350e1139260f082289c8f01ac00181149c8b19cc721c78b0d9d39060418425019538fe71f80ac9c7738ec05646918ef21a4271fc6911c7b1de433e4e3b8cfe36d408a4e39815a19f43298691023538de0568681055a1b4e32c86d29c6b001c1d44e338f121a32718c03d01aa04dc717c06b1c0b02b470286649c5b0a6c02e82e304651a7e3b4869e9c570f241cc4e119c221ab2714c19f0229389e14d82fc9c4b1e24356469b8f161a6a380c7890e01388e34d8e218f1619ea70fc64d1c3b1a840e34e1b815a19f470cc6530d22045a349c6930ed21aca70bc1151c2b01ac709c68d1c231e243324e0f8f161a1a706c6590d69382e3cf875b8f221d6a10dc6b5015a19643404215842a007410d4e0983c2089a703c0ad0d9a38163c486789c07017414d81e30465380602e829b03c608d26f6c5f31bda18e26ffc4dd0a1937f600f8033042537ee2fc8df98c72198e3cd86630f1b1e343164d83874211fa374c5f31b05198633086e89bef07b40f785e29b9b135c6e64ded8f36198c6f64df5824a0bf26f9c5f50c2537c62f98de09bdf1df436bc7910dad197e3bf865f0dea0d5a6f6c77b0c2537ae30185ed060a18826f4cdad0069379e02782169bcb17ec31d4de383860d62378c6f10dc31e743704de18c4618ea36cc6d906b2197c37a4ddf8f361e7436a4ddd859236be3168daf0db1376e1598dd984460b5a3bac7750b99375e2ff86428e4f1e743934dd58cbe1b9416c4dd3863e0c84160825e9ba31e0436c4dcf805e00c429f4dcd83aa02440c74dcb8ba236526e4c29704bd1cf6286877f0f021cf26e3c5fb06520b5a6e2c01b00620e5a0f3c1e703ca0c8a6e1c31f064602040f2829904bd370619b831e9b7f11cc23580fe89030de42404dbd810610ac1bc83f89b770aac35687890d990cb614382ad065a1b34375c7890dd536e602f860b077536de3838db58ed21a4a2b1c3bb0abe158c2f14db3817a030c01a4db18c5a1d1c6d7c7810f2536b60f381e90bc536ae30f8da982ae12826d3c5d70bba11f2288c4dd0a2136960a984a08e631e243984481810610ac1f8447b8902176423d4da38a3e18c26d0c5170c61366604183731b31367e2138d9d80be0f241b883ba9b3710a42804d99880e10941f844598c5a0d5c3c787910de50576236845902b9365e2e98d9589ae18c26c9c4ab0c5a1c9c6c8c79d0f19363e2f386150a8a36363be87458f221d126c5c6270992168c6c4c26f0c5a1b243b787949b0f174c26986309b0b131c2564d838c2a18e43bd8d818f3a1e6a30bc5e70bee185a6bfc1eb052e08ea309c5e70c25) (ReplayFast.packedGroup 6 0x1e827efcfdb05b13f4e36f8fd29fbb0b643098fdb8cc21e1a7ecc08300fe3af27ebc6010c413f56300849d0c413f4e3c386149fa30a5c0f582349f9f384c08a4fcd80a2026a7e5c8d111820e2445d4dfb8c4616742d28dfa9f9307c40f985e29f8f178c0f983229f8b078c11a464b83ba192a7e1c41d06de15641d74fc18ab20eb27dfc07b08361d027dec13b02313eee2bf825e9f7317e431c4fb78362032a3cdc79b0ef53ed66c6861485bb016c16e4fb38a5215227d8cf99019601fc1914fab862618040d78faa9f5f0dbc20c83c31e460e9a7d6cbad02762e527d5c1d9092a0c2c31042dd80be11ea16ac2d50b820b72610c285051230827d4c4a907bd3e9e029810e9f4b02d40ec4f959f2a19d27d1c67301113e8639f878e9f3f33fc68d80d7083a386a7cec049020d3e6e2c185b29f33020414c80ca82cf03ac0b34f97853608ca7cac689020d1a1e1e2868700d93e4e07180eb172d1a1e34381069f230b0c01a4ded9bda199a7c7c0570aa208620b3c19f1c321a740b34f8d80ae00d2125c28303be098c1254f7f88563dfa71fc1991c7e04627c5c493072d3e2619882bb06393e1e6c086369f0b149c2a24f838dde1d0a7c0c29906a13dfe1bc83ba8e331d1c3ae4405813209fa1cfc71908090e561ca801f073d3df62f686309ef7037404d4f7980a210341b983969eef0acc36f82c69e77166479d4f75899e02647b9c17503213dc60928f6f8c1e120a7b6c60f05f53dae159832905b13da63b887590b113d9e26c8df09ecb1cac7b1c77f0c293d86307812505f53d7e12b83229ebb14bc2c74f5b864e0c7a7acc4d91e911c663a787189eaf13742574f55889e3d262688f489ea717cc3094f51838614527a7c44f097d3d362e786309e9717bc3184f4982ea12fa7a3ce6f06b13d1619383589e87095c2c84f4182aa063279fc62d0b76184a79ec25706393cee03d80791e653ce63bf875c9e6f39a4309463f8c7e0c7a79ac429088a032a799c5290b111c263848e4d1c1a1c1400582289e6301ec20e87409e5f01f406d80ca9e5b133c26145cd8ab61d542e64f2b80a60862794c6730e053aa61d48ea900dd3ab60d880df1d593c9e2f782188d5b14d42c7404581a60ff402286ac9e4b00fc1e083a91e473aa40364d3d9e46351c1e28d3c9e470f041e18d409e4313d478fc44f09793c761aa819b1d053c6e0d282d302293c662a8839c9e2f04b423181628d7f098c35f4f1580720222760c53d1d810dee1be837b0bc5388e03c828d1c453c4e39984e49e230ecc43a4f0f884e0eea786c1e704313c2e0ee8e991c22089a784c51b03b13c1e0368f059cfa0222781c1bb02593c0677983509dff131c3904efd851e1c1277dc0c9088d3be6251816a9def055c2908ef58c3e1282779c2bb06453bc619a80ca9ddf0da41d34eed86ee0e6a775c52f0b293ba670781068d271a4c11541058d0a1a8408281c51dcf0b1c36b86f306ad3b9621384469dc706243184ee18aea0852752cea50cc93b7e167830c9dbb0a8c0e24edb8cd61a9c0e34ed98a12071c73bce77022d38763a08e1c9d1f045c747816a8d171a2c32a4ed7830e18c276ac37107753b4e1ae830a9da3181c3204ecf83723b36078812c9d97067c07581169d93010404343cb86e20f2c1cd4eb58aa20e6a753c6910f113a9671987889d370374208809a9d2f0dc41cd46bf8506077c35f824a9d2b18b437b835886ef0ddc1ba85e29d2701ac7098e289cff181c27786409ce713243af4e4f81be111a718c3ff0e3a1e3a6f6c673010d37963598db502350bfe307830085ef0bdc2ed82fe9b0b392c1d4479d8072021a3ccc4231d251ab603a86ac8c77188c31d456380be158a3cbc1991c611e561438e9487c701ec1f1479385223a9a3c8c6231c9d1e2e03a8e7e8dd3188c374478983323a6a3c0c1991d2d1de603a8ea48eef014c10947758c4637b23b7c6231bc9162e312858a8b1318942c445878c4a161a2c2c6250b0912be31384ae8957189c25545478bd2151a2a4c5e90a91059e03b8166811701d4045424b80f2092a0b5c07702d5021e03a808687c301ec1f043df80f60f7a044c07501110b2e2f582ca859317ac16442cd8bd60b32163c5eb058d093e03c824e8c2b179c30a46378c4618da258c627096112b631384ac8edb189c6c246198bce186231cc6230c7118f6311863c849b01e4126416980ee05a22a5c5e90a95150e2f485428a8b17a42a2476b82963ad23b0c7810ee91d4e3c087528dcb1e0437247478f021d1a3afc7910eed1b163c886c48ca31de432846898ef21a223a0c7891ce5192e3c4864a8e231e243b046f98f121c4237bc6f90ded1b7e37c86de8d971be436546bb8df21aea39fc7410e7d1cbe3a0872e8e3b1d0438e47598ede1d7a3aac76f0ea91c6e3b7871a8e1f1dbc38747498ede1d2238fc79d0e3d1d3e3ce87588ddf1e743a7444d8dde11323b4c6ef0ed91cde37787368dff1bbc37f47358e6a1daa32dc7690cb51cce3b487328e4b1da439246a78ed21a9a327c78b0c9d1bf63c586fc8d571e2c355462d8f3218b23c7c7970c591dde3c7862c8ee31e5431647218f2618b22e6c7770b991c7e3b885cc889b1c84226465b8e3e113200ac65b0029195e32b80148cab195400a46518ca20052327c64f0029192e32580149d0703547414ec7832e035c09e82410076)) (q (ReplayFast.packedGroup 6 0x18c4145d0b516f508361458e48841341e402d805f21b631ec6a08d770a36335409b80d500ba34741ef82091aea00fc106806b048234f2106c05b00be31ec28d8cd5033204dc06a8eda841341e402d805f21b631ec6a087c71aee146c66a813701aa017468e8025070a43641e38cf90e1a00f411f81dd1d321d1436b86670d56351c3c0820d1ffa09ac1044f0b847e3c2a86dc3c51a8241e46bb83bd004e005c21e83970a2e017c5bb86309afb09a43bc8e7d00d535de1de805f1afa2e141e28d7720ee18c286bc4d30c6143563cd8e6489a7009c00b84d3072d434611e9054a1933f4c7fe50b5804e005c2f7839aa0ef009c00b9076a15b05d482950718c1241c283ccd410f8e41e41e0805f0a3242b283ccd410f8e146483c50ad9f16359a83cc3bd0a3a3ad46af8f8b82aa421275ac027002e3d2c1cd4d498046005c097810e9a830f7c4074c3d8efa1b5c7fe4c37804e005c1cb47c780be30dc61e87c700be145c57086308f8f0f7c61b805f00ba30743e38c24986f0f041de8c37218d1f1e12087c6986f0ef41e083c3186d30e620c90b4986f43140138017186e310c61c8d951f1530de8628027002e146483c8c369a3f184c38f877a87bf140c1ef4c818e0e39346da87050012045a418c5290b321512289c5dd0bae11fa1efd0c907be0ef483690a91d690f7e1de90ad07820f0c41886190efa1e143a286d70e7e144c286862b098a132c26383df03ee0b343ed43df818602c402e90d3088e35041ef8b250c610f7e06a81c100ba016c01e83df1a32348c631908d080e0a240cc806b1a3e3cc433243df841a31e4643840708421564640904f06de0f7c38986ae841b0774142803d01aa04dc3c0806b05a2199433382c91c4a1aac10682290a4e150a6a0c05d00b6340c6a08d4d18d2339c20384210526352403d87969af70a4470b4831a15a0f0c1e090c920da017401290d7106243446bd90d521b3154479550d780ba00942b58f2b21ab1f34869d0d3047e3c92869ccdd0482339a868c3c307820ef406180b100ba156459c8d19219f42fc22350ada0da42b4836805f00ba34746a382410f9a017c5c186190f0a1cfc841850ca19b1b5c16650c9a192017c612805d183a09043e150cb88162ea2864c3bd0782431e83490c5804e005c2f7839b15bd430e5cc81991729430601c8e2ea17f103c31850bd98de04dc66250bb87f6017c02e805b078200fc6858c71198e0a4c06a819900d619943338f310ce6358c205808917c93ad61de90b707820ef402e87c320d63ad485ccd09048234ba75ac027002e3ad2835d06520d5415e82b800d075d417e02f805d20be342a85bc0c30162111c02f8b651b29416e2a8905aa16b01d401c80890cea19c433486910e8201ac1108114a167017c02d8c4f02663042858c5f30c6d42be1f6858ea15b121c41046598cb20eba855c35d03b142a60aa84a0a14f15642da50a58efa428e36b82c6a143081c2d0854aa13f02fc058812f03b242627cacf95011142760879098a137004c0028ea8a01b1684806509980b6303284bc4c70c7542563328701074d3ca679480889e4b090c68147bd85a61ef2773c2b31dcd34061b48f2499b7336c1218d00a127017c02d847ea1233ffc163508f8da20aaa843c0c3017e017c02d90870a01423602e805b18c604dc65e508b80ba016c09d814117f142263d8880f09121fd2836d06d018602c402f805b0af6111c3008d9708fd421e227847e981b303409b813d17f930366068133189937966f2822ca10b008c00b810e9f0f3e1c39c5083898a18c2840c3290ede41fe1ab907d8dee1e9283dc4d102ea06323fdc7fb0f5a070c3f650798c6241de26b8396a0eb0cdc1b1507389a218c2838c05d00b60d1c15d8300a0db1264836506f80be016c6388137198d41b62f69068a0d7017467e824319b141a606180b120cf36542235065848208fc67050638436418600983aea0bf017c82ec2411a61416e00b802504310bde02e805b067a0bda82cce130231415e1428708a0ab0a1410d464d8c9a08a2829c2bb063d41461b483bf074d413e0ee904d852608a2825c5671f894126206904786e60fc2822c6090c85410e14480d30e0941066fb82328e2f0f842d887350e2d40fe254816a9d3f06a414a8e9ea07b069c730503b88a20e042f14f2189761202747c28b0459046e0d2811a833f133c1f28f2081d7067c07581311d1d40e635b87690b6140de3b887590b0940d63ac872ca0671df43a28542a0631814320502f8b460ffa816c60f0bc540a62cf9028a05714a42a150298712150a813c1af1f3140961f68414a047149c2cf854307fe1c743a55021898e1374255501f813209ea80ec5a103fe0a8c139501b86520d6280ccd61078235a280bcd090782342a35dc74d0d76091280accfb1a1a160c68950138e4240466e882c6a01f1814321500d83fe152a805c08300fe134426050099f42143a803c4951fad401616486df0f0e184a801c07d00320204015821904f940062a28fff8e921b6a7fec2b305913fd603e807f1fe93fee08081909ff317dc30a4ff78a5215127fac4d503ae063a7f9c3dd0b113fc60e883109fdf01f4040827c9fdb00e40354feb89b212b27f4c7710e92150a7f3c7590b0d3f9600c802b04313f6e7ed86149fc701f4040827a9fc3020c04085929fbb17dc7ee4dd59baa) (ReplayFast.packedGroup 6 0x4046a08c850a36056c628813d0f4d2e0605383df17760ef406180b1088e0ef41e08b811b292f3e0618bc98162111a5e0c4d703252ef613080869777029c1ef83bd078241e45c0c05b216a2bca053c2090266029c3d84b2383ba434257ac65f0c311a367d085148c9f174c2e784828c97066465d451d8426154a168c4d708290a2e774868f022d04160e3819901c639da053c28b15ea055c09783df04120ef41e08105014e2f7c660805d17be32e458680e3018602c470386651c662f44668851918ee111a053c10507be0f04104803b05162bd40ab812f077a01740538cb9177a416c61b80cf195e0fec65a82431af9029e082828b15ea055c1ef820905a2029c06780d71781029e1de8c37080e0fec0ab812f0a3a00ec0718bc1014e416c658451d8076038c70386650a3a2f1482d807b06de192c5dd451d9c0e31f433342d1820a0f7c1e0820905162bd40ab812f01c6330430f8e0704820a143328e330e221f345e88f1b21aa334c21090a6820b0f7c1e08209007604bc14580e3077a030c05880d50332041428e844707f6103c2098409179e2c8c5f08c391a7d041606a83df0782082401d812f05160ef46008b230d1a2e041de80c30162111c2058bdf0332082407183df1a7e01ec20c836f1a8a0a4c71d867b0e820b4c168864f03ba04125c0cb23078200ec0718bc917c22e040538ce297930ef406180b1088e0fec59180d5007630fc3478db50ce619ac6088e9920b62f22346c0d5025e009c00b85030a321a3421e83968d1b0664071868d17a2350a5efd0b517bd30061ef83c1041204bc14583bd092e066406a803b18023ad45e74bd380ea01ec5e94bcf818602c422383fb00ba2f3c03a8c111a3633fc338842105121d02600c0c30162111c0cc80e300ba10442058d1700f6346c67f82891f3d2e0606a803b002e009461f868f0ce63b0c04340a783ba08fc03a80cf1d3219947198e250c96045c1d180a704510a2e10481330202016c6008b8107be0ef41e183c1051641a265dc0d91c352bd61048af5026632ec1ef805b078631ca65dc20902022bd484c83df077a016c65f8af1078232ec6374cbf841204cc57a4cbb818602c46934c61808e041a5efc0c30162104486b844695eb2bd406a80d7019e0f7c1e083bd1a5e2f7c6308cbe95eb082457a83df0782017465d8d091c0e34ba65dc20900762bd4035905b20d52bd657a8cc3077a42d406180b11976349e29090ce999f038c08b4cc38412040402d81590f612f460d3811695eb0f7c1e0805d1a1219b436986650e223894060805f004a406469784210ab20a2412082ab1c9216c41308fbb1a4d0f7e1de80c30162017c57a83df16ca2f4402f83df16ca2bd465dc3bd170241a263ec03b1f450f7e6bb83de98c342d476b4c4f834e04521efc3df15e92e0628d82dc87bf017c1ef8b8097a3148483343df877a3bdc1ef4b81877a030c0588da320cd2bd602f8af51986082457a805f00b6313c07181012166017465d8e070cce383c01d81069647038c5914b3581c63a92591cea51c0d2bd6591819900b6017c0ce8c7d15ea368402d805f15ea0ef48344b2384120ef406180b11646111c59a8b811b2a040431781929703030c05883bd088e04f402f805b0816104c3188af5170201ec5aa8b87083a134a59ac0c301620ef4223805f0412017459a8c6117a231de209863098c3016c02f805d18c2038c06180b1088e0fec01d8c111d4e19d261fc0e30f11309611f8ce49647082461286a50cd204f402f805d00b62c8c6308c3b81c63862591c13d01aa3a645918c3589aa18c2591c05f002e00947938b22984b140c104813d01aa071a60ec041182303440444c0182b61ec25ffc041020d1ede08386890d391c3602080d11f290f1e16781188413351c02f805d17fe08246858f8b183908261e3803f17fe351c104805f0f6e14742908c11033a1c345b286308e1b0354281805f00b63e2c6008c2504821c32608c05f18223e2c66347b797fe351c1de8c351876017c6d587b7182130ee5ff83bd216d30d606180b1077a111c1e3803f17fe351c104805f038230d482f906f217635a261ac19d01aa030c058844700be016c3db8c01026e3b6c61f8c250846090403586651f7e1d0461d807521951ede0aa8ef48f6b0b4c3c0470d826e1c32387c6070f6d022e134808a878f017c6bb8bff1ab2351c61a8155077a3bd46bb8bff00be016c63b8d470a42333c09b8d59186a055424283c70c3e1c3c3da8c0f8f0618625ffd0c520ae0f046bb8d4700b614846a48bff026e303a6a4cd4920ad431682b812f078235dc6a383bd1dea0ef45b19068a0af43141e08209083e35dc6a383bd00be017486d81a7218e342480c8d2f0ab2035c120905709a5431e1de8d47078243640aa8497218d43661de8d4721b2431286dc05b18de2ffc0aa90d98c3e10f425050c58782351c1de80c3016243148428497088d4316862906920f31474318507783ba089a76dc05d00be30741428c249af3017c02d85dd0bae120a6bbc3bd216a18c41de90769aeb0f0c1e28d589a8f08246a0c4d905b934f630a8def0591134e06b8241050a1d0470d8665000601aa1efcb83078a2dda104c3bd1a8241e410483c107860f7c26985171af10f7e104907907bd1f1e0f0821a8e1b3b6c03546ab8b42081c1668fff0a950f7e1de83c10786))) (q (q (ReplayFast.packedGroup 6 0x290c53b90ff899643fa891c5990c4a17d430a877d0eb61d7c87a84c714f9438651e8a6914e629b426590e0a1a329ac5428a8314ea29042639122a19f3d5488e90ce9dd3166477490f4a19f3b447aa897f1302262c26e90cf20b60f6c4b9859b0ad644fc4c250cf93023d544bf898b09ba26242f984c71e3218941ed89830b3218ec75290cf0f1e0c9c12382bb0e5e4344192513fa1ea382c892513d8b421d7a441c2070402220a89dc3370c8d44e66d8902aa26f08cc2b44f1f8a663c7a89ac6df223d44ce2cf90fea26317bc61a511d884a4472897c7470de944b629482010a8944ae02b839aa25316743c7512782ca091c19151258b4a17e431b51238b3643fa68fc2b31a3d44860ff8d8ea23f170416346dda03e094436e45118a22407a88ec43d07e9397610390ca950f24cc4c38a81150e273c54682070bfa397288dc9312206241a88cc1fd11a1445e15d8f890662180c1828c1105f122561008894a22b07f446a511393a2241c4e589cd0b3a14a4103910e9e8b07047a251118a4e443e2fa8d8ea21b0acc2fe871ea217080444451098c4617cc86e510783861a32852c20705664294309506782ea3d3a048c091031e419c0c85105889e183c092847c933316944cc51038bfa17a47354549a1221522880c5f50c2943fe2f59042a1fb179c73550fb840e43e615982c699ff134467f50f78ee21d6487a50ed8b3243b228ec033003e147287ac52d0b4a1612879c59d0b3623d27bbcf770c5943c615d8331063d43be87785a10b3e2492877c9450b462972876c59d0b36248228ec38106e61472875c5530aee0e5a874c59b0b3227ca873c59b0b32294a872c59b0b32297a871c60d08f2120c0928573094143862d29036a1bf176c6e050dd8bd63cda452c37908560fca451c8a3115222942d28fb8a1b716643af50d9938e0ca453950d182ca12ba867c97f130625844a989811312261c4c584dd0b320ca43c850cd835606bc19050cb8c4a14a42cc90c79b621512862c5991d3140de31285290b3240da85dc2750aa542de21883f8a16b031c1a850a78c0e178a84dc5e70bd2269283cc0a71009417e05388028fdb029c3f64c33865230ca7d5c0a710012eee0188bba9e8f0acc1654ec3804e417a288cf551d86135c12383db20b63eac2888f4720f2426c85390b3087a29d2859c5f30132135c1ed84dd2166184c3be87850e521cfc6a3850f02ca07040c750b3890e10e451250a78bd6091c752509b8bd60f6c7528a84a0f3135c7be85eb07b63a945414f338b323cca7b2c12519753d1e82d85eb048e0f6c7528a6a8dbb3d1c218802707f114467aa84d701323eac7be8ec307b629bc5478a8d09ae144421e8a788a233d946a3902102ca172c0c8818f0202070416486dd0e7e1442837c5cb058d41ae2fd83290c7141a60e580caa0cf073c0874ec3a0b63b0a82fc0c307f1416e2f78d949a2f0d1c68b503581be063a761c24707b63b0a7a3c4d7010610c421f8f4702da032a6f7c60b0ad1345e30486488b7337bc73245b79a2e16dc2dc8589206a12c268bc78d1dea1c9c68b4f1b9e361e8282bc11f006941368528618a087188c78b503f8bb611e27b1cf630eb940963be8618a04737441665019a19a1df27b2c5f31ec93f0601a82c31f77114c2f14fb38bfe19027d5cf4d0c813e860948f9f88a603fa7cac4dd21a93e2e55784dd15413da62cc85291d711ce639387389eaf007c10c4f478c62175421f8ef1063d30e61d98c389e73014c13f479b8f36184a2c5c52d0b4a162a78fc1e50aa530f661e861698673d1c30b4c29985230cc31a8c309e371dfc7324f198bce262278bc75f0efa399277ac6251ed11f6605387d89dd33ce46f94edb8be6363a76cc0a70fe93b0e4c189871d6b17a47524ea78bfe1912752c6250b3214a47b44e998c463a3e2f98f369cef39a430c4e49861a2da238bc41d0e2d388e02b8f189c3f06ec78b4e11833a3b626f6c1a11c45372603a90429b570e248114da181aa387a5ffc28d065d022e0728bfe8087010c0454d7d834640fa6bbc4cf204935262108fc09a8f131c7ab4d45851a09223cac0d90f290f8e20e83e28f1700e43c546e98bce1ba2288c4c70a21350e2688f1e995f07b46574bdf836e2f7a6a0c5991f6534fe194876e8ef3033c3bc4d2786123f52669ccd30136007400f825f01920fca68dc5590c99345e2e384b099ff05d466dc4bf0bc20c8a669c0b5016e097c01983f299a3188c3b84cc3840e09c2660c1e3046532fe15d82f8867b0cf48224cbb893611ea65cc1ff0b423e1265ac02f00360862658c6070c8532be16f8236990f078c11b4c8581ae193263ece1100d531e62f082fc86bb0d747d54c77827a00ec78e4c6986d20eaa154c2630551193684d864c98b707847474c398c0e113c27b8478986f28f42d1892a980300e46004c2583ca085a29cc539006930460f58dc89803033c6f6806a97c3336c1208c2497bf10b425d850097a303e472d43eb8a760fac2c74bbb803e043a5dac1b906a12e0612b82768803132c20047a78566198a35ac59f1b1d0f7e29386150efa1d143b986290a8508262ac904c814f030c058805d00b60ef410483df014e2e041e1803b0782318c63c8bdf176a31a406782410f4e111c1fd8c870ab2416c62d808b0d6a413a3d3c05b1702017405383df04120f0c6318c690482) (ReplayFast.packedGroup 6 0x15ac82d8553237e0c9c8d8850b186e3e548be450ba36246d48d584870a1614243c88a2ca36b470c2f58619236a1df43bd875f1b023c7c2838df0a38b13dc7aa51c38c4e189453751c194fa121c51651bf9d0a084c8dec2c10639463615985f705ad35e60b8816d02ea01fc29985311b6635e48c651bb8bbe14cc8a951b1a36229f453b85a514f146ae2f591ab235a0d6437a877f1d3f399474f51ada35a27e28dac5eb235618648da87870dee0d644ff89fd0b4a280a8dcd12303fa46de46684c7119d462e087918aa35729ec5388a91151a24d48d58a88a36b46d42f985f5151546d6309877b0f0e360437b86391406236449b91b385460d5a8d8c6e914f946be4c48981090e25aa8d6c48713d146ae2638dfaa35302e481151a7814e1eb2010c07f004246428d2cf910639468e01281f504b2032a8d0c4c714e1467e03f802b22a527962f985f70bea27928cec9ab09ba264239cc3dd0e71466e1fa842d1f654666313862513211ce6263850d0e7212ba8cbc0bf1af314046bc518ba3160c7c0d7818ca32b168c4bc51938996131c4ba5191863e0c840408f90a31f01fc0408320a31b3e4401a918782e2454a7c8c2c11f2137762f58ddca1bf437c8c150058bd60b2480286df1ba216ec3c38721149e185c8c350058bd60b248028dd1149e4624390518b831a064406d81d8a313189c3128aa09e7f1e1c79f51878996131c4de50b7a16e10528c2c3370c85455e15d83470c12455c1805183866e19128c0c37307e545fe1ee85c6a2fb45f42cd859d125145f64a685a314cd441e24491069297252c2cd859d124d252e4a585a314c945ee0ea8362a0ff41fc31c517983fa0b1a8a6c165048e16da811c0c5037a374a2e3c4c70c4a1e3439387710eb213746a3902102ca171c2df85890c76091c8a646c7a0461b1a8bbc6230c4e2a8a7fdc5eb0e421dc46e886c9059609c40428ffaa2eb0aec1a3831ea2e70aec1a3831ca2e307f487c516f8bee43728b6c4c714dd45ae2f985f713cd45a673290a39b1e1df42e490a2a2cf17048484f77840e3dda8b2c4cb098e29328b1c94d0b422ada8b0c211041e00d28afcfff1f092a4e2d0915a9497132c2638a4a911b081c100888c949f293c26484c714ad293e54984cb149d0d861888360a2bb137469f515b840e450a8acc2070402224a8abcc11063939ae2fb8e6aa2ab2654263899ea2a70c8c18f829904bd29462f38e76940b281426384cb14a1281652c84c9152927c68a889f1099228128a8c4c7099627ba445c20711153bd619082471de9453e2f38f36a29b0c9c190514b8bbe0c728a4cd8d0c25451e02a8398a28b04047fe48e183fa238288ec2bb06860c7287ac3290c2e30cc3bd85071b021dba543c32921a9144626e872b0f42351c6f881651eb512ae255905b21e912ae87a913b09562a0428889330b42261c5468f55223a2a3c8188d17150d447649985a114de189c88e85f30bd639aa288c4ab1eaa29bc288911d898e447453c45118a2243d28a1c5eb1eed45061948458895743d4255913b8bda3652862ca75125a32e446750b38bd62a1472e89369e3f29cc2648a489dd3166c2cc8a4089573d5425585ef1b2a438a761cdd121f139ce78f825e8dbb25fc4c588f7130226142ce8e72895712ac7aa90f5218a17ac36e911d1d8629c4541893514f63b462638e5c9d873d5436e911d227618947618dbd01060f6c212843f08120fe43188033070217542e7914106660c7418f8247182205942b490b31da216742db84c714fa29d47748a76a283032c12f8335063944b64e384c71391448e49584c7125943fe2cc912ca18b12ac89d8f5507b625fc78c89891316260c2cc911d1302131c26e913f130a15cc4b58487218943d67aa90e3884a0fd2868c5eb1cb9433e2f589cb1cba241a859c92f126e3ba44984ed194d629cc7748a6c9ce7137489f44ab9da212aa32fc65f0c2912ae7aa90cf0956416c1ed83f707020dcc2b585770aa644c40fb8e7314e22a4453d8a47151213742cd913e9ce717ac3128f631cca1df436b8729058e172c859859b1ce643fa859ca3d204228fa7b1c62514e629f45248a8b145a131c2cd85f5090e4372255cf55223a12aa774c5f30b323d8c87a4e9fa2022a2a255d0cf1eaa42cc2558a03140227e42f98f5513ee131c2cc85eb0c4a39aa255c5990bd618946de83db095629c45488a7b09ba131c89f878f0f1a2a243978d81204234fc22490e313a11d9e15d8324895714a42cc8dbd07b63ba486884ab14fa17cc3b1cd8f0402233a255c5290b3217ac31284c71dea40dc1478f170bd61e3c397875f0de61c846e885551cd616fc3b184ab09b616d23b1c7670dda1d8c34d85bf0b8217dc25584b105923a7c870ceaf06b14346294859914e617cc7dacd8f040223327b2c5991f6a40aa774c5990bd618947749123151629dc2f984dd098e43743c8848b090e0ca443a8a271eca2732774c59914d229cc5368ee90b4a44fc2829036a1673d5486790d10c4a36f45358a85150627ec53a84dd098e43842ce90b3125d43862f985eb21ba18ec2458487065221cc5128f65139543461ed90d10b3243845388a9114f61374263913f22862a22870c59921c243fc8a091438bd6166431287710e9215cc865902b04023f2a8a0c4c9098e28fa87fca3d14d243fc53950e18b3217ac87091231516)) (q (ReplayFast.packedGroup 6 0x247426585e90ee21d244858991040e15ec51983890a95242e7d2808b1ec644ec0fc91c7121624fc48e84cb0bd215ec4f5849d0ae23f5c18390d893d7132c2f48f6322ad2476526891d12ea30dc868490b8bd245444b189ef141615ec3b889eb0e92242a49fc5e9140a2a8c49f8e5d1329402626e84c7063a0c8c19381650c7640062df876c9f0f3e1c2874fff840e3fea7e3cd3f1bbf377c87c45878a52161a363c2070d8e09c27d2c08b0bda05d42688fa50c023f647aa844f09f213d42618fc7114a0fcc15d82c3003e39a406d80b5021e026c24e818f1fcf051423f4fa589a205d404585ed0c023f647aa844f09f23cb483683e91f8e0aec7c880971cd236ac7d2818e9f8f3f1c8a94ea58c4a44e2718c6cb0e9936ae08680970321022e2f68d95011526e62638a6a936f1d142f582070ebe3fdc8b64971898e25fa41bc1ff106d21f643e8a990c4a441a4b7d0f91ffe3fda490d0911fed245e3b885291fcd22f6111855a8a93051c0a5818c880743cc8a9408b81160e2e19b8dd6870f17a44dd8f771235022e0fc91c7200a152404589a314ba25144f084cb070e189c8e28a98870f17ac3908dd121f207f4473408b8a9215ec0fc808b238a292a045d0050c4a22f48e3898313f6245c04591c514d5022e2f58625220e1e3c38e878d07ba45341ff840300ee0e2c1c38625125e272c159808a922f17ac8e38920917b471c4b78a19122e26dc2f584cb117915262f690830a911cee80082c68e471b8416c45498af607e48e385ed200a1c8c39d8dab130e25c42e185c513720e24839893d040e15224b8c5e9200a25c26d5c5e90c4e261c4b8c7211ba21d1c4af8389214224ca4afc92521f6270239dc5e912e2189c8e28a328e4707e48e390050e461cec1c486250bd244e2485c38911063502391c1f90af61c8c2f4890b1cba244a485d1c512d91c8e31285e9238e4014391873b07120f74718473b8c4a17a43908dd112e626ec87d891a8e47242c31285e9238e4014308878d0ebe1c843798dd123960f74893914d1d4a0ac40b2824706423ecc19384d912d6257c097873b09221c8c34d90e11bb91cee3af873b0a19257e2f48fb309b218943af86f312be39746ee8359027e210a4afd00903862172485d00513d2257c31285e9238e1e3c390871d1ba2242c1c489ad87ba0ffa485c90b21f626b24afc95f07ba36ac2b88966917b1c846e890f903fa22f2490c9bf1242472439049b9a38a29324b8c9b912323ddc4b851cb922226cc87d8968a24f17a41ee86270f1a3a94893914ca39323146e89170a38f43b487751bf8bd2432a8a6c727229946ee23e847f085e14028bbc01d005e45da8dcc18d031e46d6026810ea25318948945199891228aa8cac0c7088d462e1938dd6a14f1144853517d88a2178a36ec98707ba15c436e5177821e036a8abca21220e21ba8a6c3dd095e13647d9511589a23df286cc92b14da27dc86c8dfa83f315d40fc4f8186463e0418f50f3803a00bc8c54f4182ae3d02802c3471bad3d86152829f1d613a66151908084b3132c4b941f9a0b609640fc4e6986a2374a55dc6230c4a2aea12cc17509a215dc7aa82590bc2130c28e8df3885a0fca12cc259064535e63c187550ab523fe4b9917f13151ce61598ddc8d1b04948ab41f98aee07e2285c3031ec107e60fc898903f2416c2858981232623fc8d791991e3239a430b895283f3142c82d81f88b6f05ec1b141f99af21ce461b91c30bd61e3c38e8df313a229c45158a8d126a208c52382b307ba40bc201838b070e1a34244808b8bd618b436f8ddd058e07e413385b701ca1a2c045468d94e230dc2f591c30f1e291c54683dd0e3a100c04289d1056618b436f868d038243e48028267020216dc0b2818a9be71ce461b91c30bd61d7c3be8df3090e3fe44da4df38bd61d7c3be916f1be639ce2b589cc9af31ce461b91c30bd629ec73589c892971cf430947398e72168c2cd89328e7329142ce891a8a17416c28591af129645d40b28d1709b225cc4bf89870e7226024a5c50b20b6252a47fd0f3232a23fa4a5c97312fe261c1ee856b0db9142e82d850b129509668a9801d006609641cb8e7281b706340c880db01350bfe09282fe92974624527894b0bd629c453d8a8d148e0f742e3c5c7152245d48a691728a1746c428590f120b605947c4824722ee30dc15d8d79222a45f26bccc370bd635e48e18a4914e63a64547450b8a1646c61a39044a35711b42f15177986e470c51f8a6914f246ac74cc3dd0b6d30de61b84cb098e28f261bca3f099229a2285c5eb0576416c2858c369af33a642438a13144245fc5144c379ec630dc8be8a2d14fa1d7c2439024986f17cc8218e65186e46ac3bd877f09ba14446c086370b0224cc2d18a448a17142c6bc49f19426132c511450ba0b6142c1cb805100aa27c2285d05b057617bc1bb860d0a153d8e31291769af3416c15d8f631af13cfe79f86df058e17142e08f369ec700748a981650ad63d8c28591158be617ac73290430efa1dec3bf8c370dae1ca46c091ab09ba144425686370b9616041639115126546ae51f859b14f1142e7b18e650efa1b5c36291230c5646e428582cd064e040418e89f1048e02141384f639ec62a3a4f8c4c51e3e448c4f881931cca07043c386f71cf646da3d6c05b213e029c0ac87ac9af346ac6bc91baa357) (ReplayFast.packedGroup 6 0x12b6103863b0e421e3c1938dd10e5e0c7c16381650b9612b24a6c895113524662cc81ff12312256294859922410d863bd87851b021cfc6f8850f064e07041b0479b930e16643cd83e5098e189c2f4808b03e646bc26e875f0f3e4494437c57313091e6e4c383e5033e131c3138599129913e62f9879a89eb21bc2a243e587ca0e1c0cf81f30be613e449184f489f30e1c4c8852911f216842f9912111390f961f2819f03e602444bf892b0be6168427aca6f0a523ed2048c89502ea113c7aa84d1063e454c26184f909ea0d0c00e802500660fcc0488fb087cb067c0f9863312be24e41f249798be61684282c20722d10f964958623040e25e41f2912d13ee14147e349798b42456c4e3495f83e618cc4bf893982ea3d5427c8f80904b166448c468d98220c021f2c4c7225a43d44fb41f38b8e07e454781f30dba42cc4c541f38b8e2a3c2948923126e07cc0cf817521e2274c2fb912111b107ce0cf85c703e61b742f38937151e39744c541f3833e171c0ba832322a607cc00e8c11063e370c2688895233e24dc54783e513a60d144c5868d09962924048843123451a362f38e5c87cb05d48cf82cf1f02408c7aa419f811607e40cf8a82870f05d41918c1122a6370c268919f070e45dc0e8818f19a63af21c3c175064607cc18f833509a237348d183e51b2e130a06dc4d102ea171c2f085db05760b0c7a484c31fb213d427c8e69018202d41c383e907e6229400f80db0136063c0a98fe68c7b12ac26044038d8a1bca0cfc5e90116171c53d8923126a2a342018989033e274487881751da229c20cfc207152217a455d82b3033e24e4538419f8566081c2f4817509a2067c18f83210baa091c7ff84cb1b2a291a0cfc175104220941938335066618f42658a471b9a067c065463d89a205d42fd82b31ff618ec12384d919b5100e0458a7b1312100c53884c70d19100e04585c715762a4453d898914022a342948821126a248c0ba84d10d1a132c523895f13a20aec44a8403063e0c8c8a98dab064e0d141238c1103e602447cc83e51e5a350c2ec84d9085e18f42b485a51511257e10385e921f60acc2fd8fc70daa1c7c26c84491e911a3649a90d11519171e2e381f914ea257c2e381f90d1a47144dc468d925e2a042ce86250bce1c843bf898312f2272c3468873091618624bcc5e715021894497859d0e42374488c90f892bf171c04581f91505171e2e38a790a52248c496895f1302081c4bc900f221e29da4bcc92d1302081c1a3896f1391257e2e3808b14f525362f48e76920f1be4338486f8e92303a331c4fd0c81171e8e2808b03f2171c8e189230bd2198c43791230ebe1df4880900f126121be8e18923120e131c4b8916d040e25bc4e3868d10de122c4db9024920f470c8228923120e254c4e7900f2225241e2f487211ba2440c87d900f1309198e8e18923064e0d1c33189cf22da2532331c6070bd214a44af912311ee241c15985f70ebe446c8b786630dc61214243844905b2244c088867e92bf257c4b8912d040e25ba4afc94d219e254a4a6c5e91cd5242e48586188b8f47148e18923011624d45468a711312081c26385e90e421dc46e887470d9243e46a089d1070a45cc2e3824707b60f746618a47010a0b4249fc5f71a3d24e62639012924716842cc8932923b091c13749198c26242e6c68ff68117242c04581f914e9242e0458a7922764454045892d0bd218942cc8c370ee21d2451f8981040e15ec6a083891445225601791868c43025c5e043e989a205d41f48dab1f210e1e0ec91b8811707e41c38a81070e07e404585ed11fe44544c18a850bd629ac8bf913b14810e1e3109117011617b40fc91151ec6242c48c8387112a247489d9164923b17a488b87211ba2273c87d8932870f0e1c43ec4c51ef90e1e2cc85e90e4221f48bf859922760e1a43ec92b10fa271a48cd115123a24644c3491da276464a48cc599121644542f4891922fe44ec4b9491991f246fc0ff889c9217022c88a8f630bd207e43109117121624648b18aa3129a279c2638f76923316642f486dd0e42274c15990110d97081c365490b8bd226ac4819155115207fc86548ff9b2a43b2445c201111522566ca90ee90fb081c76146dd898e29ca365c895120518f62c38e0b0c79188604581f91f4a3d8c89d91c70d96292c36e8621150a137443e88ff134625142f5875f0f1a1e7c3938d3f13c20aec804824711ce07f41518d8a91ff13741ee917f227e17ac2b889a090fb137452e89770bd61d7c3cf91250ae2296a310c6011496471c54e8939153226342f5857b146221f424e85710c422a5c1838dfb0652275a36eca0f142227cc503917f0bd62592365c1f92276471c0458fa51ec617a448584c7127e1dc43a486dd0d9645fc2bd898711fe246444883890402152a47fc57b13d628a2365c4c70bd21e34393862d0dbe1b2c47f8979124a257c15d9009118e091c48e48ff89ba131c2f4875f0f3e449447f8571124523fe2f484c71cba17a447f46dd9216131c2f4808b1f4a3d8c0fc913b238e1dc43a48a490dba26ac4a6857b147627ae1c490a08dbb022c49b890b011644ec0fc91c7098e3e942f48f630ee21d24524857b0dba28b410383891a8124fe0fc808b2276242c2f491c7140627b48bf89fe923b081c151826e92173e944958fa501163d8c89d81f9238e)))) (q (q (q (ReplayFast.packedGroup 6 0x2642f78c3500fa111c6698ee50c62030c0638425030225744cc8f810bc2177c40d49998576297419185dd217525760c081891a8625746ae8cc91b9a35946b58c2f194e35bc1e084a9027a217a4aec315061a056c15d82e5063d228e30c89e50efa1dec36b8d810dc20b2c45182f512ba37644d442f58dd2435426c84ab1a860bd44cc47ad8f5a347c0ac803508ce387c22e84ab0705354e15d8d530c1e0c742f1832708a200d483c8fab014e417c37485a50ffd37c669a82411a1d377e2f78c35012214bc2a98e870b21374e2f58f189b870a6c11a4d5782f205f40b14d379efe37cc23c4ccd885e0eea618c6d50dbe1b843c38e6513a230a62fd8f6a941736cc8cb803487e713441f9499b890a01f482f8a99006a047c63a810b1f3d0fce22b817307e637cc26143f389a2282c25f83f302e636ca4ccc999133505be0b784be91db134487142f5a33a13742d2898e837f15ac2f78c35037e02447bc8f5c837f014404c8397011e17bc61a85510c62111c66984d10312061c0c08277018e06fc1ba83711b863f4451d82b10bb60aec18b903f11b230a4242848302220bd461888af0c6a31dc6a88d070ab223b263bc5f31fbe3d4a618cc311a6d0bd669c8d5718ee33320dfc37506e20c5418682bb14ba414c1bb82f502b504860b68345039604840df4dcd8312061c0b14dc386ee183c7c04dab807601b26cbc0e30332386a51dca3b20ca3362122c1fd048929b653785a514d9362e0de847a9aab183c1bb4d538c1e3eea66dc5e713ca3cda15ec2bd19b535060288e9a9a670b842f14cef8c1e04948dd847f018e0eea665c46908ba178a618ccef1862332c6aa8a3b18ed347e08f81589477090c51d4cdb857e00d2669c429088d330e05387c0993321742458a2298eb05e40be815b02c604941864c0f8386132c28a4abb825a11ea54cc879233229ea54acaa31531296652c83dd15291186230847502b52aa62658a488f6b31d46888d371aaa1ed466548af915a13744574aa3a3822a4254ec60f1be92a6654c861915212a663c2873f0a1a29f252ecf710941296e8d68a009497354c69a8355199128ee8328cfc946734cc2548c989463015408740f78dca1e8207ac0f501ee178a508c0b7018e07620e7c1cf20d1282e26884bc940f377c8354a058446371a4f9c4dd14e127be047818e93d7115c25f49e18a5e3d0a4eecf1b216126568268994936f0ca43ba49ab86663bc24d1c08f04f5267e489848d10892676514848d10ed264623f8f0308f1263629490289287091c4a1495f82ea130a4a6c2691801250e1ed8588923302d4059835091ff04cc785481b87063e422c2c435088a3ec2282c5290b0913ae61a809083f307e4275881b12462a3c49985f30a0a261a40dc5290b3213ac0fc881b126e263447b481b83f214a42cc881b03f224644c5481b840e13d23cdc347201d1d8e3118625151d1b7619483568b8f13bc81843ff840e442a0fcc63b0b8e024434681f9238e2a34523868d14e20f7431285e90ee21c6c22083ff071228aa346c4e91ea918ee21e80908b8f0244287c4d51ef913ae73f809087d31b7c83743879c6209ca0fcca710992291a0f9c3892019067e1a4864281b713542759066812307cc0fc809114e9022e0f981f901222a9c31289410b3a022c55485c7155603062f38f16812307e40f98a810122132c06d85d503e607e4060409183f2036c2ea88ff033e179c0f985c7150a0244535917f0183365452040918b8e07e404880db0baa23fc15d82c30bb60ac42f0819f0c4a07cc0ba84d11eaa130c26c91a907b6030424284870916260c4af81d11ce23772060c1f903e6067c2e380db150a3d5426c84d11fb217cc30985e109a205d426182c30ef61e146c0873f1bc2143c19381c10642374c8dc818f0182264206dc09103e607e406d83871371036e2e3819f0bce07cc0fc8a85125e16748214091833e07cc0fc85c701220aec06d862513720fa2048c5c70c7607cc0fc8091137118ee2e3819f03e607e404887630dba183c2f386250f36122c4978a8514d621cc89485f309ba0494397863b20120c9c346479b8bce3a3c2f389a712923cfc0fe88ea8ec718941f4c3e90dbb167449743e98bce1d7c3cf89cb150a27ec8ae8a6a83e7022c0f982b105760fa436e899b155e250c4ee82071c851b764a6819f0b8e0fa453e85f30a5216643b143e98dba07cc15d85e10b8e067c3cd848b10ee261c491881f139e2a3c40d89330c46456c262916d099605d426183e914891e6e0f982bb033e1b742e3916b0f36273c852893293230fa4669479b8dba261a1b0c4dd06c11b764a6879b033e14a42cc81f3057617542e386dd126e26362f98eb911111b7629485990c4a1b742f98eb91156456c6ca8c368dbb1b748ad89d2929b067c2e3894d11ed24662f989191135257e096885d10f611fc89f8f10929b262c2f9894c8f3707cc26885398baa18c229bd1670a8912b630585e307cb14dc29c41f387ca07cc2568943040e16840cf85c7156217cc8b444ad83e60f942e3819f14fa166429485f3111a363a1f2c1f3133607cc47d83e5095a17cc44a889e8123024449c44ad83e6171c4cf43e583e6022c4ce41f3833e0f94263879b12be07cc26e89330be6189c2f485a10959257e0cf879b07ca131c2cc852903e617cc26e8eb9111217cc2cc86270bd2) (ReplayFast.packedGroup 6 0xbd48d790f910350bd60f384d50116278402c8bc91fa2300c4f286150f0a1cfc2a788ed04a20204107821103ee2fec26884c505ea280c53e81bf0a2a14341a881c114961eb4080817f11460c7c1aa82b11466265217ac05909aa022c4f0854f11da2f247e88c0304a20204107821103ee2fec0f384d10bde282c0df8351179e047c2288383076a073c2808a4b08ce11943d687b50bc6040415882f5209a0ca431a895912aa25441ee8d6c941713547e88c0313ca18543c2873f09a213144fc8dff13ed047e01a8171232101665fd808b09aa134408b827d0aa602041298531023e0164505411f8bbe17740b8810b01ff047c07f4bfb8aa22fea601c2bb15392f260f3830d057617bc603808b1806045c13f811d8116083c10881e7061a0aec53684d5022e17bc6048453023a36cc5e44c09824a183c15d84d509a2178c6778a0b02aa05c407f4c078a623016307917c823b0aec5369161057629b413e855304a6177402c803502e2042c08e4c0383ce022c08b85ef18060e5c108827e98070c3415d8d5497f7045c13f808a97f30c640c54bf590da2fce2458a3e976b25fc2648972955313244f64a9f892e0c5254ac60b1f7529b603f80810645297653d84cb148d0166086805893d72aa453e49bd810626f24f3c50117be26a60de831e8e47063c74081908117022c7a545b9899627b2230c2f905fe0c520b9c17313d50b2e227902c84273afc26041bf81664652045c4c509aa022c4f384d709a206fc7ae41e78bde30d42f7863108c20b2c0e8817b09ae13440fb811721e226a40f3826113c2438c1af856b064e380c1098aa3235e2a644ce86e90b721c8c2d2813510e9084e250821313e737c446b42138942084c3bacd0f1a6a090446c42138eea329c6878be91a6a35ac86a80cf048201dc0d18293083636420f3c2cb02f611840f381cd03aa131404582130586006400b825b0196279e2128f5c93b306cc4ccc0f902590b2e268846103ee045c2f789d91fc62784108820f06ca09ec1b183271c5a0cc418b83190622062c080810b028e05544f38aa3235e16e44e8905f0bf60acc01a82cb0a62114436a85e31b02182c4cc876e8b73206c15985b90595279e198832708c227840fb89e71522228e2b588a313160acc4e949e786620cd419384d113c211840fb82f50ad629ec4f989e70a0127ce46b89f309ba34841208d4a93e72a8454f89db0b4a088c69149e7884e10a423d42f58be63d4c3bd8d810c7215ac17a88a3056627342d289ce93b313140458461022e0b0c742805303160c641b144618bde118431849bd86e600d2230c11704fe131426884d708c207440bd81cd011643c429785531b8a04b42508f5d090214741f8842d08f526a6878831087ef0fdc29883730aa5266e00e803321d5059e0b38c13026e3012230c11704fe11841b148af919e088c53b4461898a022c26b82c30a5e154c08b831903160154875851d1eb90b0e2978590837f14741f84167826604f46284117837e17bc318818706ca0b0c08b852f13c235042a94117837e17bc318818121e20c440978d95030e0b0c1b1856b066608e4193818909a2131461a835300fa02448718261011e025413b831713520e5c0138377135617c42308417115e12140a7816715222a5408b89bd13ce29720b3c417012209841a9899b02ce26f44f98c6b189231947638c52937b2fe45fd8bf317ea03541428077032e38da0b3c41702ce27cc6468c97195632740cc89bc933743c41a990d505ea266c08bc1a702ce276407181170d1e1a4470786a518c2322406a81c493b3302c6038c09137b01ec269499b9ea61dec37090d50dd23d8c4cd8a5d058a0b6466d89c909ba26f42cd89d894bb31546228c571d8e312a4cdcbf3180612a453648afa1e211842f8815b022222bc55191af0e46274415982d90cc21e946f089999f1629ec26e86390b4a2a7a457d0f1082e17c4048826106a6266452e899b115e2a444f3cf6313160b147ee914f13ce166c4e248af882e22bc4f9c9f314f5297660f8c13184e3104621828514b922be048826106a6435417a8bb5058a31dc86988ae976b304c6138c41184229760ce80d900f638da4d4c1bf0bde18c40c3818105860d8c61a809104ee0c5c129809521e20c440c484d100fa154c2ee85311352053c07f8a0a935343c4188815b00b6415a4cdcd4b195a335c7638d20933330646738cdd19663b1c64842c3837e17bc318818109a230d46ca807d009e3a1c0f383230642084c2f085df011e278487185510586009c1c183b513550b0e1618db3088d1c8e55189e51cca206c3bd82b30e4525761bf83f09037272424389b48db3280419489d0837f06fc6ef89e1012a17bc61a856b00fa206c52d91af133207dc10782750a9e25748668d53038205e47c0832105620c9c36c49998bde30d440d8aa3090a06fc6ef89e1012a02642b5807d0aa617742ef85d70a6214cc13b8d37133609444cc831f02ea05c45054999864e435426c8d431b4e282c0948bb492bb46bc52d8aa3090a278404a80991ba601f42f781f7041e09d42a78d53061a25740b6817502e205f463a8c37153226740968e65208630343be859b0dae43e4428495d890a0c8c19082b1064e0b1c36c86df18621e1c08881391cca058443c481b92ba206a36cc6d9058d25762f78ed6903706fc6ef8095011e)) (q (ReplayFast.packedGroup 6 0x29ec4c089c90bee0acc270cfdb05b20c9c1b142938bde17b46fa8b13079e15f48188567162a2c245518b0708460a4c06b8e0709c2090433287c50e8137d62f785ed0a120f3c04591af0afa0acc818836315460c9c5ff4df3890a0b14080847302b5347e24282c50202056c31785230376016c0b185ef0ba217b40928473061a347c220857d06c637bc14d8f34891f123c03642c582820b126efc17521e10b1616285ed10f137662f78b63163a015c10c8033073a10e41cd42c59096376441e8201058a377c43a85731bc70f1442e4ddf8ba244442cc85a11bbd0b1641e82011bc621d42fa82c50b9639426f1c5d10ae6217424388711cfe21ec2f989791eca377e4228f4310ed37662f788729bab16846644dbb83ae148a226c2571f110f7e1d08478802b0db42268014858b149c2fa861507be1df416287450a8d36ce149828516bd368614282289b0b004c1144c7d8aaa34dc2b3805100ae2db45978acb163a413c0678c7c9adf149c7f44d6d89e2148a6b5c5d10b212d0e2cc8ea4957317442c885ed16862ccc5bc8b7716fe160c2ac8ab897f734d468d85cf0ba62fec0654d558bda46bc2f78935040e2a0a6a9c62f0bde17440408019005a01f404180af017a3f642ca839b216e111a6a5c48714e934de2f78e969a6b173c2e981b1035a11f2691ca77091621d268fc5d514d9346e2e785d3212522f62fe88bc99df399c1224cdb836206ac86f4cd7853641021bfc37f09720fe2664c2070a6d0bb62f185691bee0bb2656c25306450bb614d82ed046532ae1008536994f0fb46a146458c0e13fc3224c9d885a1ab24d4c1b71351325e227895c9923133c25e4c8d8c1e049423f4c898082034404385a31839321629a859081a709a40698dba98eb108468d463789ba360439390010c6d269683e901a92af0efc1b481e1084223b2449c8e9114e081c449490983fa07fc4d248f191e2255c0fe890891e308040ff88f098cb00f46324c7384821aca1d2c3a50e8131ae2b085e298cb090c035448f891e19aa630c2910e81123e392848e98ab00e40364c53884a4602628c1bb1b3531360f582970465312e543823901fa03140964c498e120ea4622c00d0026086a621c3731be531061f68f2c986304940b04537986216f429b4c31a1461852617c0d7211e01ba49fc5eb127d0e062ee84bf09860e046f94c278c0e190427b8c21885a0fc260cc845091624b2609c4250b1d0fbe1f784bc9813114c23f4a0b8a521d243ac8a0b0a89245e2f48916980f0a146424bff8bf637543b74ab5956a29962cf8a6497f73ab4213847897eb096c1288090950f37dc11b48278ace3672407c03b01ca03540b5811700d91fd60d38cce8fdb107c82847bd81020a5c06547b388320dbc1d347ab81ca065c0b547a9878a0ff4783470f8a1206746d0468780761a1a31fc0d700dd0d8629a8f4286b718041b087ef0c0e0d6c41084850c1e0b7426c8827150e1f8a2f8c5db0bb205d431f8f4886b70d6c300882086b70d8401180170c220d6c2f887ab0c1e0c3c087909e8be30d841ad87a909b2017c02d8cbb0fd90d6e3d4880f014e2fd41ad85f109b2017c02d8bfb19761fd22f8c7b309ba1c3a1adc60f0be2203c30987870dee18441b080bf0162017402d812f0386378c0ec835b061e32dc62682410f792fd65fa87a897f7017c02d8607197620125fac5d91eb12f3e265875e8f531ea41b085db018602fc02f805b0c1e181c5fa8bcf0fd92fd630780bf06c21ea430385f10c261dec6c080a70bb6030c02f805b17ea2f3c3f04bf5818602fc02f805b1a7e20145e7ccbb127214023d4c60f06c21ea405880bf03b218440118017061e42723d4cbcf06c21eac27c83290c1e1ea25e7c61106c2183c1879085213e1c3a5e4c175063d202e21081dd11d91fe61ed858e8feb13743fc43618186181c05f836105ba2f2428043618c0220842f88485101e184c05386010c0e183c5e4880b06c2126c3fa4361904e131c1b04bc98b9e41ca554cf830ab9292e15d8f3c946716643a2875b1f0a282e2c381f7048e09da4f9cf4304ae452a4f2c1a117fd267604c82d08a0b1664282495f89a2257a2c3c5990b0d266e2cc902a8087034c021499581a23b220b9c4d102e525662f5909a8f4f17ac3d34955826a38623ccc2950f310f7e2f483de92a315647e18e4b045523b62ac8d8504111ace359866b00d6001411448a38bd244f240dc4c90e411ed602a839686830d0419f80ca8f5b13a43baca29090e29e2391cc2f026631ca36cc07d0106105228ac12905f9079e2f08f6c804301fc04080b901763c0401040ff9f2200d4085817108a603fa08ecaa913ed045e34d86668117206c4e840598ad6416c7a5805909aa12840f384d1098a0c54045811713c2438c5fd827b1fa2145408e8a9913e514562508aa30ee9047625083151ba604744ce90430b362fd208ecd6b17d237c46ae83fd1181016682d808b022e09ec128811d1fa201640f3851518061eb454886d90e46235a08ec117011609fc26a85510a9e0164548827b04a23f440f3811d18061b6446b81bf06a21c8e69682411a0d04760f385ef061a047415d8c0480b3416c02c4515861a1c8c15d851480b317bc02c86308f5b0c641a881af031d145618c82fe85eb14cc4cd40598116045c13d805903ee2f2426a8fd11806279430a877d0dae) (ReplayFast.packedGroup 6 0x6ac5ca81ad173203540d98b9700ee06ec5d780b9173a090405c8b9d052206543ca8bb11cd61b320d5cd8501722e7476180b9173a06543768d7a824f0a2415740c581ae319205ccd85017206ac0d68b9901aa06e45d28697018a01ac33686d3024e08cc62681e3173e2e6c1548ba0824f1b3c0d540b98356031405f80b9157e00f401f8b9b174e078c11a82330c1a0bc4093837683571a5c5ca8bb103d615943cb81aa83db3c5c5d241eb97622e5434b8195018a15940d580d51a022eb47de8db50cd601c403583c3007a2ea48258b9a83572e640d78ba503622ebc0d58b97018a07ac11a82330aaa0b3c5d88e290d2a1cd43cc41eb973206bc0d581ed03d60c92680cbb1026e3e346c5803d1a022e6a6c5c1370d2e1e5c06a81951b1601ac0048fce9b17159434b819501aa1e5c7498e2f172e0a540da8ba48d2f1a5c6c2c565176135262108bb08d2f031434b8fc513c91a5e0ca85550ace2ec45d484210d2e2e540dc81b3037606b45d28b97175e2e6414a863500ee035434046979762159c5d484210d2e031411981e313cb2e6c3c9c24317411a5e5d48bb10aaa065416781190d2e1c2c1d683af00ce00340088e3b052a0a3c6de8ba48b6b06e46c545658aca2eb47d68143035a2e622b2c5650b6a2e622b2c0c5157e04dc5ca8ba30f262e7417482390466159422e8df68f273e6c09b8b9508ce2ea406a819503722e9414a81b3172e01dc38286b11c9a1e4c6a483af00d236123c9c55913c916d67cd81ad035606bc5ca8b97174a16d45ce86ed0f253e6e2118f8d175e06ec7d64f8d8842108c5d48de588be2eba4f2c467175116d609b8b990b6a1bb606b8ba08b6b06bc5d2829503622ebc31a842303562e5c03b8195018a3ac434186ed0ed216d42aa82391fa20b3c4f28b9e8f2f0b3c6268b9f051e01e4062823303c62e6c11c879708423792680c0d5018a078c8258fc5175215545d884211a023e3c5d34f19989a01e45cf4de58ace2ea26decf19173d1a4e34981188f5b0dec1dd422d834a0b4c3d687051c721ac4007822c8f5b00240058de483c301e40f0824120a916a65d88421084610745d48baf1756117c5d68c85076636f427484f70ae22a8c2d487ad1519221613c8263048622127c5c3550e821a841748e5517293dde0cc819b05e72e541798ba49ee30a0c13182aa9ed704bc09b8f63825a2e5275fc2831d7d3d6600782289e7f0f0c28c8bac9e6f066c14387409e5b01e4146870486ef0ddc7c64f2b80ba2afc632806b173600dc0f1803f006a0ddc5d34f23834a390e5d182e9172938f61448bb08d9f0ba45d146c38b060a0c03c824b04c61b0c71e87690d9e19ec721832b05593c6e6608b9a86ff095c255842d06fd3c666268f1785c62e8a3e3c0790f8d3c465cf8319172d3c1e2ac84211c9a1ac41d480130411314e2038c529de7101c5d34ef18afe16c2775c1a903422ebc25d8b969da32e542398bae9c2f2e547d68e169d93001c5d14ec784862e6a476c46311d93b165d18cd7829e23b61e18bac800f001c5cc8ec5029603e45cb81a11da62e92003c197033a066c5cb8baf174a11b423a8abf000e335c5ce400788e60c645cf8ba913b2053c5d683c3025e2ec44768d49000e3c8a476c42103c223b4761c24117413afe13182489933198c0654a9995323264246848710e124a62d0859f12513af62458a749d67185c4f14ea58a4e157272ac0d51ca93a6e60c89349d1f11dc2f14e85857a3db20b7c4d102dd39a67348b689d0317bc7594e7d8ad215f273bc29316d139c6592829315ad37ee03c8dfa9cd7108c3a047a9807e1ea2724c5ed1c9139a61498adc9ccf2ce41498ad89cbb0a4c5704e4b8a42128269bc0511a6d390e1478f9a9903386c6408011074d38de19181b50639104e06e841319a538c628080bd0195386644c8883116d382e2d182709bff0074019839a934b3f8c53680910bbe347a109c9a51a7d02f605e80b9010601fc1094dfb851a38ea010c02d003200826fac5e9206d37ce795818a9bb339343d94d57810201fc7794d1f810602042ca4cc98aaa0eba63ec201203239925ffd14913352c1e3158caa932f02040418eea8ef3159c2be43b99cfa1de2162c59f0a6d0a4e14984850772174c2e783cf08fd0a4e1dc899705260b1424285cf0ba611fc58385ed0bde15f42b3848501be17b46a98bfb0baa0744186834305fd2c1e242810102bd0ee6162812f0526052c01d83b9132e2c1c5ff80d716992ffe14982c5029600ec09784850d0e01b400880e50cce19ac58086fd1c1e1c946ab838f072204242488acb0b3e33243c54b078bde17b45b183d5235e289458388ba877317bc2f683bd07860f142be8b6516c631f41dc83cb104e015c51d4b07840237624cbc29303a60b1247dc5f71fa643e244fc89f132e07fc47d48e184822c1a446c88d11c22502270c5c9058d0a4e24282c50202056c0b185cf0bda174c14984e1024a0c344e8847909b20d8c19390d5066e274a270c485058a04040b182930b9e17b42e982cf061a138423c84d906c617b44c4832721aa0cdc4c544e1890a0b14080815b02c60a4c27085d30b9e121423c84d90bda0acc167830d02220d8c1938bff066e2a42270c2b3090a0b14080815b059e17b40b1830d022217dc27042939a3e1214162810102b604440b1812f0bda37cc092830d0526))) (q (q (ReplayFast.packedGroup 6 0x18cc5d78b970a3614041278bdf0946004c1f18baa85d72ec421082df879e2ea213cc0d7077a01e4003857f0b062eac6298ba7007e01bc332866d0da61e545d18b990ed62e540d2874108422ea421c88a4849700f4121806f0cda1b4c7b8422f81fa0a5c5cf8bb117422afc1178ba90ace3c3c7bf837d1756165c2c1824b190e30146578ba284972e7c5cd827904860ea2117c0fd052e2e7c03c829b174a2ec41408ba101ae108411782df1756314c1b984071b3215fc16183991dd6015c7308b9b0d82092a16fc0fd052e2e7c5d8822f08420a6c5d28ba101ae0b7c3618b9a85bf078c7c7422f974e0f0411780fd052e2e7c5d082df190e22145cd42df974e0f0401f822f01fa2ec42108297173e01e414d8ba505022e8416f8b9905d6090c5cd8ba31dee0fe21e3c5211b510bae06b8f230cf908be07e8bb108420a5c5cf807905362e941408ba101ae15542b0822f078e2eac32c8ba7007e0da41e082eb1d5119666428c52878f2ec45cf807907b6160c1b7859705d622fc1e08ba71f1e2e6c13c83a984c62242175c5550842035c00380b9157e090c5cd8ba31f1e2e9c1e083bf07522eb472682090e0a06945ca40fd80ba2e8406b80b91c822eac03d82eb175203f420c836f04862e6c5d18bb11f8a38b466082e9051215545d28b95034a1962175c05d0172109c065802d0ace0f3c78740fd80ba02e41ed80fd175e10a43de80cb173e2ec42c185930f9503f65d08007017203f41e18bad17620f1c175819d034e2e645ca814d02590f1e144836f083201ec06b87051c9a0ebc14480d71e621b343328007017215547e28b9b18ca04bc3298b99078e3daa329c2891cb2394a07ec41900f62e8406b8bb1051203f4329867d0aaa00f47e28b9a81fb001c05c82eb0352069c5d28b9501fa04b4332812f00e123b67b58b988f3304bc09647939bee08d23b3c2890e090bce0ce8b9885d7069c0d482f285bf2e84146824700f20f1c7bb80d500ba001c16f824317462e6c1748f8b03c62e5420b82eb0f3201b43b38ba700ae1e4a3ccc41700ba001c01b803f174e1e4e4de8827175610645d442eb86aa0baa3b3c3c1078a0c945d48de517590bae33586a71ca90b7e1e38f77059e2e8406b80071e2e2e941aa876717460ba417582df172a3cac6808fce8ecf01fc3b343c7826e390a154c0b51f8a2e6c33686d30cca1af43c98ba5078e2e5417482a8878f199435e8793174a02d47e28b9b0cda1b4c71981a5078e0aa66bf8b9f01be0aa45cc4793816a3f145cd82e3047635fc0ed8ebf173d1c2601e80cd0f2601ba04fc241050a035c00380b90cd21ac4038809f025e3eb4167812c8ddb2e540d28e1687f310845d6828901ae0f0c1fc8b9f00f21bb45ce824118e91bb65d683c31c5a321c5d282e9172a3eb40d28c8087f30a2406b83f91fa209045ce4695879e3dfc787837d0b1d19e61e183c51752367c5d344698a5e154a1fcc3c318ea1a52104c14f025a11742348d3281fb1af414d80fd173e160c1048ba920962e6c1258ba081fb10747e887010aaa159c07e8ba8841310741b787011992160c14d86bd046a076c12741ed833a3efa003c00702e22e5a0f5c559048200a63848c45075d001e0148023000e0594018801b1f223e7a07ec36f075d03ee5d28f99173d027e120863f000a089a003cbb11742001c5ce8ba301f603f401782e918d608da003c24101ae07b45d78423013e03e45cb807703d61c147268e611c1a001c5d4855920c20822003c09f01f22e5c03b81eb000e032407e80fb00622afc0d583bd0ac506ae33c867d0aaa00fc0d541ed9af6035c04f80f9172e01dc0f5870508e62ea44768f06813f001c07c8b9703d6027c0d181a1175e2e9414d8bb117422e741208473175223b463a40078052008c05c8007019636145d88d7b01f22e5c0cb800718922ea401881ed0aaa0f3c1dd41ed83da2e7407c8b9700ee07ac01480230172001c06580cd1d621a7c6248ba90f322eac37680fd01f603840188abf0f8e2e7c0b584a307f216347474c4997621bb401480230172001c06580cd03da2e7407c8b9700ee07ac2ac842101be2e640cb870920c51e665d8841d0052008c05c80070196033407c8b9700ee03ec0f580e118922ea46df8799175d31265d881ed173a15643768029004602e400380cb019a07b45ce80f9172e07ac07084191afa2ebc62481971b0b037c5cc4c4991da31226bec0770f33068c758869f1af91cd61e785628ddb07b43cc40078dda36145d2873517460b940034735882e07b45ce80f9172e01dc0f58e610e6a2ec46c5842b085a2ea42ac8ef10955362e07c8b9700ee07ac20b8eb10d3e03845d58d7d08522eba6c2c0f9064e03ec18f4d7b81f603e42118421175e36fc5d441ed8d9e07b2635cabf0c1631aa0f6c02f046507ae0f58281005e08cc0f58bb1052a07b2680c1370332000c741463f848218fa1dfc3bf0f333b0c5ce43bf807e0da421083bf0aaa0ea4385866f1c9a12145d080d7048601b45cd8fad1c5a0ba45d28c4d000e3cb45cf479781aa050c0364697829a394a34acfd117390f2e148822c836b15441e541ab9b3a2e9a05cc1ab174a06bc0dc81b517322e547c980b90acb36d43c440b983562e940de8baf036a06bc5cc80d5064a2e5c03b819501723ac2192c423176102e605c81eb973a0a145d041ab9742) (ReplayFast.packedGroup 6 0x38cc71284431efe15547ac8788801710745d84003973201bc5ce800d172a04dc0028ba1002600046a48ba9019a01ac0058003174e367c2aa856518e501be0098005016a3c6c0068b95026e2e8400280cd18ca199435e807100de2e7a038c66d0da619943888ba1002600140668d7f0aaa2ec409382ab0f2a0d4c1308ba512323044319857f0b5d001e5d08001000e3b1a009c001059e004c5ce800d172a001406f8b990f022e82009c2cf015200345ca8005019a001c5cd80df17322e8409b905918c9001e00280b5209635245d440018002004c5ce80071e2e380c4f2400780262e74000800d172a001c097813717462e641718ed2800f027c003406f83be3afa003c00100262e74003800d172a00140668e2f000600f471d8b9b059e01ba009c00d172a001400981371b09004e000800d172a001400380710025027e002800d172a01c60cc8d8480272e8400684d31729001e03c80771e2100065d080130002090c12080fb1736078c5ce4001800a03340068b95174a069400087050d621a440038b9d05a603f4007811a800f004c003803d173601be0f18005016a08ca003c013001a2e545d281a5000a03340008007017238bc7b5806f1731002e01f809e8003004c5d2800d172a001405a80790002002c5cf80711736079407d809f0cca389407e8cc1173903f6169822681f7001405a824104662e7204fc005019a001c05c806b01be23b2038c013001a2e545d2824300e22e7416987be80e33c64009c013174901be06f8004805304547098c6480272e840098009059e00345ca800501be2e641aa8e78802700345ca81a5000a03343a086a1001a2e540d2800501be2e645d083551ca900365d080fb173a09040068ba908ce11bc23b8bad0026199400280cd016202bc0038abf01be2e640a1807118ca01ac33c8b9b006e0edc6f44013801a2ea42338bad174203ec5ce828504820014066802901be004c5cc86790d4e050c2aa86b2805300345d48467174203ec5ce809f0d4a004e398800d175211cc5d78467175a2e8400280cd01be2e640a1819d0a1207245d1835306aa2e9417289190c660c94272400d974203ec5ce8285048200a433287011c4a003413c822900260eaa006c0290cca2e8407d8b9d050a0f0c5d6827908c600345d74029974203ec5ce8241000a033400380b9005204b40978ec500e100a65d080fb173a090400280cd016202bc0038abf0c1e00a45d7846d08c62eb41e1870900de01c45cd803f049636b41bb8ba680530a141208005083e00a40ce8d84805300140668279005103ee00380b901f61b3c09640fb800a02d455f812501f62ea42378477208103ee092812f1742001406680b501f619946328f1a81f704940978ba1000a033405a87011746335c6608b9b0486319415485551a920eb2006c41f0e02001406683af001a037c1798740800b07ac5d4842700be2e8407e8b9d0482035c05c8005045e3e645cf80fb0aaa367c5d3803f03561c5433486b100d6044c70441ab845a07ac5d4842701f615541dd836703c22eac5d880b900be00141178f99173e160c1158abf07c20fec77281ab175e06746d18b98835711cc28d90c281f707845d58bb103d62ea421380b900be00141178f99173e160c07e8b9d04562e84142824120720832002c1e1175601ec0f58ba9084e08ac02f8ba101fa2e74142824101ae02e40d587c7000a03ea0d5cba101fa2e7414280d703c22eac03d822b17623cc436681eb1752109c12081ab017215546cf8679174e2eb401f84671c5e2e5409781370ca62e62002c22b174203f45ce82850482035c00380b9043638d400282cf05a638bc3cc8b94845f2e940d281a91da108b60f582de83c307ac5d4822f03d62ea42aa83b301fa02e40f58ba900be39045d08bb103c20a745d283790106109c1158b9d050a035c0038abf1b7208b45ca846f08e63f243248035006e07845d281eb175208ac5d080d701fa2e74142822d172a11cc5d78635035211bc1bc842704822afc2b1824b0fa238ba125c007017204bc09682e1174507860f58ba9084e08ac02f8ba101fa2e7412080d701723e645cf83cf1efe155432c820d03c22e9c712803f0cca18fc1e28bad08ce117c5ca81a7175d08ae0f58ba904562ec420e8bab045f0f3c7bf422b817207ac5d4805f082e2e8407e8b9d050a035c120822b045e1bb45d28f990b5108be7c68bb0845707ac5d48473064a2eba0f5c24b01fa2e7413c8ba1050a090406b8007017219341e18bad03d608ac167822f172a04b4231814d05e62eba117c1eb045608bc5d28ba101fa2e74120828504f2035c32683c3175a02e40d38199175e2e645d18f3f02ae42aa089c2cf000e02e409781131ec508ae5d080d701fa2e74142824104f22ec432683c1174e08ac35b876912a22eac7788c5284f315645d8424b8832107c5d58baf0852092c1de83c11e7e3bcc223424b974203f45ce82850482035c63a8bb083d72e8407e8b9d050a035c5d8842103d508be0d28b951742035c1678ec881fb03f414b8b9f17622e8406b822f077a092c5cd827917460f3c1ec83d517522eb45d383bf07f109e61408bb1052e2e7c14d8ba504f20ef406480d7000e02e417583a90cca1b340388795055e04bc5d18b9906a6394c3b58fac875301e406b80b90d7a1be438887411e6e16cc0d481a11732)) (q (ReplayFast.packedGroup 6 0x32c432081bd087e10247cc859286b7005c7f085cf0ba2190c3208591182606f414c8ea086031ab42be42f7995622ea16ec0171e69017e2c9805f0b2109e629a86ad193a12041f88033226d059e2ec84b90c8105862fa90fc82b70fb44af410f98820fb418c85928187095c8a5800680df01bc3118a2c817f005c22a83ef006902c600b8ec080df47143138a2080bf14ec610405d802e33fc7a4825308a9016e3138d928053035c014401793de005a013c3691015005e00b87c2804b167c40d402389b213da00bced9002e0094013844103a22d0c1ad802500be016c24d815b08fe05fc2f08dc0802f1ec400b844106b604bc188802500ba016c15d83310601005e22080270c5e008c00b80b1025e043c84c8ed709a202fc41087db025e016c00b8023021e01bc24287e30c2e1df436b91710faa15dc2d740b181621ec205fc025018602fc17b8501157d02c601281d102c1009e1ec8d1b0c61009624f80271cea0092053c4cd0c61009601280a704f209043e540a7814e09e402e8f2519b9029e0138025210a0b7413c805b2116050409d823f17ed009601280a7002e15e410c40a785ba09e401380a7017e02c402d87c103b21fec3e68167211a187411f8cb28f9b009c84447cb85ba09e402e87cb0276339c11f8d028f97017402d8c57047e31723e0c4d5093e009c7be83148c3b009c0118fa685bb0b74013857b234d15e62bc82dc8a270c9c5e444ef89460fc216ec027062a127a13cc2790f9a15ec6614279893e184418a802784f2009c16e907116850b762208279814e1f043ec82dd04021ff42b580270576009c05387c10fb20b7410087fd0bde07dc02e805b04f20c9c18085d706b6435c2a94279893e009c18380a70f821ffc3ec82dd04021ff40fe87d320e2201413c85a513c2200216ec49f004e1f64183905f014e1f0402f805d05ba18342b587fd160e46fc52f880085bb15f48388058804f029c4de87e10f96200c3ec80a70f82127c30e861f0fde029c02f805b004e005c28982dd08fe136483684ef1b0e20147e381f7040243ac3fe481b8c4e206a5a1c35b00be016c24d9087197526f675b849e8f971f2c24fcb430f62127c5ca8ed900be017402d849b137a04043ed835b08fe19f43f185f721912e564f78820893f3b6424f8b9482c3016c24d8160972b016c0e98160968704bc76c805b0046005c087806f0926427a55fc05f00ba016c33e8f6e94bf14d42b449ef8af63b624f3d1010a4e35e24f2c1d513dd14e629c8f5e937b016c0af49a59fa232fa4b7cce10c3e339a1a7c34f0c89227e1a08cb0911b223444f495d80ea01ec5dc44b9897210b44ae495580f201d403d8bd892a301241c844578bc6115622b84549273074c26a818c88ab115401a41a5834a37ea481c04f0431045e3d58117124d22a612b827a901f203c6d346cb8d9622a40ff82011205249e01d80d5027a01aa490c07905061c1208ac5a1054607fc08a49199232297c2d18946923316842cf8926922f17e426e8de087530ea41ac48ed8bd22d0a021c0431c8a197245fc59f052d19362cf864c914b38cc61f489184823f2a442c3591cde3992407cccd0a251f2e308830c8f8f12044ae847e857b079c14d867c817702ec15e87c6836b015c0da47c78c1e389c74247bf819e3fb23decd811f711e762ef82fa8f3329d42cc8a788f2327f42d289fe8f030a441468cfa87f317e41fc416f8c1605ba125c1970495089e01f82268ed30664748476783623c221f9c02f07e507e62a081f88d6f0f3435b44138a2e104a34bc1ad0d2d1d4e7fa89a48e47033c62a471580ba1ef2331c6070cc51c4607189548e1310b44f346f18b3224821f9c01b07e51bb62cc896e8d9f471449c46c78b421b1a361c57f09551ade21383b28d670f24772468780a637a2340c2650f3919fe0d28e60827304e4708467d8bb231e233cc1a90c6a1a0232cc29b0471194e1b88e2a8c9b179c390914f0e8e16f481445b38dca0b5a27dc4fb0c8116be746827e8b53453c30985c32065165e7e8831c8b2b32e48978e7a8acb3f442304563a0fa37822adc5e7208513de26a8dba89db17a4293859f1b6240a2270c527205111de1a6904488df01d406790c081a708f406943f98a5a16942ad43d18bda180464b85e2877f15dc02c43b38a42393a17ec055073507d612e81f485f70bec17e829b0f250eae65b813718bd08ee14d823a87531bc416b43878bee43f2192c4f722090bce2fe82d685d7080414b42e189ee329a16fc75311790b4e2f586230ebe1e4488486f30a120d6214bc5eb0ee218b43a486df052d0aa62d082070e8a1b5c14bc4e10a8909f61838fd484f3029c82f86e9100904fe09f8f9c849704f440742338bea3942117c05517760e6a116c42507e108ae1e78ee4844f0f143878e570f2d086e0728686841b106c7d441eb80a639b20f0c241050a38ba0d5c59f0b362ada0b7c49b0cfd049e26e8f86823713b40b74115870e1512089c25704f903f62cc891681f717ac22c40b98b86363a054c3d10ace3dfa04fc42508160fd2038c083085a3eda037c723027605045fe4013a2e22602006cdaf22e1002e19491b2800f095c2ca4005a34229ea001c0d90ecd00060008e3d17410006002800301be0002001cba10482001c5ce4001800200140058bab173235245d4800d172a01bc5ce80030cca) (ReplayFast.packedGroup 6 0x189487e85f70c2a1dec370877d0dae07e43468e7f086e0c3c78f8ffd026a30a21b6c99f1cfe24dc83585a50ade24c20fdc01503f217dc24681fb1226289444a8b9c83f707e42fb80151246024431290fd03f610dc4128dd5061f25cc264868d12fd07ee60c863b0d1a040e5d0891a809717dc30a877d0dae3ff447d82b30205005600a884b002a17dc30a877d0dae3ff415990f9020621cc2f78c350095040e02386150efa1d6c31285e70a523cec7b281fb0ee603a41b6868b1f39012e42585f70c2a1df436b86250ff621b42cd8387099621c200ac0150bde07e430985f70c2a1dfc3be86d70ef61b8461a848b0bce26047fe87fb026a2fcc614859b103629f48e28a68802b07e43098611061e00542fb86150ef636043be875b0096260c3468e7f0b3214a47b28d8f12fe262c1c281f71a7e250c26c89730d8630d41ee8b66809717dc30a877b0dc21df436b86251ffa1fec09a8ee918520e1c3468e7f1e3d005624585f70c2a1df436b86250bce2eb44c08799102214a47b28d8f05663ff43fd8387009607ec3b9810317e6132400a461390b216060fc848b0bee22d44b089f91ed244c44fd41f983f2273c0fc88770b0217dc309877d0dae07e44c3893322e22352424c8e722e225122c0c1f90b02261a41ccbbb150116062c085f70c261e1439f877d0dae07e43fd8839226229e46078a44907317dc309877d0dae07e454083f711a916060fc89fe87ef080487c41f983f2160441c862507ee215449f8a510b36416c42843f787ee21222c0c8830b0218643c2873f03f244c449f8f51139124fe2628f4a910707e445589cb07ee254a2c0c1f9135d14162688f4a87ef14a42cc820109e907e60fc91310bee184c3c2873f03f214141fb81f71e9623ec26b888287ef1414308831303f215ac82d82f5046e3d2c26284d107ee17dc30987850e7e1e0c3aa8625110643742cd88c1148614b411188bd0b023432441c9731096303c4c045058c220c4c0fc85050aee12842b58c871be222d2282c611062607e42b5905b05ea08dc7a584d107ee141232dc22312cd141645a89fd0a0a088c686449384822ff21dbc3b70af907e60fc898303f217dc309877d0dae124c048843d0bee1894876882521b9124e31287fb0cb6124c412c68d1771196e3128baf09273ba48b741f983f2196c12485f70c261df43a285990eb626744b588250926220a412c5f70c261df43ad8825109609644c085f70c261e1439f8f50849317dc309877d0e8a20c44cd875b0b321b5c31290dd21f6092232dc65b13f5220e7248c348cb714a42cc85f70caf22d475c89608cab220c70c81ff11e514164f683dd13ed129e2508b688493012c79d85290c4a3ff40fd893f06da03a432b86550d82196c25385051e660a3c12447ff89fe1ffa412c59910492ffe17b8a2c904b20942948bff18bb07dc1c2894298b3132c1c347a9819e1ea202ed00b00b91a060678680817316ec05c4c5789a23dca3b3c0df0ecd0fce01883f292bb01dc4ae40d3850a034a182c30506bd078606b81e0824f131c09340fd8c4a03f205cc6290171086e0a0821a98ab036479b4c538bd644325fdc0df17f5301e1208c069893312449a47cda31e1f324cec529133620c44c6838503ee25cc4a1ce4712862672624c913090e24b25d2c38910d91b3e3678ba514253116246887a937326e453a475186960d243a844fd996213f41a04c41919e132c4604c1182ea3e02602c9c90916214a196c35506592ff61428c2e97ef014c0c54bcf8bee17d44ef4aa7a1ce2a9a5ddc59f14892ee652084c914d52ec61a58644975f26ac53a4bad9d7a21ca12cc25913012eae4e484cb13752ea60188451132116d60e685b506c519e621186789247248c497859d15012e9e36a86e11b8d271e4e384c913752e962648a20974712344394b9d973a20ea5d0c4c912552e7e027805303252e7624688ba97373f442c84b998c2201625cbc43f0862032a5cac10113dd2d0e2cd83dd21ed27be4f790ac957f167c5e745978576165c17f42178066007c10b4a5f9116227251bc0b3016e140250ec4330886032a505c343068a032a1f7ca0b07de28da50cc277120609ea505c3ef0b3628624a5c5f3098e13744a549f1837a032a4f7cf4520f526f61a390ac9357132c520490b8c4637e245fc6230c4a2ada44fc33b019512b622884ac90431664505480b8132135c0c7480589ba425a401c1d706c5008e01190d4900307fc8884233856608ca2c3c7430e9e161a3ffc4fd01951ff6633824318b11fee87c87ef83ee10123f1c90b130d1f860dc848288af0cdc8c7917b0cc61f8217bca2505ee17b445d845712d608046ca806f13e222fc50944578a1e0bde5128a2b12d60bdc5128a2b12d6115c2cc835b1451115e509859f05ed005e00b84568d0f005c34340bb802e02ea038c01700e10f9600b83e4895b005c25647e1802e227a3edc0171c810dde00b83768fb3005c64c47d5802e38c23e9c0171f811f3600b91a48683005c1a0411f802e047a07fc01701fd073e00b81ce8f97005c4d54585802e16123e1c0171f211f0600b90268f63005c7cc4751802e3ec230ec0171e5d15e600b8eac8197005c0654035802e00d2266c7511179127e12b8f4300be175c32044558c8e19042ec85d7097e0c642c843ef8b3e166450e435b86b618c400b86630c0e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94461b830306da44cc1f2894b091621b21f2ca4d21fe230a1b6c74514f243fc46743039fc639943be86d70e8a17cc30881d106060d8c1b68889066a2874772857d07ca14946f743e59d723f2c2a143b583e609fc04a8ea3004609dc462893304a609441da8bad14ea252c53543b59fc618440e8830306c60db419a87cb01fe00c41da8a1d07ca15f2444c5990b3e231c1fb89c0904320844c5433b83ae0d941b1831106720cea410c1f3111239943be87450f0622544c388210b4a26142b98973131a25aa44acb8103e5008e13b802310060a6419dc33b086a04d2444c8c51305008e26a81d70c2209dc1b18365064e0c641888f41004516f605c85bd21f907ce0f989c7112907ce44a88c503e625e444488bd135507ce47b88891cca1df43a281f3197221ba44ac8c5150a2254462860b0ab6377c5dc49238c2215f244ac8c513c6231444a89c7124522564628895125239943be86d7134a39943be86d7125224bc49c8976912b225446289e391b22226468888912f2226a491c9a713c6248c4a44895912a231454289c7926e37544c541f38e8a0aa40f949bf878233b244ac8c51cca1df43a28895137e25e422081f392e607cc4b549bf9cca1df436b89cb22e2260a44ace650efa1b5c4978895135732ac47b497792ee45c44df49a5912a156a4cfc1ff040223da4cec611235e25e4624496786c63fc41af493382ea3d5483984d90baa3d6c86a4929975e2c1c12c48bd918a182a44ac5a1117a167c44a4233840208ca44ac3f711e914c62988a74911f225444744c180fe020c26048c58ad615dc4948b99118a1844499831512a718241a389a522e524ce1a3859682cf059c2c74303860607441b2479d8bba1e72462c611118a09fc2f78933077d231689888c5012125160e883031861250e30791ab1ed924a64948015127f115c49ec611077d24e62d1855a92673b5c83a49298c2214bc2348929077d231623485ef20e62312494c58f06e6309a1dcc3b90f7d24960db80ca924707f447d491f818e2aea471cc45145923166cc8f5c917b167c2d08904912b167c2d08886911f223c2d188c49107023c81a4855829e120a323c4290c8d214e1f380ca880709bc20191b28b0f161c41848518996246a424d0e5156920e62fe8223155232e2415c1ff0a6513362948a33099907be11b8c4d03de1642412c5811455207e14d8cb0847708ec32148118b22164c29d83f08da324a436845bd8b7a14ca3fdc59f0b42247a3b1d0e514c91b4653085a312911b0e311862715491a2e2f48d6e8c7306e418f45a98b7616a22b4c5691989032606490b48bb32a3454485a515210e0e2ec85d7070516ce2fd86390b661e82309ca251a962a0a305c60b0b3e168448d45818b022a0a305c92f0b4629022c0c389148d15a61e08cc68a6717a48634531871228fa1f2c60b07ca15a2256ca95095a00d2282c031073512ae0c38362892f14cc2a9448d989a0b0a21bce0106bd0e1e02b8398839f35d40e74381990a0b0c2be436d9f2e0d8a157c285055d0c6e2078394855f035c120806b855e1b4403541fb807600e400041c981aa07220e7c1cf1ab907e60348fca839f0f046b2404b848638ba00ac04b139e073c89881cf087a005402581cf03f2125c0e989c7098a13a429141cf839e07ec315804b1396254c65588aa83f707e40e7d05b039d07e602586251396254c2cc82eb1155073e0258bab039e189402589bb0b36012c87e85f51ce5073e0258bab0096073c31286110bce1c843bf861514a217d404585731399073e2cc859b137d012e0fc9131039e012c00a898703f20acc2fb8d3d020218543be86d70efe074c83d88490bce375431d8925127a471c40d41f98122073e02585f70c2a1df436b81cf0ff6261a0e7c04b148a073c02581f9226220e20fcc1cf002a012c2fb86150efa1b5c0fc89390bee18543bf85e7103605d453741cf8636005402581fb0bee18543be86d703f21dec370898706da0acc415856b155a238c0e78a0515610db618d8015009607ec2fb86150efa1b5c0fc877b1b02207c0e78505151e4574537431b809629140258a79009620e426585f721fa470c8e28762861f13440ba838083f727fc025c04b20b607ea124c4ab089e32420fdc04b0c76012c2fb86150efa1b5c3fd89830b3218543be875b0e8a14a47b28c5d1061047629685a51179012e0fd811d009600542fb86150ef636043bf849703a6135473f852309b213a469f85e714e63ba440d8a48823b04740fdd13100950476025801521d2189426a81d3092e148c274811d070d012e00a812f009607ec2fb86150efe179c51f859b1036141453441fb802a04bc0fd804b090e09242bb8a12849318942cd8c588097189412490e7070e09640258a7484931894774838704b2012c4d541fb812200540fd86170efa1b5c31285f70c2215dc7a58059098a453c2cd897311f63ff40fb81011fde073a0fdc6251dd20e1c12c8249175d073e3318bb10c0e067c09a8211041e17bc0e780cb01fe023c29890a703160c6c13d41359fde3a8c0654015802a04d443b41f9a28a261a09ac1f90916123400a8a29088229e200ac135002a214a09ac1f9091a005460284411369005600a8091226204d4439804b109504d600a8611012207ec09a8e7f00b104d62c081f9002a17dc30a877b1b0202440fd836d0b3a) (ReplayFast.packedGroup 6 0x5be05e81250b7231041518c370c5645c477386db064e1b240ba891d064104960b7812504a302f41308938824b46dc262812503a33df4002412582e602f40fe826111f616dc89640bd90fa02f4002837f20b614544dc40bd824a13140e88175098a02f41bf84311016152c2bc8251203d152e2628f4e86ff04940b7c4c51efa297461b8ddf03562eac5d788c503ee23ec12c412590fa10c40928a5d186e05bc4de90ad13d60c9c86a84d91e920dfc6a14385890a0c9461c8a9882df049461b887d14ba10c4262801502b705d429c412590fa10c44428125000a05bc4e8898902b61f8c546416f90fa04942188a01128e2212092c38510fa10c44428099004204943f7816e8a2b18ac2a5416f8c5614dc0b78970824b18ac092817319561452092c7ef0c5614dc88881250cf105be30c8d8d02dd0e1643e8431110a0e1401089d1000a22140ad8989155e1f8e3f786ec870b21f42188885070a251c500438590fa10c41c288848a9705cc65591b6870b1fbc3158537130105be315854b070a1f8a092c44f024a05ba442d05b13f62a0c4a9905b137205d44de90ad10162a1419381c11109254e82d8a831372056c00a49479312297400281751eea42b44058101064e07041ac86f30dae0b344a0c20111ad10c68918939086115be2b780589273056c04845b98b7227e205fc27f04ee025405f4933a2f20b3415a86f71cf604f4386492982660ee22efc5df19620c5c2c8437f86fe33fa484c25104f5241e31191409203035470e48f78aa20e52474c57505ed230e2ba8394917b12ec61048a186d60ff410689070111031e0638c35088d225621489f09127187c63d46518bd21942445c5f513cd222603c8efc8b6f0cc404843ad9dde0eb46b085591a110cc67c485b70b1a096c15d8a6d21e20cc40b68c1306c6075406545b7866243c42c785d10b6e18c243dc89310f624248ac890090f723a4484894690db06f43d8476f8c5a44d487e40f78bf60b5c07b876e90a7088c8b882a319dd214612b81e984ee28640f48f42908333941e18ce6907315d41df483781c6313a0eec07b08321c12069c1dd01a608f46d04835911a070c110c2211c3225940fe890e905711fc23d844f146d2086497911913051f8e29b87e2901f06ac00a47fb8ab2301a180c2150aee013e3fd8091101e013c2a78f4b0b1e13446fe822c809f203c3fd80911dc2309400f8053009e315c1168300901f416c10a47fb89aa3d2c10a44f78ff613da3fcc7cb063d1f360ba90730baa0c8a1b6c4c906d9046e08d8c108f7b11b423a8dac88e311c42358dac81871df439480c28813102431844038546100a282c01b0a090fc681d83f08cab17a432a479b816a3bea3b2c6591bad1abe0678fa30d5d1d8e4df8cea8363342c20f8d10817704a40d880bb046906c630781b0857f0afc7d046d980ae00d232ac5eb114119462f589828b6317a455f45438f36254a1c2c3851aed145626388cc894f08048df43e794be222c0ff88f883cf0f9c41a8201108106c615f8514825704ac0d881e71edd0c16198830488a314ec407443190a224b21f5c2bb068e3cf21f3c207106d05be30891af02de2612189c3e7141509560ad863a8443150432a40bf84aa02fa0f2c451006900b612991bc80330064016839b0db1072e3218641037a2e5a010c1ab002a0084085c0991151008630881ab002a10f421c8431087e079401084d702160c4c11081ca83cb07946ca41cb887210f42538630821710fc21e84d70c62174408581cb0ca1079665885d50ea1042e26b810a831b27dc26389f882b7056c2ee90ae82171d8c08583ea82e725c44c040bf89a205cc05f410b82e2042c0c641d19e9a46120d5c1ab09ae150c0e8901f080a365418c81e503d63c9a0e8c5b103a21844188835e8b6306ac2a1809909ae063c1b18319203d150e2a185b101210fae1f5859104ba00d23b1c10d0c411d3e3088e9b1baa19e6425848b130119462c8858f17ea214a2d8c1ab0c22372c68f896706660cd45cb430386062e0a2a1c43d035514ae0198f5683e707cc08f42218c222674551421f9d122f440c641ab88ae18442a085430046259c0fb83270cf2087c0d5898a843f17cc73286e921aa1df43bd84230e8a1b5c370883111aa261c4e78889056646347a391111b1e152c16c8221043e0124071852b0b621d9440e86508cf3184433c89670046150480184d503ae2e7c2d7808f086a1f2a2a1c5410cf2184401189670a861d3c2be900308661f2a3a7c257134519e62a0864d842a008a323c5a110550fb62f485a1040e36220f9c25d0f99043e13b81f304fd030e3fc9020800f0fb400380c30bba043a2d4cf850f7a1d0a2a1cc8504ae08520fac2c103e9059e2ee81668a7b0bdc50f450b864e27ca27ac48709e913de52985a3128113d62cf864d071216a2260cba510b90f962938838876b15043b141f58a7a07d21b6c62516850cee14a8678817f130405f430387822dea011c457004507ce19b825106c6336c323861c804707cc44a80231042231418181ab91b2292410081ab151e14a441884f51b1e1d0c2fb874f13a6377c7c483310576091c285858910f6122c52c43038046231454241f383e618447fa81d704ee0cec1b28363063213544f28f410f9610a427b4023876a07cc13b8ea31042008c732877d0e8a23144998b8104a6)) (q (ReplayFast.packedGroup 6 0xe46848d0f018e3f5c3098a99128a2cbc0d58d951049031e7eb8d0f235e040401c8fd71a12343c1e28b31018e03b4624859d01e611a4180838081e71dd451c40ed8072342468783c51fae2a6413080571e961e2c6e68bcc818f2a640028ddd0e720ac454e808a807301140928039072a031c24e84470cc60162063c0f3146100e609280f3031a342c0c18e9d18be00e46d28cb68073015c2088bcd080e3434063841906de033c5e983fb165a2cc401c83af0aaa03343df81990cca0e9471986f90f1204641f080ed01de17f429685a70b99060e24e8a30819b03342be4039819e00e41fd8f28824b06346858d0f0306015c2088407179a04946864183831a342c1e18057008a1ed41b98d0d024a1ecc5e6870703061a9c65b870f19a63442079c18d1a16015c07880f31b8a317c6498ecb1b6a0654687866b00ae0f0c3918411179906560788c5f01e6324c02b8ecb0d1e19cc6e283fb0a0a06546d28cb701aa104478a8bcc832b2cbc300854d01e9063602a8e9706e2416c1cb41878f66342a0b9ccd900ae33f451d816f84d20ee20a1c72303062f32092c3c3018f0dbc20c90950e45015e5978057196e031c68781411836061431840c787b2031c5e68039019e01d402b8cb7025e344c67e8289009e021c33886770da60ab41a98e530ece06547358d10809f0984132826919f6013c66c40eb84c209941348cfb06023362063c057196e061c05ecb2f0c6102ce0788a3080af07040a183ab1a1e119c02b81c10756031c31c80c70382050c68780eb027a306c1d580f1025e02cc8da8bcc8167324c0d88d0b1a22067406a803901e201dc0228a310166342477788a11c9a02f468640c78382050c68780eb036234440ce813d18360eac06a812f02fa2f3468580f10072031c6868a31016634243d983fd1e51031e03a81b301e2011451880b31a123bbc72680bd8e0a0a043ed40578576015a059c0f11462119c80b4057817a2f340e081431a1e03ac688819d027a306c1d580f101aa04bc76784671a1606c402b80b31a0e01d40b78eee817b07040a18d0f01d634440ce813d18360eac07880d5017a06e40d98c9308ce06c468580771a0e013403e812503e200d41b380c7074e05be7268705050e33f2063c045165e0ef480b8411018d0496685807719f61e046f68f2d1cc200440078e4d0d8235141d382611a82405a05ec12f057602f2070c47318bd03362a88a3a816f0f5c1c340b394623422022c0451a25015e5189016808b03745e6803901be033402b80b71a1e011468880e1202e02cc03680eb88c60eaa059c0e11a1610840228d1119fa0a2406e8bcd00ea037c65b80cd0cca02cc3a081971925038605b8d0f008a02be22f8d10808b02dc687805719fa0a2406e8bcd007201d406f8cb7019a108c0ce8dc90cf61d0472686690ce61a840759017024a38bc0228c1b1dba2652022c0df196e067406e8bcd00ea108c0668cfd051202dc68780571a1237243348e4d01d6405c092816f015e2cbc029846718be116c232864b1b5a038401a83791a1a01141308dfc824b037c23383aa81d71c8c1d58467075a342a05bc0571a1233f414480dd179a00e403a80df196e03341e287970cca02dc6888423033a1d0205bc0cd01ba2f3406f8cb700ae342401c83c50f2e19ac35386670ce619a40a18cfd016e2cbc0598c93032e1ea43408089038a37246868cfb07f60d5421084b91a0e342c18b83790e6902ce33386730cca33f406e8bcd00ea037c65b80b318aa341c340831919f502ce06e8bcd01be32dc05986670ce602dc0578b2f084210746858d0d06f23c841fd843b183a3dfc6dc8c1b08d6157c07a868681670494333405799fa0a2406e8bcd007201d406f8cb7019a2cbc0758d0b0842015c68783c30f2e1994333870118aa1d043398d07033a065c0cc8d111926317c05980f901be02bc0b98e1f0c1e0bbc3de837682e703e4057847508da0e9c1b3868682df01d433d81258ce633f4059cebb19b1015e06f8cb700ae06740cc8d1108c6317a02bc0eb1a16108467e828901ba2f3401c807501be32dc06680b31b9219ec334867300ae38bc493812f075602f460d81291461015e1e980dd179a00e406f8cb7019a28ec2a88057024a2ef410b412587320bf41fd8c1d183503ae67e828901ba2f3401c807501be32dc06680b7015e2cbc1e483711b7203ac22f846708b6344462f83ab08460674717864b147603846d686d881d70f241b88d9f19fa0a2406e8bcd007201d406f8cb7165e343c0a1812508e6317c0b7841d1a1a101c6cc88bd0946324c075856b228e306a0b7c19906e203340578e2f0c9628ec07084710db1049606f8cb71a1e050c67e828901ba2f3403a80cd1a221424211819d1c3902f665b83ab027a3b3460d4005817a0984048816f000a0b840b94005898a0494167816f227600140108f4b137105ce0b78125059e02f413084c5127205cc4dc802103a105ce0b7913b077d0496092825102dd049613991b7000a04940c6816f07f602f4122817284e744ec0b74259890a184419283851a4509160fe862b0546096430a91010b8245e436d86b90d920914137827318b600e43574259854607f4315877d0f0e1b1436b893304e505be05e8c4102de07f412c416f84b202f409285b9188230dc315816f17560dfe15d8175215a0c8c19382470805) (ReplayFast.packedGroup 6 0x12420d819d00f6015c022850904e6013c480409b81aa00e460d80711a1a012420d819d00f6015c25481170f561a7c34c8eb10d420714044c2a119f901b60448c9300fe026c0d980711a1a012401c8c1b00ae011401d80d500da199438081ed0502032c2138186813700e460d805718be00ec06a8b3500d9022602480711a1a00e460d84a9049501260388d0d0092107468940499a260124683819b0112343c0388d0d00f600e460d829501362f3402080d1013e00e460d809b179a03440248d07052a066c0448d0f1a2201c4686807b07861c14685871101c1026e04d8d090112343c0578051008a0f0c685841101d61aca057c0491a0e0a540cd80891a1e01c4686807b0072306c01d80d5013f38143cb409b8092341c14a819b0112343c0388d0d00f601f61e280d51c0a0492024c0891a1e34440e080711a1a00e460d8045037a10a43d88cfb01363424024836b02c60f1406a81250cce19a437e838f07fa2f3403e8d131112065c0cc8c9318be03e45058f02813734440de804508521ec467d80891a1e01c4686807b0072306c02b80d501360f0c6858d1308e60a3c6cb8c5e813700e460d803b1a2206f402284290f6233ec0448d0f0f2e199c339809b01e62f3204dc6650d7a06f402284290f6233ec038807d1a822254130901505020932045c79518aa1b32044c0891a22117c80b8d110852022c28c8045088e103c05e40899a22117c68580711a1a00e40448c1a8117117c68580711a1a00e460d83bd0113118c3d980cf18bd01c6038808901ca02ba044c09f179a022465b80391836026c684804900e2015c0d883fb202e022a072c089196e067404f8bcd0072306c21280d100e2015c02283cd08ce050c62f868f020a19cc2818195088d027e205809e819f36dc61f409f811232dc0388045165e06c41e682ac811301c40448bcd084a102c1ec83b28113033c01c8c1b01363424024807100ae1484044901701160f6407640898072306c04d8d09009201c435b845f07f6344410b8088813701c40e881a3179901c60388d1107b60a1c041c0d719f901c604f80710966026c0418bcd0072306c02280491a1210347e685391885027e01c8c1b0136324c07280570f6e01c425180391836026c64980e502d101c6216809b1926020c5e680391836015c02290491a12012409f8cb700e2046404f413f81ca1edc75741198afe00e460d8083179a10b48248d090092026c64980e500ae0a0412d8cfb020e1a1435e8119049a076c0ef826119b20b0c6f341198afe0a0412d824f19f5026e0228083179a026c68883db02f232dc06a82868137102c25d88bd013e007c29d8f430135020e01c8045010a020c1708d110232324c0db87db097610945e083f504b6017a08cc083196e00e460d8d0f01ca065c0c68689027e060c68486a31b321a6c77c40839a1e00e460d8057019e020c68583c30e4605ac649821b0232054c684416b80ae343c0418d0b07861c8c33587250cce1bf4332870107b60b446888039183612ec6cc8d0906d24144634849112a21084445408387b60b4468880451a1e00e40b58c930106146c5ef847302be13f43b3416b86f2033c01c8c1b043609140b58d0885c30f6c168c0cf050d0ab62158481014e111a143cd0d1a1e00e460d803b00ae01142128287055a111c1de806d0cca1c041ea80451a1e34243f6822b1a150ab601c8c1b0076015c1fd840b080e2f3468483c501150a1e12885031a1e00e460d803b00ae34241e2848e84e700e460d803b00ae10942138d0d1f5e342a128c25119b2015c022843d19fa28ec68980d70512031433686d30cba0aac5e682611f9909461ea8b2f0aa20c6c31842458072306c02080570e46022c1fd8481117a128c08c8c92842f19d434881438072306c02b8467028507c666c805719fa28ec4a641d19ef2014420683730aee0e720d1c3d70072306c02b81a302d6117c2338d1118be069c6678db50cd61c8a0d1c425080e06c41d98cb6834305e45e6416b877a101c7bf856b0729046601c8c1b01ca199433386990ce605ac02281a303423444683842d0f8204620d8c0d5036219ac3538425008a07441ec844683a3015c2818519038e067468841b181aa00e460d803b00ae249c036901706e6388c51d41838306343a0cac03918360fec2058c1d1799063601c8c1b0d3a3aba0c1c0391836060c06a870f0436344468484731b32342c25183c30495060e0cb80391836039462f80d50e22086c34e8d0902d6054e2518d9882871fd462f4125807e1e5a01ccb2f186a00e208cccfb01e71a0467e40eb89aa3d2c32940c79a260a2467e408b8e46033c782403980720ef402b808b179a33f4075878a81172cbc771404f8502032a01cc0c7011603cc65b815300723424022804f00ae2cbc08c8d0b024a19943808eef0f66105c6868409088d049602b8142823320ec2b88575147614ac78740f3809e035407981891ef903ce01c8d09007e013c02b8045179a03b404486750cd21c8c80b85711dca3dfc16840ed808a0fec1fe81bf0f361f6c686404f811600e46848057094236940a48cb718be035401f80c700da19947198ecb192605f45e68cfd009e1e2a063c039008a2cbc80b8d951dc9022e6878fd7007234241e280c705ee2a8c08080ed14b603cc04591af05662e9c7fe40f39fae343c6018a9881db))) (q (q (ReplayFast.packedGroup 6 0x47405380fd144a016409280a7062a21a441e885701fa28940388867058615ac8228fd110ca0c9c01c85f50482197a092c11d014e03f4512833d00b1047641e80a701fa28940388867109e0c442b5848d01422192053c0a701fb047407e886900de212c09288430b4221f414b4125823a03f443485ed00e2219c03783610c62219426285272276216c2cf853281fb03f408ec1d3109503f62a082f710d601c443387af1cca1df436b884b12f223ec42182c5058e213c12b885b056238dc88e8b96814f15d4512407180e207440ed82f710d616940a94071814e21840e885ed0c6213140ed82f710d601c442b8a250b3217a403780fd0ebe1e34123879f20d6213c15d832302ca18dc88a885e814f07442f68631098a076c512857f014e36540928df480e3076c0388a2503a220f4182884f099a054a038c1db144a0bdc435883d03a2210c0388305109e04740a9c57110c901c641e81db02a6210c512859905ee21ac2bf885700e2213c31d837f10b6217c09284c91be9076e2ba81d183a2212a0e9c2011079074643481d103a601bc17b8a2510d603062cc80c083a721a4037856b10ca17d487e859b20b6216a0e8c4c51e9621a45128b07107907162cf84cb05d506c6244808280e317ec038412b835e04aa0d1c53508a1065e2eb8196832b13240ca404f81be013a0d0c8550941012e01e804a833713cc16e41978ba21e720cac59b135906362f3876e830f44c4512418384ae35aa0b9c457107105ae002872082d3166c3af415f8b363fca08eccb91f0604720adc0050ab5054e43181ff1085050e36b83f6827f0cc40d5412590be219c1ee885a823334941218cde820b34e41218cf081e7168c39040ed8c1e1182063c0c704a903ae47888971102081c45840e58d9623ac4a481fd134d02ce0a480b281c321ec58e404983ce0122063c0c7099e18c42e9895e818f031c25d84cf20b6026420280cf83d63a32063c007049102f60ba84d10c6217c42ea84fb1792220c3a840af88ee0d3c5cb40a1844600e204fc09504f5026e1208d3881072604009c013015e29d2009c09f119e080404d80930bda0014041801314f21bc441885cb0e861c9c31891751a2e059425a80a08027026c00983eb1259020e0498a230ae229dc2f6800514fa188c27680828137233c009892d0126272405e80c7115e026c13b8c4d0af600e4511830900d221c2066cd7f04ed031e2b88092817b024c2b880af14ea272446780bd0dc61b5c1fb8980817b02bc53a89f913922604009892d119e29dc15982010dda02f45028a79064e29f42ef8f3c817b29dc45782f2815f15d4049409b81360c14049409b919e026c438809f00d2288a04fc57b0125026e4e488af190e024c18480388127233c0498a7514f602240108a3f0b3e32ac4c0409394f6416c46281f70112027c4e4408994f6179c002809314f2189404d8a7d0c120d1c8ba8165011243f4528878f0b7e17d439782590c9202867f58a688113022453c409b81360aec0498a7914f60014732855b0f061e643aa856b14ee16941fc86e9043a0c9c3078597062a0be2049ca7b002624b4409800507d6095c5258a7d0ab627842c98a750b3e22a451f80930625026e53d8013125a113404d845714f9026e53c80050ab602263cc859b0111020e6ca8a3e80270014467801314ea16840ff80830b7a29ea041c08313f2026c18289c88137004c53a88cf130207fc2d091710db61d242b88f8514ed004e2ba809b14fa020c4fc800514f6004c2ad859d066229e2009c56b0025027e47d89808027233c53d89c914ee004c880409b8106115c4fc40838106272404d8a7b0bee233c30a80138efa1b5c009409b919e0a8c04189c904c215d42b88a7514ee22bc0ff86bb218900362f5800c8107020c46791b114fa188c4c081fd000a026c14b857514e9026e2d085a314ea022682d8a3e810746c453e80830b4229d42bb863300b1020e53d80050ab646c453e407d89a2056a038c2a3065241fa036cf850e9a1b7c16385c5052d015e1e28d9f19c50126423884d03fa20fa022c5c50e7500ee60a8243184500e601c83cf010500e604180711a1a01ec01c8c1b00ae01b468480891a22106c01d83c51a1e119c62f80e3034e031c03e403b8106012465b8057008a217401d83fb03a63b9201dc057007201b460d8d0900e234340448d1106d600ec0248cb7071e1bec37f86f90cde083439181a1192502260368d09010600e402b847308be057c6f18d0e80db020c022806d04a23b92036cb2f008a020c0368bcd07f606d40b9406d882201b2041cb2f0106405c85f8b2f009232dc04190171dae2f341de88f703e1020e01c8c1b00e2343468580570f661c2c33780831b5501f60418e1a809f146c6694049809e012468590170111012603e80c700e23434024841b033a01ec0a18db501aa3ac2044c0c7009206740388d0d01aa37640ee407d818e01c4686804f1a12012420d819d00f601f4687406d986a3b92027c049033a00e460d8057009e317c61f86911b6a1a94335806d01420714044892680db01240278c5f0072306c07180711a1a106c0ce807b00ae035470d404f80da0ef40388d0d0092106c0ce807b0072306c02b8b2f0076035404d8c9300fe06cc0278d0f08ce342c1b780c71c5e077472683af0aaa033431885750635013e06a80711a1a) (ReplayFast.packedGroup 6 0x2d605a8009103a3cec3ae877f1cca043c73f8828821f01ec03c80051d6902d608780b5107220b2087c0b50012043c3ae877f1cca185441785f502f9043e05a810f102e205400486110add043e03d80790a5a162c2c4882f0b36416c40440c9826a005205ac009013a0d4c8d88014813b002405a80c902ee00240bf810f016a1fc40d5809d1cca0cf4419417f8fe2002409f80c9016a00240bbc1771cca20ba0bbc4570fe1043e06480090fe205dc05a87f1001239940bf810f067a1f7a0bfc009016a399406487f1067a20ba087c1f70402081c00480b51cca1fc43e8810f0f71032605a80c9001105f62b58816827300242f9813882ef06ac05a87e70bee04e630a8008819315ac8808816816b1fc405a877d0eb6002440a8f3b027e207205ac93f0011029600480a3a0b6231204ec8310e323cea04bc0c9102100a612b8f5f096e164a006c35b093d0026411824b0a1e445440680090fba1f9405a913b0106131c31387d7100e168c00687c48013028c2f682bb0c06027481d9115016a0244004825d00e600d401480970c4208b204bc139012d02760048097005202d403d8075013a00045f38307014a2f1409cc17b1ef9029603d8075060215d40ed8bca813b060404bc02900120aec167809d014a01dc03d831f012e302c4ae8ca505c60b947438c95188e23fc647409780520aec30191150bda01dc03a809703222edc0c584d7060e28441f84097814617b415d86032076445405a80910012097403980970069028e0148171057d00a605a80910012097401480a30eee0c1c30185ed049a040403b807b02fa46d464d8c8f01ea090c2978250814701dc03d8075194a05f45f34029816a0244004825d0576180c2f6807300ee01d481d858d01ea00d4026805500522edc5f1831902ee250c1068bc317d6089c5f44029816a0244004825d00e617b415d86032076163407a8035021a00a472d831f02fe18c2014c2bb0c06445489d85ed20761204610861f08f5002615d9115016a0274004807500f20c8c8b9831d049e0b94014817d02ee25545d98bbf0e122f7409c861f17b500a605a809100520b0c10a402985760c7405a9115049e0b9419182cf0012028c03a8079030200045d98bc717aa04cc014424f8576180c2f6807b00ea01e46948bd72076093c04bc0970459093e03c807b1a5201d41278bd684a301d403c87b90f761b1c3e4424f88163dea05ad13b016a094488a824f00ea01ec03c8bd912ba0c640b68dd71b35093e128807b00ea02d45f7807917b2257418c8ea717da093c4144251a22a02d421288a907e9093e03d80750c6a2fc2126c95d02fe3df205ac181049a17fc319808f013209842f6809d014601cc03b807b017a3df405a849f23363b5c6458c9b0fb20d2c1968ca8849b060488a88290aea2054041880d00ee01ec6a384dd0e5a1cbc3ac87a31e761fc440e8d3f1ebe0aec3f2418183023df2125c24d0496135419a83330c6217542c2424d9006092e041824b10462034263807b00ee09342578d4709b218048c18828849b17b4395872d0e8e1c6c12688170af61fdc6ca880709c215d440a424d83be093424c87f6849b17b403d80751b2a201c20083890ada2052125c17509a201cc03b807b00ea18c47aa85d516062b0421680dd0ff1056e0ad8082849323d403e897482b70584010815b142626ec24386170efa26ec4b981431181056e1248161101e08f42a082f71226056c1b08a268493001427a416182c209240ad85730495056e2cf880f047a179c880877f02b624dc03e881b14e5092e125824902c22a2c0028083139a167c19482d31309092e0b081ab140606ac2f982490b3e15cc4fe85270356195a124c1ab004227b40418161004208f42b98249138a298c880877d0dae25f41fb88ca8493008448d880f13760ca486a84dd00fa28f20b0c021101e0584122d1c5093d0586010823d02c223d448288fb0402221a0b0c573010608f4498859f02c2189c8e2892a82c3132c0b0423d800a08f42d08dd50ab6262a11ecdd5000a08f42d08a510c4e25fc2d08083047a18645288625130e13443c2873f08aa1364286423d847a1df400288a30c4e47144bf423d8106150424382f7220221ba11ac4a115322da2031c339113d0186031806111750876745827e84371f3c05087e8842f00d43e18cac826b085c1a784770cc6154409a821720b6086c23b855105ea097c8b9421b8cc647148238f5c842f15d423b856b042e182415d8347230a118210bc2351f8a125a106cccb1ed900b6016809083fb149c32341e5876230240f2847e83e32b7431841eb83c6240a028c39b00a209fa0efd13b0af615c40ef8f7c83cf0acc2fe86e10dde314c16d855d089204446c141df83be3c3c2f681e709d6135422b84d10c0207ac2298c0918a211e20f5c4d509a218047eb83091bd626442ee858f0c0226442f085dd07a21c2448f41e78ea613540ef86010aea3f5c1848deb0bda115c4288f0f0b6a079c096847b1056334a0f3c02f0036373c3e941df8c0215d47eb83091bd617b45d4852b06fa0dec7be81df09d609dc13f83170955077e7bf858e83bb2a9c873859f14a9076e09e804883a72d2c22c41d1848633b20a9c6630f5902d605a8fb30a2e15ec669412585663f1c1949081047a03da08ec567190d03f6172835c814f0674211800280e3)) (q (ReplayFast.packedGroup 6 0x1f84322417d8cb6253a0bbc2c30a5e05dc180855282ef3d7428e82c30a5e265c2f78607184e0e4c12e87d282e3022c3be85e70ebe156c3138a728243121c041408b811605dc30a85f51cca05c2045c177011618647328e9f11c605f422284351aae032c278812082fb0aec1a1823105fd05de73f808b8116186430a85f51cca184455181718ae62a2a045c083069e04d423b86190c2a17d4732848717fe15cc40c8a1c800f001c0454161800e2402025c0070095054e0038e1c8273001c19d4117800e19fa08ac00703c1000e0038002821f001c71740ad800e02b2084c0071c41041e0038f608203001c59140fb800e192a07cc00709a503ce003903c81cf001c71f40db800e386a068c0070d0503360038eb08193001c3a040b5800e1c12055c0071c71029e0038d90813b44c42be4097864e259a02bcc87019901161c580970c6601c42a08571008a258c47c821507ce015c44e4045813a149c1c5809707ce029c2d08f850e9a1b7c8d880ab025e011439d8e7f05660ad416689d5136222b408a81c50e1a1652055d1b1012e0f9c04e80a70b423e143a686df0a8208541c5830b21f633844d882a31159029e04b892a814b17fc2f68152813b15c44c7838b012e18cc0388541141224ec103821511ba015e1518ce10c3e25bc02b8840812f44ec31980710a820ef4046ce7f011a037406f827f134608746eb83191be502366698fb2810f187c0ef40458c520112038ca7300e2023417b80970af615cc22b91b103de021a04bca7300e2023417b857b15362a848c4844111be166400282eb132502362bb88e91469021e54488df061a02844ed407188ae01c203cc92b047a29aa038c07120b601c417b861100f2021c00a40798c2215cc8d881ef00420c3403c407180e20234037896d05ee245450a9131118a168c51781f709960632046c577236200543088573042a0c340f7807907ce058458e8c3480f3275c54b80a111b501c6308807100f2021e8b982bb068e18242b9856480f3127c00a407185ee127c064404186c20052008c7650141003e007826704d22cfa007cb1904ca2c6a004c13d0082249c3338e0f001e04242f58008801f001c0438079033a0344493866b0d4e071c3338673183a132c3878c891c1e30040208e830cca11bc14f808d014a029c63080971a71002604389270cce19cc644819d01a219ac35381c7183a132c60080411d061e3400883bd00f21c3c70786651c4a38cc37580ab083e137c26d8c3f022e041c084800f01d202d4046832f00e2025c114855518a600242928c9f013a3532038cc01033a249c3338e0f0ce63074068866b0d4e071c2658087016a01e469c4011924e199c70780410212067406889270cd61a9c0e38071010e01e43338673183a132c3878c891c1e1bf433286eb1802010474186690bd603cc3b88dd10e3602d404680a5014e036c0088267051a3cb487c84df065d00461f6801081b7132c81781ed0522025e64f8d4d18da025c6824011820e00441c840b5808209a4083810901ce17ac80880f2814f2cd449340a5924e199434c8eae813b03e40d9820908ce2d5204bc2e9029e2762043c0790082021c78e8b60810f189c08b8079124e19ac353870f0cca38cc600808704ca30fc5b78097160a0c645ba409796822d1c57e809715d5021e0ce80d1124e19ac35381c70cce19cc60e84cb191201047418087033a0344493866b0d4e30040208e8306ae1bd437286f30d8a189c08b86670ce61c3c64486650e623894719809d114a17142dd86270c460b64704826f1e1602ac273409d8b8a16ec16b883716b62bbc5a88aff012f0b940a781b9133101e6003819d01a2249c33586a7038e199c3398c1d0996322470786650e62010474186690846029c2378295011a188c31384e680e3067406889270cd61a9c0e386670ce630742658c89180201047418071053e01e414a8086811b03ec0844087969e074a03cc29f1a7101c6003819d01a2249c33586a70e1e19947198041038204047178423083e30fc6b8807902b231c41e6807080f3119c6b440778ce21a140438c890c5a1b7c08380e722f20422039c4291249002620d841f19063dfc63f40078012001c3be86150bea205c2b580770012001c3be86150bea205c73f80730ae60bda03bc009000e1df404b4073801201cc003877d0c32121c03ac611011101ce003877d00123fe403980070efa04e43f54073816a027400480070efa440440b86050c220d4c186853500e601dc03a86432062067c64291c50cc62ec418c83170f62097413c8bb7160202342564007816a001c0fb8b8100f1001e36b80070fba43e43f2400780f2001c36b80b500120fac7328615223e1f7a04bce65105101ee0b880b0800f02d404b8079100e001c03d905b102901ee03c880d0fba1ca436b800900ee01ec05281f7058e14dc2e5862b096102965c080b480f3036c05281f70d8a027403a80790fae09b415187c481b71b1404e8075102a1f5c80e87c4812f025c1fd86c5016a002440a88c503ee036c4f087d681b701d403c8e0a812f0fec3bf86c5001201d403c859f021e056c06d8633012e1f5c13881ff0f89025e05a809d06a6095c4f9807d012d043e3c386f7016a027403a8079021e01f44f787d702021b1c3ee410f8012167c3bf85e7021d036e00485e71052036c087c81b1019) (ReplayFast.packedGroup 6 0x3dfc054855516763b7c34940ab96ba0a242f78395080e10445c580ab15a1015602a811b87b20f3c2e785d308f101560a28b0b16d6046c2f7805900aa048c21e839516c60f042338b64824701640ce8b4d01ae18bc2f785ed046a052423381231aa607c45b283c116c60e5420383fb030e2e5c5b38c1d05023efc338405580b2051431785ef0bda2da429183c5078608d45b18b6500aa058a0a2c11b029a2d342f7869716d2051402c83c507862d8c5b28395084e06d41fd843d030e209c58e8a3b02df06c40b741458d2e06b406f844103b20514734414d829a10e4220836501be173c2e983d9045611e20a6c3650bde17b402c814d046a10f4290839503c62da20a6c3650c5e076c0a68e7703e101ae06b806a8237173c2e9847d0c9e0f345b585ed15e22d340d38b6d0512108c0c1812f1c96046a0c1cb4d01ae032433280cd1b6a18bc0628ccf01f22c740f88183007107b6134892883cf0f0421e839516f9078e1e28b6283c3108c00141db828e05141b241c9833a07220e9c1d30486090458b41d3963608fc595419b8bde078c0cd400f801e2b245618263158d072e2f683c6838f17b425085190c9d07061e28b5280032b640698000837301640908d5483670a4c56d402796be2d4c5aa8b1b004e2caa0cdca19042906468a188b2830f2d8c2088aca807b00fc01e8b208307014c740411b82362bc2070c5ef0bda08540704181893632320bec62f1a6a35b209ac5ef0e9e2eb208dc137161502ae20e846e80ab015474b406f8ebe18b43cf805c80b322ec4b580590bda365402c8575144a02ac03782eb0b3e284a081c5e90c5a1b7c3af879f0dc617e429387a720d63ff41948c291d2a241c07485ad0b5604c407d40ab90fa016203dc09505763d7c03d8f4280b328ac05580590206061c2f3806f0a82203c045877d0ebe10f41f7410392d628ac08181811449040e8988059823628940818a2b015628940be8058823702ac51585e700de203c045877f000a1c842cc8a28821700143af40ab826a289417b8a2b021606ac0ad80ab0ba617540c181910236244c03789b512d628842648a92832306ac010806f136624444b486cf1525060658388ba821728ac09a81810322042c4894191945604d40c8818101161dec6c0877f144a179c037800512261c842cf853d142e292c1b0807d064e286c48b8a1483230604489818318690606045877d144a0aa44b5413582ee0162020c5eb21f637440204103826a0162055ca25186a056a043c1a7015501c673f8011801a2a0c0438029002201c418589cb000a23444c186510c0e12742b88a7f0446214c497913b048a2904540859b0c4a14b40f3878c810f00440068087150500460068a8300e215c44e588d1001a2a0c0088a7e80e300348028a82801b181c081817d0c82190c0de8fe1033e0034268817509f6032c2bc80dd031d0036081817d001a181c0cf8fe1039639fc0ad817d02ee181c3208279179e01c2006c07d0019040e0c08102831b268c3ec4181868e403c2cb410388ae184418a854280e3179c30a877d0e8a18cc30581030ebe189c2e18a6b00e240a451e4103976a2ee4154810282fb115c00a4177814205da0b5c73d0c31014689580508203190c21f834081b7069c06d40a18aea278441c8135014215ac6438173061a0054544821b0bde153c10782111762181c3e9819f214e1f64047827b062e190a05fc17d1131028e4ad8223114d028682d827f0aee15d48988059011e198c223405da0d634fc211832905661bdc36f866106ae0d6487c8dc701b2067408040418c4e3bfa014c8b5028627ec2ba8029135e22d40a189fb008227f4500830d002a12340504029805222d40a1813513f500a60b58a01005220e40c640298322280c041818109b213744fb80a303ee00a44fd821100b9028e0c880831406060426e89f709b205ac50080bf0336028c4fd419b8082280c4ff816b1402179c3118191000a27f488090db0ef906060b58a01140601044ee90d50a161e420b5c8b50aea27ec0a1c19b0053258402089fd0a4e06440028029135e056c500816b13fe050c50186230a66168448690f90daa1b8445a85fd0a16376a0a1c04113fa25840a188b482d720c43a385990c4a17a40c8816a805301044fe8527005227fc2cc8181221e28020c0c57b030100a62f48191000a01044fe88b5005224342d08cb90e9233448d88a02805301044fe81b3140217b42938191010606e44f6859f0a8a1d0c6c082bb2362292c3188a03064e245c01489f6837306cc89d8a00836701044fe85270a8217d40c6808b0d6a1dec4f68d810322020c02089fd2362292c0638a03064e245c4fb4191916a44c44fd8191033708044b041918a1e28040c889af01161df43a2913113f601044fe85270a8a167c21e89ec8323143c500913113f601044fe823312c106364fd890d0b4201044fe8801116901062b889611402063489889fb0fe622d41008191121a01045018e650efa0d843a2883113fd0106807903103360d3402041918ae228040c6913113f625844bc85c7140506360c6900f068e15ac4fd815b0ae228020c6c19113fe15c45008361121a08f40c64191940625840d9856b13f614a42b881911db628020d9c5990319064610088b4831b15ac4fd41438bfa050c371918b1bb5060613e89e910b201a445a417f89fe)))) (q (q (q (ReplayFast.packedGroup 6 0xa74026800d08ee0cfc55c830d007e03845a6803904c2124a026c0010882010c21483d9001e00641de85cf0ba6140423f84a300a2013459f8b491652015621087fa809b00041ec83d5001e01345bc8b57171a2e2459b824112ad014600c8b831cba3a245b2404d80020f5400783bd06de1ecc381870b0e2619bc1f18b5f16fe2cf401f863e801f003c02680010032173c2e9817f0ae608ec015881f1439003e0268001087211042218043085200641de862f0b9e17b42e9805108fe06ec38a87d5053615cc11b819b00ae00740178f7b1322003c09789670f160c34565405187b20002026c0010ae63f440cd827707b2110400c85cf0ba611fc0c082e916d204d40704019879e0006021800108e60132000c001003201641e2843d00ed013600c8059078a17bc000843d072a2bcc021851b161a06640e08b7f051204ec06b842f090a173c27487c716f2107407c80e700962ccc167811d164100062e78019090a17b42e9804300b20f0c035847f052617bc30991af078a00041ca822b15be03743558c49009a0142000c01900b2173c24285d300860f0c035847f08520a4c1e2805515be2b6c2088ed5036a209c2aa80011ce1015600c8059078a17b414985ef0c2646bc355805480d70a4c2f68a9908e62b840a38b6480ab3124026809900a317bc2d7404d809a3ce200cc0430bde0144217801900aa2d645bd83951a6e0dc476a847307f62b3c17e912b15ee2b8c04e81ed1649015622f804280330144021801908be2d6200cc051008610bc31785ef00d6006421e845f00aa02a47bf840b17be15542b38acf1672034c0678b248153010c028806b08be11cc57b8b91051210fc1fd80d70bde17b45c4836b0afa1074021842f0aaa159c38b8b390b060f2c5a2886d16e501ae02c804300a210bc26c85cf009e117c588847317222bdc1448137033201ac28184e90f8e2e2420e816080d717bc2f680a90b01014602c804309b217bc2f6806b072a014403b85810a3202a6002816b0a6101de02c85ef072a014402185ed16a62ddc0278519161a12845bf8463025e0a242108af301f62d8c071815515bd01ae21e843f008617b42f7862f003217442e7806b19621ffc14d8e7c80d7010c21485d5018e26a428040558b9e04040578e488087173c2e98077008611e2028c303078a0f0c5bb4043815201dc035811b00b2015431785ef0086140c21e84450a460e5402883c50c5e148c2e785d50bda174c23e817d0526052c56f80fd01e23b343b581d708c1014606b85cf0ba62e44144842308fa052c07e8b73035218d478980cc808702a408d807700860154035842700a217bc2f683b680a301642e785ed0ba60eec23e85550ace01441e28a990526051c56f405181ae17b45bd8b39172200fc09c8b7305ca0c44186812f06a60aba021c0a900ee01ac08d862f0bde0e542088d9f06e20fec00c82fd2256014404e8e7103722b3c571804300120a045fd8b10815301dc08d80590bde2d641e181c116aa0e541b881b5163610f402881b880ef046c02a862f0bde17b40e58077072a104421e90a9032502762b381d280ef015408d81cb00d601dc055843d013a016458483c1161e17bc2f6857d1f96159c470409d80b20f042f785ed087a160404e81f9033a016428183c101522e1c144842302c102a62f7803f018a108c20d8b8d0152224459e40c5833a0454087828905062cf40628b48821f067406a85030bda043a04ec19d01aa140c24285ed16aa119c5af8aed084604dc09180cd0d4e072404e8af50aaa04e2091cb5f1b660a3c5958b3f018b159c7e840ab8236015403581cb0c5e173c2f685d303421284233812f02aa03140558eab1dc903165848ae715aa035c0d38ccf162a1a441448423016902ae02a811b0bda12840aa812f0ba6173c0d0846700d603540ce80ab15a62b6c57282890846012c07380f915ae0b3c08e8ad8815701ac0ce811b0bda128409780550ba6173c0d084670156249c33286691c66333c57681e115f502ae02a811b0ba6173c2f681a108ce17bc0558aed048215f42b38ae881570fec08d85ed094204bc02a85d30b9e068431780e3187e1a3c3488673183a02ac5648415048202a456240ab81aa01ac08d85ef0bda102c0558b570afa106c2b380db1b662caa055c06b033a035408d85ef0bda0904055877903a502ae2f78e8703d62ca459b841b124101de0e585ef0b9e17b42e98b53161a01dc1fd843d03421284233812f02aa2bcc56f8c3f0d1e36d4339866b183a03147038acd164207ac599407783962c345a980d7157a173c2f685e50ba602ac00281a10942119c772812f02aa2bcc06e8adf159a07ec61f80091c6601da055c0ab08462dfa055c1cb161a140c0558b7f08ce2bcc09b8503033a2d4c06b85ed0512043e06486a103920d4c54f40ab83962c340ce8b5301ae2ddc20f8b7f00060a2434880d10e6e02ac57981c7026e05546678ade81572c340ce862f029e139431a821f16e101ae08d805900aa17bc2e785ed0ba601ac57c80ab171e119c0d081e7170902ae5ae811b00b217bc1e283c316fa2e141ca8411084e06d441383fb087a2b4459381d302dd01ae2e785d3022211f40888b5d0bde17b403582410afa2cec2b3864e80d7072c589813703322d745c9828901ae01642f680ab16fa00fc1e0810f00d62e1420e83531716) (ReplayFast.packedGroup 6 0x3f8c050800d035e054462b80430022287408780d880f7032c1a18103068e021c17282e700c63f8c05081af011e187403d8179012a02640ec80151e02055c12981e5000a003408788ec8197018c18680878142021c14c890904ee027c0bc8f0c810f06bc08180df00c604e40508fe3143a2e5c44a80cb06a2105c16780df1dca016408783951a5e35846af81cf05121a5c6d280d718de30ac071808682733f8c1a486070fb1040e28f803c80c7009c0318173021e0154008800d0afa03641b0801481b3266c3a5871d032a03e2031c063002a095c031801502e607a2031c0270ae610cc22180631fc61f2c4b340639fc60cf4031836302e615fc055827b048e040c00680d90b0d04d602a80108247129c03a400d801a2a0a090c00d0321028e00680a2823b003443c411b801a2a2208ac00d10f5044e0068848821f0034412410d801a1b0a085c00d0769040e00685d88203003448c40fd801a293a07cc00d148d03b600689c281c300344bd40c3801a27d205dc00d14ad02e60068988814f00344e84097801a2392045c00d11dd0226006893480ff00345484075801a232202ec00d114d00fe00688b8804700344594021801a235a00ac00d1519004e15d8072801b003449e8015007e004c01180210c2203e418680751fa200e474f877b0f0e360402e8223139501d600a80f90c2200fc18682150026008c03a85e10bb6029c51d4075863a196451d401590a2005201fc015007e014403a825b1aae0aec03f831f068a287203fc0150026014403a8fd105760cc4308831901d901d604587870dee008400a83310576008c18e8327125e46cc01440519aae01ec454403f9732248c009c03f0ad600842b98012807f0aec00a803f0a6a01fc30680730892014421e808280a3005429a8011001a022c2b5802101862a1201fc0150a6a01fc3068073089200dc01f856b001a004404580150a6a038427b80c30da100fe1b08014806304340c5401b805e006c01880ba802b003441c8014804b144c0084015806e00340108025007e00f42688011150a005430880971f2900fe0068025004e022c15d877b1b02014401f8011215a13440ba83271ece18f2028c021000a022c3be88bf0bce2adc0b48a60807f1dfc010851115020f745204025804e00340ee8021155639943be88bf0bce042a011c03f0046140c0488051127a0092028c177004900fe050802580422342011c0370105008601f80370c22022c3be8745004607dc41880b900ea008404485b1001a29245228a4b064e3e5402b4023806e003400280230ab6009465588d8804b00344c5402380ea00840068023004a01442cc859f09460984080814301fa09244c3410180fa231a07ec08b0f0e1bdc5ca8c7c80a316642cf807d14cd009603a80211fde022c3bf85410bce004407080250b3201d40288a4480470084011808b0efa1d14010854103ee20c407e859f02021a34070410181161df40fb8745106203f405c86110b62022207ec021027e2912010c0750086008203ac54100ea03e6013864c81eb12f40084075806e001401b815b00ea00dc11e80f5108a00dc0ad808b0f0a1cfc014848b1ea103d601b800d0a8218440ad823d01220014044808b057624dc3bf855b0c1609540088f950a220c9c1ed86ad0b2d01764ef89a1141a017455940e1801a0044045877f0bce206c0b88bb9176a2c1c46040dd97f209ea06cc1f700462a0c4a0898881a7188c26384dd100a1e342df87270ed9033e2f5878c819b357c6ad84a9194100060008792818f000466540178002005a062c00105f5030600082ec815f000462540ab80023b5a054c00109d5029e0008a86813b0004776407f80020b2a03cc00101e901de0008dac80e700042f1406f87fe208200fc01d003e14fa02bc07d002100fe01b815a8027004c02c80570052260c097800d00de00fc3c389cb001a2a1461e82b30dee30cc4db832909f231dc36e84230512067406c8c3b016901be0008c35024101ae06c80a680af004c02c8ba31306015c439800d007e1e1c37b877b0dc21df436b8029139630a480d81311ff9015e0068a8480ab0004839403f9ea63aca009c1ab002600fa026c175002100fe22b8a848027016401b8121009a00dc01f8012809b06ac4c1403f8002252c8398011802225fa00cc6230bd6006201ec0010c61004601f804d010600f40088623119a071489d8a3c80a301ec08940458912016201fc50f00790046000803d14e6011401f8c3500210136535803f8aea00f601e8a73001a29c201ec03f014200f2021c09912120aec6ab8b9702da0d1418f403d800230d4535803d14e2188c00280c0807f000401f403d800200f401fca710c6630d41df8078807b02844288a6e806f000461a40278002365200cc10300dd003e06c819d014d000601b80270032000431785cf0bda174c1ec847f001e0b942a48310801f2d342e780190ba600041ec847f006e003c1de805116da015401c40378baa0c7c013c043004e000401b844117bd00de02185cf036e01fc000819f1439009e0008057006e00f400781d3008601fc00c83bd0ba2110c22080730502163c0488261185e009a01bc001007e003c1de85ef1d0e08547468261006e014c1ec804d0926399a02bc3d5000101360d98b58807f010c0db807f000200640078573077a17b41ea844300e6)) (q (ReplayFast.packedGroup 6 0x13e01f806301b201c4208804f00c6028c06c80791819013e03180b31781013601f806301b2028402b401d803a018a004c015059e018c004846318e200fc66380d50ed204dc70a40098062359c03180d9001235640138fca801300fc6638063014603641178395082230b40048be4807f018c05180150256037a01cc2431a5d00ce10a801501a6027c01f8cbe805b005415e8fc50cf9005603180d900c6028c0318015013200b40968027037d00b6067801500c6024c05780ed08ce00c40788cb50a0a28ec0108057027a20f200ac09300290076051883c802b018c06c8091004e008c018801d0caa23643118015005a223c03880051f961d7c675879f111a03ac0728d3f00aa0232016c03104c200f41ca8fcb005a06140c490bd18022f8a016cc6f185604cc41e8c0102b202ac5f14015803a02440138031006600e403182150a56098401e80b71f96017c63780231a5e0a1406b82ab0da61e6c0df8f0f0116030c00a8d591ab6106408b401d8122009c0188033013614ac01e805f00c600c405b8fe5004602443cd81bf1e1e022c061802d003a047c02980b1009e05ec02640b182b2303443a409b8122009c51d80338f3608e2016c0390136156482e402b83a234c200ec03300560074016402f805e00ac00e80b104ba1642043c22f0a9a021a07ac02311b1012e0258834817f012c05f400d91260032076c04b0d2d0396025822081c3012c3b340df8096394a06ec3070019036624c800c81a7180c00640cf8c020032066c04b141d032e02588b68053012c01440c380960d42060c04b113102f602589648177012c18540b98c3e0032054c04b11e5029e025890e814b00342ba89cb0b3e009c4dd402d83e600b2022c0890089028e24e800c80f328c4117800d0c36153403c40a18062009c1ca4057801a121430f805700fa331204cc4950019025e006857511a102561938a4b1155012e00681df0c3e012a049c57100190246803800c811f33b403e8cea8097003489d800d011215d41ca808f01260d940e681d5009e025410a80ab06be012c0bd827b026a0a643ed8091019902561ca809119d5024e1b2800d0aea008c04781f7012a039404481d7009e223404984dd0269024e1ca8d5f012301a47e5408f801a15d404483950122023c41e809319d6012404ac365015609fa049c00d0ae210dc85c40919a4e003202ac4dd00a90236006860109b21374241805f1efe03d2044c57b0019013602680cc810f01e4518407f99d2090c696407191860032026c07d0099018e7eb800c80bb167c02e868a80b7088c2d9404d9ace328c2548d62804302346154011809a004200bc2b30bf60ea200acd4f00fa3542006c023002a022409a8627004200dc1df8017000a00340fe811a802f008c03f8015011204d431380a9006e0efc3568005010600344ac83db09ba168405c82070c5a0fa402d4015804600dc01380a1001a021c00a852900c6017c02685e90216005c18f85e1000a01c41ed8ef4810f018c026808680c70244031808784ae005c1904063804e021c048807f0142003400a810b00c6005c82980b901260f74061801901d9024e29485e91de902460b2802701f2005c03f809113e60052048c0a1001a167c01380870c46024439380cf017102461ee8d470105023e2608872811b01f4616408b884a13ba043c4c7099202ea042cbe100f6434a009c60f002502061de83a680b30e8c02c407d8782016203dc3c300b10196032805880cf019c02c4075878a0162034c06900b101ce1c68058802312fc00840718986004202fc4d100210156227801080973df4031404380e22a12020c0d7009500c641c8023a362008c0208575004e15ec0464023808217fc01380230eca15d401b821501223f8465886410bbe00f40fa911502ce01cc02f853b0632010c02085ff033e15ec2098579006203fa021c023008215ec01b80910bbe02942ff86410aea009c1ca876500b201d41a9830b008501063038041002e190a020c037004e02448d88177001a040402a8011010602e40538041011101d622b802880bb0e2402c4057998e187c66a4043842a1d9c2b48a3b0ec620d441e4023a01e0cdc2b5900f004615c400b40238ae6008c2b88115004e040410a900f206200dc0278059163e18140218a3b00d215842b3811d01821d8c1ba82fd02b9010e03a809700ba132c1a38120804715c480783470619005e00b8277002e008c1a583490142400c303818c8047008c00b8037064e010c050807b001a015c2cf80f880f701f4086405780fe02e4642811b000a033c6c08093122e015a021c0170f9a0c9c01b80230142044c008804302ca374c04180d300fd010e00b8043064601ec04a8bf680f7028416082188047407c00bc07b0022020401183190086134400b818e80f7095c04080a1006e008c02c82530086128c07e800d002a091c01f827f010a01ec09180e081030c64021880a802f095c050831704a60c6414c8081006e0c3c05e84d107e6023c04a863d042e005c1ca81bd0faa10b4217838280f714a42cc83dd02be0e241cf40238142094c0218023007f09d410c805301b9008e2b98fd10236018c12b8015014200342cc8299010200dc13f808f00f6001450e8345061a00e40518a3b004600fc00c808a80f70d2c09c4043810e018c18a808700f6032c45480150686) (ReplayFast.packedGroup 5 0x1d543d286f51d4a34fc1ab8359054e0674068870b00220164084820300e6151a008c08106d2090c2a3400f8bf2188c3b986e3140900360678015065216ac2d685f90892172c0068223140a03dc37384d90eaa0f7c752400d8b960ca42fc800d001e0b62006c449019e00540888e630055000e2d585ad0bf2188c2f582b30006149c0088015019e00a4194800d0446003c61481110056008426c86f30ee6112423e4011800643ec2d0820722bd000e2d2802d000600c40668261059e155400a8089042a032c0178695046e0212001c02d056617ac2d585ad0bf2188c00b8557044a00cc61480351ba21d8487c8ffd040a000c8408011034e03bc145401182663ff2001c02d0bf216b42d58017006a374487c8557044a00cc6148623056617ac3b084491ffa0ca4135800304263a5426c84c5094a0042001c1991cbe30ec00140358bf216b42d5802d0aae08940198c2906520acc2f586230dea1e841ac83571a7e067415281071b6a00d4390826b058e1b5438f80ef0f1100d60ce82b30bd6141c01a8ffd0daa1c7c25280ac806b04c40a9403386520acc2f586230dc6198437286d70ee61e9437a90f91ffa03a469f835906ae08140ce82a504d6041c084875f0e66112c28384e2802f0ca415985eb059e188c6e3801701ee1b8c372819d0dae1bd487c8357054a09ac3af8507001204bc0a9402d85660b3c2d285ab0b5a00b41118009025e00cc1948125140a005c37186e5033a1b5c37a90f900820d5a019c031019a2144053402d805a00c4065402d819e0ca415985eb0b5616b42fc8623001e371c6148557044a044401584d9034e008437986d70ee60b2487c8449008e082c23e86a901b238cc0648065199d00861ac802106ad00ae109908100430664035400f8cc21b943d286f51bc20d640078356801b0acc19485f9002e0b5c07b819d0dc61b9436b86f507ee01ac1ab4001801a000200fc2e90001007606e800080370b8c000401581720002009c2e50001002605d80018122024c00a80090036018c0698031002603b422e8001042a14ac7f28077006a28647e880328003018c22e846701b200540698a3b00563f44178800100fa031c3cd802d080e02742c9801e802700c403180d90146007401f80130056008403e822f005b00e40474013802a065c01680128043019c0348015059e018c0828a3b0ffa00ec7e880e302320a3c0158421034a039c03f80571bfe370a00ec015032e018c22d801280130024031801508ce116c06982bb0189002603180a301b20024030883c8013018c05180d9002a002403e801d009a04dc09e804f18de00840948fa7236a33ac018827f0095))) (q (q (ReplayFast.packedGroup 4 0x1c037889a800f267c41040018112002c004801d002a1554000803100920854003869519f1001e00a85550ab2003466e400180d200242aa869500ca002c0188215003a033c00a80030b4a16ac2d685f9000e003c00d80130002156403e8c631a3204cc0438c1e8003085467c8d1d0002039483b81371c1a0d640798562800f00240058031042a005400185ab0b5a155431a800719f2039419580b50d6241dc0068d1c800f007400a85550ab2003469080e11a06001c65e400f802a15546b98cf30ab234ec68a86bf1fa234aa006c01f03462e6a005c009011200542aa8a4b1e86004c22840098b4a0024044801d00d221da004c623011200c4473803d098a017401388c68007022400480030b4a261c01880bd059e155406080bf00162144054400b80620b3c2aa826107ca07fc10a807d00f6005466e8cf71bfe08da004c089000600342d585ad059e0024097832911363a6400582230dea1b9450282d500ce0ae406d400d8006169400689870062214447e400d800616940068541130e214443f400d801a088c194801105aa17a4293800f0572088c19485ab0b5a17e4010855d0eae1bdc1ab801706b100860888015074211ec26c82132102005e09b80fa802317a4293800d001e0ae415b8223065216ac2d685f90dc61b9c33086e50e8a) (ReplayFast.packedGroup 3 0x235448580190129003e0148001140e22ac15d859f000201b42d484c900490036013800701ea08040118a490b3e001601b800500d9002e00082230652002a004c1270269001e0038008801741ac2d987a10b920b7a004c0311305001e011898b0126261404486230006017401389728007131401e4001811200c42d280030002273c0018001115600242aa8001000e07bc00a80848013214410a40078aaa169400180010d2a273a000c555003a00240058001011200c434a8007107a012410a807500f633d45f08fd10b26101c1ca40078aaa0024005808900021a540188215003a001c0a0807500f6305c1178cf4800f)) (q (ReplayFast.packedGroup 2 0x10a004c0050062003c01b80430bf2000404181c3008a0022007c031000a21ca006c2b30652016a005c097000b001c2a08027001e0804005860b0009002e014800d001e002c01380110b32167c052805114890046003800f04020012007c0270052003400085f9000e17ac460859f001e0ffc09a836d0992) (ReplayFast.packedGroup 1 0x62024c00080231516188c53f800711a6080400182970b3e009c5214001805200c4004801d000e002c002800f000200344e5400f800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27808 : (runProg 6 (evenMask 217) (s27808,get4 s27808 0) p27808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h4 h28 h30 h42 h64 h78 h84 h90 h93 h104 h106 h107 h116 h118 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27808 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4498,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z879,(R (R Z5615 u42 42) u106 106),Z879,Z879⟩,⟨(R Z1946 u40 40),Z7046,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5058 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R Z5775 u42 42) u106 106),Z1129,Z1129⟩,⟨(R u107 Z2240 107),Z7279,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3388⟩,⟨⟨Z440,(R Z5206 u90 90),Z440,Z440⟩,⟨Z1393,(R Z6254 u28 28),Z1393,Z1393⟩,⟨Z2451,(R Z7581 u88 88),Z2451,Z2451⟩,Z3642⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5375 u42 42) u90 90) u106 106),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1704 65),Z6630,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2722,Z3861⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4582 u42 42) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z922,(R (R Z5664 u42 42) u106 106),Z922,Z922⟩,⟨(R u7 Z1996 7),(R Z7106 u119 119),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u7 Z305 7),(R (R Z5082 u84 84) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1187,Z5833,Z1187,Z1187⟩,⟨(R Z2294 u106 106),(R Z7354 u28 28),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3469⟩,⟨⟨Z525,Z5262,Z525,Z525⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6370,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u104 Z2498 104),Z7627,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3706⟩,⟨⟨(R u7 Z719 7),(R Z5403 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R Z6890 u88 88),Z1765,Z1765⟩,(R u62 Z2790 62),Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4768 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u4 Z976 4),(R (R Z5711 u42 42) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z7159,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5138 u42 42) u84 84) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6038,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2345 u125 125),(R Z7436 u88 88),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3524⟩,⟨⟨(R u4 Z561 4),Z5292,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1589,Z6459,Z1589,Z1589⟩,⟨Z2560,(R Z7708 u88 88),Z2560,Z2560⟩,Z3763⟩,⟨⟨Z758,Z5460,Z758,Z758⟩,⟨(R u4 Z1822 4),(R Z6935 u88 88),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 Z2941 57),(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4842,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1076,Z5742,Z1076,Z1076⟩,⟨(R u107 Z2221 107),Z7220,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3339⟩,⟨⟨Z387,(R Z5172 u84 84),Z387,Z387⟩,⟨Z1370,Z6142,Z1370,Z1370⟩,⟨Z2411,(R (R Z7512 u28 28) u88 88),Z2411,Z2411⟩,Z3572⟩,⟨⟨(R Z597 u68 68),(R (R (R Z5342 u42 42) u90 90) u106 106),(R Z597 u68 68),(R Z597 u68 68)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z6531 u88 88) u119 119),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2643 116),(R (R Z7747 u28 28) u119 119),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3818⟩,⟨⟨(R u1 Z823 1),Z5495,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,(R Z6984 u88 88),Z1894,Z1894⟩,(R u121 Z2963 121),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4551,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z885,Z5627,Z885,Z885⟩,⟨(R u104 Z1952 104),(R Z7057 u88 88),(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z269 u14 14),(R (R (R Z5063 u42 42) u84 84) u106 106),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1139 7),(R (R Z5781 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2260,Z7293,Z2260,Z2260⟩,Z3415⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z5216,(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1439,(R Z6306 u88 88),Z1439,Z1439⟩,⟨Z2461,(R Z7589 u28 28),Z2461,Z2461⟩,Z3649⟩,⟨⟨(R u78 Z696 78),(R (R (R Z5380 u42 42) u90 90) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1724,Z6658,Z1724,Z1724⟩,Z2744,Z3866⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4587 u42 42) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u3 3),(R (R Z5668 u42 42) u106 106),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z7128 u28 28),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 Z315 7),(R (R Z5087 u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1203,Z5841,Z1203,Z1203⟩,⟨Z2310,Z7364,Z2310,Z2310⟩,Z3488⟩,⟨⟨(R u107 Z535 107),Z5267,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1560,Z6402,Z1560,Z1560⟩,⟨(R u57 Z2512 57),(R Z7646 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3735⟩,⟨⟨(R u7 Z725 7),(R Z5411 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1788 u3 3),Z6894,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2839,Z3990⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4784 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1044 u29 29),(R (R Z5716 u42 42) u106 106),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2083,Z7185,Z2083,Z2083⟩,(R (R Z3263 u119 119) u125 125)⟩,⟨⟨(R u71 Z332 71),(R Z5146 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6058 u88 88),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2356 62),(R Z7449 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3531⟩,⟨⟨Z576,Z5302,Z576,Z576⟩,⟨(R u93 Z1594 93),(R Z6490 u119 119),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2585,(R Z7719 u88 88),Z2585,Z2585⟩,Z3780⟩,⟨⟨Z783,(R (R Z5466 u42 42) u106 106),Z783,Z783⟩,⟨(R u104 Z1845 104),(R Z6948 u88 88),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u57 Z2946 57),(R Z4167 u84 84)⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4847,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨Z1088,(R (R Z5761 u42 42) u106 106),Z1088,Z1088⟩,⟨(R u107 Z2225 107),(R Z7244 u88 88),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3353⟩,⟨⟨(R u1 Z396 1),(R Z5181 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1375,Z6182,Z1375,Z1375⟩,⟨(R u107 Z2428 107),(R Z7522 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3579⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R Z5352 u90 90),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R u1 Z1663 1),(R Z6554 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u119 119),(R (R Z7753 u28 28) u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3823⟩,⟨⟨(R u65 Z847 65),(R (R Z5588 u42 42) u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,(R Z6997 u28 28),Z1902,Z1902⟩,(R u62 (R u57 Z2970 57) 62),Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4563 u42 42) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z5642,Z909,Z909⟩,⟨(R u104 Z1963 104),Z7075,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3071⟩,⟨⟨(R u78 Z288 78),(R Z5069 u84 84),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1146 7),(R (R Z5788 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2266 u42 42) u43 43),Z7316,(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,Z3425⟩,⟨⟨Z493,Z5247,Z493,Z493⟩,⟨(R (R Z1444 u84 84) u90 90),Z6334,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z7594 u28 28),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3661⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z5393 u90 90),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R Z1736 u42 42),(R Z6698 u119 119),(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R (R (R Z2767 u118 118) u119 119) u125 125),Z3875⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4702,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,Z5681,Z961,Z961⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z7134 u28 28),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z319 71),(R Z5096 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,Z5849,Z1235,Z1235⟩,⟨Z2320,(R Z7400 u88 88),Z2320,Z2320⟩,Z3501⟩,⟨⟨Z547,(R (R Z5272 u42 42) u106 106),Z547,Z547⟩,⟨(R u93 Z1580 93),(R Z6411 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2541 121),(R (R Z7690 u28 28) u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3750⟩,⟨⟨(R u71 Z740 71),Z5435,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u107 Z1796 107),(R Z6900 u119 119),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R Z2848 u56 56),(R (R Z4010 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4802,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1051 93),Z5731,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7198,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3321⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5151 u42 42) u84 84) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1355,Z6090,Z1355,Z1355⟩,⟨(R u126 (R u78 Z2384 78) 126),Z7465,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3547⟩,⟨⟨Z584,(R Z5316 u90 90),Z584,Z584⟩,⟨Z1604,(R Z6499 u88 88),Z1604,Z1604⟩,⟨(R u116 Z2602 116),(R Z7734 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3786⟩,⟨⟨(R u78 Z796 78),(R (R Z5471 u42 42) u106 106),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u116 Z1852 116),Z6964,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u121 Z2951 121),(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R (R Z4861 u42 42) u106 106),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R Z1101 u30 30),(R (R Z5766 u42 42) u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u107 Z2232 107),(R Z7250 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3372⟩,⟨⟨(R u65 Z415 65),(R Z5193 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,(R Z6194 u28 28),Z1381,Z1381⟩,⟨(R u107 Z2434 107),(R (R Z7530 u28 28) u119 119),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3614⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z5359 u90 90),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u65 Z1689 65),Z6570,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z7765 u28 28) u119 119),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3833⟩,⟨⟨(R u65 Z854 65),Z5601,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,(R Z7026 u119 119),Z1919,Z1919⟩,Z3018,(R (R Z4431 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4572 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5657,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z7091,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u78 Z293 78),(R (R Z5075 u84 84) u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1169 71),Z5824,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2276 107),(R (R Z7343 u28 28) u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3441⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z5254,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R u93 Z1487 93),Z6354,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u104 Z2485 104),Z7608,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3671⟩,⟨⟨(R u7 Z710 7),(R Z5398 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1761,Z6886,Z1761,Z1761⟩,(R u62 Z2777 62),Z3879⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4753 u84 84),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u84 84),Z5703,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z7149,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z324 71),(R Z5125 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1251 57),Z5864,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2332,Z7415,Z2332,Z2332⟩,Z3512⟩,⟨⟨Z553,Z5286,Z553,Z553⟩,⟨Z1584,Z6434,Z1584,Z1584⟩,⟨(R u121 Z2548 121),(R (R (R Z7696 u28 28) u88 88) u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3758⟩,⟨⟨(R u71 Z748 71),Z5450,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1808 107),Z6926,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u57 Z2936 57),(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4828 u42 42) u106 106),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u93 Z1060 93),Z5737,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u107 Z2216 107),(R Z7205 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,Z3326⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5156 u42 42) u84 84) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),Z6118,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R Z7491 u28 28),Z2401,Z2401⟩,Z3566⟩,⟨⟨(R Z593 u68 68),(R Z5323 u90 90),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6518 u88 88),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z7741 u28 28),Z2632,Z2632⟩,Z3801⟩,⟨⟨Z809,Z5484,Z809,Z809⟩,⟨(R u116 (R u104 Z1861 104) 116),Z6976,(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,(R u121 Z2956 121),(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4866 u42 42) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5770 u42 42) u106 106),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u107 Z2236 107),Z7268,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3382⟩,⟨⟨(R u65 Z424 65),(R Z5200 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,Z6222,Z1389,Z1389⟩,⟨(R u107 Z2440 107),Z7548,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3620⟩,⟨⟨(R u78 Z680 78),(R Z5369 u90 90),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1698 65),Z6606,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2706 116),Z7812,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3854⟩,⟨⟨Z869,(R (R Z5610 u42 42) u106 106),Z869,Z869⟩,⟨Z1923,Z7040,Z1923,Z1923⟩,(R u57 Z3029 57),Z4482⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4506,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z880,(R (R Z5616 u42 42) u106 106),Z880,Z880⟩,⟨(R Z1948 u40 40),Z7047,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5060 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5777 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2241 107),(R Z7282 u119 119),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3390⟩,⟨⟨Z443,(R Z5207 u90 90),Z443,Z443⟩,⟨Z1426,Z6270,Z1426,Z1426⟩,⟨Z2454,(R Z7584 u88 88),Z2454,Z2454⟩,Z3644⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5376 u42 42) u90 90) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1706,Z6638,Z1706,Z1706⟩,Z2735,Z3862⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4583 u42 42) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R (R Z5665 u42 42) u106 106),Z926,Z926⟩,⟨(R u7 Z1997 7),(R (R Z7118 u28 28) u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z308 7),(R (R Z5083 u84 84) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1193,Z5834,Z1193,Z1193⟩,⟨Z2295,(R Z7355 u28 28),Z2295,Z2295⟩,Z3470⟩,⟨⟨(R u107 Z526 107),Z5263,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6374,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2503 u128 128),(R Z7629 u119 119),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3726⟩,⟨⟨(R u7 Z720 7),(R Z5404 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1768,(R Z6891 u28 28),Z1768,Z1768⟩,(R u62 Z2792 62),Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4772,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u4 Z982 4),(R (R Z5712 u42 42) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z7167,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨(R u71 Z329 71),(R Z5140 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6046,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2346 u125 125),(R Z7437 u88 88),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3525⟩,⟨⟨(R u4 Z564 4),Z5294,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u93 Z1590 93),Z6462,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2581 u52 52),(R Z7709 u88 88),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3775⟩,⟨⟨Z777,Z5462,Z777,Z777⟩,⟨(R u4 Z1827 4),(R Z6936 u28 28),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 Z2942 57),(R (R (R Z4150 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4843,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1077,Z5746,Z1077,Z1077⟩,⟨(R u107 Z2222 107),Z7223,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3341⟩,⟨⟨(R u1 Z389 1),(R Z5174 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,Z6154,Z1372,Z1372⟩,⟨(R Z2423 u43 43),(R Z7514 u88 88),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3574⟩,⟨⟨(R Z598 u68 68),(R Z5344 u90 90),(R Z598 u68 68),(R Z598 u68 68)⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z6538 u28 28),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R u116 Z2647 116),(R Z7748 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3820⟩,⟨⟨(R u65 Z840 65),Z5498,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,(R Z6993 u28 28),Z1897,Z1897⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4330 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4558 u42 42) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,Z5628,Z887,Z887⟩,⟨(R u104 Z1954 104),Z7062,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z270,(R Z5065 u84 84),Z270,Z270⟩,⟨(R u7 Z1141 7),(R (R Z5782 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2261,Z7301,Z2261,Z2261⟩,Z3417⟩,⟨⟨(R u78 Z467 78),Z5236,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6310 u28 28),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2467,(R Z7590 u28 28),Z2467,Z2467⟩,Z3651⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R (R Z5381 u42 42) u90 90) u106 106),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1725,Z6662,Z1725,Z1725⟩,Z2745,Z3868⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4660,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z942 u3 3),(R (R Z5670 u42 42) u106 106),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u71 Z2016 71),(R Z7129 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5092 u42 42) u84 84) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1205 u56 56),Z5842,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2316,Z7385,Z2316,Z2316⟩,Z3489⟩,⟨⟨(R u107 Z538 107),(R (R Z5269 u42 42) u106 106),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1563,(R Z6406 u88 88),Z1563,Z1563⟩,⟨(R u57 Z2515 57),Z7656,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3737⟩,⟨⟨(R u71 Z733 71),(R Z5414 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1789 u3 3) u43 43),Z6895,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,Z2842,Z3998⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4789 u42 42) u90 90) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1046,Z5726,Z1046,Z1046⟩,⟨(R u57 Z2100 57),Z7188,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3317⟩,⟨⟨(R u71 Z333 71),(R Z5147 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1312 u28 28),(R Z6062 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2362 62),(R Z7450 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3534⟩,⟨⟨Z578,Z5308,Z578,Z578⟩,⟨(R u93 Z1595 93),(R (R Z6493 u28 28) u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2586 u52 52),(R Z7727 u88 88),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3782⟩,⟨⟨(R u78 Z785 78),(R (R Z5467 u42 42) u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u116 Z1847 116),Z6953,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2947 57),(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z4848,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨Z1089,(R (R Z5762 u42 42) u106 106),Z1089,Z1089⟩,⟨(R u107 Z2226 107),(R Z7245 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3355⟩,⟨⟨(R u1 Z398 1),(R Z5182 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,Z6187,Z1376,Z1376⟩,⟨Z2430,(R Z7523 u28 28),Z2430,Z2430⟩,Z3606⟩,⟨⟨(R Z625 u29 29),(R (R (R Z5353 u42 42) u90 90) u106 106),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1666 1),(R Z6558 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7755 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3824⟩,⟨⟨(R u65 Z849 65),Z5590,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,(R Z6998 u28 28),Z1903,Z1903⟩,(R u62 (R u57 Z2972 57) 62),Z4367⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4564 u42 42) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5653 u42 42) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1965 104),Z7078,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z289,(R Z5071 u84 84),Z289,Z289⟩,⟨(R u7 Z1148 7),Z5821,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2273 107),(R Z7322 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3427⟩,⟨⟨Z499,(R (R Z5248 u42 42) u106 106),Z499,Z499⟩,⟨(R Z1445 u84 84),Z6338,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R (R Z2479 u40 40) u64 64),(R (R Z7596 u28 28) u119 119),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3663⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5395 u90 90),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1757,(R Z6706 u119 119),Z1757,Z1757⟩,(R (R (R Z2769 u118 118) u119 119) u125 125),Z3876⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),Z5683,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z7136 u28 28) u119 119),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3211⟩,⟨⟨(R u71 Z320 71),(R Z5100 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),Z5856,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2323,Z7407,Z2323,Z2323⟩,Z3503⟩,⟨⟨(R u4 Z548 4),(R (R Z5273 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u93 Z1581 93),Z6418,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2542 121),(R (R Z7691 u28 28) u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩,⟨⟨(R u71 Z742 71),Z5443,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1799 107),Z6905,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R Z2849 u56 56),Z4018⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4803 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1054 93),Z5732,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7199,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3322⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5152 u42 42) u84 84) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,Z6102,Z1358,Z1358⟩,⟨(R u126 Z2388 126),(R Z7467 u119 119),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3550⟩,⟨⟨Z585,(R (R (R Z5317 u42 42) u90 90) u106 106),Z585,Z585⟩,⟨Z1606,(R Z6502 u88 88),Z1606,Z1606⟩,⟨(R Z2611 u118 118),(R Z7737 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3787⟩,⟨⟨(R u78 Z797 78),(R (R Z5472 u42 42) u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u104 Z1855 104),Z6965,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u121 Z2952 121),Z4206⟩⟩,⟨⟨⟨Z194,(R (R Z4862 u42 42) u106 106),Z194,Z194⟩,⟨(R Z1102 u30 30),(R (R Z5767 u42 42) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u107 Z2233 107),(R Z7253 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3373⟩,⟨⟨(R u65 Z418 65),(R Z5195 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z6202,Z1384,Z1384⟩,⟨Z2437,Z7535,Z2437,Z2437⟩,Z3615⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5363 u42 42) u90 90) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1692 65),Z6586,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7778,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3835⟩,⟨⟨(R u65 Z856 65),Z5602,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,Z7037,Z1920,Z1920⟩,(R u57 Z3019 57),(R (R Z4432 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4574 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5658,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z7097 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u116 Z3105 116)⟩,⟨⟨Z296,(R (R (R (R Z5078 u42 42) u84 84) u90 90) u106 106),Z296,Z296⟩,⟨(R u71 Z1172 71),Z5826,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2277 107),(R Z7347 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3443⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R (R Z5258 u42 42) u106 106),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R u93 Z1490 93),(R Z6358 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u104 Z2489 104),(R Z7611 u119 119),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3675⟩,⟨⟨(R u7 Z713 7),(R Z5399 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1762 u106 106),Z6887,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u62 Z2780 62),Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4756 u84 84),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z969,Z5704,Z969,Z969⟩,⟨(R u104 Z2069 104),Z7152,(R u104 Z2069 104),(R u104 Z2069 104)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5128 u42 42) u84 84) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5871,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2336,Z7416,Z2336,Z2336⟩,Z3515⟩,⟨⟨(R u4 Z555 4),Z5287,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1585,Z6438,Z1585,Z1585⟩,⟨(R u121 Z2550 121),(R Z7701 u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3759⟩,⟨⟨(R u71 Z749 71),(R (R Z5454 u42 42) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1814,Z6932,Z1814,Z1814⟩,(R u57 Z2938 57),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4838,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1064 93),Z5738,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u107 Z2217 107),Z7211,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3327⟩,⟨⟨(R u71 Z362 71),(R Z5166 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),(R Z6126 u88 88),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2403,Z7494,Z2403,Z2403⟩,Z3568⟩,⟨⟨(R Z594 u68 68),(R Z5325 u90 90),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6519 u88 88),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R Z7742 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3803⟩,⟨⟨Z811,Z5486,Z811,Z811⟩,⟨Z1871,Z6978,Z1871,Z1871⟩,(R u121 Z2957 121),(R (R (R Z4274 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4867 u42 42) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5772 u42 42) u106 106),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u107 Z2237 107),Z7274,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3384⟩,⟨⟨(R u65 Z427 65),(R Z5201 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z6230 u119 119),Z1390,Z1390⟩,⟨Z2441,(R Z7568 u28 28),Z2441,Z2441⟩,Z3632⟩,⟨⟨(R u78 Z682 78),(R Z5371 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u65 Z1700 65),Z6614,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7814 u119 119),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3858⟩,⟨⟨Z873,(R (R Z5611 u42 42) u106 106),Z873,Z873⟩,⟨Z1924,(R Z7042 u88 88),Z1924,Z1924⟩,(R u57 Z3031 57),Z4486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4510,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z881,Z5625,Z881,Z881⟩,⟨Z1949,Z7049,Z1949,Z1949⟩,(R u121 Z3055 121)⟩,⟨⟨Z247,(R Z5061 u84 84),Z247,Z247⟩,⟨(R u7 Z1135 7),(R (R Z5778 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2242,Z7287,Z2242,Z2242⟩,Z3412⟩,⟨⟨(R Z461 u14 14),Z5211,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1427,(R Z6291 u119 119),Z1427,Z1427⟩,⟨Z2455,(R (R Z7587 u88 88) u119 119),Z2455,Z2455⟩,Z3645⟩,⟨⟨(R u78 Z691 78),(R (R (R Z5377 u42 42) u90 90) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1712,Z6642,Z1712,Z1712⟩,Z2740,Z3863⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4584 u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z932,(R (R Z5666 u42 42) u106 106),Z932,Z932⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7121 u88 88),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z309 7),(R (R Z5084 u84 84) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1196,Z5837,Z1196,Z1196⟩,⟨Z2296,(R Z7356 u28 28),Z2296,Z2296⟩,Z3471⟩,⟨⟨(R u107 Z529 107),Z5264,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6386,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2507,(R (R Z7633 u28 28) u88 88),Z2507,Z2507⟩,Z3729⟩,⟨⟨(R u7 Z722 7),(R Z5406 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1771,Z6892,Z1771,Z1771⟩,Z2836,Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4774 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5713 u42 42) u106 106),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z7174,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z330 71),(R Z5142 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1296,Z6050,Z1296,Z1296⟩,⟨Z2348,(R Z7445 u28 28),Z2348,Z2348⟩,Z3528⟩,⟨⟨Z573,Z5299,Z573,Z573⟩,⟨(R u93 Z1591 93),Z6478,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2582 u52 52),(R (R Z7711 u88 88) u119 119),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3776⟩,⟨⟨(R Z779 u14 14),Z5463,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u4 Z1833 4),Z6940,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 Z2944 57),(R (R (R Z4151 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u4 Z159 4),Z4844,(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1079,Z5748,Z1079,Z1079⟩,⟨(R u107 Z2223 107),Z7224,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3351⟩,⟨⟨(R u1 Z392 1),(R Z5176 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R Z6166 u119 119),Z1373,Z1373⟩,⟨(R Z2426 u43 43),(R Z7515 u88 88),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3575⟩,⟨⟨Z599,(R Z5346 u90 90),Z599,Z599⟩,⟨(R (R (R Z1658 u88 88) u94 94) u128 128),(R Z6542 u28 28),(R (R (R Z1658 u88 88) u94 94) u128 128),(R (R (R Z1658 u88 88) u94 94) u128 128)⟩,⟨(R u116 Z2648 116),(R Z7750 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3821⟩,⟨⟨(R u65 Z843 65),Z5502,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,(R Z6994 u28 28),Z1899,Z1899⟩,Z2965,(R (R Z4331 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4559 u42 42) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z888,Z5638,Z888,Z888⟩,⟨Z1957,(R Z7072 u28 28),Z1957,Z1957⟩,(R u121 Z3059 121)⟩,⟨⟨Z286,(R Z5066 u84 84),Z286,Z286⟩,⟨(R u7 Z1143 7),(R (R Z5784 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2262,Z7304,Z2262,Z2262⟩,Z3422⟩,⟨⟨(R u78 Z477 78),(R (R Z5237 u42 42) u106 106),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6318,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7591 u28 28),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3653⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5391 u90 90),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1728,(R Z6670 u119 119),Z1728,Z1728⟩,Z2764,Z3873⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4679,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z943 u3 3),(R (R Z5671 u42 42) u106 106),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2018 71),(R Z7130 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R Z5094 u84 84),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1206 u56 56),Z5843,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2318,Z7392,Z2318,Z2318⟩,Z3498⟩,⟨⟨Z540,(R (R Z5270 u42 42) u106 106),Z540,Z540⟩,⟨(R Z1577 u29 29),(R Z6409 u28 28),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u57 Z2518 57),(R (R Z7688 u28 28) u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3738⟩,⟨⟨(R u71 Z736 71),Z5432,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1790 u3 3) u43 43),Z6897,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,Z2843,Z4002⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4793 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1047 u29 29),Z5728,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R (R Z2105 u42 42) u43 43),(R Z7192 u28 28),(R (R Z2105 u42 42) u43 43),(R (R Z2105 u42 42) u43 43)⟩,Z3318⟩,⟨⟨Z334,(R (R (R Z5149 u42 42) u84 84) u106 106),Z334,Z334⟩,⟨(R (R Z1314 u28 28) u30 30),Z6070,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2377 126),(R (R Z7452 u28 28) u119 119),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3545⟩,⟨⟨Z579,Z5309,Z579,Z579⟩,⟨Z1597,(R (R Z6494 u28 28) u88 88),Z1597,Z1597⟩,⟨(R u116 Z2589 116),(R (R Z7729 u88 88) u119 119),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3783⟩,⟨⟨(R u78 Z787 78),(R (R Z5468 u42 42) u106 106),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u104 Z1849 104),(R Z6961 u28 28),(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u57 Z2948 57),(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R Z4849 u42 42) u106 106),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R Z1097 u30 30),(R (R Z5763 u42 42) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u107 Z2228 107),(R (R Z7247 u88 88) u119 119),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3357⟩,⟨⟨(R u1 Z401 1),(R Z5185 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1378,(R Z6190 u88 88),Z1378,Z1378⟩,⟨Z2431,(R Z7524 u28 28),Z2431,Z2431⟩,Z3610⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z5355 u90 90),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u1 Z1668 1),(R (R Z6566 u28 28) u119 119),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2694 116),(R (R Z7758 u28 28) u119 119),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3825⟩,⟨⟨(R u65 Z851 65),(R (R Z5598 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,Z7003,Z1905,Z1905⟩,(R u126 (R u121 Z2992 121) 126),Z4422⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4567 u42 42) u106 106),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R Z912 u84 84) u90 90),Z5655,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1975 u118 118),(R Z7085 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u78 Z290 78),(R Z5072 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1149 7),Z5822,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2274 107),Z7326,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3428⟩,⟨⟨(R Z514 u3 3),Z5250,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6346 u119 119),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2480 u40 40) u64 64),Z7601,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3665⟩,⟨⟨Z705,(R Z5396 u90 90),Z705,Z705⟩,⟨(R Z1759 u106 106),Z6884,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R (R Z2770 u118 118) u125 125),Z3877⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4751 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z5685,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z7145,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3231⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5117 u42 42) u84 84) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1245 57),Z5858,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2325,(R Z7412 u88 88),Z2325,Z2325⟩,Z3505⟩,⟨⟨Z550,(R (R Z5275 u42 42) u106 106),Z550,Z550⟩,⟨(R u93 Z1582 93),Z6422,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2544 121),(R (R Z7693 u28 28) u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3756⟩,⟨⟨(R u71 Z745 71),(R (R Z5444 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1802 107),Z6913,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R Z2850 u56 56),Z4042⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4807,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1056,Z5734,Z1056,Z1056⟩,⟨(R u121 Z2126 121),Z7202,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3323⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R (R Z5153 u42 42) u84 84) u106 106),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R Z1362 u28 28),Z6110,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z7470,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3563⟩,⟨⟨Z588,(R Z5319 u90 90),Z588,Z588⟩,⟨Z1614,(R Z6506 u88 88),Z1614,Z1614⟩,⟨Z2613,(R Z7738 u28 28),Z2613,Z2613⟩,Z3789⟩,⟨⟨(R u78 Z798 78),Z5481,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z6971 u88 88),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,(R u121 Z2953 121),(R (R Z4214 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4863 u42 42) u106 106),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5768 u42 42) u106 106),Z1108,Z1108⟩,⟨(R u107 Z2234 107),(R Z7254 u28 28),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3375⟩,⟨⟨(R u65 Z421 65),(R Z5197 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,Z6206,Z1386,Z1386⟩,⟨(R u107 Z2438 107),Z7539,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3616⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z5365 u90 90),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u65 Z1694 65),(R Z6599 u119 119),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7799,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3837⟩,⟨⟨Z859,Z5606,Z859,Z859⟩,⟨Z1921,Z7038,Z1921,Z1921⟩,(R u57 Z3020 57),(R (R Z4474 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4575 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5659,Z917,Z917⟩,⟨(R u7 Z1993 7),Z7100,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u7 Z302 7),(R (R Z5080 u84 84) u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1177 u88 88) u119 119),Z5827,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u107 Z2278 107),(R Z7350 u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3445⟩,⟨⟨Z522,Z5260,Z522,Z522⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6362 u28 28),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u104 Z2491 104),Z7614,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3677⟩,⟨⟨(R u7 Z714 7),(R Z5401 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1763 u106 106),Z6888,(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u62 Z2781 62),Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4758 u42 42) u84 84) u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z971,(R (R Z5709 u42 42) u106 106),Z971,Z971⟩,⟨(R u120 (R u104 Z2070 104) 120),Z7155,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z326 71),(R Z5132 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),Z5923,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2342 u125 125),Z7419,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3517⟩,⟨⟨(R u4 Z557 4),Z5288,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1586,(R Z6446 u119 119),Z1586,Z1586⟩,⟨(R u121 Z2551 121),(R Z7705 u88 88),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3760⟩,⟨⟨(R u71 Z751 71),Z5456,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z6933,Z1818,Z1818⟩,(R u57 Z2939 57),(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4839 u42 42) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1067 93),Z5739,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u107 Z2219 107),(R Z7216 u88 88),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3328⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5167 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1366 u28 28),(R Z6130 u28 28),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2404,Z7497,Z2404,Z2404⟩,Z3569⟩,⟨⟨Z595,(R Z5326 u90 90),Z595,Z595⟩,⟨Z1638,(R Z6522 u88 88),Z1638,Z1638⟩,⟨(R Z2637 u52 52),(R Z7744 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3805⟩,⟨⟨(R u1 Z814 1),Z5490,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1879,Z6979,Z1879,Z1879⟩,(R u121 Z2961 121),(R (R (R Z4275 u42 42) u90 90) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4877,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5773 u42 42) u106 106),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u107 Z2238 107),Z7275,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3385⟩,⟨⟨(R u65 Z428 65),(R Z5202 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z6247,Z1391,Z1391⟩,⟨(R u107 Z2444 107),(R (R Z7578 u28 28) u88 88),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3633⟩,⟨⟨(R u78 Z683 78),(R Z5372 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1701 65),Z6618,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7827,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3859⟩,⟨⟨Z875,(R (R Z5612 u42 42) u106 106),Z875,Z875⟩,⟨Z1931,(R Z7043 u28 28),Z1931,Z1931⟩,(R u57 Z3033 57),Z4490⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4515 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,Z5626,Z882,Z882⟩,⟨(R u104 Z1951 104),Z7055,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R Z268 u14 14),(R Z5062 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1137 7),(R (R Z5779 u42 42) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2259,(R Z7289 u119 119),Z2259,Z2259⟩,Z3413⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z5212 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1430,Z6298,Z1430,Z1430⟩,⟨Z2458,(R Z7588 u28 28),Z2458,Z2458⟩,Z3647⟩,⟨⟨(R u78 Z693 78),(R (R (R Z5378 u42 42) u90 90) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1713,(R Z6650 u119 119),Z1713,Z1713⟩,Z2741,Z3864⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4586 u42 42) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u3 3),(R (R Z5667 u42 42) u106 106),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z7124 u88 88),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z314 7),(R (R Z5086 u84 84) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1199,Z5839,Z1199,Z1199⟩,⟨Z2300,(R Z7358 u28 28),Z2300,Z2300⟩,Z3472⟩,⟨⟨Z531,Z5266,Z531,Z531⟩,⟨Z1553,Z6390,Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R Z7644 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3733⟩,⟨⟨(R u7 Z723 7),(R Z5407 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1787 u3 3) u43 43),Z6893,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,Z2838,(R Z3978 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4778,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1023,(R (R Z5715 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u104 Z2078 104),Z7182,(R u104 Z2078 104),(R u104 Z2078 104)⟩,(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨(R u71 Z331 71),(R Z5144 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6054,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),(R Z7446 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3530⟩,⟨⟨Z575,Z5301,Z575,Z575⟩,⟨(R u93 Z1592 93),Z6479,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2584 u52 52),(R Z7714 u88 88),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3778⟩,⟨⟨(R Z780 u14 14),(R (R Z5465 u42 42) u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1839 u40 40) u52 52),Z6947,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u57 Z2945 57),(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u4 Z160 4),Z4845,(R u4 Z160 4),(R u4 Z160 4)⟩,⟨Z1082,Z5749,Z1082,Z1082⟩,⟨(R u107 Z2224 107),(R (R Z7238 u28 28) u88 88),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3352⟩,⟨⟨(R u1 Z395 1),(R Z5179 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1374,Z6174,Z1374,Z1374⟩,⟨(R Z2427 u43 43),(R Z7518 u88 88),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3577⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5347 u90 90),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1659,(R Z6546 u28 28),Z1659,Z1659⟩,⟨(R u116 Z2649 116),(R Z7751 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3822⟩,⟨⟨(R u65 Z845 65),Z5505,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1900,(R Z6995 u28 28),Z1900,Z1900⟩,(R u62 (R u57 Z2966 57) 62),Z4347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4562 u42 42) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,Z5639,Z897,Z897⟩,⟨(R u104 Z1961 104),Z7074,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u78 Z287 78),(R Z5067 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1145 7),(R (R Z5785 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2264 u42 42) u43 43),Z7314,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3424⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z5241,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1443 u90 90),Z6322,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2477 u64 64),(R Z7593 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3656⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5392 u90 90),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1734 u42 42),Z6690,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R (R (R Z2766 u118 118) u119 119) u125 125),Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z956,Z5680,Z956,Z956⟩,⟨(R u71 Z2021 71),(R Z7133 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z318 71),(R Z5095 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u56 56),Z5848,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2319,Z7398,Z2319,Z2319⟩,Z3500⟩,⟨⟨Z546,(R (R Z5271 u42 42) u106 106),Z546,Z546⟩,⟨(R Z1579 u29 29),(R Z6410 u28 28),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2538 121),(R (R Z7689 u28 28) u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3739⟩,⟨⟨(R u71 Z739 71),(R (R Z5433 u42 42) u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1791 u3 3) u43 43),Z6898,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R Z2847 u56 56),Z4004⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4801,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1049 u29 29),Z5730,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7195,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3319⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z5150 u42 42) u84 84) u106 106),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1341,Z6086,Z1341,Z1341⟩,⟨(R u126 Z2382 126),Z7461,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3546⟩,⟨⟨Z582,(R Z5314 u90 90),Z582,Z582⟩,⟨Z1598,(R (R Z6495 u28 28) u88 88),Z1598,Z1598⟩,⟨(R u116 Z2590 116),(R Z7733 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3784⟩,⟨⟨(R u78 Z795 78),(R (R Z5469 u42 42) u106 106),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z6963,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,(R u121 Z2949 121),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R Z4860 u42 42) u106 106),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1098 u30 30),(R (R Z5764 u42 42) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u107 Z2230 107),(R Z7249 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3359⟩,⟨⟨(R u1 Z402 1),(R Z5192 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1379,(R Z6191 u88 88),Z1379,Z1379⟩,⟨(R u107 Z2433 107),(R Z7528 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3613⟩,⟨⟨(R u78 Z629 78),(R Z5357 u90 90),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u1 Z1672 1),(R (R Z6567 u28 28) u119 119),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2695 116),(R Z7763 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3830⟩,⟨⟨(R u65 Z853 65),Z5600,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1914,Z7024,Z1914,Z1914⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4430 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4571 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),Z5656,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,Z7088,Z1977,Z1977⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u78 Z291 78),(R (R Z5073 u84 84) u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1167 71),Z5823,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2275 107),Z7329,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3430⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z5252,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R u93 Z1484 93),Z6350,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u104 Z2482 104),Z7606,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3668⟩,⟨⟨(R u7 Z707 7),(R Z5397 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1760 u106 106),Z6885,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R (R Z2771 u119 119) u125 125),Z3878⟩⟩,⟨⟨⟨Z35,(R (R Z4752 u84 84) u90 90),Z35,Z35⟩,⟨(R Z967 u84 84),Z5694,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2067 104),Z7148,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z5121 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1250 57),Z5859,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2330,(R Z7413 u28 28),Z2330,Z2330⟩,Z3506⟩,⟨⟨(R u4 Z551 4),(R (R Z5276 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u93 Z1583 93),Z6426,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2547 121),(R (R Z7694 u28 28) u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3757⟩,⟨⟨(R u71 Z746 71),Z5448,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1805 107),(R Z6922 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u57 Z2935 57),Z4046⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4826,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1058 93),Z5736,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2128 121),(R Z7204 u88 88),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3325⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z5155 u42 42) u84 84) u106 106),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1363 u28 28),Z6114,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z7483,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3564⟩,⟨⟨Z591,(R Z5321 u90 90),Z591,Z591⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6510 u88 88),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2626,(R (R Z7740 u28 28) u119 119),Z2626,Z2626⟩,Z3792⟩,⟨⟨(R u78 Z800 78),Z5482,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u116 Z1858 116),(R Z6972 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u121 Z2955 121),(R (R Z4215 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4864 u42 42) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R Z5769 u42 42) u106 106),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u107 Z2235 107),Z7265,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3378⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5198 u42 42) u90 90) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,Z6218,Z1388,Z1388⟩,⟨(R u107 Z2439 107),Z7542,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3619⟩,⟨⟨(R u78 Z679 78),(R Z5367 u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1695 65),Z6602,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7800,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3839⟩,⟨⟨Z864,(R (R Z5609 u42 42) u106 106),Z864,Z864⟩,⟨Z1922,Z7039,Z1922,Z1922⟩,(R u57 Z3022 57),(R (R Z4475 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4576 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,Z5662,Z919,Z919⟩,⟨(R u7 Z1995 7),Z7103,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z304 7),(R (R Z5081 u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1184,Z5830,Z1184,Z1184⟩,⟨Z2286,(R (R Z7352 u88 88) u119 119),Z2286,Z2286⟩,Z3446⟩,⟨⟨(R u107 Z523 107),Z5261,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z6363 u28 28),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u104 Z2495 104),Z7619,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3703⟩,⟨⟨(R u7 Z716 7),(R Z5402 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1764 u106 106),Z6889,(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u62 Z2789 62),Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4762 u84 84),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5710 u42 42) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z7157 u119 119),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3256⟩,⟨⟨(R u71 Z327 71),(R Z5134 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),Z6030,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2344 u125 125),(R (R Z7434 u28 28) u88 88),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3519⟩,⟨⟨Z559,Z5291,Z559,Z559⟩,⟨Z1588,(R Z6450 u88 88),Z1588,Z1588⟩,⟨Z2556,(R Z7706 u88 88),Z2556,Z2556⟩,Z3762⟩,⟨⟨Z754,Z5458,Z754,Z754⟩,⟨Z1820,Z6934,Z1820,Z1820⟩,(R u57 Z2940 57),(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4841,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1072,Z5741,Z1072,Z1072⟩,⟨(R u107 Z2220 107),(R Z7217 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3333⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5170 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1369,Z6138,Z1369,Z1369⟩,⟨Z2409,(R Z7502 u28 28),Z2409,Z2409⟩,Z3570⟩,⟨⟨(R Z596 u68 68),(R Z5341 u90 90),(R Z596 u68 68),(R Z596 u68 68)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R Z6530 u88 88) u119 119),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u116 Z2642 116),(R Z7745 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3806⟩,⟨⟨(R u1 Z817 1),Z5494,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R (R Z6982 u28 28) u88 88),Z1893,Z1893⟩,(R u121 Z2962 121),(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5057 u84 84) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R Z5774 u42 42) u106 106),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u107 Z2239 107),(R Z7277 u119 119),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3386⟩,⟨⟨Z436,(R Z5204 u90 90),Z436,Z436⟩,⟨Z1392,(R Z6251 u88 88),Z1392,Z1392⟩,⟨(R u107 Z2446 107),(R Z7580 u88 88),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3641⟩,⟨⟨(R u78 Z685 78),(R (R (R Z5374 u42 42) u90 90) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1703 65),(R Z6626 u119 119),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2719,Z3860⟩,⟨⟨Z877,(R (R Z5613 u42 42) u106 106),Z877,Z877⟩,⟨(R Z1945 u40 40),Z7045,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u121 Z3045 121),Z4494⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27808 ok27808)
