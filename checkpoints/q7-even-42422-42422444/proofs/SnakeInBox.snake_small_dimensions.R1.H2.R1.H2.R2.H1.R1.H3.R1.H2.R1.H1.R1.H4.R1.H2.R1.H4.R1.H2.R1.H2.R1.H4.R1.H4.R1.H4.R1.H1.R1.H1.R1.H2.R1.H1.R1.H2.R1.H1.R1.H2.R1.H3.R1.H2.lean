import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s37789 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522871) (lf 7305766428382346068006) (lf 90117)) (node (lf 1315075282931302404) (lf 7822194192156302082076) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729259986953) (lf 954863184077553718) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369789603) (lf 792710503452540940) (lf 15369789603) (lf 15369789603))) (node (node (lf 1400971) (lf 3309929) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 981870488190664732) (lf 4228243499) (lf 4228243499)) (node (lf 8707854109071898132620) (lf 1035951066443415616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 66528037642313) (lf 8191210129628363997196) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14027202705) (lf 12482723851) (lf 14027202705) (lf 14027202705)) (node (lf 135801968320663) (lf 119860458373196) (lf 135801968320663) (lf 135801968320663)) (node (lf 120960574963908) (lf 1026937270790029396) (lf 120960574963908) (lf 120960574963908)) (node (lf 974947) (lf 1071978764487606292) (lf 974947) (lf 974947))) (node (node (lf 121506840682651) (lf 102262098051083) (lf 121506840682651) (lf 121506840682651)) (node (lf 8338874188302428700867) (lf 8412616112101741101100) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241869853) (lf 936823494652624904) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 936849887898239002) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3547567) (lf 7305793455477668479024) (lf 1335431)) (node (lf 127005875364007) (lf 837755296893321244) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 1026922976333267002) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307766132933) (lf 7453160222693544607756) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 14966989007) (lf 8486466154184659615816) (lf 14966989007) (lf 14966989007)) (node (lf 15906660555) (lf 720658405899026452) (lf 15906660555) (lf 15906660555))) (node (node (lf 84023517546408279781031942) (lf 15033491552) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155454634) (lf 126458199326806) (lf 104466155454634) (lf 104466155454634)) (node (lf 135804116066455) (lf 8486529214475047567450) (lf 135804116066455) (lf 135804116066455)) (node (lf 958549) (lf 7305658333195195957270) (lf 958549) (lf 958549))) (node (node (lf 6375596055) (lf 981896874993221643) (lf 6375596055) (lf 6375596055)) (node (lf 117111747322053) (lf 8265105209906579554348) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832738461) (lf 6272586614173472079880) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 7231916398394055458848) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3490125) (lf 999910180299456586) (lf 2483200005)) (node (lf 11745452195) (lf 1008892084880932892) (lf 11745452195) (lf 11745452195)) (node (lf 120410416455883) (lf 8412697184591615311930) (lf 120410416455883) (lf 120410416455883)) (node (lf 108203214782563847118798886) (lf 6272613637970259607564) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (node (lf 1532083) (lf 12482773050) (lf 1532083) (lf 1532083)) (node (lf 101553901350691461298454544) (lf 8043735291414593568844) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7315693613) (lf 792721498568917012) (lf 7315693613) (lf 7315693613))) (node (node (lf 270357) (lf 837764092583575563) (lf 270357) (lf 270357)) (node (lf 4228341815) (lf 136354877866086) (lf 4228341815) (lf 4228341815)) (node (lf 6510256201) (lf 101165808132128) (lf 6510256201) (lf 6510256201)) (node (lf 16577650871) (lf 1071957876451164182) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214830097) (lf 1026938369496236043) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 7527109351664846848054) (lf 1630279) (lf 1630279)) (node (lf 122610245099679) (lf 7231916385199915925512) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293467) (lf 7674701306558673305632) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1368199) (lf 3318163) (lf 8560181070686570725444) (lf 1368199)) (node (lf 130303739125925) (lf 8412634117704157593628) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082885) (lf 1008918473160097856) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266394310) (lf 8781397853597086302220) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5435957261) (lf 85766202163211) (lf 5435957261) (lf 5435957261)) (node (lf 11437260579116744491030) (lf 15033172032) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6107603027) (lf 8486529206778466173004) (lf 6107603027) (lf 6107603027)) (node (lf 131407076245678) (lf 104465953177620) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 120409073901723) (lf 963870384875814966) (lf 120409073901723) (lf 120409073901723)) (node (lf 11806208975238779502624) (lf 837764096207568940) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 12765570287405265141786) (lf 828739306377019400) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1711431637323710524) (lf 8781587010278994346006) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1335331) (lf 10469507100) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 100063074844726) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025212113) (lf 7674728314962298044424) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326247) (lf 8560054952304818077732) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 8560081977201117233194) (lf 155659)) (node (lf 15369281699) (lf 8412490002516081475612) (lf 15369281699) (lf 15369281699)) (node (lf 7047028805) (lf 8412697182392592056374) (lf 7047028805) (lf 7047028805)) (node (lf 1859779) (lf 891789696731086860) (lf 1859779) (lf 1859779))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 1008892085954936860) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 136347495825472) (lf 5436465227) (lf 5436465227)) (node (lf 136904835916005) (lf 8191246158425383026700) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1812111379) (lf 1138752) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 13691125836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14765695172) (lf 8412697199984778100822) (lf 14765695172) (lf 14765695172)) (node (lf 811059) (lf 6493974572352735019030) (lf 811059) (lf 811059))) (node (node (lf 990879889489084556) (lf 117653516058635) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55531042054213) (lf 7896125292435443646508) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241820749) (lf 5903633718300100444168) (lf 6241820749) (lf 6241820749)) (node (lf 3482023) (lf 7674755346455666966554) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3211591) (lf 8560289146082511536176) (lf 1597579)) (node (lf 1035927981531652230) (lf 7896044218846057807900) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035209) (lf 7822338323837052616762) (lf 128107132035209) (lf 128107132035209)) (node (lf 1062977070778040516) (lf 5903651734897633214476) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 139275) (lf 3449251) (lf 139275) (lf 139275)) (node (lf 11216124826914795126800) (lf 102266795671606) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714443) (lf 8486484168583169130568) (lf 16040714443) (lf 16040714443)) (node (lf 16040681643) (lf 855766396733407252) (lf 16040681643) (lf 16040681643))) (node (node (lf 819742003734659206) (lf 15301959780) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855786745484361882) (lf 125358956118106) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1108003719927611542) (lf 1117015860944175200) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147479) (lf 7010555464011580047382) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819112095) (lf 1026932874555457612) (lf 12819112095) (lf 12819112095)) (node (lf 117111478853765) (lf 8265123224305089069100) (lf 117111478853765) (lf 117111478853765)) (node (lf 6510338135) (lf 828750301493461000) (lf 6510338135) (lf 6510338135)) (node (lf 3244303) (lf 8560081971703559094304) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3260753) (lf 1071978769453793374) (lf 13221568645)) (node (lf 1417261) (lf 1116978477548437532) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 918844280247222336) (lf 14698537163) (lf 14698537163)) (node (lf 135805726957799) (lf 7305631306099873546252) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1695883) (lf 3473791) (lf 1695883) (lf 1695883)) (node (lf 12282388643) (lf 117660227125306) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556937) (lf 954875278705459276) (lf 123709085556937) (lf 123709085556937)) (node (lf 1941677) (lf 909815090625380372) (lf 1941677) (lf 1941677))) (node (node (lf 50031738724379) (lf 954857684640038923) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911309487) (lf 7379517379178834346028) (lf 105015911309487) (lf 105015911309487)) (node (lf 696393) (lf 101166881873968) (lf 696393) (lf 696393)) (node (lf 141303956300009) (lf 8191210135125922136086) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 53330676293661) (lf 1008926169741606923) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 8264979114614571089974) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1008928926708908190) (lf 882806691161735176) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440925) (lf 7305793446681575456800) (lf 3440925) (lf 3440925)))) (node (node (node (lf 900799099506311300) (lf 3514795) (lf 8560226107782356140102) (lf 900799099506311300)) (node (lf 130303739076749) (lf 7896161312436369653788) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793849541) (lf 1008922871206674496) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076870068535266164902) (lf 7453250294686092181516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288604689) (lf 954848892238331932) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091763) (lf 16643981376) (lf 105015777091763) (lf 105015777091763)) (node (lf 14295916739) (lf 1117004865827897420) (lf 14295916739) (lf 14295916739)) (node (lf 62129856913489) (lf 909831583300042772) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 8043618172539944263818) (lf 1035927978913873974) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4765294659) (lf 954857684640202796) (lf 4765294659) (lf 4765294659)) (node (lf 122610245066907) (lf 675614712372822024) (lf 122610245066907) (lf 122610245066907)) (node (lf 17181802716) (lf 7010483408616565243930) (lf 17181802716) (lf 17181802716))) (node (node (lf 3422904355) (lf 117658213859356) (lf 3422904355) (lf 3422904355)) (node (lf 8486466157489772093574) (lf 8043681236124437119030) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709890896033) (lf 8191246156226359771144) (lf 123709890896033) (lf 123709890896033)) (node (lf 3309867) (lf 7231979450987862016036) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548899) (lf 3277119) (lf 8560181056392919564330) (lf 548899)) (node (lf 15369281669) (lf 6863008536317934354460) (lf 15369281669) (lf 15369281669)) (node (lf 5436416009) (lf 1008906379606097974) (lf 5436416009) (lf 5436416009)) (node (lf 107598678076773038304280644) (lf 1044912086343385100) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 95118293082253) (lf 3408241) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 102266124582956) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 7896161336625625464904) (lf 5302214727) (lf 5302214727)) (node (lf 1117020816129425608) (lf 8560199054298754662412) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 14161207443) (lf 13691347020) (lf 14161207443) (lf 14161207443)) (node (lf 34638576050203) (lf 123159530176596) (lf 34638576050203) (lf 34638576050203)) (node (lf 5839052823) (lf 1008923971792142422) (lf 5839052823) (lf 5839052823)) (node (lf 2023635) (lf 7453205264187376533526) (lf 2023635) (lf 2023635))) (node (node (lf 2214846491) (lf 126452897726528) (lf 2214846491) (lf 2214846491)) (node (lf 97926681115941660810297348) (lf 918828889500385324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832853205) (lf 7010438362724686807048) (lf 14832853205) (lf 14832853205)) (node (lf 3211529) (lf 8781650062872800903194) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 936853188446388286) (lf 7158066364012550996100)) (node (lf 10994466657705893576714) (lf 8486340029205837201436) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044945627757707400) (lf 918836586081779770) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1062977070777794724) (lf 828747003226963980) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 385035) (lf 3219847) (lf 385035) (lf 385035)) (node (lf 97318457409680) (lf 116560447045686) (lf 97318457409680) (lf 97318457409680)) (node (lf 1712209) (lf 9150593976835685220424) (lf 1712209) (lf 1712209)) (node (lf 130857723052202) (lf 999881586956746772) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 7896026205551422750854) (lf 917511) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575917) (lf 125359358771296) (lf 4362575917) (lf 4362575917)) (node (lf 5839167561) (lf 1117019159479058534) (lf 5839167561) (lf 5839167561)) (node (lf 974903) (lf 7674638250666331865110) (lf 974903) (lf 974903))) (node (node (lf 14966579355) (lf 981901273039798283) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 8412724198492798189612) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376087631) (lf 7674566185375712411656) (lf 6376087631) (lf 6376087631)) (node (lf 3211543) (lf 891813892027105312) (lf 3211543) (lf 3211543)))) (node (node (node (lf 882795696314450053) (lf 3424597) (lf 7674737351848366751806) (lf 882795696314450053)) (node (lf 26941055082509) (lf 8043681221830785957916) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 1008916274136809536) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608413863) (lf 7010501415318493364236) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433759) (lf 10470088732) (lf 1433759) (lf 1433759)) (node (lf 12416606373) (lf 126456320278586) (lf 12416606373) (lf 12416606373)) (node (lf 1008921229322191048) (lf 8265123241897275113548) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1957999) (lf 765702099425329172) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957989897410068490) (lf 1008900880973791243) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192414) (lf 8264961094718503436332) (lf 105015844192414) (lf 105015844192414)) (node (lf 991329) (lf 630578715964833800) (lf 991329) (lf 991329)) (node (lf 140754200477928) (lf 7453367393773962166294) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 123705863954589) (lf 1026943867054456843) (lf 123705863954589) (lf 123705863954589)) (node (lf 113812943986883) (lf 9150422830154240180278) (lf 113812943986883) (lf 113812943986883)) (node (lf 6510338141) (lf 1044936277747367944) (lf 6510338141) (lf 6510338141)) (node (lf 3277089) (lf 7674755349754201849888) (lf 3277089) (lf 3277089)))) (node (node (node (lf 109960827576452) (lf 3457381) (lf 109960827576452) (lf 109960827576452)) (node (lf 1062944631225090188) (lf 8486457122796149047324) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 117655261069376) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500755045) (lf 7010555458514021908492) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 85769423388683) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091735) (lf 119860189937736) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430134419) (lf 963886876006727764) (lf 14430134419) (lf 14430134419)) (node (lf 62129454063665) (lf 1071961172301299732) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143888236565) (lf 102258876825611) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 1026915279751872556) (lf 13624713411) (lf 13624713411)) (node (lf 999920078253867162) (lf 747672307484491784) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 210014640521278) (lf 7010528444612839030810) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 15235063971) (lf 126454307012636) (lf 15235063971) (lf 15235063971)) (node (lf 4899528773) (lf 900819988549009462) (lf 4899528773) (lf 4899528773)) (node (lf 1153045214564941984) (lf 8560226073697495678984) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178801) (lf 855785095410728998) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 7231979457584931782704) (lf 1204357)) (node (lf 10847144912192639614982) (lf 7822239228152575868956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147973) (lf 954865381221597242) (lf 128106595147973) (lf 128106595147973)) (node (lf 107598678076773038304034852) (lf 6493929530858903093260) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 112710479093893) (lf 3539313) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 116559775957036) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 954873079682203720) (lf 7449731143) (lf 7449731143)) (node (lf 136355080093896) (lf 8560289126291302236172) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 5704491029) (lf 14362402902) (lf 5704491029) (lf 5704491029)) (node (lf 11584834533905444192282) (lf 136353669906516) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 118211661586583) (lf 1117010363386036310) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 8781370837496880168982) (lf 1728691) (lf 1728691))) (node (node (lf 2080595991) (lf 963880280748900424) (lf 2080595991) (lf 2080595991)) (node (lf 125907571876035) (lf 8412670155297269645356) (lf 125907571876035) (lf 125907571876035)) (node (lf 15101305037) (lf 8191029983444245594120) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 7453250305681208459296) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 891820490707484740) (lf 4630585349)) (node (lf 102815948431523) (lf 918820090991345692) (lf 102815948431523) (lf 102815948431523)) (node (lf 99739700883462732043010058) (lf 9150539925943575281722) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273252903) (lf 7674539165976971395084) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 81605370723245044590002182) (lf 3441021) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 125356540198966) (lf 1466419) (lf 1466419)) (node (lf 62128917192777) (lf 1035937872975020104) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194661) (lf 855768595756695572) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214780937) (lf 16644104312) (lf 2214780937) (lf 2214780937)) (node (lf 35738356244535) (lf 126459138850916) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120967255) (lf 111058526748692) (lf 8120967255) (lf 8120967255)) (node (lf 16712130775) (lf 855785094336987158) (lf 16712130775) (lf 16712130775))) (node (node (lf 8191210140627843104918) (lf 1117009264881107028) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8412634141899923931268) (lf 9150611975841031946284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025195679) (lf 6493992579054663139336) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326231) (lf 1044936279357980704) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3473755) (lf 8191291221909447508030) (lf 319495)) (node (lf 90673421238059478307602444) (lf 7822338307344378200092) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928551661581) (lf 1117002666804314176) (lf 59928551661581) (lf 59928551661581)) (node (lf 135805726941383) (lf 7305658327697637818380) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187857) (lf 819740897712504843) (lf 1187857) (lf 1187857)) (node (lf 1507492) (lf 13690830912) (lf 1507492) (lf 1507492)) (node (lf 1008921229322158224) (lf 8412724216084984234060) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7449927727) (lf 855775192826560532) (lf 7449927727) (lf 7449927727))) (node (node (lf 102814874558611) (lf 94565516541963) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356260913) (lf 7527109346167288709164) (lf 35738356260913) (lf 35738356260913)) (node (lf 12765570287955625001034) (lf 6051162634893771505672) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 140754200363192) (lf 8781541974282720559126) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 123156108132508) (lf 1117018061242564708) (lf 123156108132508) (lf 123156108132508)) (node (lf 127007486189767) (lf 963870381587300406) (lf 127007486189767) (lf 127007486189767)) (node (lf 53332689952801) (lf 8191210127429340741640) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 8781650066171335786528) (lf 3211559) (lf 3211559)))) (node (node (node (lf 352267) (lf 3408231) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 9150548916650155622428) (lf 3288719399) (lf 3288719399)) (node (lf 121509793800333) (lf 1035947767908483136) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500755017) (lf 936849886958714892) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456905) (lf 12214255627) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841255) (lf 13422690376) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 981901274516242516) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 999907975236206612) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 85837127663781805736280084) (lf 963872580610506763) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161600707) (lf 7527172396562072010796) (lf 14161600707) (lf 14161600707)) (node (lf 1810525) (lf 855758700151996424) (lf 1810525) (lf 1810525)) (node (lf 3187075) (lf 828759098794573850) (lf 3187075) (lf 3187075))) (node (node (lf 12013887651) (lf 6862963500321660567580) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 8265060179407863906358) (lf 57729796874311) (lf 57729796874311)) (node (lf 6913040483) (lf 720652908340871180) (lf 6913040483) (lf 6913040483)) (node (lf 3326257) (lf 936849888703545382) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 8560145025396877279270) (lf 155653)) (node (lf 10773348923200854310916) (lf 7895981168451274506268) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436416069) (lf 8265105215404137693238) (lf 5436416069) (lf 5436416069)) (node (lf 1892579) (lf 101164465160204) (lf 1892579) (lf 1892579))) (node (node (lf 1663115) (lf 3342697) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 9150566931048665137180) (lf 7449468971) (lf 7449468971)) (node (lf 8707854107422429315212) (lf 123152819290176) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282160193960349040712) (lf 8560145011103226118156) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7674638256168252833928) (lf 12483387450) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653869361651925158) (lf 123158993305676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14765695186) (lf 9150611997831264501844) (lf 14765695186) (lf 14765695186)) (node (lf 974931) (lf 5903651740395191353366) (lf 974931) (lf 974931))) (node (node (lf 121506572230797) (lf 112155286831115) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 8486403088396713525292) (lf 1613893) (lf 1613893)) (node (lf 6510321749) (lf 999873890375335944) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 7453340374375221149722) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597575) (lf 3195205) (lf 7674728336952530599984) (lf 1597575)) (node (lf 819750800901554310) (lf 7379535384781250838556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035269) (lf 1035930175722225722) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307766132901) (lf 7674521151578461880332) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 126455380754476) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730831) (lf 963880278936961096) (lf 16040730831) (lf 16040730831)) (node (lf 15906463915) (lf 765694402843820052) (lf 15906463915) (lf 15906463915))) (node (node (lf 118208171532435) (lf 15033171979) (lf 118208171532435) (lf 118208171532435)) (node (lf 104466155454618) (lf 14362214486) (lf 104466155454618) (lf 104466155454618)) (node (lf 1108007568553951430) (lf 1026940569324912730) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023543) (lf 8560036930209727168534) (lf 2023543) (lf 2023543))) (node (node (lf 6375858207) (lf 1008918473160097799) (lf 6375858207) (lf 6375858207)) (node (lf 125907840344261) (lf 8412679162496524402732) (lf 125907840344261) (lf 125907840344261)) (node (lf 1826911) (lf 828747002958528520) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 7305703374689027883040) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 999913478834339920) (lf 4630814725)) (node (lf 12550791339) (lf 1026906483658850332) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 981886980865081402) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777123) (lf 6493974566855176880140) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 109963645616186) (lf 1466531) (lf 1466531)) (node (lf 114912858317001) (lf 8265096220299510841420) (lf 114912858317001) (lf 114912858317001)) (node (lf 7315497005) (lf 101165807435796) (lf 7315497005) (lf 7315497005))) (node (node (lf 172041) (lf 94562295316491) (lf 172041) (lf 172041)) (node (lf 4228341791) (lf 16643981424) (lf 4228341791) (lf 4228341791)) (node (lf 8120967253) (lf 909815093511405600) (lf 8120967253) (lf 8120967253)) (node (lf 1117028512710705334) (lf 7305766419586253045782) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 4362346525) (lf 1035945571099918422) (lf 4362346525) (lf 4362346525)) (node (lf 56630151028807) (lf 7822257256844736544822) (lf 56630151028807) (lf 56630151028807)) (node (lf 1008928926708973774) (lf 7305703361494888349704) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3326235) (lf 8191210140623480274976) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1630343) (lf 3342687) (lf 8560226106682844512324) (lf 1630343)) (node (lf 130303739125901) (lf 8486421093999130017820) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301387) (lf 112157702848576) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870068535266394278) (lf 828755799320117260) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731785) (lf 85771235622940) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 15301640256) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107619411) (lf 1026932872743518284) (lf 6107619411) (lf 6107619411)) (node (lf 62129856946281) (lf 114361557975060) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120409073868947) (lf 963870381587218443) (lf 120409073868947) (lf 120409073868947)) (node (lf 1441187619047604256) (lf 9150422824656682041388) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610379350219) (lf 7231754255613330292744) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105581) (lf 8781650060673777647638) (lf 2105581) (lf 2105581))) (node (node (lf 2617548835) (lf 109961632350236) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 1116992771199598646) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141302345490641) (lf 8560172030501967134728) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162411) (lf 7010555471708161441828) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286731) (lf 3506491) (lf 936849888971980842) (lf 286731)) (node (lf 11611185285) (lf 8486276978811053899804) (lf 11611185285) (lf 11611185285)) (node (lf 4899512329) (lf 981884781841825846) (lf 4899512329) (lf 4899512329)) (node (lf 1859747) (lf 909804095509004300) (lf 1859747) (lf 1859747))) (node (node (lf 81000833945388945089052676) (lf 3309935) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702699) (lf 9150593952646429409308) (lf 11879702699) (lf 11879702699)) (node (lf 5436465223) (lf 7822338331533634011208) (lf 5436465223) (lf 5436465223)) (node (lf 128108608659657) (lf 8560181039900245147660) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1812127763) (lf 13422878792) (lf 1812127763) (lf 1812127763)) (node (lf 16711622839) (lf 136353133035596) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 981902374027870294) (lf 1761367) (lf 1761367)) (node (lf 679987) (lf 828750302432985110) (lf 679987) (lf 679987))) (node (node (lf 120956816408716) (lf 119852807749643) (lf 120956816408716) (lf 120956816408716)) (node (lf 55531042086981) (lf 8043699245025388494892) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820701) (lf 6272568599774962565128) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 8191291202118238208026) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3227975) (lf 882809992917844030) (lf 1335443)) (node (lf 8486322024707295297670) (lf 8043618171436002656284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044949476249747652) (lf 7896125300132025040954) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1062977070778040484) (lf 6125012663782550487052) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 253969) (lf 3473785) (lf 253969) (lf 253969)) (node (lf 11216124835161333678096) (lf 12214337590) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966972615) (lf 981894677446475848) (lf 14966972615) (lf 14966972615)) (node (lf 15235375275) (lf 891795194289242132) (lf 15235375275) (lf 15235375275))) (node (node (lf 963857191810515078) (lf 15436144742) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362575931) (lf 126458467762266) (lf 4362575931) (lf 4362575931)) (node (lf 1108007568553853078) (lf 1035953266137808996) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147447) (lf 7231916392896497319958) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966595743) (lf 112157702848519) (lf 14966595743) (lf 14966595743)) (node (lf 125907571875973) (lf 8412697176895033917484) (lf 125907571875973) (lf 125907571875973)) (node (lf 53332690001951) (lf 7010483398720960593928) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260687) (lf 8781442900588476366880) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074117765) (lf 3293521) (lf 1071984267011932264) (lf 11074117765)) (node (lf 26941055131685) (lf 7527172387765978988572) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504387) (lf 954873077803057216) (lf 14698504387) (lf 14698504387)) (node (lf 131407277777095) (lf 7453205258689818394636) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1302663) (lf 3506559) (lf 1302663) (lf 1302663)) (node (lf 12282388627) (lf 119859250413626) (lf 12282388627) (lf 12282388627)) (node (lf 114912724066449) (lf 8265105227498765598796) (lf 114912724066449) (lf 114912724066449)) (node (lf 15906676941) (lf 936836688792256532) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738740763) (lf 963864884028997643) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911309471) (lf 7822239236948668891180) (lf 105015911309471) (lf 105015911309471)) (node (lf 991317) (lf 855780694075883568) (lf 991317) (lf 991317)) (node (lf 141303956299961) (lf 8560145016600784257046) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 4362346513) (lf 1026940568519524363) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821732469624815622) (lf 8412553067204515938358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1008928926440472734) (lf 891813890416492552) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473693) (lf 8560172043696106668064) (lf 3473693) (lf 3473693)))) (node (node (node (lf 900799099506311300) (lf 3375461) (lf 8560289163674697580624) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 8043735265026314502172) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 112713566560397) (lf 1117009263874179136) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870067985174806694) (lf 8191120057635816423436) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 963856087935844363) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 112163608428616) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916691) (lf 8043744303011894837332) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913457) (lf 936853181466918932) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 8043618171440365453450) (lf 100063074762759) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033730115) (lf 963864884029161516) (lf 5033730115) (lf 5033730115)) (node (lf 122610245001371) (lf 693629111150739464) (lf 122610245001371) (lf 122610245001371)) (node (lf 7449862207) (lf 7305631313796454940698) (lf 7449862207) (lf 7449862207))) (node (node (lf 11208532131) (lf 119857237147676) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 8265042165009354391606) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 141302345375905) (lf 8560181037701221892104) (lf 141302345375905) (lf 141302345375905)) (node (lf 3391789) (lf 8560145024297365651492) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 855785096081817648) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 819740898383806492) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 1116992771199991862) (lf 57729796874249) (lf 57729796874249)) (node (lf 107598678076773038304280612) (lf 1071933684510261260) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 112710479126669) (lf 3441009) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745452199) (lf 11543248940) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 8043735289215570313288) (lf 6375989323) (lf 6375989323)) (node (lf 136355080093924) (lf 8781559983183671934988) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 12013756563) (lf 14227767303) (lf 12013756563) (lf 12013756563)) (node (lf 11584834534455804051498) (lf 125358553464916) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 52232641372183) (lf 9150593984532266614870) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 7674566193072293806102) (lf 2023603) (lf 2023603))) (node (node (lf 2214846487) (lf 7516717067) (lf 2214846487) (lf 2214846487)) (node (lf 97926681115943860034904068) (lf 9150503889449974857772) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14832853197) (lf 7231799291609604079624) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 6494001599448057430048) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3162443) (lf 999903583229689918) (lf 1089541)) (node (lf 10994520702001000833034) (lf 837755300114546716) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1044949476249747592) (lf 7896161328929044070458) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1892455) (lf 7010456379322219577356) (lf 1892455) (lf 1892455))) (node (node (lf 647179) (lf 3375485) (lf 647179) (lf 647179)) (node (lf 97318457409680) (lf 117659958689846) (lf 97318457409680) (lf 97318457409680)) (node (lf 53331750395977) (lf 8486529204579442917448) (lf 53331750395977) (lf 53331750395977)) (node (lf 129757540335786) (lf 1044917583901540372) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 2214780949) (lf 1106032) (lf 2214780949) (lf 2214780949)) (node (lf 4362575901) (lf 126458870415456) (lf 4362575901) (lf 4362575901)) (node (lf 8120885333) (lf 76973665845260) (lf 8120885333) (lf 8120885333)) (node (lf 7986798647) (lf 8191147084731138834454) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819095703) (lf 1008922873824018516) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182341) (lf 1008900882047959084) (lf 125908377182341) (lf 125908377182341)) (node (lf 105784551419033653416149022) (lf 8191075019440519381000) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 909828290536620064) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3359067) (lf 8191246185913173721150) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 8412616103305648078876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388921869) (lf 1026930672914726976) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143526599) (lf 8560027917512914272268) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695903) (lf 10469212171) (lf 1695903) (lf 1695903)) (node (lf 12349489316) (lf 12483166266) (lf 12349489316) (lf 12349489316)) (node (lf 8265082710607389065360) (lf 8486484170782192386124) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584211047) (lf 792723697592205332) (lf 7584211047) (lf 7584211047))) (node (node (lf 87421711769747) (lf 1026915279751708683) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015844126878) (lf 8486322023603420708908) (lf 105015844126878) (lf 105015844126878)) (node (lf 991305) (lf 5534653800828964536328) (lf 991305) (lf 991305)) (node (lf 1153058410315186360) (lf 7674728322658879438870) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 123705863938193) (lf 123152819290123) (lf 123705863938193) (lf 123705863938193)) (node (lf 118210990497987) (lf 900819985864589366) (lf 118210990497987) (lf 118210990497987)) (node (lf 53332690051105) (lf 7231979435594699227144) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195173) (lf 8560226086891635212320) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1138699) (lf 3506533) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 954848890426392604) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724033677) (lf 1117010363385823296) (lf 114912724033677) (lf 114912724033677)) (node (lf 57731273498697) (lf 8191147079233580695564) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456909) (lf 11543830572) (lf 11879456909) (lf 11879456909)) (node (lf 135802505339063) (lf 123158724870216) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698569923) (lf 9150548947436481200212) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510992464) (lf 909834881834975252) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 18143888236557) (lf 918836583665713163) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 1035922479140831276) (lf 14161584323) (lf 14161584323)) (node (lf 999920078253801626) (lf 765686706262409224) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 210014103650366) (lf 7231889373497756303386) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 11476983971) (lf 10469900316) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 9150485880549023481910) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214564843680) (lf 8781650052977196253192) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211569) (lf 882806693175001126) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3473729) (lf 7453340386469849055280) (lf 1335429)) (node (lf 10847144912193109417990) (lf 8043600157037493141532) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 110514274869385) (lf 963872580610555962) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474425541) (lf 828744804203675660) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 112711552835717) (lf 3359091) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 117659287601196) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 9150539933640156676168) (lf 7449862223) (lf 7449862223)) (node (lf 136355080077512) (lf 8781650055176219508748) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1237015) (lf 14630469639) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 119861129461846) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804653068487) (lf 8412724223781565628506) (lf 135804653068487) (lf 135804653068487)) (node (lf 135255098540210) (lf 6272631657866327261206) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 4228112411) (lf 1008916276754251848) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289283) (lf 954857686519414828) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101304989) (lf 8559964864919107715080) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 7674611234566125731872) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3375437) (lf 999907981276201030) (lf 1409392645)) (node (lf 11611234467) (lf 954848888547180572) (lf 11611234467) (lf 11611234467)) (node (lf 12175202411205714526218) (lf 963872582355566650) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 56631493189671) (lf 8191048000041778364428) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187979) (lf 3473789) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 126456051843126) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 9150620998433449492552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194637) (lf 891797393312530452) (lf 7584194637) (lf 7584194637))) (node (node (lf 270359) (lf 16643981323) (lf 270359) (lf 270359)) (node (lf 4362592315) (lf 15301738596) (lf 4362592315) (lf 4362592315)) (node (lf 794711) (lf 909809595953266710) (lf 794711) (lf 794711)) (node (lf 16712130743) (lf 891813891356016662) (lf 16712130743) (lf 16712130743))) (node (node (lf 1318945) (lf 981902372551442443) (lf 1318945) (lf 1318945)) (node (lf 8412670170696942895236) (lf 1116987273641852972) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123710025162959) (lf 7010501413119470108680) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162395) (lf 1071957877122252832) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3490139) (lf 8560226103384309628990) (lf 581639)) (node (lf 97318390292645) (lf 7896125283639350624284) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947084) (lf 954875276826345536) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 135805726941351) (lf 7453232280287582666764) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1140957193) (lf 819740903416971292) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 14227767360) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 8486511192379956658252) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 13503521126143398363182) (lf 792726996127137812) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 120407060603027) (lf 837769590141796363) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 7822257251347178405932) (lf 35738356162593) (lf 35738356162593)) (node (lf 12765570287955625000986) (lf 6124949611188743929864) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 893021) (lf 7674755344256643710998) (lf 893021) (lf 893021))) (node (node (lf 1008894837821505680) (lf 94568469331996) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 127008023060679) (lf 981884780365217846) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510321697) (lf 8560145008904202862600) (lf 6510321697) (lf 6510321697)) (node (lf 3227943) (lf 8781695102167609573408) (lf 3227943) (lf 3227943)))) (node (node (node (lf 614411) (lf 3424615) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 8265123215508996046876) (lf 4228259887) (lf 4228259887)) (node (lf 8707854109071898132676) (lf 119854284357696) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66528037642341) (lf 7305766414088694906892) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14026940553) (lf 12214951990) (lf 14026940553) (lf 14026940553)) (node (lf 100617327796375) (lf 136352864600136) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704818709) (lf 8486511196778003169364) (lf 5704818709) (lf 5704818709)) (node (lf 974965) (lf 1044943972181000212) (lf 974965) (lf 974965))) (node (node (lf 85837127663781805736280076) (lf 981886979388424203) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15235342531) (lf 7822320301741961707564) (lf 15235342531) (lf 15235342531)) (node (lf 6510321755) (lf 882780298318872584) (lf 6510321755) (lf 6510321755)) (node (lf 3195139) (lf 7674638252865355120666) (lf 3195139) (lf 3195139))) (node (node (lf 15235113123) (lf 774704902110019612) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 918834387058524214) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504023779) (lf 738667307118788620) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 999900283486847014) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 8781505954281794551846) (lf 286725)) (node (lf 11611185315) (lf 8043555121041219354652) (lf 11611185315) (lf 11611185315)) (node (lf 57729796874309) (lf 963870383332311094) (lf 57729796874309) (lf 57729796874309)) (node (lf 15504007363) (lf 855760899175251980) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155085) (lf 3162479) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 8412724189696705167388) (lf 4228243495) (lf 4228243495)) (node (lf 8707854109071898083468) (lf 1117015860944044096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13282196222757368004680) (lf 8781505939988143390732) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1204243) (lf 1105984) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 125358016593996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295908548) (lf 9150621005030519259220) (lf 14295908548) (lf 14295908548)) (node (lf 974899) (lf 6493947550754970746902) (lf 974899) (lf 974899))) (node (node (lf 87971467575436) (lf 116553870213131) (lf 87971467575436) (lf 87971467575436)) (node (lf 46734412161093) (lf 900814490990870572) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510321741) (lf 1044909887320129544) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 7674701303260138422298) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3227973) (lf 8191246178216592326704) (lf 1204363)) (node (lf 1035923583015338118) (lf 7527109337371195686940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455598217) (lf 102262098100282) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108474179749) (lf 8191029985643268849676) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7527046286980976582794) (lf 3408249) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446929) (lf 11543642156) (lf 62126769446929) (lf 62126769446929)) (node (lf 13893198023) (lf 9150548940839411433544) (lf 13893198023) (lf 13893198023)) (node (lf 16040878283) (lf 792716001010696212) (lf 16040878283) (lf 16040878283))) (node (node (lf 118209782145171) (lf 15301927012) (lf 118209782145171) (lf 118209782145171)) (node (lf 104466155389082) (lf 136353804124246) (lf 104466155389082) (lf 104466155389082)) (node (lf 999917328870719638) (lf 1035947768579670106) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 991351) (lf 6494019608349008805910) (lf 991351) (lf 991351))) (node (node (lf 10805829787) (lf 1008918473160097803) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342661) (lf 963864885774172204) (lf 112713432342661) (lf 112713432342661)) (node (lf 53332690034775) (lf 7453178234893030866952) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 7674638256163890004000) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 1044949475108126800) (lf 9463472261)) (node (lf 12550758563) (lf 1035913683047809052) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 1008908578629353530) (lf 13758980291) (lf 13758980291)) (node (lf 128108608643271) (lf 828750301761896460) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302667) (lf 3408255) (lf 1302667) (lf 1302667)) (node (lf 1466515) (lf 112162668904506) (lf 1466515) (lf 1466515)) (node (lf 123709085573325) (lf 8412670172889455689804) (lf 123709085573325) (lf 123709085573325)) (node (lf 1941733) (lf 855771894291628052) (lf 1941733) (lf 1941733))) (node (node (lf 270345) (lf 918828887084204043) (lf 270345) (lf 270345)) (node (lf 4228309039) (lf 6863008545114027376684) (lf 4228309039) (lf 4228309039)) (node (lf 794709) (lf 999887086058979360) (lf 794709) (lf 794709)) (node (lf 2039929) (lf 7453340372176197894166) (lf 2039929) (lf 2039929))) (node (node (lf 6509830173) (lf 117655261069323) (lf 6509830173) (lf 6509830173)) (node (lf 56630687899719) (lf 7896044233139708969014) (lf 56630687899719) (lf 56630687899719)) (node (lf 8265145767599913156766) (lf 8560081958509419560968) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3375389) (lf 8560145022098342395936) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205138888510980100) (lf 3408225) (lf 8781560015069509140550) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 918820093407363100) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 963886874261880896) (lf 130306155323595) (lf 130306155323595)) (node (lf 8781695141208057757862) (lf 7010528436916257636364) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473609) (lf 918820090991050763) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 15435874368) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14430150867) (lf 9150611993433217990732) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946257) (lf 882809985133166612) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6862900449933387776138) (lf 981884780365135883) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1441187618913386528) (lf 900814488306450476) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610379350171) (lf 7453115184498247565320) (lf 122610379350171) (lf 122610379350171)) (node (lf 2105565) (lf 8781695096670051434518) (lf 2105565) (lf 2105565))) (node (node (lf 2885984291) (lf 112160655638556) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 7527172402059630149686) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025113761) (lf 8781532959386884407304) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195179) (lf 8560081973902582349860) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548875) (lf 3522875) (lf 7453340383171314171946) (lf 548875)) (node (lf 15369347237) (lf 774704905331245084) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 8412724203990356328502) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 936825693675880460) (lf 1876069) (lf 1876069))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 8486529180390187106332) (lf 11879702695) (lf 11879702695)) (node (lf 6376005711) (lf 8265060189303468556360) (lf 6376005711) (lf 6376005711)) (node (lf 136904835915977) (lf 8781541968785162420236) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403111059) (lf 13422911560) (lf 10403111059) (lf 10403111059)) (node (lf 16644513974) (lf 117661971955796) (lf 16644513974) (lf 16644513974)) (node (lf 6376054855) (lf 9150566962934502342742) (lf 6376054855) (lf 6376054855)) (node (lf 13651122103079349665842) (lf 7010483406417541988374) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 120957017759884) (lf 123151745286155) (lf 120957017759884) (lf 120957017759884)) (node (lf 97926090784102505085681668) (lf 8265060173910305767468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6241755165) (lf 6493929528659879837704) (lf 6241755165) (lf 6241755165)) (node (lf 3383707) (lf 8560226083593100328986) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3260743) (lf 891817192172601406) (lf 1597587)) (node (lf 1400875) (lf 8264979100320919928860) (lf 1400875) (lf 1400875)) (node (lf 936859236700815496) (lf 8043699252721969889338) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1044961022799544484) (lf 6272586616372495335436) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 90119) (lf 3539321) (lf 90119) (lf 90119)) (node (lf 97318457409680) (lf 109963377180726) (lf 97318457409680) (lf 97318457409680)) (node (lf 16040714439) (lf 8412724213885960978504) (lf 16040714439) (lf 16040714439)) (node (lf 130857723248842) (lf 909809593067159572) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 963870385950048390) (lf 15435874315) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124077) (lf 14630649946) (lf 4094124077) (lf 4094124077)) (node (lf 9076798001593970114710) (lf 9150621013826612281444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974951) (lf 7305703369191469744150) (lf 974951) (lf 974951))) (node (node (lf 10671579287) (lf 112157702848523) (lf 10671579287) (lf 10671579287)) (node (lf 125908377247941) (lf 8486484153190006341676) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338079) (lf 7231844327605877866504) (lf 6510338079) (lf 6510338079)) (node (lf 3293455) (lf 855785095008075808) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221601413) (lf 3342673) (lf 7305793463174249873470) (lf 13221601413)) (node (lf 26941055131661) (lf 7822320292945868685340) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 963880277192015936) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407277777063) (lf 7674566187574735667212) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433735) (lf 3539327) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 123157785346106) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556881) (lf 8486466156383682871372) (lf 123709085556881) (lf 123709085556881)) (node (lf 15906676909) (lf 1044923081459761172) (lf 15906676909) (lf 15906676909))) (node (node (lf 85231410240267290920763402) (lf 981879282806915083) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 860289795624386718) (lf 7896026213243641315372) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 8120967241) (lf 104465953628222) (lf 8120967241) (lf 8120967241)) (node (lf 136905775456441) (lf 8781505945485701529622) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6510092321) (lf 119854284357643) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768226848774) (lf 8486340043499488362550) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1004422578034032798) (lf 936849886690279432) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3490077) (lf 7674737335355692335136) (lf 3490077) (lf 3490077)))) (node (node (node (lf 109960357789828) (lf 3391845) (lf 8781650092559614853200) (lf 109960357789828)) (node (lf 1062946280693907620) (lf 8265096193911231774748) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121509793849485) (lf 981902372551442496) (lf 121509793849485) (lf 121509793849485)) (node (lf 1908841) (lf 8560054939110678544396) (lf 1908841) (lf 1908841))) (node (node (lf 5436219409) (lf 981870486713761803) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957911) (lf 116561655005256) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698602707) (lf 8265105231896812109908) (lf 14698602707) (lf 14698602707)) (node (lf 62129856716849) (lf 999903577189629972) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 8043618172539877081226) (lf 100063074762763) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 5033746499) (lf 981879282807078956) (lf 5033746499) (lf 5033746499)) (node (lf 120410684874907) (lf 720650709317615624) (lf 120410684874907) (lf 120410684874907)) (node (lf 210014640652382) (lf 7674566195271317061658) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 11476967587) (lf 123155772080156) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8412616117599299239990) (lf 1646665) (lf 1646665)) (node (lf 1153045214564942032) (lf 7674755336560062316552) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457325) (lf 828755801064947750) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 936849889374634032) (lf 1106053)) (node (lf 10846928735012479320070) (lf 7379517370382741323804) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047028745) (lf 900822184887844922) (lf 7047028745) (lf 7047028745)) (node (lf 107598678058756990325784612) (lf 6051207673089068548108) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 109962706092076) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 8265096218100487585864) (lf 7449731147) (lf 7449731147)) (node (lf 128108541542600) (lf 8191291194421656813580) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14161240211) (lf 14228185172) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455804051482) (lf 126458065109076) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122609976631495) (lf 1026938370301657174) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 8191075027137100775446) (lf 1859795) (lf 1859795))) (node (node (lf 4228128799) (lf 918844280247222283) (lf 4228128799) (lf 4228128799)) (node (lf 112713432342723) (lf 7896161321232462676012) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832853149) (lf 7305586267904576503816) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 828753601639006240) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3195211) (lf 1044939579503476798) (lf 872488965)) (node (lf 10994520702000933650442) (lf 9150422815860589019164) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1044949476249731208) (lf 8043735281518988918842) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 61029942616135) (lf 7305604284502109274124) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 647199) (lf 3391869) (lf 647199) (lf 647199)) (node (lf 11879694480) (lf 119858981978166) (lf 11879694480) (lf 11879694480)) (node (lf 62127843418185) (lf 1026930673720262728) (lf 62127843418185) (lf 62127843418185)) (node (lf 130857051963562) (lf 765696601867108372) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1543675913) (lf 917515) (lf 1543675913) (lf 1543675913)) (node (lf 4094009373) (lf 15033303136) (lf 4094009373) (lf 4094009373)) (node (lf 712789) (lf 792710508083281932) (lf 712789) (lf 712789)) (node (lf 7986667575) (lf 8560081966206000955414) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966579351) (lf 1026937269984591883) (lf 14966579351) (lf 14966579351)) (node (lf 8412670172896167502018) (lf 9150593961442522431532) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025195735) (lf 8560009900915381501960) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277079) (lf 936849888300892192) (lf 3277079) (lf 3277079)))) (node (node (node (lf 73735) (lf 3391835) (lf 8560181067388035842110) (lf 73735)) (node (lf 90673421238059478307651596) (lf 8486403079600620503068) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 1035937872303685696) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143526567) (lf 6272640659568023879692) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695919) (lf 10470121500) (lf 1695919) (lf 1695919)) (node (lf 1507506) (lf 136351925076026) (lf 1507506) (lf 1507506)) (node (lf 941365585509941392) (lf 981896876469731404) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7584211023) (lf 855774093314916372) (lf 7584211023) (lf 7584211023))) (node (node (lf 102815008792731) (lf 1026915282369413164) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015575691422) (lf 819749697698054188) (lf 105015575691422) (lf 105015575691422)) (node (lf 1794139) (lf 5682227753418909384712) (lf 1794139) (lf 1794139)) (node (lf 140754200477880) (lf 8560172038198548529174) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 88521290514576) (lf 1117015861950873696) (lf 88521290514576) (lf 88521290514576)) (node (lf 127007083520195) (lf 918834384642506806) (lf 127007083520195) (lf 127007083520195)) (node (lf 6510338129) (lf 7305766411889671651336) (lf 6510338129) (lf 6510338129)) (node (lf 3227941) (lf 8781587015776552484896) (lf 3227941) (lf 3227941)))) (node (node (node (lf 106507) (lf 3539301) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 8043744272225569259548) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 1008926169741606976) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642343) (lf 8560081960708442816524) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940557) (lf 11543085067) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 125357748158536) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569875) (lf 8265123246295321624660) (lf 14698569875) (lf 14698569875)) (node (lf 13577312605488510992432) (lf 936856480001851412) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 15944730714125) (lf 918836587893719098) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 94565516705836) (lf 15235326147) (lf 15235326147)) (node (lf 990912328639266970) (lf 792708304429285384) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018081) (lf 7674611231267590848538) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013854883) (lf 136349911810076) (lf 12013854883) (lf 12013854883)) (node (lf 40136939708425) (lf 7822338321638029361206) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214430625952) (lf 675616911396077580) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3244337) (lf 891813892429758502) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3506497) (lf 7674701315354766327856) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 8264961085922410414108) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035271) (lf 981886979388473402) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474425509) (lf 7010438364923710062604) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 112711552966797) (lf 3391859) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 119858310889516) (lf 16040583343) (lf 16040583343)) (node (lf 14027448523) (lf 8043744296414825070664) (lf 14027448523) (lf 14027448523)) (node (lf 16040960227) (lf 8781695091172493295628) (lf 16040960227) (lf 16040960227))) (node (node (lf 3691241495) (lf 14630469643) (lf 3691241495) (lf 3691241495)) (node (lf 105015911211163) (lf 123159664394326) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976533143) (lf 1008926170815397978) (lf 122609976533143) (lf 122609976533143)) (node (lf 991349) (lf 6493992586751244533782) (lf 991349) (lf 991349))) (node (node (lf 6375596059) (lf 954875276826345483) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 9150539918246993887276) (lf 125907840311491) (lf 125907840311491)) (node (lf 14832804045) (lf 8781325793804024987656) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 8191120068630932701216) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3391821) (lf 1044943977549987910) (lf 2483134469)) (node (lf 12550774955) (lf 963856087936139292) (lf 12550774955) (lf 12550774955)) (node (lf 12175256455500821782538) (lf 9150548933142830039098) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 61029808136231) (lf 8559982881516640485388) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 3506557) (lf 1187975) (lf 1187975)) (node (lf 3959840803) (lf 12214730806) (lf 3959840803) (lf 3959840803)) (node (lf 101553901283135817486237712) (lf 1117002666804641864) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194605) (lf 909811792090447892) (lf 7584194605) (lf 7584194605))) (node (node (lf 188425) (lf 16644137080) (lf 188425) (lf 188425)) (node (lf 4362592311) (lf 136354743648356) (lf 4362592311) (lf 4362592311)) (node (lf 712777) (lf 765696606900404250) (lf 712777) (lf 712777)) (node (lf 16577781975) (lf 936849887629803542) (lf 16577781975) (lf 16577781975))) (node (node (lf 35736342749213) (lf 1008923973335646294) (lf 35736342749213) (lf 35736342749213)) (node (lf 8412670172895966150788) (lf 837769590544482358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025162911) (lf 828753600028393480) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195163) (lf 7231979448788838760480) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1122439) (lf 3539291) (lf 8781695118660283990078) (lf 1122439)) (node (lf 97318390292621) (lf 8043699236229295472668) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939107644646129676) (lf 963882476215304256) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407143297191) (lf 8191102043237306908684) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731789) (lf 837755296490422283) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680295) (lf 14362001472) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728595) (lf 1008918474234003532) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 855780690384781332) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073885339) (lf 100059853537291) (lf 120409073885339) (lf 120409073885339)) (node (lf 1441187619047702576) (lf 8043618180232095678508) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12765570287955624935450) (lf 6272523563778688778248) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 892989) (lf 8560199059796312801302) (lf 892989) (lf 892989))) (node (node (lf 123156108132496) (lf 100066027552796) (lf 123156108132496) (lf 123156108132496)) (node (lf 127007486173379) (lf 1008906378532094006) (lf 127007486173379) (lf 127007486173379)) (node (lf 6510223393) (lf 7305793433487435923464) (lf 6510223393) (lf 6510223393)) (node (lf 3260711) (lf 828753601907441700) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155211) (lf 3457383) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 8412697168098940895260) (lf 7449485359) (lf 7449485359)) (node (lf 8117504253868195217548) (lf 1117012562409111616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454227529) (lf 7453340366678639755276) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 11879587985) (lf 12482723847) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 116561923440716) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726246480931749908) (lf 1008922872280514644) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958547) (lf 936859778536783892) (lf 958547) (lf 958547))) (node (node (lf 85837127663781805736230924) (lf 1026922976333217803) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161633475) (lf 8043681230626878980140) (lf 14161633475) (lf 14161633475)) (node (lf 6241869909) (lf 891787497707831304) (lf 6241869909) (lf 6241869909)) (node (lf 3227907) (lf 8191147086930162090010) (lf 3227907) (lf 3227907))) (node (node (lf 8338730055520019054755) (lf 7379472334386467536924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 8043735279319965663286) (lf 7047028807) (lf 7047028807)) (node (lf 1876195) (lf 747674506507747340) (lf 1876195) (lf 1876195)) (node (lf 3408183) (lf 1044936279760633894) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 7010555475006696325162) (lf 548869)) (node (lf 125905692565667) (lf 8264916049926136627228) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 8265123229802647207990) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007331) (lf 882782497342128140) (lf 15504007331) (lf 15504007331))) (node (node (lf 42334217805837) (lf 3244399) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468967) (lf 8486511165991677591580) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 125351842578496) (lf 1695823) (lf 1695823)) (node (lf 13282196226605860044872) (lf 7453376395475658784780) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1543675923) (lf 524299) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 126457528238156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120960574963908) (lf 1117009263874408532) (lf 120960574963908) (lf 120960574963908)) (node (lf 811091) (lf 7010456384819777716246) (lf 811091) (lf 811091))) (node (node (lf 120957017759898) (lf 117656804573248) (lf 120957017759898) (lf 120957017759898)) (node (lf 55530505183301) (lf 7822338316140471222316) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510321693) (lf 1071931485487005704) (lf 6510321693) (lf 6510321693)) (node (lf 3449251) (lf 7674728324857902694426) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 3162439) (lf 8191291214212866113584) (lf 1335435)) (node (lf 1035927981061849222) (lf 7822257242551085383708) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 1116994970222854202) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307497435301) (lf 8781325796003048243212) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11215908654132681342992) (lf 136350985551916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972619) (lf 8265123239698251857992) (lf 14966972619) (lf 14966972619)) (node (lf 16040878251) (lf 101165136265236) (lf 16040878251) (lf 16040878251))) (node (node (lf 118209782210711) (lf 15301640203) (lf 118209782210711) (lf 118209782210711)) (node (lf 102816283967642) (lf 123159932829786) (lf 102816283967642) (lf 102816283967642)) (node (lf 1108007568553951382) (lf 1026943867859796064) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121147495) (lf 7453250300183650320406) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805829783) (lf 1026932871938015243) (lf 10805829783) (lf 10805829783)) (node (lf 125908377215173) (lf 9150548925446248644652) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338139) (lf 6493974564656153624584) (lf 6510338139) (lf 6510338139)) (node (lf 3211535) (lf 8191147090228696973344) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 1044957171689521246) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 85769423683612) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698520779) (lf 1026922977138868282) (lf 14698520779) (lf 14698520779)) (node (lf 128108608643239) (lf 7010483400919983849484) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433739) (lf 3441023) (lf 1433739) (lf 1433739)) (node (lf 12550856883) (lf 116560715481146) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573321) (lf 8486457149184428113996) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941709) (lf 891800691847462932) (lf 1941709) (lf 1941709))) (node (node (lf 1269787) (lf 918828891312324652) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 819749694476828716) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8120868937) (lf 792723702222815268) (lf 8120868937) (lf 8120868937)) (node (lf 1693419988264583272) (lf 7674701301061115166742) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 35736342732817) (lf 1117010364392734806) (lf 35736342732817) (lf 35736342732817)) (node (lf 98530627489893313900199942) (lf 8043618185729653817398) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1008928926708973726) (lf 855785093397463048) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3391773) (lf 8781505950983259668512) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79174032212100) (lf 3490145) (lf 8191291226307494019142) (lf 79174032212100)) (node (lf 130304007577765) (lf 9150503880653881835548) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 981901273039798336) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076843046387410583718) (lf 7305676342096147333132) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957257) (lf 954848888546885643) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503480342) (lf 917568) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14698586323) (lf 1035940071998275660) (lf 14698586323) (lf 14698586323)) (node (lf 62129856946225) (lf 891817184522125332) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 8043492070650799079562) (lf 1008906378532012043) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 918828887084367916) (lf 1597507) (lf 1597507)) (node (lf 122610245066955) (lf 7674476113383164837896) (lf 122610245066955) (lf 122610245066955)) (node (lf 1941725) (lf 828750302701420570) (lf 1941725) (lf 1941725))) (node (node (lf 2886000675) (lf 116558702215196) (lf 2886000675) (lf 2886000675)) (node (lf 8486466154191170060422) (lf 7822320307239519846454) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141302345490593) (lf 7674737322161552801800) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244331) (lf 855785095276511268) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286739) (lf 3244351) (lf 8191210146121038413866) (lf 286739)) (node (lf 125905692565637) (lf 9150359765465805717532) (lf 125905692565637) (lf 125905692565637)) (node (lf 7047094345) (lf 8486511180285328752694) (lf 7047094345) (lf 7047094345)) (node (lf 57731139018789) (lf 999876089398591500) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 95117487743109) (lf 3375473) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819243183) (lf 100067101294636) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 9150503904843137646664) (lf 7449747535) (lf 7449747535)) (node (lf 136904835899593) (lf 8191264172823892541452) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013723795) (lf 13690830855) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 119860995244116) (lf 1531963) (lf 1531963)) (node (lf 6376054807) (lf 8412724221582542372950) (lf 6376054807) (lf 6376054807)) (node (lf 2023651) (lf 7305631311597431685142) (lf 2023651) (lf 2023651))) (node (node (lf 1302559) (lf 125351036977163) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 8412634126500250615852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101305051) (lf 828744803935240200) (lf 15101305051) (lf 15101305051)) (node (lf 3178761) (lf 8781587012478017601562) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3293511) (lf 909831590682116158) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 8412553052910864777244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560226109437932765320) (lf 8265060181606887161914) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1062975421309026468) (lf 6493947545257412608012) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 253963) (lf 3187075) (lf 253963) (lf 253963)) (node (lf 11879694508) (lf 112162400469046) (lf 11879694508) (lf 11879694508)) (node (lf 16040845519) (lf 1008916275210747976) (lf 16040845519) (lf 16040845519)) (node (lf 130857723248810) (lf 936831191234035732) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 963870386419851398) (lf 15436177510) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4094124061) (lf 136354072559706) (lf 4094124061) (lf 4094124061)) (node (lf 6510272597) (lf 1117018059967430756) (lf 6510272597) (lf 6510272597)) (node (lf 974935) (lf 7453277321781414592534) (lf 974935) (lf 974935))) (node (node (lf 12819095707) (lf 963886874261880843) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289221) (lf 981879284283686956) (lf 117111747289221) (lf 117111747289221)) (node (lf 6376087639) (lf 7305631303900850290696) (lf 6376087639) (lf 6376087639)) (node (lf 3326223) (lf 882806692772347936) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 8560172060188781084734) (lf 13221798021)) (node (lf 24741897609229) (lf 7896107269240841109532) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 981894675969933376) (lf 1679437) (lf 1679437)) (node (lf 135805324288199) (lf 8781370831999322030092) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695879) (lf 1105931) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 125356808634426) (lf 12550824083) (lf 12550824083)) (node (lf 123709085524113) (lf 963882477960216652) (lf 123709085524113) (lf 123709085524113)) (node (lf 15906480301) (lf 1071944679626637332) (lf 15906480301) (lf 15906480301))) (node (node (lf 85232590831888008332066826) (lf 981879286095626284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015844192430) (lf 8043600165833586163756) (lf 105015844192430) (lf 105015844192430)) (node (lf 794697) (lf 122058139672670) (lf 794697) (lf 794697)) (node (lf 141303956185273) (lf 7305793441184017317910) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 87046201075363972919820304) (lf 119856096477274) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821735768159698950) (lf 837769593765707830) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1843297) (lf 999900281473581064) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 8560181050895361425440) (lf 3522845) (lf 3522845)))) (node (node (node (lf 109960827576454) (lf 3424613) (lf 109960827576454) (lf 109960827576454)) (node (lf 1062946280693907596) (lf 8412670146501176623132) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510062301381) (lf 1008923970718318656) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454243941) (lf 8781415867995595816972) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9731940489) (lf 1008892084880637963) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 117661166649416) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134467) (lf 8486466160781729382484) (lf 14430134467) (lf 14430134467)) (node (lf 62129722695729) (lf 1044939574134423572) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1286173) (lf 102258876825607) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1008900880973955116) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253867210) (lf 738665108095533064) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 210014640652350) (lf 828753601236353050) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12013838499) (lf 125354795368476) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 8486403093894271664182) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976714698912) (lf 8191291192222633558024) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506477) (lf 828759099599880230) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1044936280431722544) (lf 1138821)) (node (lf 10847144907794593103878) (lf 7527091322972686172188) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614661) (lf 918836583665762362) (lf 114912455614661) (lf 114912455614661)) (node (lf 107598678076771388835266596) (lf 6272568601973985820684) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 112161729380396) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 8412670170690432434248) (lf 6375989319) (lf 6375989319)) (node (lf 1117020816129425608) (lf 8781587004781436207116) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 945853788618670227) (lf 14227767307) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11584834534455803985946) (lf 14227996756) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122609976631447) (lf 9150621006130030886998) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859763) (lf 8560009908611962896406) (lf 1859763) (lf 1859763))) (node (node (lf 6375612447) (lf 963880280480464968) (lf 6375612447) (lf 6375612447)) (node (lf 117111478853827) (lf 8043735273822407524396) (lf 117111478853827) (lf 117111478853827)) (node (lf 15101305045) (lf 7674521149379438624776) (lf 15101305045) (lf 15101305045)) (node (lf 3326217) (lf 8560036935707285307424) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 1071961177267748926) (lf 2483101701)) (node (lf 11745468587) (lf 900805692213428252) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 954865383100809274) (lf 1663051) (lf 1663051)) (node (lf 61029942616103) (lf 7453178237092054122508) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647215) (lf 3416479) (lf 647215) (lf 647215)) (node (lf 11879678096) (lf 123157516910646) (lf 11879678096) (lf 11879678096)) (node (lf 62128917192781) (lf 9150611991234194735176) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941613) (lf 101165404733460) (lf 1941613) (lf 1941613))) (node (node (lf 188437) (lf 1138800) (lf 188437) (lf 188437)) (node (lf 1564735) (lf 136354475212896) (lf 1564735) (lf 1564735)) (node (lf 6510272585) (lf 1071933684980760588) (lf 6510272585) (lf 6510272585)) (node (lf 16712130791) (lf 8781442895090918227990) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966841503) (lf 116555749425163) (lf 14966841503) (lf 14966841503)) (node (lf 7822338331541218279556) (lf 1026915280557473836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123710025195727) (lf 6272631650169745866760) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 999900283084193824) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3440987) (lf 8781541996272953114686) (lf 188423)) (node (lf 90673421238057828838834188) (lf 900805694897848348) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 109958679560256) (lf 44535388872717) (lf 44535388872717)) (node (lf 127008828350631) (lf 828753600296828940) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7600842271574581133446) (lf 774704900767711243) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1458340) (lf 13422362688) (lf 1458340) (lf 1458340)) (node (lf 1008921229322190992) (lf 9150566957436944203852) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584210991) (lf 101166210138132) (lf 7584210991) (lf 7584210991))) (node (node (lf 120407194837147) (lf 94565516541959) (lf 120407194837147) (lf 120407194837147)) (node (lf 860289795624386718) (lf 837764092986343468) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 52232909840411) (lf 5903588682303826657288) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905708339384) (lf 8560181045397803286550) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1008894837821505680) (lf 125351842578443) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 118211393167559) (lf 954863182198341686) (lf 118211393167559) (lf 118211393167559)) (node (lf 6510338081) (lf 7674701293364533772296) (lf 6510338081) (lf 6510338081)) (node (lf 3162407) (lf 8560289137286418513952) (lf 3162407) (lf 3162407)))) (node (node (node (lf 221195) (lf 3359079) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 8265105201110486532124) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323533) (lf 1026940568519524416) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454243913) (lf 855785093665898508) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10805715081) (lf 12214919222) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669463) (lf 126457259802696) (lf 135802102669463) (lf 135802102669463)) (node (lf 8043744303020015894674) (lf 8486484175180238897236) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577312605488510795824) (lf 909835981346619412) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 18143888187405) (lf 954865381221548043) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 1116987273641459756) (lf 13624729795) (lf 13624729795)) (node (lf 999919527894007962) (lf 101164196724744) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17249009888) (lf 8191120065332397817882) (lf 17249009888) (lf 17249009888))) (node (node (lf 15235080355) (lf 6715389547731715719196) (lf 15235080355) (lf 15235080355)) (node (lf 5436416071) (lf 8043699250522946633782) (lf 5436416071) (lf 5436416071)) (node (lf 1859683) (lf 693631310173995020) (lf 1859683) (lf 1859683)) (node (lf 3309873) (lf 909828290939273254) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 8560145030894435418160) (lf 1204359)) (node (lf 127005875298467) (lf 819740901605031964) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455614601) (lf 1008908577555349562) (lf 114912455614601) (lf 114912455614601)) (node (lf 125909316706469) (lf 7231799293808627335180) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 6346382602072256233604) (lf 3424627) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8781505959783715651750) (lf 123156845821996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448519) (lf 8265105225299742343240) (lf 14027448519) (lf 14027448519)) (node (lf 16040960171) (lf 693636807732150292) (lf 16040960171) (lf 16040960171))) (node (node (lf 5838921751) (lf 14630871130) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 125358687682646) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804653068439) (lf 9150593986731289870426) (lf 135804653068439) (lf 135804653068439)) (node (lf 958565) (lf 828753600967917590) (lf 958565) (lf 958565))) (node (node (lf 4228112407) (lf 963882476215304203) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 8043744281021662281772) (lf 125908377182403) (lf 125908377182403)) (node (lf 14832803997) (lf 5903651732698609958920) (lf 14832803997) (lf 14832803997)) (node (lf 3260685) (lf 7010555469509138186272) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630618117) (lf 3457357) (lf 1071965575314260038) (lf 4630618117)) (node (lf 102816082649251) (lf 981870486714056732) (lf 102816082649251) (lf 102816082649251)) (node (lf 12175256455500754599946) (lf 8265123232001670463546) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 108203214782563847118798918) (lf 8781343810401557757964) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 136351656640566) (lf 1499315) (lf 1499315)) (node (lf 101553901350691461298487312) (lf 7896161338824648720460) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7315693645) (lf 936833390257324052) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214764553) (lf 819749693805658123) (lf 2214764553) (lf 2214764553)) (node (lf 4362592287) (lf 15435956326) (lf 4362592287) (lf 4362592287)) (node (lf 991319) (lf 909811794976522266) (lf 991319) (lf 991319)) (node (lf 16577781943) (lf 1044936278686892054) (lf 16577781943) (lf 16577781943))) (node (node (lf 4362346527) (lf 1008923970718318603) (lf 4362346527) (lf 4362346527)) (node (lf 8412670172896167501956) (lf 7379535399074901999670) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 122610245099727) (lf 6494019600652427411464) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277083) (lf 7453340377673756033056) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3277151) (lf 7674737355146901635140) (lf 1237127)) (node (lf 95119232770189) (lf 8265060165114212745244) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 981896874993221696) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 135805189808295) (lf 8560036924712169029644) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473613) (lf 837755301926486044) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 14630469696) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 9150593979034708475980) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 1044931877552914452) (lf 16040911023) (lf 16040911023))) (node (node (lf 102815008776339) (lf 900819990360948790) (lf 102815008776339) (lf 102815008776339)) (node (lf 1441187619047702560) (lf 8412553061706957799468) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12765561280206010400794) (lf 6493884492663606050824) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 761917) (lf 8560226081394077073430) (lf 761917) (lf 761917))) (node (node (lf 123156108116112) (lf 102265050841116) (lf 123156108116112) (lf 123156108116112)) (node (lf 127008023044291) (lf 1026920777310011446) (lf 127008023044291) (lf 127008023044291)) (node (lf 12986944728738600452128) (lf 7453367386077380771848) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3309863) (lf 7010528450110397169700) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1269899) (lf 3228009) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 8486484144393913319452) (lf 3154468903) (lf 3154468903)) (node (lf 8707800064226900869260) (lf 1026943867054456896) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66527500738633) (lf 7674701295563557027852) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14027071633) (lf 12483354682) (lf 14027071633) (lf 14027071633)) (node (lf 135802505322647) (lf 117661435084876) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330785989) (lf 9150593983432754987092) (lf 121510330785989) (lf 121510330785989)) (node (lf 958515) (lf 1044949469739221012) (lf 958515) (lf 958515))) (node (node (lf 88521223397517) (lf 1035930177937129530) (lf 88521223397517) (lf 88521223397517)) (node (lf 15235375299) (lf 8265042159511796252716) (lf 15235375299) (lf 15235375299)) (node (lf 6241869901) (lf 909801896485748744) (lf 6241869901) (lf 6241869901)) (node (lf 3252619) (lf 855785094605422618) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 7527046286976412385308) (lf 1351717) (lf 1351717)) (node (lf 4899528713) (lf 8486457137089800208438) (lf 4899528713) (lf 4899528713)) (node (lf 15369789635) (lf 765688905285664780) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 1071957877524906022) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p37789 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22723d4c0b90f4a1ea445788a10f1e20ac1e3800700c94736030828d01ad472e20384baa38f066c03b91c6a39323143b651c782160b7c3d951c581860ad28e1c60d0425470601a808ca363039424891b0a37b122402a836d237946fe02a91bd87f60f228dcd1b9017146ee42184bca3731ea43c980648f5f1ebc05c51b7817e46d606882b0a36717648d051b188021dfe02a877ea28b1e9405c489da28a085a386c8b7113a1c328d7c33b15512f1619e8bc4a35b0c441a351ab86b60aaa89dc0d1019644ea8d4c5d9098145568aa821a9023222440851a7817e034415a51a5868225c28a6c24905591dee00980b9229a1dea3f4c8610fd1468e06a84d8904b22844124831902620c23d3c7a7017142de05c90b70975468605c84c1216f42dc3d2519f81e60ab28a9c1eb22a546763c9879c845f0c44117518b80c2462a8cdc1af23330a3c1a9519780f208ba8c4c71d23114656195833b06b9464e4628805916e20123d1c84d10261e8a3d0c7e910c21e828b6c28d0569099603e80f304ca45b28c8c8a710311e063c0884ca31f07fc16b518d8e8e1d8445288b71169462e146913aa3131c943a35187918a215645b8854a25b107426a4803a2fe200c461912c914f22a445347ad8f5a02e2427c8b7109d44961ae91251005461639785a90ee1460e0d78356a30319c484d517f85760d0418a517d8946035a8bdc4af0b91451e02f81b3228d45e607b81d48fcb08c405c914d0fc91f8e45787e2a2ef079c31e821ca2eb22843ed479391421e4a033c0ef00cd1ece02b80b90f6604828b9c8c310051fce3f287f305511e6e458879aa27f44fc154517191821dc284fc71d225223063b0909f118145be842886a9137184c386889b10d545b6025809ea2c301e402c81e722c208c43ec915791621f928aad1570fb51f7e02c91608faf06440b980b901161e9445787988f0b20c43c0c0b90f0a1eba3bcc7d70fbe1de43c0878f105e45528b5c7a901711dfe05c87a50f521de43bf878f105645568aa8064a2d30da48b3c0b907921ea48b2c8a11055458e3ef8861105d45860f38216a2bf0db428983cea2bb011c86347f391621fca8adc08322b3127406b47b38f66455e45087a88fef1e043fb5155800e0f228a9c29900c20bbc11147bf91121efa8a5d14b0fad454645787d68f7b22c43de4827915e209a8a7c0b90f7a453645887a682d301fc0b447b58f6a22243ee514b915e1e3a44dc8c3113545263c087dea28f0bc409451458fbe02e43c087ac82db01fc0b6514383ce08520b6c10d02d94506153913f81721fc445787a4a27b018414c913b83d6088a036c05d00d9225637a87898f122252034c04900d144e607b8066a26f01fc0b65087895617321a8c725210d0d3e1a880d1069d44d60698352a2670e84400c59d0a011e2e3c58800a26307d40fb871aa25f1a343a8512d902a0d7a895c09309091e36451878d118244a639287708f0f229c3c3881906b9219615f82d48bbf1d842ef88651169449e39d830b0ea944963c68814a24720543c688c1223944860f6804b0425447e2728502a23b1cc43b8511b89ca44662cf8502a22f20543fdc8c30ff544560db835490cb22dc43251138b261da2888c11f05c92146454885090a7214c46187c4a21f044c38d510d90b621a4405510b9186214a44fc7870ffe0b9242bc55b0e1a215c454889e854b168404981d30311072e15281cb06c944263ba8750a20f1b1c2c9844708f5136e3b686f31182230c44744d189a2030c26d51058c521d9c2805103803200b41db510183de07b419350ff8a3a145408b50fd80ba03e403350b386ee42ca87dc7750eb143e68798df107fa379a87bc7d7115e1fc287ac0bf01861722879c40f07ee37aa878c06307ca1cf41f150ef905a22243da50ed87ca43ae322864f0e3543a616082d2a1cf03240678030a1cb1ae438f861921c71d8443788a9117143860f781f10e35149639e852500c612941f250df80c612941f150dd8e72170a86dc0630ea21cdc39c83eaa1b312bc06b50d78b32120286ac70f0e2a149a869c4a121a306ac2e250cf8e6e1d5a866c5a70bbd432e07b90c980ba019a0efc599090907660ef80bf03b1431e02e842900d543163678768a187179425084d8a1830ad406881daa17f017407c806aa17b0174213806aa17703f415a50b9904e42de4578842a16b0a4437050b381061294226452b8a561c4429245eb8bd617a43b445e18bc617843b450af81060dc485745c7893e018c20b836f07c9170e2e380d30b8542c602e849f083e0f92034c05d01f6109403450af88c2127422650ad893e107c1f150ab8ec20d7445a88b7102d42a610882090061429e36790a58b421da2851c55921431d84429909f918622ca84ec1f3048d426e38e87470c264266452886d916e21b284bc253212b1d843f688971175424e36785990ed1424638c82d4a11f15ec2ad508d822a061a845c4c7099e035a844c71d0e4a199c335866d0da2421e3a3876f1146421646188c0a10704540b34cfd8e2a1c4433386610536088a612cc2519fa14cc6884c258a72150c6784a33984a0cac1998a32984b291c1978c24a1030ccc19a8b74a0ff291c1988a0ca0fb13a42758030a0f71af415186f8a0f30aec19c907786560c4a83ac1f3052608aa839c4e30ab141c615186bd04a541be25a84b919bd) (ReplayFast.packedGroup 6 0x1fca95fc1a703b94af60d481dca577143c09052b9836e172a95bc1010561483e01b80648cb3182c90746538ca6196438d52b58aaa1732959c59f0ed14ac614782b2a55f0dec1bc871aa55b20c41e3514ba296085a955c5eb03b14aa61b983b6a54f127c1f252a589ca1402951c4e10ab14a8615f82d2a53f040415a529d89560faa94dc41907c94a662478e92a52f017c0d980d6a52b03cc15a52938bca0772948c1b502514a3e36386b2a51b445c1ae528b8d8e4292944c01921914a1e00b90c8a50b17f4314522b84fe079c03c805922d61eb48ba87e924554a0e2bd8782a5030a4415851f580be47d293fc0d103a949f614790baa4f717940ed52798b3a1da23ddc31105021eec3f19279001e08d293cc3110336053293bc35306aa49d61638326a1b306dc86c52738dc249c630186b2a4df1394899526d8bba12ea935c369078d49a6285812aa4cf1b6c932c8130fc1498e1b983baa4c316243b0525f842e00441e4525d895e48ca92dc2db0435496613c86370dd61b6a86cc29d21b1495e2fe86b2a4ab180c333525389560f8a928c61d0e35493e22b808aa18f03ec863524d884e01b2925c59d0a05492607d90c89d233a1c31c8e90a35709348d55161a2c21e72923c49f07c54916168871aa487127c2695241818202fc1a9523f84d21da291ed173116548ee1b783b6a47300bc1dc5237a1c2084a342c2170fb21f84411883111060e441e585330d0948d62898120a37721a48dd5233853a1b82918c36f07d548be1608326a45b079c8a887e32457085411a82db24530c3c1a652278a3243b2912c79300c9488e256836f07c9488602390c8a43f0da41e4521d893e0faa90dc6c904d9486640f8760a42f0a7490ac4ad01ad47ae0d481d48fe709dc3f98230a3d31ae444251d9814616840c351d5853a0d4a8e5c6c70ed1471e36590a4a38318941dd51bf81ea11cc05151b186de0eea8d5c0890f4208c28d4c76122ef207c1af437386ea0dcc38d5163853a0d528b0c7d50401457e07f84d2a2ab458c1e4489d80b222728a2c05922a91f5e06e87d6a1db018c87650f980f646c2879c49123b11de602d87788a4b1494293422f80f208ba860c0e72395420624691a8a0ff09ec8d5507180f64752461c285238d22fe02d9176917b124c8af48b78cda43e245ac0fd218122c603191ea915f018c8f448a9891646fa450c0752381225e13f9160911b1044879406580aa019230ac71f0c29185e38f8616829b01dc0a6421580b20852046c075011908c603c8230829f01dc0a7415180ee05421e5c05b07950f2602d83c8811301d4044443b80f610ea1e3c05b078d0f3e02d83ce879b016c1e6421980b2086210ec0590439085e02c82168437016410d412180ae048221cc07b087110f603d843c811701d404544fd8e4213f211ac079046910fe03d843e8e8f1c743a3423380f208ca445d08120fd222619890708c331c7c30c46118e3e1842309c71f0c2521ee454887a8fff22a43ff486f915221ba442c8b7116920f645b883c8fd722dc3f547c7916e1f1a3bec8a10ef921fe450887e8fab22843ea4869915e4512419c8af110920864578832903f208440f480d904220323e7c8210f9d219e434886690b721a442d484190d221023e6c8690f9921f644b887c907f225c41f4871912e21c243bc8c310ed204e409888c9107204c44148639026218a426c81310992186430888a91032184440485f9112217a3e8c8890fa1208e45888228fa722c43e94761917e1d8245dc8bd0ec122d645a8760916722cc3b048b991761d823c1c8b90ec1004e3c180128efb1df400951d180b247428bcc1a922f1484e39b912ea4231ce43aa50ad80c642b2861c0ff21851136041844c814f01f405340a380fa028a111c061044508ae030822a844f0184113422580c20892114c0610451091e0408246a13b020484e43e580c60f92094c05f025104be02f812e8263017c098406f80ba01ba050c07d0141027e03e809e814b01f4052412d80be04b2095c05f025501ae02e806aa10701fc841416780fe059a0b2c07f02c905ae03f816a87cf018c1f343e980c60fa21f1c06307c5437e1bb90dea17f011c85f515d81f6457283ac06120e9483e30480309d7b1ddc3b447ed912e1fb26d2cda51d7911de23b85ea9b4b050c6d2520d80be069c094520b8e721d42904c27b01d20d6c153513980be069c89c4f9982763e62903c6cf08f5434e2f290d2a40b092c10043eb80c60faa901c1ab0b9948062e485cb235b13b42ba51438d9209ba407c0ff09a91f6e1428059033646b48a187db1142203a8ffcbc706762f6a41cc813107147f61a980bf05691eee45787baa3f701d406f8251007a02228fcc02d077947de03081a705ea04a28fac1a701ad47ce0f58212a3e30f6c294516787f2459a3d2c05d008e01aa05cc0b90dda1e9445787f105551eae3d580b880cf011402e8066a3df011c86551ed808e43f28f5c42100d547a6080849f01ad479e25080d6a3cb284419e8a20a27344e409451e380be04ac89cc019227101c60248070a3c30a4415a51df8dda12f28eeca9306762a428edc8270f1d476602a807b0f0a46f244cc8991042207c1b251d7889e13528eac36d087d474e38e8350a2ab455405c51d184fe450a41ac8b11069473e040828b01ad20ae02a80b90f4a22bc3c78065000a)) (q (ReplayFast.packedGroup 6 0x1202a07c2c505ad50362bd85a70ab1502e367809d04dd50261cc83ab006147e600c91f8a80f0cf49c85405809a029a938c083010249c2449c86f1125452e8a580649d3f046474f54038d1618a2a00c62b0e2e0b4a9ffc4b50de53d4e041807f0b2a15ca711cf531c46114470f4f5388a611547a953ef8b324fba9fec4c90be94fee842876ea7df020c040925700fa00a400b86c727dd4fe62d08480a7ef0324063808301021d8c9e749a98d8626a29fac6e10d694fce368876ea7e3020c04092569d6f3b0c75b81731c054fbe241848109920eea9f6c761101a45fa4aac08301021afc92b8954a7a701f404086cd27a54fae03e808122854fa63b3826ea7cf01f403f859f031547c639e91f0a7cb165c88f528790c21eb27f1c0bb250d0d4638e834106a139c6127824b1ce13946728824d1fc54f8e03e807f031526a604180810d8226a2888c08300fe16449f14e9f9d3e37d40b98ea08e6b1cd488853e389ce15d29f0c7ff27bf046c17253dd8c861c6a9edc8b90f121bca44ac89511714f6645c88710c214f5e13793d5818e02ec15a52e789224b9a9e9c20d04e14f2617293c90e8d4f4606480c7010602049e7d2730d614f36460876e8def22e43c486f69353495c4d453cb8e2e0b5a9e1c67b126d3ae603e807f1c8f3ae49e18ec502ea391a44fc89f118d3ae675c8f68a7931e2c45653c7810601fc8d653c5804a03140944eb99d7205dc71953c382e205cc70253c1852607cc11253bf851a4eda9dec04d01454eee5898afd070e2bb20fdc4ab21d907e60fc81fb0e354ee603c82770f594ede0f58224a76b172c05f84d6a767040426b529b86de4a6a9d8c0fd05594ebe31e83cca75b164c9b153ab80f6124c43453a9850a068c8b553a78e5a1dba9d2c0fd274706a406b53a181fa4e7e0d580d6a73b12b41f4539b893e13529ccc28b2731470e12491c2a733096c9cbc1ed048d32e633f867b19714e5635c9368a72719d433c86711969426633d861921321d1a9c8c33106bd4e3e1e980309eb3017c7ac531d89da4c729c6c59b223d4d760279262a533114c2288e068027004c18651ab86620a8c8554ea38dea362e3c488aa80270d3c160935d0e720d3c0d481dd0eea07542cd8769061e0c9c03f817f02ba05649068355019a035413a8299051e0a7400985290e2a13bc1194d73827a37d26add1ef05ad1a868c3855a84671ad4363844c80271ce40ee8775241a07542cd87690ea205bc9c685ed0a2a1c6c322837b07ca0b5c210841921c200c401986a10026356c0a1813d1bea08cc7514d5b828604f4752401380261e866c681371ae9004e6b987a11ace359494c8d5d1aa6356c6b1807b08a20dac21d8057020e079c41c80128f4308cc09b8d8a8467037c12680890f4208ca6b9cd511ae635c406f81e723554e360ee877503aa166c3b487390ea2107436384d49eb3018c2954f2181fe03c470642e79eae3d6431b8f2085c30b8438282e6a71709349c5529989124a629c5c0890f42465a9c4c28f06a94e1e040829501ad4e1685993838d8e1aba9c0c107021637da9bfc113226d4df60278030a6f718149bcc73f0e354dde13b81e5049608c29bac4990c6a0f229b9c0d50186089400d806aa6e31bb415543bf835a043409842b7894a0efa157c2b701820aba9b7c5a1013a06329b6c4af21694dae513833318314da62fc8612a6cf190443b886a913717e444d486790ce232a9b2c5970a014d8e2768570a6831afc9a053618a021c54314535f89ce44ca9aec1a926b70a541aa533d86564cf29acc4af0dc14d5e07a84d6877f0ddc1f243b5876a00741df535591721e2437c535381ea028a9a8c04d08d64d3e1b883b6a69b1d44387862aa6971dd43b453498b22139c2815347888e4b229a2c07b00ea141428183830af211729a1c58926830e2c22e45618b5e158299fc4e70a0d4cf619d8316a677083416b533985820b5a996c5930e4a17f4223856f265a1ab299bc3ad0a0d4cd63a0852ca6670e9c998c4e50a094cbe1d38508a65b1b442d1876ca6570cf4172532985824c9e11e8326a64b17f43565323866e0c8a990c593088e15ba98fc595263b05742b85105874e441298dc60100614c662d3855ca62f0a541a953159046211222dc4b70d76116a989c3830c214c4630085ff00614be62c392f8a61f139c2b752f58afa4bd2986d19106bd4c2e0e981d101ad4c261518254a60f1adc3b45305847a1aba981c85b0abd4c0611e8320a5ff08f497ec2c106414bee03d8075096e116a97cc07700ea0ccc97bc1c902f50c6615d834106314bd6270855ea3070a5418e9182a5e701644179165229245ac0058216a5e301ec24a8868a5df01f407880d6a5db164c2ba52eb809a028293dc0ff24f54ba63cd8828a5cf0db420091db8792476c03251e7835603fc8f348bd80ae144c45e90ef02414b960bb8088a5c709ec1ad8346a5c300e4072840d00c94b7e30186aca5bb166c0c6502187fe102c81052db9d2618f474352d9808a028296bc10d241916fe2df84ed0add4b560d6810d02c94b4e3678482a5a315a484145f38dd218d436d45ef8be61d942f752cf81f242f602490bca59b06b409452cb8c4a0ef42c88502a59313b42c785b50add4b1e10982c305a94b161b7851d24a54b0e070803f08ae023292bc6c524ad4b060b28169022a15ba3f9c24b03ca) (q (ReplayFast.packedGroup 6 0x1dd490849558d862552968c1b125a14276149909ca9cb15ec2c289a0a9c718f43bc54e182ba15caa6fc15d29bb15c438c8326a9b712bca6cc29701ad535e03b807b09ba139c2af89c8a9ab0574a5554d383d6088a12ad09504a953462739364a99f0a3411454cd85d6089aa65c1eb044d51ce35c8610843351cc10c54c98bfa1b14315423384661abaa63c2c1064553161b483caa98703d40525209849648223bcd4730ef1530625781b70b914dae9b5832b065e28eaa5fc32b065e28f2a5ec57d0b16162452e54bb8b2e140aa57c67d295d52e63a0873f07cd34b633e86770d0234b2a5bc3fb20c152d639f85fb0cc122de57d867515ed1f5e3eb88b6a96703e415a488d8fae22346f847d787fe1f5aa58caf5295f1a0459e539387160e245754cbb8cde19f433d8cba996f32dc9c98cb2a10f14548434569822a15a296cc0ef25b152b60f68212a957139c2b854a98e360dcca53c607006152961b79246a9470c9c1ab54a18c9650e2a4fc1150ada44daa3cc4a728f152760869146a91b1b1c30484450d590c06332866106021cf4098544183660d52a10c23d04d94d9e2fc93950da64d9a98ac27b234303b437891a08ef7013404f438d8806115c01f80e109160da43bd9445105245944118847071a151425d477b8806115c01f80e10a6a14ec1c693150975042e03b810b03321dea6ccc5350a7614fc67f478580ee016c286819d0f0a51126c9c06f00da030c00e83e29b071afc3084d6f8e4e17e4a108746938f1afc84d49978c7a5102029d48d00a60ffc02f805d07da0fdc1f88d971b2635bc4cb8d830bc23d646cc850d0aa64d2c4e347d58b420632101c79d0faa080aa4dc62529330afc16b549783c6513aa4ac5550b8927562b58166936713dc38d4997932e0fb406780cb00c6017c01180150a5626cc1db93490b91014e09b80529367470449089b30a82151c4ea54938e221c64184549188c21352a46c053028652329c8d3910551523e151833106c941868308407081a41a2830d05f082641824dcc593090126ce4d9854d13715236029805d00c6017c09b8d949b07008c00a85971b054a962ce92a4a917188c34d548780c6018439e8666a90b0fe4a42408d84a202323c0c5fb0c5112fe3c084bea8b3078c10a463f8da618fa81cc6d3067a4e9a755d3e509b1372e38c87130a5937266e48dcb081640e26e4c3ff07e23722029d45907fe018c02f8eab00a6168c7ac9486a8b35164029548987fa10246ee54598b463d64031805f00ba51646ca94878a1e2462a2cc5a31eb2143448c499787da265aa24c40b082a41827b5c1e711391f7e13f87de9adf033c05e8d6e9bdb24cc15189049b3f08b483c478d8f1a46226c1c599076d35c66f583f11bc535be23884d49acf37b422a8d669ad70574a2449bd8e8251623ebc411082a41a2029c05d00c6014c6be805f027a3aaa029c3ff00ba360ca4487d712421ce43ba875107ee0fc46b88d8100a635ea3ebd48900ba360c2a7805d07ee0ff41f88d811b0a35ec6b880530aa62752029c05d07da014c01180150b6a4f94a4385e3215e3dac4de83b71ada35fc6b7844f08e6367c03d84911aa21f5c6b5548980ba360c1f6899700ba017c6b49487027635b26b8c05d00c235c406680bd04f20ad46ba54878bca0fdc6c0548587e63782a41c5fb0c551f5e01e87d6a9031c5438785288cd31a6c34c85fb0c5d1996334870f0cc947062ce911e9f930ffc81e4f6b804600548e04e499f923dac0ba8e489f9305dc0b88e349e9f3d3c09c8fc8a8ff187c922533789ca167499b547d8e4a1db2a3dc4470d5951e62b585c8a8ef1b3c04e8484a8eb0cec8944d9f8196007c85281669aaf16443b44d559aaa35b46a881731ad535566aa8d5702ea367a6aac17702e23552a39c011000a476aa38d2e9011526f601180150c420eea4cdc6cd0ed12486a388920932f266c4de854f132d266e29d853d13352486a39853b124151ce02f80630a562462a38c0cf0196018c02f85cb0b921ce42768528a8df04ec6c7546da8da04e409f8ea6a8db3b0c09a8f0a8f6b08743da8120a8d7365c0998d809b6736646d981331b0540ee81d863d2091264619e8990a8d3018c030873724a9519e19e911d28cb0d74a31c81f1199518609c813f1d5d517e06680bd0569517612d82aca8b716543b45459858e0c22a2bc5fb0ccd515686494538036088aa28c6a90d561982971c19525c5513e13c889c8ef31de410b544da22e0d7aa25c7150e3207f2a24c2c70645511e2ca818ca88b0da41f883c6a887078ca20c287042d489625d9225108d50960229424a87f00740118029005e41f4282543d904a20daa1dd0e707c950e625683e4a86f180c35a543581a6030c0ee54338dba50c63018660a85f11ac9c5c371089915a62b49136829b44c4111408986220934044814d0006003c9c540898f821efc3f4879f045e0014044542d813e4294051542b8aae05429c5c277271550a602b81a10f59509e277837f86fe1c6aa12c0ef00d54a1e94386daa8470184112802701ad5086452886d0c21215e2c082bb0292215a429c85302f5507e272941d8e821c6a90ec431243a10d2a0dc4e9077150660d49386a82f111c24154038bf6500a439c84110e54d3e3158629009e4d3aa0ac5fd046e1aba22fc8b9107e117aa09c7410a4550463b287630886) (ReplayFast.packedGroup 6 0x57419156638b5e4c8ab30c39b0a0d597e0178212acbb1c2c2ad565b89c24c8e45288a310aa4214991855aacb3160c587565782ba4c742e0935aacab013c91b5653886e1562b28c7eb102d593e277937a8f471e8c25d47878cf60a8c3c3564d861a0b52b25c38b071232329fdd3fb111d5926390857d2b15591e19e835cac8b1eac42f85b2ac870c2cb20c68d219d58fe39784e30b5e1a843b8563d960615fc593563b81321f52b1cc86f272958de0a38186ac6b047c547521986624864a0355e586625792af1c885102e578a44cc8990df158ce08f8f34ac6303dc0c6562f8a2a554a265c4c3099548560319214ac5b149c29484ab0b9158ae14d814cac53153c29d8c90ac4f152429a8c9eac4b030c2e556238a9e326ab10c7891035134e06984d2ac230cdcb088252a7674ecc08080d50565587e27790a8ac3b1a3c905561b822204b2b0cc0ff03ba585e06984d6ac2b0a8c56d5613866e584611692fc870313bc1e98380ac1f42149f946f785460cc437b560d85462b7ab05c7392c130c2c3ab560789de1c6a44ac2a3112958161858864ac07084416b56018b5254a2affd5e12bfb01340c555fba81218a2afcd4eb17e94d6e193935b064532863968ca0abef0a8c37a55f5875618b2af9ca9f05462b82af8c1eb0ccd472644291c8abdf13b4adb55ed8bf65582af3c73d2bcd57ae1ed8432abd317ec316556187b65582af3c3db0ccd57960e68364abc70a8c1b255e1830e062c07880a2abbf006c01783b6a6f317ec9bc55018b421b2c04c9500abbb15142a48cb0abb7129c2e555d9ab960c82aebd5c7064657560d48186aba7167c28455d186460c9404095ca974f14ec5d355cf80fe020419255cd8a7e154c64f5059ab9a41642ee8fc2ab9b175c2ea8fc0ab970b341678030ab9307740c455c7830e062c07881dcab8b439c06285c8ab871d8c3a855c18d121d5aadfc7110ea15196a32876eab7b16bca3e55bb9d464622adcc6d30cea1bcaadbc6670cc612b41f155358d9654d2adad53d067a5192ad9c8890fda206c1ae55b1910a205c1b255af89ca549aad6c1290a5956ae19e9184ab531cfc303871aab4f16bc2d38d12ab4b569468f8581151556962bd85871505566e38a87112b35568e2ce8099075e1212ad0c57b13d5567e51f857b14815676163941eab37087c33555998e2e0c82acbc23904e1565639e871aab270b1c1a4832099bf337c53385851515337e2c6858719bd176e19e85db0ba2448e891835eab2316344f654a98e7e52a2ac7c59109ce56360278506a64744a40a39322ab170cf4855558999ee15fc66355878afe29623c3c7870e8d54fea9f8522ab0b1b04442512b8b4244aaac1c04f077556060dd85eeaaff1ce438d545581f25152abec881105d55ee2c488b890ef21dc45151818bf21c9c8c0531b8c6218ac1d8931aaaf31cfc18355778ada1c6aabac73d07b6148a439c45d10e6185aab1c7272ac5029e02580a6aae71b44a9e54df8b2a537a1bfc37d06fd55c684a8256aadf021c45d884108b955b6ab6956f14b21614536556f8b0e1634661556d8b12160c2c58a5eaad7012c0505569839246a2ab3c33d06bd4bde150826c86c31f3c40f81c906660c9c1908147066e4bdc1b08085054209baab2c4f502c615c2ab1c6710e8d558639e8660aabf10ac0248432a2ef45dc466555d858e0d2c190555b864e556619081af02cd555e8718612aaab127426c55538e6e19aaaa8c73d0cd5553e39785af22e155360e28a42aa97034c1aa55498b3a0ebc2835547852a55160d78352aa8700ac89b44cb8996035aaa0c1bb06bd54fe38a8660aa7b1cc419e876eaa7712c437950a1a1424bd2a9cc6752a525416a8288c6aa6f1c543878522aa6b0e8ca015533835a04340b3553181fe1362a97c11b0a5554b633d86f4aa571a242fd9524a7b317e433786b927b11e063448780aa531cb4369876caa4f1ce429155258e6e1982a91c5a70b5233aaa90c37d005a1ce42969427058e04a2a8fc031059e2236278871a8faf1f5c446551d89e2049499a551ba19210baa8cc0ed2375545e06881dc98770cec61d55158cd6198c34683e2aa2713242f65511a10a4e9aa87c68d0cc554361d1862eaa17013c2425509874a1212a83c3b1041e18baa82c8a723114e9e36993a6aa07069406b550187621212a7fc88529fb22948c454fb8d721d82a7cc28b056953de8c9876ea44b039c912408984f60222965c04f25954cb6363932ca6cf19bc9b34785892e1e126b7c6711add18fe396863e9ce303dc0374e519ce239429b8c0ed26e14ea602c93a8a76b12849da48bd834222f22f9c4990be543ce07390f2a96f12c4a5b54218d925082a7ac0fd257d023601e808ca8ab0a34a2a548588025212a24c3ff289150ae0ce942aa82f164ca0b52bb83424aea9d7c499275d32e63388cb8a49f038492754f382024e6a9d2c28f27494b9601d92e48ac3138c2b053198af64c6297dc6bb25f508be140822ea10303ac840507f81d241faa78c495087d53be2489070917f0a0c45f50cd8af64332a70c59529c153562c894d4a99b07d4a665479836251e24eac1b113a951de2d09476a9db0a4485d54158d9250529cac66f272953ae19e911ca9d306dc8b1531d8b2a4c72966c10d259949ee0d5927a916303e445848a181b62282992c6c5264915a60d88568a9cf)))) (q (q (ReplayFast.packedGroup 6 0x28f2bcac291238a42d2936c3f724d95e4e35e86daaebf1b14baf57918ec609b2976c44725d95e3e14d8228af1b06cc097578b891212f2bc4c77524155e1e39c8756af0b129c22655678666559abc1d07d0a015e06225856ea283068c1a29140aeff13c4294577da74e45bc9ca577b841a2702bbcc32f11094506076848d22815dde02796faa6af119c9ab57758c7a18dc81e489f8e62227c88e5159834a01fc07f9158aee71b3c15751df81da477a8dcc05523715dc68988226aedf194494d576d892e5112bb5c48b0a225112bb4c0810526035abb3c49106da0f1a962c41725895d9608689d4a46b068491a5763827e04e475257619f4e3e8c2898f08aebf17f435754ab8b2252aabaec0e500c95d6e412838eaeb3180c98257578e320c8abaad4632de1261e2c2888492c3261c19e8960aea740dc31e902caea312640f19154ae9f10dc356574d87ea418a871d0e31b05362e6c58746ae9704d40998db485c70aec19c82e2ae530b1c9805599a60a08f4acc53058d924c12b59c3a728055a3632e96ceaa271664a8953678e5a4d9a9b8c27d26e1541e04e96b2a7fb16649fe54f38b2a5a3206fc6cf2a0d023606f808ca82f1b1ca0b52e5883a53ca06ec0dd25c94bee2c292fa976b163c5da56a78b2a5a9a99fc6cd2e5148b62c8933e88ff0b34190447d84fe48b21c8c47f0ece11f2020c04107fa0da430784fb0721455631e9155132d561638f9584ae931c7c44257478afe1e0aba2c2c505a95d0e0ff8618a61b4c343a353a185224e82ba0c5a722395cfe0268184ab9301fc03e95c8ae7b0ceca32573b80fa020c2415739adaa5b7ab56c07f00fa02ec06296acae6f03bc05157358bfe0e7c314408981be02222dfc5950b7d363609f81331b19266629f855313315a263929688ae67196c38d573189c213f2b97c1b706a516feb5785750b7e06c406b572d8e7e199ab74d5cb2dd15b6e1d996daae574c5c0d481af03115ba62cf96e900615ca630082070c555c9e0609516ae4b069489b5523859644da68fd5a72a46347ab91c1a903095c8601881592ba1581e3a09606a647169c99156e784225b9ab8fd4c703524d6ab8ec2bf26f551be17b871a976b16d49b14ba7974e2ed2a36d46d28de36a2b8dc39f2e3313a4283488d8e7a2232b8bc1a924820772aa1c07f01020c9a803d543048d3f7e0d281dc9ca339448038e6504a23f7aae4c0bb018a5722b7dc0832df55c560db8322ae2705640c54b45867a0cec5a2571186760c52b87d6d5283946b68d685730942172ab86c0fd03b957be38895eeae171994b4890dead4f056cb53541d89da5072156c0d505595c2614582910d5d5c1e024806c89a702fc2695705835a04aab81c04f0c515ac616296b0a5634904958570186625192156c0c30559493e01f924eadff0b0416a56fd835e44dab7dc37100615be61be844cad4717f4b5156f7adda587eb6f961eadeb1b448e95673817e59cab44c72f2d11576eaed8574ade712ac1f2415382a6061c0d38116ade30cac19d835eaddf0cac8bf56ed857e5072b75c1570ae15ba60ac95d6adcf5b7416a4be38e7e5b5438d4bd197a22f8a5dfc33b177d5b961b7943aa35f5b4c8d78aaaab9b1544ae656e3860e5b86088871aadbf1d0444656dd85860b1401856db873e5b2ab6ac2c92da946fe02691beadb3034c1f256d789da5abab51d6a30d5d5b561658030ada70cf41a08ac0ada3014c48556cf85360892b11c54b0aa232525f1cc2706822f8aaeed0310bba3eb2a91c5a91a1933d6a918cf499ff5774b118cfead9b0cec195877123260c5ab65d40f05ae0b0c018569fad3e31aab64c74109e20b2c38d56c78b3e41f428156c58b465412b61c2d905ae0afc18656c1841a09cab5fc09d27f153de19d832b29ee0c5a5e2c33b178941de19d907699eb33b42d78cf4ac531514b1456bd8b52169c58d4bd798320d045eb4bd1867a0cec5e856bb983a16bc60d56b98b364d2ab5bc1ab0b955ad60d48352ad67168496956b1a26e061245bc8b715f15abe2ca856ead5b07740c256a38d920834b5156ab821e14a2b54c33b274d5a9625a96a4ad4f13d42b856a58d764d52b51c27104da02448f0569b8b1242aaa6ec5fd0d9208f4357969b02ba1654a6e8325053a06dc93b569bad3617f4364823d0d66020c357809d0b42541ca05844504e20a4410382b5017a03f4018815903115a6e2fe86c9047a1abc35984a9089a0dc4106862eaa0b5414a3e4c4dad361524626569b98ca14f46254c6bad3631aab4fc54b2d3d313629a8c4c80470054011805d00c60ef4216435986b2474ab50c4ab08655a7e29f8c649937326c2a4853519495a7668385351a315a6e29a8c72ad331dd489356978a96154c5bd56958a9614fc5ca446588ca1da2b49d0852a795a4639e8662993733cc29e8c9aad1f14a49488522aabf10ccaaf90c8ad1b05742ba568b8e221402b44c72d1a2d5a1e06080bf06a95a161b783e69a6319cc69856838afe58fab40c67f0cf62be2b3fc57d0b122fdab3ec5b5263959ee0bf85f4acf3074c00956778b4617c2b3ac30d05a544bea31876e8edb1cdc3ba912e8d431cbc2d784e30d421db29fec77527f959ce06185cc91830cf446093a6ace313842718cf2acdf133426280d6acdb1bc489f566b8e2a13a4adb56698e7a1c6ca53c605294d599ead48030accb) (q (ReplayFast.packedGroup 6 0x1bb4343c5d5098117cec3493710c6a0fe413e848b0d0e0f2441788610be51a1e376827d01da61a415483310c6a0fe4245805b001a21fc1e6882f22ca2204430884722d61a1cbc991df09820cfc2d68585213d21fe00686ed04fa03b4c3482a9066218d41fc848b00b634cc43f8847110e45ac8ef84c12f2616142d5872f067e45c243fc6ed04fa03b431a83f9091621fc34385f31066210c29c84c0b0d309f43f888330be5619e0d9812900320fdc1ff83fd1c1a35448638e10b0cb063cc328df9241a04340978df703363814009d687002561960c892cd1bed618e1f198618a3a617e3b58e0eb0bb235437486eb1c1a380414788aea7bb18f41b48499079d48160f292048c9319249ee56238832528275bc091031933fe67f85532c45345e68b8eb697bf0cec5634bcb97962f7c1a08c2097970cf419d8bca968b2d145a3834116ad146e28a851b2261616e78985d51e293c765ee8341183d3a8609e8143028a3a8270ace15049e092c70c4e159c2a093478e585996d22dbc2a18b76b0af148438d58558e82149ab75c5952dd53bf62d0847a9deb4a6477a4455b0aa3bf422a8e0cb0ab115c2288e0ab0a709ec8dc5851891617741fb84c0b09f00741f2584d809e0ef2c25c4512f166126422883508755e2e228978ab08f0a1c4155845a7824efc1385843864e06bc19058418bd2457a5e4c33b067a2f22c1fc5830b0e279ac1ed83d039a07144f0583d95c2070c4f6583b844a0c22527d83b14d21524527583b8a7a14d45264bbf867a2efa12bc6c304ad288e199832b144560e68ca8ac2b06f2dec2c589fc99431cbc650583586620ccc4fe583387f60fbc6f1583181f201bac17c6a9090160b69a783b488d311a42b197ccb057006c01783bab053162c2c68cc6ab2b1394aca50cd882e18a2433c86721994f0e1f1866091ab4fc446a48bb91761f340bc4929a7e224a2997c597265d235649493c311a9609e3648768ab931d94ae458218616433a769c24f049a3b4aa1bc58f0ed14fde3649270a4eb44342af51ab81060204a1b50618e261c5c33049d98d724fc44ec4eb98d7a46aa724cfad02723ce2481c1351dc123ee336840120c1235649e88d50e7619b418593f70ea5235646a8dbf120523566dc88d511f6242406380c5061e0ce41a68eb9018a02ec0ea4db980fa01fc0c280c5017607742cd93e29b6f031c06298209abf020403f927482e739240b94d599b6e36e46ac824b1abd36e6126824f1b7160966fd860f1c0d608e2e5858f0ae960866df8352a7eb0324063808301024fd28b3c05b01c2459abf1d165079148be41897e29b7f020403f922e9b6f35746db82511b7d4c6e365931ab03f1c4c169581d8d9618a2c0dca47274e2912513d81b0b0215f4513581b9456162c61a4c3fb03630fc2c38a2ab03716042bd8a2cab3f567c2c3858118e96066ae882392bb1605e273839b26c9574601881632ba1110622085b70add60562c2858d14590b3e2fe802d047a0b3c9829257064e12a40b1844c81e708f4a10827101e60282897c33b225e5bc2c09c3350b0e2212a96c6b92a59604614e86aeb01f12a491950d18ad6434284cc6b92131603613c8216b01711cc975547181c25d9c2299470b01303f413958078e564c3267dc55119f508ae094802b045502e607680b8b00b1cfc1845803ad2255441ed869ab0031b24bffc6030d5d5ff611e824504253cfe7fe8f3f05be40d297bc32b067241e41ae822d25ed5fee19590aaaff310dc96f56e3ad565a3a181c303060e06ccb71941f02555fde11c8326a473006c91c57f586620d72bf9c6cd041a520abf8c6cd0c555fbe07b81d6ae735ce401853a1895e4e82a70c44729c15c560d89714afdb13b4b7c57eb96e64e9c5ba547d8b4e51f2a1ec58f0b36059a1c7c36b087650f41c75737808a5cdabebc04b26a55f561a082bb062555deabb832693ab1b2411e832506421c5c08989d50d65345e68b97d52fad08063ec87d304015fa63658630afcf167c28344db8cde1b4c39684da9a2f05dcbeb4d059a2e14d468254e38932538abf2c0db00c95f8e0ca80eb0f5d5f8624f83e8a24b41e419c9124afbf16742845407aa7a518ca0357dd8bda03fc2f857db8e42162c4424c3b987631c20b9c1731c11495692a86e09d8f007403541739d8e05cc75d57d99c0e37f4704849903c60da41f89154afaf39140b88e30afab05d47b357d3afa62cf45a1866f1681362e6c586f8afa75f4c59d867516715f4e338867b167d080e01e825104060232be8c0290771090636f82410d5d07e60fc8246af9f129c2b5938a9dff06bc18e92c09df73bfc1fd8efaaf9b129c9c557cba7ca165c0da850309d604aabe4c1f30c9a0892be3c55502cd3c1e0ca8f06af8b040426a54a5882e5292be1c6bd0d722e02be0c0bf01a61352bdfc11102615ef62cb85f4af6f0064bdb57bb805a006436386c507715d8e15d83149b1b06d40974d75aec636346ba57b980f201dc71640b984fa02e2bdbc02d07715ed636496b8950f2a1c0e68a44a57f03dc95f57b38eea17d2bd8c5fb0d1218aabd7c1f30526088abd6d4d3008e5eae06090c8af53034409457a78e6e1ce411480d1025d5e96ae397a3834e061ab82c10d2e095e8607b81dcaf3f12941bb83ea910718dca2187e111061a0abced2f307925e6e006979980222272bcbc1cd038a) (ReplayFast.packedGroup 6 0x1bacabe545385320bbca2990caa577108473847b7895a03dc02e808128320a5c70280d723ea0a140d581a51bea383c16f938125761edc8a49863a8b2618ac34d4ed1c01485e46a86390c6e382490b8e12b0c747bc6fd47b5852637fc03c828d1c020a6c709805704ea03b424786ed250d1ece70986ed091e03b4319827501aa142c1ed98631bea015c0cf80091bfa0a4c6ff9869277100260cf805705be00248b587b322ea003c10e40098012002c3da586387be618aa8cc6ed2a3162fe135824b152962f60c98195317737d417e8e04b17304e46fa58b785fa04c4c5ac10f2dc162ce0f2827f042d62c66a880fd027237e2c57c1291be962b6285851331154b5e0d0819d032e37d46fb92d71bf162ae28e8e0ea36712348d95873a11661cc2478e0cb0e709f41f685cf211638343769873098162a6c1185ccb14f03dcc52c13b1bf1628e210806eb1431084328937307c9627e00b8083017623547058e1100d610a4706842124da3822c4ec6330dc1626e02e80f901ad626696e9764b12f065413d8868b12b37dc1878164b12701e4140916aa15b0ddc85658919c060bd46fe537d86e64df2c42c19f2a67380ca60c2f51be949b6a2780eb03760db402d848900f649b470097c9310a20dc423916b032a065c0c981911c0a383c6fa8df730a212243768e13087e1554a9992dd298149b6c488e0f259e4a6470380f901d61224864801924da211c8b297672ed6142c6fa81b502556246967929901d612242ec84bb108e45942869766b11b1b847095885a2ca5d9c2859885032606446fa97051bed6216be4805b00f61224075886910860db48b283c90c6603ac244926d30a24a64376842700e2384cc29c0c101861b82be4c27504ee09e413e8dff1bfa5f24709544f87de381c02483ed00d94eae0f182790916016c07680c3095e12a47078e0b00f64eac6fc81970bb2513c434863910863844c2983ef217a381ac29c48b097642f494c53ab80f6122c02d83f7310a20bc8b2914922d608540d0819d05b637d496b8df684570fdc02d8e0101da00dc032878f104e45441158dfd04f2078c93382151c260b6c25784a91c1e382c9d59767034206742858df5077e37da115c3f71c0203b401b80650f2e21343ca87f70f1e209c243988d0c66623c70984af0952383c705807b2ece142c2898df504565c1417e8df71c0a066cc29588f9c0203b413e86ed27820aa41258dfeb11b121c07691bd1c1612a470986ed001b0034260588b826237d29eec1eb03ea0b5a902cdff1bf63804135824b15411f4e0fb81f31bfe07fc06180f701f603e4700826b04961f4c210841b1c2218b4c128aa08fa707cc6ff824b1c1a37e42ee802f07c6146c2f78a9e8217158c6fe827901ee016c85e8e0706d247bc865806f1bf600cc21481e31c1a122c076976b021620a44178df70fa6452410a82db05be381490291831bfd158e25e8e1305361934112801b219512f636885631bea4f7425e8e00a7bb4b3c703849923c65114417914923da37ec9ee828d21754f766fe82870c7a078c10e82df24fa381225ec0f7219203dc85e8e0723c6126402e80471bf64f746fe806f07da10a4a228e0d1052459437680ed22ae211c25e84c108aa175470781ab094e5da49bb8dfea7bb4f7431e882f2292510a2b1c0f70ac63834c44c42900dd158e70980f7217a069c1e085631c0247b48658dfb002e621c06a90bab10f4734bec45639c2612648f180f7217a381c1b483f7078e459442384b1034e1bb407691df098211542e785d503ae383c25385c928f2158c0c55885aece478e28585111bea069c8f1588381ce0192c40c66d01ee0f04258987f085601bac3fc049219561f607686f1098134ce12582a8906761d46fe81eb01da20cc421888722ca218424c805b07f61304006863327824edc6ff8299277238140cf8df5044e16ae17a8e02801b0fec24c88a9237a0f340068e0b0b5634cc707557d8c6a381cc1283f326ea55f4341587b85de380ac3cc36d06d63824703841b00e161de02c87af113a20e4008843e9ed701e47b5515d81f645741f687a4a2bb457470886eb050e126431e9871110e1b6ac3ac2870c7a126407686ed24ce35448f78df930a261cec34884ab0e318f424c916522ea0f24c37c011132d499e076828707f6538a932c0e9032e49922b2c5651bfe499c3ef4565895606dc02e8295270e0c7407b85691bf2064c6fa851d02da4b541df856505fe3adc0fc56918c065a42932c6eb0c6e09e4c36800b24c961b613c8059250d61a643086dab08f18dc8a598468acf02d470685f31c1261a4c3685671c0961b60d1819b1c1e15ac6fb58698dd642cc22784bd24b2218442545679c1a17cc704837700c6063c46a98691bee06640ce8df51c1e14742b3979f025604bc00c986b8c062f8ac34c56b1c1e06846fa9793a93a380a8a5c0010016452a9b8c07b091220aa965c1bb032606446fa8df70faa5d92699c48b2596221c419916510860f248ef801106d2113c6998e06a59709f4376848b0db534ce13e86ed09165f342b58df7033606647028df51a6637f431e92658db646ee93282169a670bf443fd8651c0500361b68e0b06d2381c00683670be6384413e86ed01da122c02d87af0f5a46ec42688130fd2113c36d86330c7a37f443f8e0f2f9a159c9658dfb26ee4f046ff487f81da))) (q (ReplayFast.packedGroup 6 0x626c216536d85960444a37520f81ce12c47058455091212ea458c4ad031e0a44c4d801711aa22c470851f788520404037517d852245f28b6c6d121760abc14598009d8f3b1c0d181971c0a49f46fc5169a3ee380a763c3fb01ce126402d828300f221a43c7916922da18f46fe93bf1d8d45b603c82830932039c1fd877ea2d3016c07387ad22921ebc41883fb031e18cc45498cb079a00446fa850b025e0b6c10e9890a163039c02d810b259e37e4703819707de45a2763d20f1bf508c61418230897b12f4461d16d1bf912f6319863d26da384a10dc63d278237f20fac0fb00dd07060c7827504fa626c700418fb1a235440c783ed31b9063e10d8e0d031e123470781b51bea06acc52418f831e37e40e08e05036651120e0c18f1bf204ec6fa81b50382383a0c7c21b1c1a039c46181f51bfa063c25e81a5035235446fb8e0500ee0a1441540e781ce03acb4648c38c66230c704821b1c1a07d46fe98d11aa2042c6fc8ec70842106c7088e070c6e177470990b11186382410d8e0d03ea37f402c818f313a5e7c28598cf0f5621a442f88430976113c85985550b8216cc70758cf83ea63646fe589d84363834705845506d6612425d4ec79186382406980bf1d8e0f92858c07900f6634c6ff48c383ea37f44618df503663814142821b1c1a069c6fc80eb216235441fd848b0ef218f470980d301a26272c46c0391c0d42c685898dca4d70fbc93550b18436383424588c31bea06b46fb8077031e07d46fe8059034e37e407581b31c0a0a148b59165036a383c06980d107da14341e693af0c6662320e0c1c1319e384a461c21b1c1a122c0fa8dfd0a2204ec6fc84bd034a06a46a88df71c0a039c461421bb1a235440858df9288a086c70098d11aa26384c6f8e1103ea37f405f81b323da38146fd90c9050a078c00e90b1042d63863f0883131c6637c70898d11aa207d46fe83ed083e10947048e070c725314286851131c2383a10dd8df1c2263446a8810b1bf207d46fe818f04f203a4c7183ed083e10947048e070c720da4bce821b092e1f847078831036a0f2c2888df4a16318cc31c90b11c11638ec6898dd1aa163860da8df4b1bf63446a8842931bb02fc03758db84b64ada892c32b2249636613f86a91bfd635e1439846b1ab180c3548662843702dc0fa8dfd0c72125c10d8e0f036a06dc6fa82df1c09634e3548e0ab19b104cc6958c981d20394b46cdf902163542155c27d055507d60fa85ab319107d6c4081f4a70361ec70247b18ca208920fac1f51c2663346a841f59bea03440fa82232d1a0b6c70498811aa204e46fc81a5035606a46fb93811c1e38143d8923483eb02fc00d90c903ea62e46a841f583d607cc6ff81f5017e37e40d281a91bee0ca4702831123c24c52c69c48d23714c566ff8dfb1c0209ac1258a908f631ec43dc915710624c540f081eb03e637ec6ff822f0492092c9d88e00a62b0894b4686330c9a382470884970802632a0e0c0bf01a263446a8810b1bf2432409d801b1bea380c0e08dfd05ea088a0e0d8d11aa2042c6fc813b1bea06b46fb8077030a02fc86480471bf601240c7828503c6634c7089825262a22740e089ef2bd227c298ad8d11aa202fc0858df9027637d40d68df7050a634c708805900ee01bc1f685d7031e034c31986391c12107c7069315216a3802c69c1451aa242f4703806f084210a47048e0d01d61e12c68cd73028a069c6fc58cdb19a04e46fa98cf836638140da985eb19b37e40d48e050356617ac65c5130799632606893dd04450aae37582aaa42f018c46a80d7270e09d414c828f1bfe37f470081e7242e085c3f0881324b116b614384870956127c2528e0f1c1a382c20980e726e216b426058c7895a0faac62d7af0b566202c61c2770506380470981010946473210cc4010c720862c60c4a71c1d62066fa986982166292c31c3fb31055dae07e91f4aafb12241b5843aa8ab108470851e7821637e407583c107da109c70397d9008661443768e0123ce511609d8df4a3cf16aca2a404380860da4075848b00b6211c42691652ed651141e48df50a1614343198e0f278206d46ff807903ca0a0c3be87af020a62f409851e386da0f22085d1e31c1212f40858e1111aa0174c408e0d00d2381c1b48e0323de432cc12801b003247dc6fa851130c6479c11296cf051a384cabe8e00a3cf0884af491e70a562c7ac31d0cb0036042c70891e31c126204706806923de609425e97af28aa089caf49204a577617c70951e38216384425e805d01ee478c70781ab11aa12ac06b829b1c26473470086eb2ed237fc8f78dfb04d6092c55251e3a576478aa29c41f1d8e42c295dc4bd27ba5a328f1ce13097a514c441c76b1c09158e16f91d10fc220c428894c4897b37f40858e1101ee12f470985631c0247b403790c91bf60fb4024982511061ba4bec87b7883e38322b1c5631c12042c70886eb01ee01bc8f783ed08361a166fd9825110512f66fe810b1c2203dc25e8e010ac638243db8dff00de47bc20f8dfb04d6383412586f11549158e0858e11310238340348e0706d20ff431c827901ee43248f780331bf660940f18684897b0a4407b82b482174aec70484bd1c2661a408584970916383c70684292185042e07b90bd1c0e158c6fe97c923c65114085882f1bea452489c82db30c5514ea298e02aafb) (q (ReplayFast.packedGroup 6 0x1eb4430836b1c120d5c70582ff1c264e047028111021e00b47b58dff0d561b6c38d985d0a42384432783ea86d70bfc7098025003e063c07280d701b24e0470287b91bfa04346fb80b70c7a12641b58df9032241c21b5c0d902163c841fb94e31aa10d5e17f8e13092a009400f818f01ca035c06c93811c0a1ee46fe8059021a37dc03b810f016e04143528e0906d6049487f83571c1e0c3c0ce914f28550dae3528e0905fe384c24a8437004a007c0c780e501ae03649c08e050f7237f40868df7022202dc082802d07d618cc1b598a91c1d1a9617f8e130f7237f431e916c85ff0394370818f021a043c08893811c0a0bfc70586330ca645b470442ff8d4a1aa417f871aa2db009400f818f01ca035c06c93811c0a1ee46fe810d1bee02dc2489071032237e40858f2107ee1de46a8507180ee4514bce82db30cd0dae02c8077033a45143d582db0f7e48a217fc2ff294503961b587b91bfa04346fb811101ce5e4c7068e13093e128424e8e091c1e15dc705863d0aae41c46a880e501c638046fc83ff22da32a426394f4a0e337dc0738e0d093a382c2508e0f0aae127c709810b1bf203a4700907123ee1992838cdfd01ce383424f8e090c7a2caa1b5d3811c0a0dac70182f130c90dae24387b91bfa01640868df700ee02dc00c87ad22d61ebc8a49165107241c4709836b094a12747048e0d0c7a61bc24380c3079222a4c11436b821a37dc03b80b7090e1ee46fe80590f5e20e4838938106d63812c11cd5107da01aa1b5ce0b1c26121c03b80b700b21ebc41c916b22ca1eb4430932506d6155c70784ab09423824706863d06da1b6c1e484b508750dae243802d003210fc21e836d06d6113c7048e070772106c009c0131aa141c624384ad095e12a47048e0f20e2382a9c0c7b91bfa01640868df700ee02dc0cd93812f26608c24384ad095e12a43d78e091c1e382c41c90718aae41c2c11d3812f2604346fb819b0f7237f403b8111021e02dc0c798910c66194c70498cf1bfe608c3548e0f1c16125c2ab9876b19f02dc0f383110fbe630e3ec98b1a2ae08d2c11c6a70d521c6c39e98230a3e1732c48c6e12701615ec6386a530ad5e6628e98c6af27007c012818f01b2039c06b84a31c194e0600f8025031e384c9c080d901ce035c70684a130bd4e06709810d1bee066c3dc8dfd00b201dc05b90ef246a45ac8b293810a166184704863d2f320f3a9c0d85f246a00b494e8e091b1a1ee46fe863d021a37dc03b80b703360b6c8a25235821e043424d8499092a383c7048e0b21fe5e7a877c18f21de1cf439f812ea1df044408788bd8c061c6a3dcc5ab21dd197e32b865f0e350a06b998e13093218cc03b818f025e1cf438d86471c22100443f877e816f09d4015989104464e0470982811c12624405b8105004a063c16d82cb316218cc32686550dba5ccc70896df022213d46fa85cd1c1e48d445e87b91c1620c435498cb1bfe0fe4bc98e0cb163624413a802b04494e06c4882750056088c14498c31c090a06c4898b127020b2cc48802d05120a047098dff0cba1a9cb6f98c6b18761ecc4858b1b12209d4877c02b0445048609090ef2ecd629645e8df4ae671954b99589d89ea1732c48cdfd050a381413c8e01031e009413a98913136354400f93a510bd62466fe82851c0a09d40c78353050e384c2548e0b095a38241b684af1c1e09fc6ff82851c0a02dc082830f063a37dc2ab942b0f8620e421f5793b18609fc6fe5229a45250aa009c18f1ae605147018df905e2004c0974863834661941788e048b670fb42ea848d01ce213443184bb089e42cc2aa85b3270b06840ce81a31bea37dcbc98e04a41f063c095451b80aa018c2ea848d01ce063c43488432182483c6b9844f01060ddc25290b30aaa591428583eb0a3604bc322801909ea2f8a28dc0550baa039c0c796450a1e08760958df483ef087428d8e0f03ee175470981f3005e46cc1f2976f07da10847038d5130924e1427691310a4235cac24c48f0962382c22a920f06d661228d9c4a50d69087601783eb2f3e631c1f38e0b1c2608746fe81f303ee1ad210ec07b0956383c1f6848701ce078402c8287043a384437485ad1aa2042c6fc8197236516b631b8287042e1f8442685ac843b0fb421084191aa2381c94c85d50072489202bc41d248d0086015818f315e123c073863300ae62440108dfd03e619446ff8e1100f20a0c3749286804362440138021031e087403c807b1bfe382c14584a5313662c406b421d850e015c24780e703c2063c8b59175043a0b7c9c48e04b123009c01081a10326067c7078df91c0a12ac9d2559b8592566cad4568d891e126424a8e0d1c12382c04188aea8df123c144916aa16338140d181951c1e37e407e8e05033e37d40cd8df7021a06546fc818f30ca0bb409581dd064216d489b485f828a37e23c2c28b31b5086e319821a808738241f687850c6618f46fe93bf1bf6010c36990808f0b17640cb81bb0b4638241b4848b07da039c258818f079220b48b2885f108e42043748e110bde14342d986d70ed6155485887851c0a01e44df8df71bfe14ac18e816ca88b381c70483690916016c04183ed01ce063c25394451c2651bc6fc968d00ba03e4c4d91cd239e0a3c6fe8dff1c0a18f40ca97e331255a36258842ca8df12c4085842ca88b129c258818f0522) (ReplayFast.packedGroup 6 0x9e4055818f0f2645d417f8d73246b0b6c094522986de6324c3e84c11c221bb4b118e128b671e5c15b979f0a1616cc70791f78a3a35ca8e1c27d31920ffc8be94e31bf945f6a6582f51ae545b61ff840b1c12381c24f929aa1ff17f43174eab806e09f4c6494e300ca37f43c780610fc6063c13e937729c637fcbb48dfc88fb384475580fb1aa243fc700847d1c053aae7088e0321fe3804c448d5108fb217c07f98c9094645f47558dff0f1e1f8c23e8dfd053645b2755c10b1aa203fc25180ab031e470c0328d73006600e401b920d0256381c6fd82f705da108c3128eab24c5470e20583ff1c0e3824325929a88fb02ac0c7915123a20b6c9068df505be381414e847ca2fb042c6a880ff0946020414b91f51ae545b60c780610c9a5da49db8dff26ee37ea8a7c36f2c4543fe70891f71aa253b442f50ef89aa166426c42fd85fa220a868c0ab031e49a2863cd5131923804055818f05220a341458e131bfa37fc31b87df0fc220c48638e0908024ebc285812b1ae5431e6a898c91c020a4470990ad851e3814838cd73132f02ac0c7986102551f060c780d901ce383446a98c91c0245f470988af01ae382424e87c106da382a415c6c904e5086e1b68495104e0f2431e8dfd0c665d9c285805b10421f8c03d80ab031e086c6ff94ef0aaa20ac700828d044a078411a830f0622220689b8df6905702ac0c798c910d2067c10e421b86da1254413821b07911f0620093748f73063c03087950fee1e3c02a88d501ae473414d82991c02384c70298c925e20cfc15547ab820245f23c8c0ab004e005c014808311aa382c70884911c12192c20e943a8d4b129c86846858c7a0f3e979979b079d1a0e92e8e0e8acf0a64c3d82228a43155411943c3893e38321b5c113022a197a194ce05270e37fa117c22f00c90bfebae822f800a0852055c0ab016f37d4c3480b6844f12ac25692ba81cb12ac2528e0f0aae382a05bcd731aa102ae05b8105005a043408781111bee01dc07280ab044e384c148829d052e0a6c7008e051bfe37f4c64831100b243bc1178e092f32383cc2b8e0b2856124c8a7422f81ca089c709829b1bfa0bfc14b8dff23a20b6c0c7822f025d0a060ee8df8845f03941138e13053637f417f82971bfe079c05b80190522380410b86391c2201640868df7053a381418898c9021e0ca40558077022204140159315050205443e087bf0fd21eac11784970492383c109851f24a10a0600c80e50182089c709829b1bfa0a4470082971bfe0bfc0f380b7042e43246a88059319202ac0868df700ee155414087910f4e124424583c31c163834bae90af31190a0607282271c260a7408682971bee38146ff831105360a0217fc0e5044e384c14d8dfd021a37dc14e8e05052e37fc18881e7016e630a113c0e5044e3804145828d1bfe37f417f87d906d618cc3ef436b85fe1f6407282271c020a346fe828b1bfe079c1b589971c110dae07282271c0204341478e05021e035401683eb21fe617a17fc10d1bee03941138e01051e38141458dff06220a34140cdfd03ce02dcc58422781ca0354088810f005a00ac17f8dfd0502382432f83eb024a089a140c2ff1bfa63241b58d511c0604346fb810f022202dc01582f50502089a1b5c0e501824a2217fd8c90156039406a810d1bee01dc05b802d05fe383c24d836b1aa2148470485670c6618dca2a83e48acf1484704810b1bf20164c6487ad0fee0304a4b8f6b1bf637fc14a8e0520fe1baca2a87a48a43632431e94971bf661d48ae8e0c86d702ac02c810d1bee01dc05b916b22ca1eb48a4818f06d6382431e8997228a004416d83cf0a1604ba1b5c0ab021a37dc03b80b701ca0354088810f005a0d5c1f690ed082a38421abc82b2372635c31980391c224a6c70342ffb19202dc016801900560bfc2478499092a48d47068e091c1618cc28e9247258a42b402b83ed1c0e354470886eb25c21a143ca87f711020aa48e1868285ff0164c6480ab01ca04346fb80770222043c05b802d00321eb43fb914905fe38141ab8d51021637e483f86eb0dda38448638e0c86af02ac02c810d1bee01dc05b916b01ca035401683571c120ffcc3843578a3a0fac1f1863307da20aa17fc0d501820a546ff81e7132e0bfc70440ab81ca0354060810d1bee044408780b7005a007c01280ab016a06740c8819b1c1e37e470290d902160a647098d511bfa0bfc70483ff29c50bfe0c792170a3a384487583ea81cb04346fb8111021e00b400f8025031e1ee46fe80e501ae036417f8e1306ae382c1b58e090a4237e407f976b1c021a940ce8e0f0a3a0fac1f183ed0ace43ac70846a5804a007c0c780e501ae14846fc8f2105fe384cbb58e010dda123c06c87b91bfa04346fb80770d4a61b2290c36b1c120bfc7098025003e063c07280d701b204346fb802d03221a94290849b091e5a347078e0d1c021474923987309964ed2352c36b1c120d5c70582ff1c2603943dc8dfd021a37dc03b810f016e00b431986372f3e0f9470890ff07da4a6c20e84211c1e381c706851b1aa114860868df7032201dc05b8025003e063c07280d701b21ee46fe80590f5e21341b58e0906ae382c17f8e13021e00b429086330c6e1b4cbcf83e51c2243fc1f6841d1c1e420470645218f7237f402c810d1bee01dc05b8025003e063c07280d701b2))))) (q (q (q (ReplayFast.packedGroup 6 0x22c470081e501f6383437881e110961fdc91a98a71be907860f080431c22070470988b11c02079407d8e0d0de26324256810b1bf212fc1f298c707da629c8408283b15637d20f0c0431c22070470988b11c02079407d8e0d0de2632446a805d015618cc32e8dfd04f20a0c3fa87f922ea213410b81e103c637ec0238565806212fe1b783771c0e382c202978a8507070470988b11c02010c70881e501f6383437887dc83cb070470988b11c0212b40218e1111aa042c6fc805d031e035c13a829b052e0a746fe8dff1c0a079c0f28633042e45d43fa920920fe37ec37887b70f4907960858df90382384c14e8e05032a0a5c6ff8079116238040218e11053637f402c82753192079470686f120fe1fd43f8917510d24744244848d05be382c7078df506ee5e620e0c0431c22235402e80ab038218cc31b86351bfa38240f28e0d01ce123c37482831bf6011c0f593b7006203041b3836f06ee0d1c7038e0b07da612a141c0431c22070431a8e090c6e37f4319828301821f4c1124283808638440e086330c6a38240f28e0d0dd2123c07386371bfa4f046ff828311aa042c6fc818f068e0fb420d8e070bba1304c24884b094a1fdc8e68d331c010d1e0359373309d079607d945283830d1c0e08e0d00d2079425f97d91bf512fe0e08e0d068e382424c80431c2201a470383f306d20f24417914903ca37f407d915d1c020c043ef8dfe86030a2ca2e41e5860224b41a38e090932010c70881c11c1a01a470383f306d20f2441880fb00b6042c6fc93c11bfe0a0c25f98bd0f5e6324700828d277e08940f2933f056112fe9e08dff299e532c700826b1bf6092c5514301868e382424c80431c22070470680691c0e0fcc1b483c922ca016c36888d5021637e402e80ab031e199425f804703d600c4302866106021cfc6fa918b2f5e44f40c98e011bfe3814c649892897f1b4402183470cca070470680692bd263140f2c0431c2207047068069304a37ec1a38e090932381c1f98369079220a48ab80fb1bfe48140f2828d0562092411841c1897e24b41a38e09008638441fc86e901ce126402d88d5021637e4c288847109a45941e483cd06da142c28685111c16383c6fa924d094e07043d744bf868e38240218e110be6380407c83f90dd2039c24c86d111aa042c6fc818f0cca4734c28884722ca0f241e6836d0a1a63047054347868e010c708849f1c1a1ba425f8e01167e1294705849f1c1a030c0218e1107b242fc038982507224a64af48b04897f0d1c2528e0b00f6042c6fc84ab1c1e065c24f8e0d0bb2010c70886e901ce121c061827d167e24c41ec84bf00e24a621a3c0431c2223540c783471bfa159470080f9239915961a38dfd27ba042c6fc85671c0a06541ad87db1c1a123c2b247db81f6107c0374565808638443758e0d126a24c405c4347868e383c441849b0086384446a810b1bf2063c9328e01051e626a1a3c0431c2223540e0810b1bf2063c1a380b5032a06447028df730ba15921a3c0431c2223540e083471c02632437587db0fbb48d4c4047db80b2010c70888d500ba02ac3fa87f122ea4bc410b94431c1607846fd8377008e00c21a3c0431c2223540e0805d031e03e48e7989b1bfe0a3c702834705be265c6fa43478fbe1f7440887d9106a03e41a387df0fb2455c0f3833b232e092415743478156063c3ed83471bee0c3c89b85550ad6382c24a9879087d48d60858df9015641fc70291471c0520b613c848b07f218e4c3e884722ca45d492f4043b102010c706851f885207d2021d20f021637e4055818f0086065c0ca81911c1e38146fb851d0a3e38249368e0b094e4b2c2b5844d226e0c6ca134043a41e042c6fc818f105a380496780f9313e48d497180431c26383c253851d288a621c85f8dfaa46b042c6fc8e0b24da48d470440438b4620b470092cf1c0e042c6fc989f23ce12c40c792e31c26010c21085ef08062bca021c82d1c024b3c70380f9021637e4021806ea5c712a4148989aa41f02ac907524d9bf2063c0cb81911c1e37dc25398990ad6171291ac82d1c0203e4c51482d8156063c4168e091c0610840378d93025201b4061851905da0074876482d905a381c90fc0492499479e08585dd1bf120b61b483ef021637e424597c901ce1774701805b021637e4055818f025604a48a3850b05b638141e3835b105a45943e8881122d6073c971807702de6252868c48b07de487a117c10b1bf2122c25484af1c16383c936944f0bb261f4708422b9c12030c6fe822f1bf608ac70992670be6354470891e700dd08be13c805b01ce121cc3a8e13095212bc7058e0f00f60db41fb822f22d6459428683c6845f02ac0c78197034237e46fa810b21a23544bb3882f106245243cb9235045d08ae15080d5031e4eac1158d50a5af384c2548e0b095e383c03d805b01ce121c0f581f31bf637fc13b92bb0f5a1fa49bb52bba5764b5a98ace010de2632411281eb03e637ec3f98dfea57706840d198ba8f634bcc707848d01ce4efc6fd8037257612b470981f71c22104c374868780ca1e5c426868683ef07dc3d852bba576063ca1152f3831e12ac979828d2576508a979c4ab1c024bcc8fb83eaa5e71044073802f06ce0dbc1bb8e071c161224b678e130dda612a962c18f239a4aeea6780fd1bf2380c17a98b8a51300dc06c8064a4a3) (q (ReplayFast.packedGroup 6 0x354470080031c2207841178e0d004237f414686510f6108c670280e785be62ba010c22f1c1a039c70081e100c600840c78e03071e473c1188487095612942568dfb1c1e382c70981e300f6510c1439149079a22721c7ce03045e38340738e0103c2018c01080031c22010c6a88055031e37fc03c827f0fbe45d48a483c3071e035c24384ab0f5a383c1e6c863285237d21c7c083071e24ba1e1cdff00f2039c0218d5100aa0a441478e131c0a42c4a37438f8c8a192c35a423186023802117ce01031e000c70881e1093e08bc6fe8063239e37fc0f3841d09b243bc23e8e1325ca0084157977304920e3c3ec915704610e3e15798b31bf64d2c106869a845f0a34328942283c3230c0018e11045e078470480431aa20f0c70583c91c0e0fd470480031c22078411783c31c160f24703836908fa0e3c70943c9884652421e1ce09000608bc23e8e13093200841b682fb079220a48ab82b5055e0a2c1248dff03ce08c21c7c49922aa5d440f38dfb0f0a37fa17dc04307fe3542117c1e105f608bc6ff42fd85b621fc6fa42fb85f6382c7048e0d118608b401080431aa246f4414915703ce09fc87991e11c06384c8588231051e453217dce091c1a122c0218d5107f6039c0f0802100aa02ac0c78083239a37f41178dff056a4784701828f1c263814858989322ca45d41e688bf0a160a0616d82df311508be0c7810ba8be473a010c0211bfa18cc0018e1123c2384c31e8e0902160adc1178e0d25ca171c24f82af21de4b4a117c0031c22478470980211bfa18f4704863302160adc70580431aa20704703929b03c3035415a41c18962125401c840708aa0e3c306869482170fb40108dfd000638448f08e13050e063c031841d08323834703810b239e07046ff8e0f00f2038a0e0c0431aa218cc0e091f72f3d0706706818f3092173c2ee8280821712ac2528e0f1c1601ec071c4191c0e0fb40218d51270a146a010c28d00424a7c70640218c664f046ff818f0042384c1469423021638240218d511d8e12f47074021a5021b24c22400380863544055818f11aa000c31980211bfa4b149df80e31bf600dc0858e090c6a10047098065095212bc3c78e0b1c1e209cbb38e030a265304c56410b851a010c6a887b10785008600188d5031e18dc31c8e131c120a4490a40038006010c6a8805f1ae5000e0018e1311aa19b40218d51031e07040108dfd0cca042c85680d6804307040018e1311aa19b40218d510156063c8e680211c1241840f08e0d0942383c11781291ae508be0218d5105fa35ca0f0c0431aa2100446a80ab01ce07846fd918b03d61cfc9be8e0721a200e4418879731050086243828d11aa02ac0c788af09560f747068e0f045e00cc873821f004108be0218d51051a23540c788af1c1a104c37480e70d0d070646a80431aa2063c0e08dfd258a0a349df8dfb01c6078470488af0f623832071c0431aa202ac07182199ae645a46fc41e5a26208920f0c0431aa2100401b84870156063c97380651c161e3c25388271c1e0f34c659533315907060018e1311aa010c6a8818f050e042c06b90c7051e38140f08e09093207020f0c04320e23542085c28711aa010c6a8818f01aa121c08581c11c1222bc25584a51c1a383c70586e908264dc42d6819d0346079c6fb8e051bfe0c749cc81e31bf5070620087788217010c6a880ab031e35cc3e0882f2292496c094400391aa010c6a8818f0f560a4470680d701ce121c25684a9095e38247058e0f237a01ec41791652292000c97380371bf64efc0858dfc8007063c46a87ab1c1a010c6a884a91c1612b470491bd10621e5c417914922ca01ec2578e0f090e104c0738291021637f432d9883008635440558003007200dc7038dfb231607ac9be82db05f66292085c0431aa2063c9d482191c0a0b6c1aa404383ca18cc0858043097e3802021c10b03ca18cc0f08e090382384c0218e1111aa0174055818f045e3834251806901ae381c14d8297053a0fcc1b48dfd1bfe38143ef87e10ac620c46fa9269079508be08581e50c66078470481c11c26010c70888d500ba063c24583f90de21e9414d80d7095208bc705884706da5f8a085c1e50382384c2b38dfd0cb619540218e1101f2380407d8e0d0de2078470483f9091618cc0858df9031e629c6fa91e730fa211c42591650fee0f3483f850b316e38122b3c1e11c12010c3db8e1083cb078470480431c2207946fe85670f6f03e407d8e011c1a479c416456783c238240218e1103ca37f431c81c11c2623540858df900ba063c2b387a51c021eac14892e31c1a035c705848b07f212bc1b68e0f079242e484047a59bfa07840e08e130086384446a805d031e1e9406b84a3045638323d2c0431c22078470486390382384c0858df9052e0a746ff8e050fbe43dc83f456783c238240218e1103ca37f431c81c11c26235402e80ab031e12fc70086f11c1a128c03480d71c0e0a5c14e83f31bfe38143ef87e10ac620c46fa9269298912fe0f08e090382384c0218e1111aa042c6fc805d031e1eac14892e31c1a035c70580e709160fe4257836d1c1e0f242ec9165108e12ec94c8277809243220f2c1c11c26042c6fc829b2f1e4f04b6793b7317a37fc00d8dfb219201e40f08e0900b6010c70880d901f203ec7008e0d04ee092c245966c83c3010c70881c11c26) (ReplayFast.packedGroup 6 0x67c0d181951bea383c6fc851d0bca172a08ec0331c1601ec70980051c12127c0108003001a37f413c80431aa263240c783ed083a49441ab8e110fea485c155833f1c0900ce7098021000a3824001800d1bfa09e40218d51319200cc702811d2f3e0adc1f6841d1c2235ccc23851d0346383a08ec00d031e0014704806322b6000c1508e1300660a7c0218d51015618cc08e83db083a35cc098873f31a9047600680051c12000c70980331c0a00846fe827900863544c6490df0a1600246fa851d1c1e068c08e8e11082a611a08ec0331c0a001470490df0042000cc64800d1bfa09e428580091bea14641bb849f21da02d6055818f02520bb47014033800a382424f802100c6010c6a88003001a37f40c79387242e37fc708841d056e18cc1e487df1c0e454401c878f08165d72010c0431aa235cc0028e0900c6010c6a88003001a37f4055818f025204ac16d85190a3a383c246849b092638347098e0b08fa1e441bb915b082a0a5c6ff91d122a21e3cbae92e10066381cb6a94a90b8d0016055818f000a02d401040e385b602ac0c7811d315d00160068dfd000a383401b80431aa2000c13c98c907fe1de2010c0b724d2008201bc63d006d008605b805f01c612440108e0a81c700147068003001a37f413c98c9079e1a1401bc63908fa384a010c0051c1a010c6a8818f22b60ffc0028e0d000600346fe827900863544c6494e31c2611f414b86391bfe1f7c3f0915110621e3c1e580072eb900161e08003001a37f413c80431aa263240c7926704560fec2458e130ef218cc0108dff01020a5c06b805f1bea00dc467805522d646e43d49175000a047c10a4037833e038c7024021801a37f40218d51000609e424598c907f61de431992671c260f0411581e70042381414e803701c637d494b807f010637dc705836d24a21f9c41b8235029610fa071c1a10d0500de0068dfd03ce01e424580431aa20fec001827931920154055818f22d61ea48ba850b042a047c10e4021801a37f40f380790916010c6a883fb000609e4c6480550156063c010916b0f5245d428582810429008624580431aa20fec001800d1bfa09e4055818f033e37d401082150fc245443c7975d000e04ac28592ac8043067c17e400d800663240218d51004209d414d82931c2637fc0fb8e0d091e1bb40068e0907f600dc6fd883301c618cc36d40e38086354400198c900420a4c6ff81f71c1a003470483fb006e37ec8be8e02801b00340fb8e0d00420a6c70980d500863544071976f0ca2381c15b81c11c15038e00680210536384c00181f71c1a1bb40218d511c22104c57c400d80420a6c709800303ee3834376848f052637fc03c82991c0a09d406380613192010c6a880ab031e0fb401b8dfb03d6003470480e31c22086470792f30c660f6c11081311bea067c3da42198086354402a80ab03466334434803310861592006c00d0c66532c0218d5123862192006c5f3001a3842071c0431aa2194407192f31c1d07de010800303ee0fb41498dff00f20a64702829b1c2609d4c6480431aa208643758e11083a108c7048e0709320da401c806523721e3c0d1819b032a209c10d8e0f1bee37e41e38e0b0bca142c352421984ea0a6c70982931bfe0a6470280d500863544055822f05521fc483f8218855301e4c6480431aa201540c787e3104221a4c4b81a3033637e41a18e0f1bee17942e4823528f2155400894f11c1508be14d8e13052637fc14c8e050086354424c8495093638247058e0f083a105c7088e0725c21e3c3ca87f720fe37e42f2927b02de1eeca3c8df6806f00dc032878f0fc64dda0fbc021052637fc14d8e13000663240fb8e110dd608bc3f98dfa845f000c010829b1c2607dc70886eb0086354403080ab03d608bcbbb8e07081a2be2117c1eb0006010c6a8802105260a6c13a80d5018e01840558e0b0f724b84703804f00620dd435a41f780420a4c14d81f71c12194495382b706f61ad20fbc0210536384c11781f701aa000c0218d51055237ec17d8eaa85531894a6596050d2d08be0218d511c0e0fd40fb8021052637fc00182a1045e532cc5f8dfa845f010c6a88e0707ea00e4010829b1c2612641498dff00f20a647028275000663240218d51310a46e20fbc0210536384c24c829301aa000cc6480431aa218cc32381f71c160f24703803906d20fd48ed41f7886e1ad20f0c2d126f90086030818f004238348ad8e0b03ee078470441f780423834030818f093e035c01488d51c22194420e92a683c3008470680610006010c6a8818f03c2383c25080d711aa11f470981f707da3aac6fd91ab276d07de0218d5107fe24320f0c0431aa20ffc248807b0042383403080033192010c6a881e108fa384c13e92bb0efe46e43198037276e37ea0f0c003008635440c788d501ae128c709863504fa4e1487c402180c2000c150818f0042384446a80d7262a010c6a88e110826000c37881e11c120f6457c41e1800617cc36e8e128043000c0108e0903c218cc3268e1304fa0036376800d3192010c6a898630066001c01c80371152381c6fd882f0c4a07ac3fb821304920aa2006c6ed0916010c6a883fb31921e3c3cb8827109a00320f0c0211c12000c15080431aa2063c9db8dfb006e618c3ca87f7311e089496b9422804319440fb8651031e12b4a1140038086))) (q (ReplayFast.packedGroup 6 0x44a4462880510aa597418a47b58f6a27ec19589f88f6b0cc41968a208f670cd41998b6e82d705940b581b10add114e6f084531bbd1e967118f508f3f1e7c3d28b048f63021470a8f1b04a23c923d6d2af07c51ea6060927e8f4f00ac01795df26360eea3d2d3bb0f3e0e1457a479fa7264eea052c0f101491e5e02692628f2b42cc2168791893a11323c7c04b03151e1605d80c503b51dfe24f852a8ef308f416794dd2ab51a9615f971d2ccd1a1e988820d045d1a16162812c8d074abc1f34605841a17ce3b396db21fd16ce92287528b5b13d427990a88b575b7438d4567978a2f622b2c6b304e212a4a1745638ac619bc33b8af48ac72bdc33e8b38898319cc59d4043808634b4260867f0cf234aa260cd2d098234ba28dc6c728f513063068d2d1a6112fe0178247052e523225ec67b23a5126601580190425125e023806c892b1b2411e82708923084499c4487a79618b223ec38b1b0510fe2fd868b2be910f63b284848877070c1af881f087316343b0440d899251da1f9c60507be19821eec58d0d761e0a1e7c2eb043e5b7c9be43cd87b6515a1e5c20b26710f26199832b14550f1e15197f48787162c528438f9b320e3c2a5855119d90f062a58cfa8497020c253939e816b02d473a8e53049639b21c7cd99071e344a1cdc4c903bd0e3e6cc854519e50dd679e8ee3026a37321abc35720d61bac813436999aa1afc69143578dd21bb481443438da61a82194c1a52fdd0bfe163952285fb0bf475381431b1d0bf609e81371aed0bee388871906090b7eb6786ae85573d8c6f981351e010aa636784d485271ae433785f90de6224c308428380c2000a140c2c52675093e19a86c32add08d619a86c3010e1634ab8423187425f7a117c6cd0c5d08ae38787112209089e368975e843b138cb31421b8d365c2a10cc6c5048a502494242158e261c44bf381f785ae0e0cba141c1a3b206120d0c73f0619063e198958482a30064af0414f8d9208f4359414b85e60d52098d58f26710476223928e81cf0814acb40e584160b5a071c03120fa0e6cbf340b98d9e5afa05bc48d034621a2045c29d2745001e24680e108a6155c0a787c30f7e20e43cf8439000e022a05ac0b52012093c7f240b584a209347f040ab8eca0632032c1af2e45010e65b8cb9197632f201bc6e109521aca019c07d01325c82010c44300271b1c96f400f88d64ef2001c1eb26f9000605b80030086354400080fd10bd00060218d51000210440098e0c8003483c0008e090a3a383c0218d511c02003c6fe800301b2494442380131c1a12342ea84bb098248a4c3e92990dda381c7088e0b1c26038c32585b28027010c6a8800301fe217a000ce01001e37f413c920f0a1600043c7882722a20bec0098037042e00441e54013a41e142c000878f104e0bec700800f1bfa09e4021800322a202ac706810309160f1c008821505b64832000c0ab031e04a40218d511c02003c6fe920f0a16000c06c80bd017602ac16d87410002383c28b83ff251201946fd8039016a43849be8e06800309e40218d510006125c00081971bf23c841fb986305fe001c95687e08003000c06c80431aa201541e780371c1a0fec000400f8156063c2d5812880031ea40009862801b14e42a18c648007010c6a88d730006483a002c36f07c5000e0018e050086004a001c003000a38240cf81a30505000e0198e0d004200147048063000600346fe827900863544c6480ab031e02e46ff800f1c0e00e420380e323721e3c03d800b22a2382c10a84a505b64e1c118400f817237fc04080331c1a00840028e0900c6000c0068dfd04f2010c6a898c900aa063c1b7800f22d601ec70584a5270e035c70282971c26039431987b322960fb486f40e5800a382403d8e0b094a00346fe929b125a18dc708400f817237fc04080331c1a001470480630006063c073800f07ca4e1c06b83e31c0a0a5c3d9400fa2ea010c6a8805500066324010800d1bfa09e40028e09094a382c03d87a70f7a035405c8dff031e04747028355262e0b6c187831d042a37dc00780e502a1047600282271c1102e60198e0d004200147048003001a37f413c80431aa2632402a818f00f2079c7b593b922d618cc3f4879301c6381c1b780e728720f9470980d5017208d419d922b1c09039e0218d51000600346fe83ed24a1038e01c8407310500ce01080051c12018c001800d1bfa09e40218d51319201540c7849f006611f446a80d7052e37fc03c80e322d63dac3c9863325c2171c70340e3806600147048063093e063c23e88d501ae0a740984033800a382424f8063001a37f40c780e702624e1c6ff8033106e45d407191d0806704740028e09093e052c31983e506ce00cc705802123ae10ea0a5c0331c160014704849f031e018c08e80e702624e1c6ff800d1bfa079c010800304f202ac3ef87d922ae20d411a830f09aa113c21e855502962202073c0331c1601ec0028e09093e00840318003001a37f413c98c9031e06847b580e706510686001800d1bfa09e4c6480331c1601ec0218d510042384c0028e09093e0d5c0d08e110c6645b2073c021000600346fe8279319202ac0c7914505b6039a0d0c0331c1601ec70980051c12127c0108003001a37f413c80431aa2632402a818f0c6e485c702813125e2451419e87f1055504c6702849f031e) (q (ReplayFast.packedGroup 6 0x3c5c7ae8f4b00f648bc8f150f9808e196c87c97af29965d7cc0091f2a1f307ac023903da3c247da32dc371008e01740f596fb0106106cb67829b0cb6534cb6a90f9074651448f291f29eaf3d5c8ed903ca3ef5eac11251e7827647bc09b8ecca3cb4edc39f804703d6017415f90c900ce02ec13783732e661b3c83e83bca3c3106c39f9430a3bf144409051db85ea5eb27cbcfdb1f9e18f47cb51558d1e45528ecc58f0eea13b439c85b523af43dc29351d18bea06ac2f651c38bfa46f6879883288f311e497551b9829e12a498251ab8b0a56427b4cc251a5234642978d069e0f1b24305823b0d5d064e78381990326067c7b44f079e0e06440cd8f0c9e0f3c1c78149039206371a8c6c23d2285417e82f8a650b0e33728c5c71d231943e625496cf271613d4b99501589ea045a1a3c42131421944017834701820892708ce1125d24b0a805c08129b5036e06d94e29e7b02fc06984d89da743e486a4e798bae17547e94dcd8b1a1624526477d89da149a077c44901dd0dd6247951886cf3b4c0004265869e572c9ad40ef8b1e16dc2b940dd9dc646e4b7f837525aa3e04084807710ca0b6416a93c5058a03bc80a82652732462c73c900b1ff2079c02c80dd236e04a206ec03b058a017c124820b2dba0d9c3be879d01ba46aa077c2d5058a0dd443280ef206206cc09440ef85aa0b1416c88651dc646e4b7f837525aa3e046e680ef1cf205d4044900b2f524e5a6e6c2d5058a0b6443283751dc6082c09480bf034e43246e6437585b23cf48f7837481df46e402580ef013d3cf67718f3d02663ed28dccee323863ed48dc81331e7946e68dc91c32dfe019c8de8184a39f06140c685952df94736b7f8865069d470e8e191b881df3b8c07880ef1b9b3ed409f8dcca37337348dc8374a38747bc16c51b985aa0b1443291b91dc546f6a23816ca37304fc8d5c129034e3ed28cbc50b2b9a14ec6584e6780f201d47335191847a5d7a45dc333117545de8bb93a6994b5734652854f1a2545f6286850f1e851dee240877b08f52ee68be8ce50d862ee28bec6c10d7e2e4a8b6c6c10d7e2a5a417c4b1105d45ae2238012a2d353241d18698a2cb1cb42d38770a2bb1c7c35c9778a11f08b418b4315900a215418a870b211d44368869318a2b71ae445748038672200a8abd709253d45561d18e00a2a30dbcb7947b786761eda8a6d6d50062182ca0f514b802e5f428a4c33b22414516254844ca26335e409e8ea8a24704ec6b4512186be46448c45105824a045a87fca210b02307287cd6f3290143de2f881a7216143ce36f92dea19b107486647b7829216043db50d1a1665be429450c7867a448a85fd0bf23c9124e03b85570926591285fc33b0682284a85cc4e526c942c6bee81d50be142b6322929aa12b06ecb3b507f8b0e55a2838c33923511c1619d88b322e245cc3828df2985f30bc2c38a24a0bf16142c68a88a0530ad413550278392559a804c1cd2de13f960e496f09fc33b34ba58f168dd31ba47d286eb1fa91ba637886e91f553dae81890130dda40da7b1c717059657ea7a8cb050d722c22646cc8d1986153c6454c8d8a9215146464f2586b604cc7a34f21839a070c5164f1b8b46046c44f4f019dc23eb40998f389d8f1aac38d42e985d20d3a0b5c16b0ae93aae1a091849d4f0d0488e4ea38d7a57da260c677098139d61fc98329ca71cecbd344db8d72136a724c1ab2525385624791de9beb1c546fa408983360222709c4512af93846245926a9c1f1b3c88943f38e7a0fca706c25f2241382e2ce96608883163c22042418c0e090201ac0352fc9382624e93569c0f1434bb64e058eea544a701c591261d380636292849bff01d4bdc416d835a05b26fec0f5301537ee15f961e8b7f13b42df46f78d7a1bda6fcc3772a4121ce35f88729bef1cdca8a4df589e657ba6f9c32b2e21326e4168c9a88b7161422d4ddf859256a2653c3790a0d327664e85a9194d36662ea90309b1f1ab435984ad29b1360e026837108d60ee26bbc49d292135ce0d793869aa335441ff83f707e237826a8cd510816100c6f34d51a0be10446ee4d338b2e34c63ba85ec9a5b166436584c9074611ea67dd18f0c3133ce19c8bd899db16a44544cbb8b520d048b84cb98da620ba65bc7372a56515ca41829b29a5325e21a9231086532463689504915307244544c65a5a214a25ecc2bb0e692946bdf8502932f3a8c3a3492f8e7a0f6ca9f48cf8da6474a461c1c32de122fe38e94fe91630cd435e8782915f0ccc3c148a9a9d6518cab3489d89ce563c91b4893afba13542f648839c92371a100c1e304a200f410048818e7a14a243fc5bf0892035c2e0c5c12dd5218e19a80870b1a425412c485f8b2a0574af0484d8e3e1c8464b484b8e725fb438d48398d86604a419c6b30d5a20c614b86e0905f4fec37942938da60a4a416c5530fcb14fc2a58c908f6358a4b138c950a7a33b2183c0790fc90a663d88e151c2d0796182830705320792413d7af25fa0c9c14c81af06a920461a790128fef0c2c95047f385a61c4c3aa47f1aa2221aa3f4c74f0ed11f9e38c84e909d642a416b47e38bf211f23f0c2bf2ded1f7e36290fe8fbb151454c47db89da4c823e9c5f70e024fcc35747c3823a1c5497647c1867646123dfc58922e11ef607e81d48f770e8cbf447b9b0aa504c092938e8f6f) (ReplayFast.packedGroup 6 0xbf43a7830b11ee033405e82b5120a032c00f80150046075446880a1231a23fc0b2834d0672391a011c6c9019e02f4bda84d72566008a48acf3b00a62454485868f1271245679d89392da2018c02e8431074e0e8c21980bd019e135cbc489150a6a24627a2d05d200a18e482b4f3b80a6242ca2f8727126619d43a388ad103e3d0c79d88f3041a1f7c1d3854b12293cee79d89249e87241402f805d054635d4a474f3b9266014c4859563114a21b42fc867128e60e0c30687450c66018c02e8693086105c60b88f489e6f027436782729e5f1afc2fc90e29e330b04b3242fd80be017417e4f17a1225f9a78ac7370ea93c46bfe92fc9e1f165c2f64f058b025de2781c51b0e2a4c82648c06300c2521caa8866d19213be62fc866f0c213bde12283269dc708f499383250e2e0b1c0db8ebba2c64c12758c71f27b13a7e27390829ceb1c6c18f81f89a07340c6f8974d20d1393638b87130e32199cb1590609c6f013c9634e238d5a1acc14b81f89a0752dc73a8dea99eb1b2c1d6859d26c131f686f932498e70e8cc0e4a798d1e0e9c3a887630eca4d82536c6bb27fd296630081eb0c5526e653d85af14ed220603f950290932124b4094b1167521265a194af15f51f467eb85dd20d51e9625297ed21bd196e00184968cab3804bfe46478ad60bfa2e2c07500f638da17fc2ff09130c8489b4465950616bc53c4463829258fa1e7c7410a52520438c819886db0ccc4f9436b98e616bc63e43478e3e1c8468142f98e8a0e3a13dc2a313b5073e2cb85088333581cb9c41938a22143c81241718a1e1444829412188c61192083c50d1e75041638d80d989ea13cc01840898a862c5a001cee32f5a011c86480c1276e590c06c8047219203049db80fb0176000c0f5805d011210ac1ea836b0061022602e8047219202ec06093b72f5a022417591ef01b21cfc07d80bf000607ac215865707aa0f6c01885ab202a41f41c790870bdd0366bd6808905d6011c86480c1276e1cfc07d80c3017e02ec03391ef000607ac02e83470c8e193406c871b20fa04143b187670bea0e3c29584ed0b91041639f871b20fa4b7c1be8031202a5b24b7c81df071d036639f80d9005a04542d540d98062593cb8e84f309d2059c96e838e80b7388c3d2805b1c41022643297ac80b7115c7ad403b8d9e0e6a001d7ad057e0b542138f1711aa011c86480c1276e3b8c04481212f5a1cfc02e82bf083647b400180d9018602fc03391ef00d20fb48a981070332016c01d8105313a5cca082c107296a0f3c8f991f904c2435c4dc85c480b7109c78b88d5008e432406093b72f5a1cfc02e841b23da019c32d9451079d00ee8a9805b1e923aa47868f431e8a38748be803b02ee51c202dc5ef22a604141b69733022a13d40c982f900b6073c70c8f331e5e3c140b88ea4839f17740e781411d61073e1ad908110921f440e78e9f19e9016e7848f0f1e223c54781827b00b6616c286849286db17bc185836d0dd23da20ccc05d008e106c2138f1711aa432406093b72f5a3b8c0619153020e022409081eb057e47b405f806723de01a41f6823120fa4d24a5d9733271617140cc836d1e321dac78a436d86da3cdc3b58f3286db1bc41ad8ae6833306647a48f4d1e1a3ca47a18f4520b2065c13e836c8243011c86480c1276e180c2138047219203049db8f1700ba2354bd682bf0e7e000c8f7871b2d9213ac27a812100d2011c86496730bde109c867838e82e72a2c2a58a6c8243109c78b97ad008e4324060805d11aa0afc9db873f00060484b64871b022a13d403480472192454c8f780671c8e0614b3985ef20b227b2090c05d008e109c20d8f1711aa432406093b72f5a1cfc15f833706e61224a288003020a046c083819f05b6019c8f783ed0112195408a84f52ce604840b9813700023aec77b80071df1048609b819f0a2204ec090465591aa61aa090c1211d911226bd6804721920cdc06093b70e7e109c78b88d500ba0afc001841b23da019c08d83cf060a0c2cb9984f509d6041c8f780692ce617bc1c743cf8e7e4184a5a8661000647cc38a93e90a0609bc36791f886db016c03d91a106da01ec79b8e190c6a459a17dca5914ce14cc52d42f98de23c143788f331d4a3c2470c8f2f02e305c4003429b867a0ccc8d441998916123c244906481130a6c20d806907da47bc8f697ad00ce0b6c39f86551dc63d2c0cc81330111041e39f888129020f3c17d40898326041c7b68fcd1f4a39347e081750a2202240908f9b28a23f420ccc3ed08363c5c14d865500d247bc8f688d51dc63d2c08397ad0e7e0b6c02e82f90006045c38a86610cb604cc7b68fcd1fa206648ef4f4b82823c4a771d7ad23b6219232ad1ef00d23b2c09d8eaf23b63b8a14dc0690536195475791ef02763b2a32ac655053601a48f781371e253c965a18aa705462ba232ac29b1e2e2354034804700ba5eb48f68f57219203049db873f1e4a195415f8f4a9e4b3c9437581331ec13d5e03481331e613d2e38d811500053c9643291531e4a2b9a14dc41b03d6476c14d4f1780d2479c78b8f4b1ebd0a6e43282d50446532c14d90609e9701a48ed90449e2f479c7a5829b29a647bc43291db1d66050478b4f4b808e07ac81e91ed21f20fb420d91e71eae532c7a5841b20c20b527a5d4cb0c6607ac1118275227a122c02d91ef23b6)))) (q (q (ReplayFast.packedGroup 6 0x166c3018cfb07162de436380130d5e10dc221824325ea3d84b1b495f85820f2c99381591e85245678c935b036e24521acd25117e22fb45f98bd30d720d645f38bd3142a0ccc8c488bf11562fac6f6858d0f1204c45f2895f16923a8c36886d324a9257e4af8bef23a6605c19b90d897cf28541998bf10d72497c5f3435997da2fcc5f89251246a4d245f486b906b21c9416082d7117e07fc2bf909917ca0e0c8b38800a46b494491a82c12cae326a940c15d05823c6441781b726b548d69288bf117da2fcc35c923506b31c945e9833116922fbc1ac899697df1b44369975917dd0c5619783412e82169c0a48315118942568d4909522e149fe2da877c993f112c3564c9d993a169c2d78c9ea4f7459ca5d452589da4d8cb6b92cd0a5614941ef82b6a4db02742d08188a4d7047c15d83410e6a1ff444f88050b465d8c0a394aaa4d305242c093eca4cf167c8b38502a4cb1ddc85251e5a3ca02742285235a46a22fa92fc58b117d324e3688c92a4b720148bf97d50f87051c11687c2a4ab2fbc8b58be4992731248b58c54949b1ae445f43c38786324c5265251977e0d3c424869b249b0c3481a52458546591a91acbe70afa2fa277fceff2f8632d2649c58b0b02324a60ac6dd0dbe035a5dfcbbf17a62efc1a08c14a45f1b74a1984a525bd3ac675892dea45712ac3d65229809e3d5a429c8530abd485e7ab850297d728542c38bea9bdb28542c08be88a0f141c01184eb09d2288e10582050061190e5118ded18290c0e3268643060548560d3812e9acf030c06981d488a3167c9a4850309d61eaa1adc35b1ace114422b8d648f571eac0c551e58b3e4d24281850909d613a41dc91e5009a1eaa2efd0f905ad16962d285de81c7167c04e818b02b24f8c1e59339040a038a907c2051ead482616b81ff0c3248161c18508a3ef167c06695d32976013ca0d51e786720734a268bd8a3cb57f41dc51e384da4a5413851e1ae0a5e928efd2cd2f49476e1579016a343114c1845197835e57528b3c7192c9945660b384992671005600a9782a01700548054881802a22021e7c015079d041600a810481b3005406c4199802a06628a6c0152299099600a82649b1f00546c74f63802a3d8a3f3c0150fcd21fe00a887e9ae700546b94219802a0862302c0150c0916b600a85ac8d0f0054343424b802a092a3d3c0150f4d454e00a94a6a2270054b3447b9802a1ee22f9c0150be516ae00a85aa8d4b00543524033802a00ca87cc01526f9078600a81e0a1c70054bbb408b802a022a071c01501c5436600a981897c700545f150a9802a5742848c0152621422e00a951ea10f0054aec5081802a456283ec015274141ae00a97208b7f00542df5069802a5ba2832c0152df537ee00a8dfaa0c30054b87505d802a5b9a3f0c0150fc1415e00a96c6a0a70054b6e5045802a5b6a81ec0152cdd409600a96caa02b0054b6a44cb802a132a802c0152b953f4600a931a9f370054a044f97802a50627b4c01527493d9600a92ee9ec300549854f5d802a43627adc0152151035e00a80d69eb300548454031802a00c27abc01520f933f600a8cfc9e970ccc0e183649e93026c138443b866610ea7a1c65926093cee18696fe9e4760d451b833516c93bfe36086b917093ac686f866a9bdb0cac1978a369497162c2c48a4a9ac70bc4bc64ca5a58215ca648c015013a4dbca3b950722b2062a1e1c57d07853166367809d04e12fce5f8867b17e5270e62b867b18b126f6395918a932302740c548bb838622ea4bfc32b1d6125a607a84d492c3012c99c4939ae12467a499c4af240124ae3638447023a1ac4301925c924b4c84a708715124924562ca8914924b164c223811d1dfe15ca490c1ff2671246600a80d92f0200c248ad33905820574a70878f264e5782485c71b0cb3005432c490595f223fe1518a94905f0f2c41748f7a91e588475148f3a32e3292113c22d044d23463639112905f0054a6f931f047203623d5d7250319156600a86c9231a08f40a786b10e2e610c3d540fd81fa53e2229d8b502550d6e2298d62850f1d5438982d481b70a1c06d42fd841a1b34a0042e78d725f6a14cc6bf2e8d068622885588047008c16b40cf85ae1c64bf340cd85ae1c6428140cb8d921aba05ec2d70e3252ea031cda7027a3c22030cd59027a0a6202fd1090e2252ea02ec2c126b5014e2aa844c80471c6428340158046014c00a892b00ba24e4346890a80bb0054011866d0a7e017448c806300be3d64a4085a319210176482806100be270c7ac85a30f1a0cdc4c8833b12d226f44bf402380460bf4a3480cd00c6018433280cf03424952011c92b002b2454492801500460d6c02e80cd0c66033c37080cb017a1cec49991090da619bc0ee8fda80bb0d6c00a8023019a18cc06786e100ba19bc499405d819602f4031806100be3e5c0ee978905ce0174791863d1ec9017606680cb06aa017409e851112c2376a173c06300c2017c02e8deb027a0b9a1adc0cd017a0ad400a890500c6017c02e96d1126635d4219872d0da619bc35c835b105d008e79d8938802b3cec00a8938803f362409b8d6c802b5b44336891505fa032c05e874f124a17e400f88f3002a429c0ea93fd1241007e49986b9019a02f415a890500c6017c02e83311bda3d0c6ba8899102e12c4436842d070651ca00ad6d1122a) (q (ReplayFast.packedGroup 6 0xf7c9775399aa92414a9c9c2a323294e3e1d48f5729754926218924908554e1e4f38335153130865328335172128be9c38a2f066630829c3c32b065e290a9c2cd110b0a333a968c0cf2fce0844968538182ba4d6a9bec1151eb633f6017837919f94dde2cc86cb0ed14dd62c08c0aa6e7585454c443f842210fa9b8d6ab0e35328e27685b52ae90beea5e82fb0b1a16046604bf397e6328c4f253618af6297a651c57f13d52fce2c6858116012dce5b9982917e50beea5e8ca305f54d5e4f7858d160949a619792689a2b000c55e4d019a0214cc68a533f92063ce2997c1af22c54c6e97e984306a94c563a2830ca623531c97e92e582aa090c06b408f8416023c13943bd886610d41ea83bc995f058465785730e325c52657c1610ae90bf618682fc94df4b945374c0f86822b2a537ccaf14dd2dcec148a70948b4a5c4f0833113b5282e5b98a0b066229125b9c333066a2dca5ffcc0f0a862ffa987cf1726170b54979c3a9072e414a978c5c109da5a9cad652ef89de5a3a974c7192dc54b9e82982d48bb71d7c2ed51aba3562c0c2c389e4a5cb162c2c48a60a5c70b0c16b52e1abe233f2944c73d07b652043334089a512162c04443cd8e7a0f3294cd299307e2c4296bc9f10b1a2c1a969ca8d0b1a33826e6cdcd04d94b461048f56a59f167cb8d80cd0a0613ac7ad52cb8a7e2bba962c8b3210a53ac19e85d7235149e6367927891f723ec532857f150123ee2c6858119a9101647d94851bba10146f352c18b1a16045fb52bb8e4a1dba5fecbfd0afe2fd294cc58b0b0627b294bc33506662a4a0b5c58f02d5483e2c48b04a2cf11c41da4e4d97ce4d4c0c64cf59c9a0f7c8294c6f873a6072146d3c105192f9e025818c8fcb0e7c90747978cda33d2001cbe700061f943cb932f0c591e5e00187e527ca2f9c2fd88d50cda1b1470096b32e6a1e5c10f920e8fcb1f942a592988fcb1f943628be68fcb2f9c3369483041208443f28c6f22ce4a5a3f2cbe70cda520c46a85fb0fc24ab434087e4a55b2c5c2998b22a5332c5433a8b16a52f152c29f8b0ca527152c2a98aeca5132bf42c689e6811316244f24003800618b45f3808924bf0e9c92a40898006022291ac6cd2d8102260448675078102260448b34851b0894146826ca19b19b4a6446798182035426b462d8c5a1d1445b462d8d0219e459f400397ce19b491a8003074e3802001cbe7219a48d417c85fb0e7e235433683db28ae087c00191671f35000e001862ca46b48d4ae652558cda380291acbe70e8a17ec46a87e12d85483e2fd83b318ad43365f387450d8a4332904c49f094652d2866d2090bf61cfc33686292d6643341d59457043e31bc8b3838ea41317ec33684d10d9660742378ebca3ab16042c68cd2a2cf17f4b644ca98a8614cc66542dfa7820b7a637c8d50cda3e6c848862898d331a42c1858515f931a66548b10801b0034637853318d14366a80912b2191380e0e18a869bdb06bc8ea4dcdaad609ba0edc0c301a6076a504c3310666282265ac54b0a7e33ba5f9c58914c5261e35f89868f6b1ed45f9832f066a2d5a659c02f003a084a657c58d1989170627685c0995715f42c48b009953160c2c48b02994715fc5354c99817e5892649c0e5241d28a61998a289923139c38d4c8b8752141262bcf5717c531561d485088007000c2174c5386920d2c06b4c51ae0a531a627c2bf05e20b52625ca290b5e28aa3cbc73f2b6e5cb4274836f26c911ee23d879709012fce19987b497db127c3d64be797da2f9c33d8bf30a9631269f28b1697e72f9c33d8bef8aa22cd25f6cbe70cf62fae29f8b2297d33d6421a4be794ae2e0e5c193e50a962c4a1e7c125079d2f961ca847a90c71b0c4314bd38a7e34525c2c5810439118e2c084628f6f0ccc3db4b838a7e2c7a5c0c2c706465c141844b7d843e5cb25bcc60317c52d9606c86a494af15445984a5586665f6a529c4ef2225292e2cf9208946f0cdc3e94a159496373464549c38b423242457c6ef0dc656d21acca1524a20d6462989c318ae1ae451b8dbf0e3a462445288af1e462d9445f97db302616342c08c4b18a23124627813114a60cdc97e8245302e42a2529d189114642148e993a7192522be5c1833725fd0d66424925106b228545299189115a207c4578a5713fb070cab348afa31222b440f833d0f1a168c8e986d1114e229438e86b90da622bc3af85792c8e0a8c5c08a552aca380c5be89fd0b1a111c5bc4b7d826236fc7a14a5594aa27f42c08b7c94ab29542c0975919512e063af983714aa5f6c57648af9d7222bc4fe8a55aeb22952529ccb514a60ccc424833d2312474c45686d10da6207c65996472eb20a8c5c04b83a312228c84291d3274e1b44bac8c54942b49441608a15122b057448a4a15909249441608a1505ae07fc57a83590e562e0c5c28c56970749441608a1505ae07fc57a83590e562e0c6558b85a1320e0c8b397e697074624451908529d60cf4ba085af170632bc9c68ca2970707fc395909916f70e0cae94a159092494457a8359142a152c6254a15a312228c8428dbf2a7a1b4450a8cab193215f44af8eff170a0cc445f4a1591464214a9e86d1115a207c81c8a1519525d645be83312489285619e88a3210a40e435c953d0da2229442a886d1b7e5d0450a89bd0afa2bb250ac2c10662257c5bd8b7f1706) (ReplayFast.packedGroup 6 0xcec5ea4faf83b654c2506c6b90d822832241d55509051a7632c869d010251a27a9cf5301b215c26d4d05b0f550fd66d483f51f5d439e09b8f38a0b7028c05f9136a09f0e54363844509923bf2800c15d0b2a13cc22585749a5f0354aa54ce589de55fa60dc6370c6a40025ebcce517ae34ba5e2ce8320b6115c827469d8cb21a9c34e80c721cd159e2b38341178a306a837c5f90c2933161998a0e97332e6435f86c1170d0f461bb83d110652f5e35c86bf19d12e665cc86c3198928eea158a3a935300b4a6c495597ae0cec19e8bc2928f26a44aa8946991f41bc64755138eca1d52a88c58f2ac9541e26486c703bd540e19a8331149153fe0e281c3190953e635c88c099cb1aec35c8ce4a9eb3d5c9d253f58e2a4fd47ab54f18eea1d521fac3f51f6133462c38cd0a9db0b0482984bf29d953be38f9556a88f511c6d44fc79f3e3f1c3768fc0a9db1c5ca629052a9c733742a18cc8a9b7091ca4154d9889605aaa67c4ad236532e63968cb8a1cf1824a3490e70dc15316222928e99c7129c3584bb7abb615c25c7cbb70d7a1aec35c8b8e976f53145db86c319c5531635f86c11721530635b9482a97f14fc2a88ccaa5d31c4c20e92e8a96f4abc29454b585b2082c9734c95ac963252a58c2c5025152269388d52a89f189434b51538e7a454c335543d89421352949d29315f5444e88996fc82134cec10687172fe1001e0848006a1e317d42f785bd28793f86027945c9f9f0dbc8784eb39fa60fec7e744159fc204fc09c8eb28807100c20a8409081e3782a24c5fd0d8a363a77ad449291235c26b4d44f1685354e3018a5282ef36246b481771aa5294e4468a5300613bce9c5883288ab115477a8ef2a0c7180caca4403a0c6102c2018df0a0c7378c20890629ab302d420a8d58a95f5a5c2a48b9c998700b41dd45f38be6330aa54c8ab23113f2e7e584b309722c227e5cb35096a2c0a7aacfcb1bc604e47aa5229a94e0ed48a59239019a48a42814cb18b522bca647ccbd191e12dc65854a78b3e16841da54a3ae96366a02bc0570cd5525e57d855115e5524619a88bea90f3d5c28247e78fce4de2a42c35915f5515626887d691e723ccae69454a0cb1f7c8329256a90700dc357547b818620ca628cd6318a151ce577853515d951c614b8246a8df51a485a80370c12439aa34c6af0d62020c32c54639e2a1a52a2fc25f064d511ea238fb48b9b163c2e6545dacbe0eea8dacdbf058204120ebd1b503ad340e95790e70f5910162028d029ae351246b84fc9894217c26e8cfc91ba14b8638a871125c1008eb838022a8ab153c29e8d12a8a7125c16c545185ae1c64282544f8cee2d02a26c4b319d1511e2038faea09703fc26b503fa07e3ffc31c904a81bb134406e544599f21604539487790ee1d1aa21d1d514c550c62c2857f0b1a29ea9ecd3d90b1a15fc50253d993fe16045c54a2ba7b216342bf8a2aa7b330b42c08a24947350c462f85811471319e4f5857d13cd28ee51d858118cd297e2c0857f14bd4b064f68581164d301e9bd915317c52ff69608a170afe286a5a3d67f17f9287650e8581180d284650893d893ef27dc5a3543b86824e9a9ebc08100fa4f5aa19c163064d50ae2c5942aa86316342bf8a3ea85f1c5c16282c30c5e0e741d8803084cb41ac132803099875c6c01183b3204932fe6618539197d50ae2be8a3ea84f160463c5423840a4092302c60527a60834343933b2e360ecc8294fd198de3d6c7e8541b839e4e3c10280bc8cd31b2c33497e8845f3e6c1175419875a5f7a933c74524cd504e1988a06a81308341d386869c6f2a1471b5401a0a60b4a9ffc1c516dd4fce2fd9594a7db070c52341bf837e0d8a9f4c4972d853c5e9b78f3701fa3162542cf1727ce0e7c54253c7873e414a132c159232e099289ed13d2f5e4bf29dfd47720ca02e271bc2d91c6e3c5a9ccc4b917194d8638992e89ecb1ea47b24c7f825e0efcbd14a1186660cac50849f786660cc44fb4a89a6c22972523ca47039a2a22343d40f0d0e08bc38b80e49487290c0e1954d18fd329e65383e6a61f1c649cc43598e8a0d624afcdbf12bd479e19591e6905f3d4c4174285804e0a127e8cc6f1fa14b469df92cfa7ce4b42942c68b2bd942a69f3930e879b1a2c1e65087a7ce4b3a77cc6b91df103362cf80cc84571a3c1154e4981fe3922637c5ff18dd171603b85c4868f1c741a34e0b89d2382a2b2c5650d5d0d862c38360849f1634127437584fa0dd26fdc7151bf532de3448cb690ff13b443f47a78d964a1210cc08104310a1600d87a680130a140044007833a001a682d5cf215103ce36480f2996b32d4682505d8d925a8a3f3d3f10fcd18169e986048d0f4f4c3434c19ab9e421a542d05d05b1290e52181cd15092da6ba2812c945352fc51493c696b72d6c5b4832d18312d6e198832b16b52d1e5098335168d4f763d98a4096d72dac19a8a3ca7b32ef41978a12983f29041978c1ea78f52fc60d53bfa7ce41129ded3bd14720cd45b353bd86620ccc4ff53bb8a9614fc61953b9a772305c1978a38a7730ccc1958a2487370e541cd53b59ec2061a9d7c73d07b61394b4753ab867a40d29d2d38f26c94e8e9f380cf25e60b5a889d3c709da444a675d08326b529a6534858119d54e8604987d4a73f16048c552ef8e32382c9cc49f993f216045ae43df805a))) (q (ReplayFast.packedGroup 6 0x296a1c3d5f5070e07fc5c79664870f0db438e9189114e0e1c3af962718410e1eafa81ff171e0224380436d8d7e0e1c33d86712c4a0db45734387acce57d410593eb040a1afc0ff8ebb29ea0d641c3861910e252a275dd5f504161afc0ff87252312271c45285f710da18641c580890e024dac160823d1e22610c75d5667abea596c35f81ff2ccb4624452886d0c320e0c0e7565b8d7e57d40ff9189114a21b430c838b270e596a624c67b0a7e152c6248b22acc70b0411e93272c72610c0168166acc304cc172565f886e08b4359541f919a54f2989d0b92626507a27ec38b09f9597640f948eacb702249435657800622fab27c58d0e01592e2aa90b2ac8b08b483b56438cf62c22b1ed7af30015896b1e962515cd58f62c689f2ac4b34544f989351262427a943c6bf117d427e38e829b067a42ac0de81c72bf6427c13e849b250d349e35c8d2694c7336c2c38a62a9c71ae4a7154c5aa52143431f4f11841a3c427a9c5951ea52a26a188a88a8934fc4a2454238036508a9b0c2bf26c13d8e3628f6294bf15ec52f4687841a1a1a53cc609298908ae1158a78a50315f4b2d43038e7e0c0a382c32b0e0932ee3978cbaa3ef166c9da48539b7e4a02249c58110a506760ce8492915f1d744574c4f989e5e328e1d08723ed2466b1289189ec703548e142c985923d8ab1cc14f237211322e5d7150b9558de01690248e031c048c5562b954219ec552562987161862b13c9e511622a5ab12c07f010615cab11c54b173158863a0812509e258b20f2c12503c93f267e485f4ac3f1b44ba7513581aa44d2b0bc21f06111eae2cf80190f5557ee38e872527994d562c29354abef0eac1cc906aa0d309148344ca5884617b241cca9b15fe20e44f44565888e146c2c9814f106612bc0698ca481e708f42b2404d81e6013424a445d8b1a11725fec73d211528ae5158bfc8ef7111c28d883330a6128c3bd5089866e0bbc84455f58e8a5b0aaf8c55315f11f9e15f87e6abdf0e8c3ef55ed8a962c5261ecc390a6a30f2617d815185d57a6baf9325048e576e06a938aabb302fcb0b55d58d925222ae8c64529014fae05d80c7056a4faaae6c4cb086540a6040807d0176031c8144ba7804a00a427b4ba197422e9aae5c06723da09baad6c373279156a6b9996ce814b0294a6185f4a8730adca1c86b0ab2f0ccc83f4eb18c063ac2acad79f318e1ac28acc2c1064e610c8ac55918f1e57820a8c59502b60542ac7d3e70a0e0ea41cb9589a84600c266ccd270d763362978d2f12c79200e1958802aacb2b842a18ada950755945418b3a97ff2ffc8c553c9b09a0b5a7a8c72b05764f2266bcce70d7e34aa622cc45186f150c61b4a838d763d42533ccd7150615fc5334cd78b1a160466b52e3848e4e5c971557f9eb217d2ab8c6bf199155be38a86aca2d345a43ef4f2f87163cbaab5c6bf0d722feaab4c0e525cd559635f8f50a8575e7c2154a4994922a943618b089743154429f8ba0a5e315ec2c28b0098cf319c2c0858b161d309e5b8959f23152eee6ba8b930d762eea524c6bd0d762a5a292c73d0b2a4bc41ed8524940b1eac50295fe946b28d4524832f184d2ec6a158bb0aab7030426c4ba385462e8a44ac6bd1129555e16b86c70b421c643898717058a53b47118099088e1eaaaaad6390f055546b508c969e1f3d642164da98b2e36a478754efa9b60354779530b89ca4c2c282546bafc23bd2a30d46128d505de7508d6d026e05daa22c38326c928d6199832b146950f635786b10c1211326bac6c30d7a33a2031cd7500c5349e69386bf19b928e69ba9673287a3bb2515ca2b20f228e2768c3671da126ce1b989b2a6eb224c06990b0a62717dc9894c9fa8d2020432c8c9f0061444636089fe9b5359cc7764c87839a321a648d1111921311eac4857d0b12334a380c70129dd28ee2578832944f1ed451d8a01144e2e5ea22858b0afa2a02500ca010b1616045cb4a1fa6ea287a5afcb5f0d721b045b047c3adde1f0c83c4b5f96be1af46234bff8e4e1cac5ff4bb19a4e1af45d84a05809a36a2500ca010afa28120bcc1c302f153fe50681c92855321e0e18a0696e32dc435e86c1190d2dc65ba86b916e13c7635f876097932f2478e4efba9fe55440e68a8a9b0b3bec6c255038d7e1b045b34cc5aa0633145bb4c918cb23242662d50319895546a7f8a48a0cb17f40fe90649b3f5bc489788170da220146cf975e979b0cc41518ea3232a591c3698bcc944f1af41518885232a289aaa6d7db102d4bde19588850ec2205c40692f6aa9716245ea553f8b461b447815533a59a4d6c0d98322912b0cc444a5523813a0e5401d42558b1a021c12a5019a032051409d8d90a03336ac09e8f0c88ab025c415435ba03213ec76e42b382020aca02dc45506b604d402d552192aa159c2998bd0aa3f4ab4b4e5223856e488c35651ffa37e17ac96e50ffa17e16048ff833d068243fa7decee51ba604fc7de54a3813600c27e2c503223e1c44b354415882a528c6c24ddb9bb63f1409f8eeeaa3316748e54dd9993a3762a15c6c10d722eca528c1a714a1474621185f49ddb47440ea85f49bb33bb47e1813f1bb11a76305869c85675c24159505ba0b650aaa8ac57d0b1629d2a15d04d07fe374a9e3c3b3278d416e20583f11ba9305e30190f3272e1aca5eacbd506820cf460b4bd59782) (q (ReplayFast.packedGroup 6 0xc561a2871506290f462ca96a712310e0622283950c120e021e4c3d507a10dd67ab890a86a31a6c34983d908590d1622394f2862b1684223851b29c205746578932862707fc19b87d30c25086e1a2906a83470c4c3a2860d034619ec33896811a2a5f4c5738931126a27cc199821b165a160484f86c12c560c5456982c114550c563db83150292168c59a88030992560210dc3330e8a1834be986030cf63454b40935f185e1f0c58b88c515a6162c49295852c55068e3a28f3b0882180c3a283130d8e462445288a310aa421423681a30eee086c3b492790af224ac1a883c926d6307c64f832f183a138450e4351917e0d4435c8c448437068c23684410c060c4c30687b50e860d4461f8b5f117d068e23691891146421422086030e8a18343c383751422068c199832b2a7a53ac62586d12c7a600a0d1c375142228cc3af875d0f0e11b422086030e8a0c4c30681a323a61e3436898012f5e600cb5d8a29065e16bc51f41a38b9e462445190850e8a18341a08c1d12de25c40d1895504361b449f28c208437180c3639271291a004cc008f07261e5ebc07294f50435068e8c488a510aa113c2a384e103461b443b5965300250dd63c3918911464214220860306261d14306837506a22b04a9e833d29d6601c36885a30376004cc0097af043613242f743758f0e11b48c488ad103e22943a2834f0882180c189844f0c1a284c512912106ba474c3c6819705421b4400998012f5e086c1f684c9061a3dac818896b12da0dd23c3c46d231222b440f88a50e4a110430183130e3e18343da883906a22d7c45f8a2721fe27e43c693e518965aec2c08787188520e63da846d2312229439289f71426289450f8787151d11b622086030e8a0c4c28d88390da2139c276952123a511063a283130d8e110450d8777218a26f416092ff047a2d5469792330d620a3c236918c937b1104189874514361ddc862857924f2383c3928747114642144958a21079226f435c8b35146e30da510ca1b062611043a287771c1e43142bc892b0e4a1d1c4519085145a2882495ca111255286e3a28f3b0e4a1d1c451908516a6286c5198a2d06660cac81c8a30945b28cc8d7981b274e0cbc6114a1b96a60c4c2208a1b0e8a0d3c3068693145a28863928313235e28848e98ae70d721b4ca13918a96a70c4c2208a1b0e8a0d3c3928747114a18343498a13249a289650890bf06762f1a509c71f17b62f845de8a130d723c1250dc7450d8e4d1c2b287152642168c3c693492a41110652283130e8a11043bb91cb0af227dca8c88d10e4a18346138bff067a53fcc0349f793ee28923a1ca1b144911063a28f3b0e861d143068693069e28b43da874308821c943a388ad103e228c84288ab0f12289450f90ff179a4e9c5a94a2d861a4eaa3a1c4410e8a1c94306869306262dc45558f3b055e1d1c45190850f6a0d3c8c590ff1d7a288480f85812c1a31ea220c3130b321d1436393470ef61c54304860b2642168c3c68337088213249af9107074a3414a90444186261b1c3a285990ef61c5499085a30f1a4d1c220860907d617dc392874711464214452886d0c1a1a4c1ac874329d627dc512875b0c220e0ca0b94251ae11d0e19b8313268e1b1c3a285990ef61c5497683bf0e865dc4306869315560c3479f43c994220ccc19583c9067a5d045164e5f9cbe18f47454bcfa0aa18f480147c38f86146c40686d1283d28863958747114642145108ebb30352f1e5e78bc70d721c949cf4ebd96ae5fac75dc60306a1327e85f8a3f2e82284a617d53d2a7e53aa610d5bd0ace474a5aac23d26350d161228c1883474624455878923a6541437995bb068a068c2d880ed216d29d604d83a5282d2876a3e961f2819286e50e8587143528de8c488a3210a0d04ba08b2c925722fc35c8a36924b08f497f892b1249298e96085872b41286e2bd8a1a946f15446084a25a3122294ac288bf0d722d5250bc4e71073146c99086d12d890d468c488a5100a0d44bea86d106db08b49c143138c1a20e4b218a370d9218341b695f503fe20e43928a25231222944518805210a285c84d87090fa60e1c11693b9062630bc3804a178eba1834afa8a3703fe20e41b68a750e02297cab6872514c64624364905f2136228c84c908507060e1c9168cd1142d29d63068a8294cb0e0c8374a378c1a20e4b21860d10720db451b4a63abea07fc45f918114c528de4f291ab152e45b4a484a2b847a5d6436f931a907320e433d836d17dd20e61b68839145657d43a281ff0e4a46244e388a3210a0e1c0ec830d0aa20d3c60f8bc906563c847d64a2b8d921d14afa81ff0d7e1c042bc8ebc907328ac1b695f503fe1afc8c0871d231222948d587010f6a282c1609063146e14e441c4a37a7ba1ecca094a2b86da1afcafa81ff2ada1c04b2d87250d7e271c3a388a5114621b4842861907160e1c9b549fd8b5229d21c3c6c905824c0411e8a3686db0db4b21836d2bea07fc1c386c90e4a46245128c9f114a228c45691d3100a421440f86d113fa30848c0909b28861f4cbac822d145527f61b686b92ad629944fe8c62993f57d41c3820504160db43648745144a474c3688c9f058a5932610d5f503fe1c9445f909b277217dcb314a2584160cdc7888bd4942f462445190850bee1d1450b8a5d144a0d041a8911d0fa61b442d797af3006) (ReplayFast.packedGroup 6 0x754012812d003d20ce0ec8497193a170c4194285977e0d3c1424cc3869e173429e8566989b50d48af45cda26211e60a181371b210a160ec85c31bb1033e037851f017e030c07b85ef0b9a5eca05ac479061a1a5405a80cf2e0e5a14142804f19a232cca2e8c4d294e330c3888a2c99a30b440278205294e48a451890a70e96498a142c0b508f2033cb4297070d2a0c34142884d05ae0b140968ceb1e2e0ed402f8cd093ef06344fb818a99d71a54b83968505ae1c4ca538cc299a33f2c2688df11ebe04d46c24cc38fae1d448df8775195b1d0c0c642858d2a0c3499c82d7058a04b41428f17076a017c6684285855e0a12067c0b508f21a5418680cf092e0b4468a80b508f2033c626c1ff18993256b8680d12175313657a8af9155a2b5c57b833d2ef929de09b81431b35033e34a830d019e29dc3d84a4f81aa0aa2321c06700de293c99c82d7017e03dc2ca96b0850b2a5434a8af9155a2b5c5778563054658ca0bbcaf915ae45dc57b40b588f21a5418686432e0e5a1462680b5009e0b440bb83b528ba498c367874b0ed211bc3eb4177816a190c0278479189a5a14b838695061a017c0bb82051eae1f5c92584d082ef0c3402f8499025a5c1c3eb8dfd02ed02d623c8c4d109a190cb4297070d2a0c3464a83b5050a091c09680b5082930de3ba9092816b4ce40ec87750b32431405a42478032330a05ac7750f52091c15787d70ea212c46fe870f016a53048ee8c36992b1a54186805f05ae4bbca2a4c4d93c62be45568ad715ee0ccc0e1833d22ed2d261bf844c851f0c84147931a942b1c7c3908b12909b13042b18b3e8c8711e434a830d19d6125c1688d711a2a190c3ba81d9142a007c6288d8d025a358c0888bbf26423762321c30d0d2a33ac24b82d11a2a35c442686430f61285618686951ae20764268801f18a236346b18bbf20b23ef464a8cac8c87424c321484d892e12645a4812d03b2007a321c497189a190c00f8d8d025e5f042f746438c862efc4268a831429313624b9533003e1ea45aa4b49892e1a5424c8cb3025a0f9c77a8b49003d28560dd8a15235231325a4cb4917e316648e54b4983763bfc791884d142a31348d48761067a207c5f8948f169135c628285090e221d943a8499b93361d42675d451061a33ac3d84d15a8d63452675c69514ef1dd43a8871305ad266e3ba87b090673a846d9417783b220ccc1e853d02ee153c53b483383b2384223cc479061a421c6754743a86a54c22f9d3cb05ae18ac38995c288f320ccb83830d0bfa1b143a1820d2fe21d3c4cd85f326760b140968479105609c407e801e88f311e49a8947a8e8720ccb42830d1ae2082431282d11d161ec436285fd0eea4ddca1b982d1de61d0c9928f631ace32fc2f74e8b8d8a17f4b8383ad00be4d24a0284d103b253bc3eb95331c23278cc1e81769ae320cc18694c90e9a1d3c82287b126721b142fe82d70e320b0c71194db26ee50dcaed483390664b3c1868ceb8d8a5ae43d848338fbe0844104948705a2125c343830d0bfa1b14700874d0e9e1c6c08287691066536c06887a92f7e007a419cceb01a620cc2cc87b090675be44194d15880635443a686829a0b1cc484a4061869e416c0308b44949f019cb18806e803f31347508a4f0386007a47bcaf915ae23dc54a4cd79d9636c409a8f1299a32bcc5568ad71586479c5774b918eca02ac0c581a52f4112ce5c884b3096a2eca5c8d399172132fe25186e0997b000c8e94ca9a62e46641374c9f8d121d4a647caa105462cea374c6e91fa63f6c3768fa8894f1a2cbcf83c9318e4c9213fc4a70b91079e0f3827f060d316613880fd04e5312e7758ee5000238447734c45a02a06624fec5a713f907963a0901503ca00c2300c6cd0c02081c31749f7834a5c32165c2cb13ed30fe2cb957e986f2a9465c8aa2984f1ceca78477b8d9617f43bd4c2396861af45534c218bfa520a60fc5fd0a3530762528d8e85bf07ac16f4bff838629da5f0c39d076240525e6d70928dd261e38f8986978f2f1c588857d164d2f1e2bd9658977b316479b838305164a7ca3b4103812a040a5dbc72d0e5e2c82241c48309a12d7e35c86c115492d4ebbe8b1486cf00041b382511db52a263018c1501ae46cc3354a278cde289a3b8d6890ee1297e2218efc94775c145db4a378e3e162479747f18fe23be2519c125229928c682b83af0a1128b692583b90a0928ae9fd8ea2944f1b4c9ed4a25a2de3be2510c6091da5286e2c88a1a943f323c694944d19792846a188a109437139c5db489b8e3e226a509cca9197d28465448a5f19a127e611d83d093ef13c4882447f810201f41374239847211fa4ded42b240d1eae04b87aa92df600435986dd2df125ae36493f7182a3ac243cc879118a531249ac719033124ce30686150c3217e4498c6b919ad0e563638445072a3bf2495cdbf200a41a498d4839ac760eea236c6c703461d142368839125617ac9b7492ba7d602e4222830d296920e641c9267034520e6157846d0e8a1834186883909920d6434d96972d0257c42a39615202d20e63a2830d0d8e068c16c88391233168404c950a90731d14186846d27de0b643068cb325cd1f0e2a58b168f6f180c60a95608f0f168404c950881271b1c86b86ad251e024c805474394761ab2236c6c703461d149324441888a00c21ecd19d0069)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7b4a0580cf258d07ce0fe864d03e64e0a0fecdf703fa1b1cc174a318d1a1c443ba80cf0ea924ae02780cc920b24141b244518fb213a427584e70e321c543889109286a07642cf87511ae21d8c228818b02aa077406080ff1256113435982450bbd24ae38887510ec6167c88484e909ca1c5411895a3146256dc10f892a8feb1f64274871109ca1c5411586892b6e13ac38c87511ae21d8c14197b08fb30324041808109ca139c38a92030f0a165c3b687750bda4a3c4074785a7ce1e123cdd7cd215e17b2243c20f040e00c2229ceb31b69109e095906102510bfe56b88a913c5094638d90e10226438a0b9cae906762b5207cc0671a06345407c817304a10a9e13c945884a30b6c6578cfd05ea312c13c94590fb245d43cd87f504a205040004173890e147c2138d151a0630fc03381bb008e432465780bb017e0bb417b82a70e2a0444229941d2662145c0cc90590bde07b417f81851c8e05ca153cd151a0632bc17b82ed0e36180c6818487195e345417b82ed0e36187461f869284a303a412891fb03860a9a243c4271a2a30fc6a080fb2192011c6b68ca1090e33f26a0cd7901f2345461f8d40884f03e468a8c3f2e0e01a42138d791a8332843788003168503e66aa8049219203e46a04d559a2a30fc6a080f923da01bc67e8d6d1aaa35e42148ca1090f000c3078487167935e60a08eea9aab35b468a8cfd187e019c6aa8ca108420504000838d1dcd35563368d549adb05047724d558006183c7008b3c9a83050476e443d8ec610f268acd03061a30fe61f8d0382823b82625c1411db108060f182013019190e24b8642987f0c2c61f806718953346294852b09da43d2625c1bb195e4b340c24c3f80ce06ecc1e877519a2011c24b90c927fa02ec06080bf01f630fc2f7912705a232bc6c681290a161ce4b0e851d2b5a1264124814118953346c1e877519a21d44bc4873b050a32ba668d83d195e06ec3ba851f0bde449c6684cfd82823b52675c76704e209cc14594b299a34a4408782d6950f2a1c70181c51901330e0a081451af132be09d81411d5132860a08eee948f291c0e293ed190532769f08526940b167c9a491192ba613ac5024bed80fa020c2404a4f809e0e9ca564a399b9e155c6d14a2580061c0206dcff11b8e40b473b80db206d287620192a71de9266e3c794ac92d71ae4aaa47d381260c523dfca252a511c2638496450fa50d1639087be812716543638447068a538465787150bc2024a471d2571ec64e5a46fc7212af5236e1d392ce90671b2ca864269afae09a42f0482da2965edc91c81e08e1b22944518855210a28722f9d0e91585137e2f984df15e614ec577863b242213943b285028c77151457645f389be525a288c55115f5137e2f9863b0be6137c2cb94e70eea309cbd98aef0be25f847d885111b1a3c2a2f9c7ad15f64b2c9f284df8be62bb426f863b8d3222dc7dc44df95f22bdc6a094e721f6309c5778ca10cda2ab436984df1f765e3c9ce8f951f6218ec28688790e1a3edc16e925d1f5917ce2f9882d15f61eb639b94f08be7539c94945b386364dfa162d23f2b210a16096812f003202fc864419383263ccc2868f2c84cf50d4c2995170dc109867508171026e05046c441719d42448c6b640b5816a3cb47988e19071a3caa05ac13b0169054e8be8170816b3e947218fa1071a3e8a052c23704e1014618680b50e6e007c6dc80a50bf61a240a982d100a2237c38d87650eea44ec9be95c682a71a242f940a5861a007c05a80a5019a033c6dc873705a235c40278cd1042647cc0f888de819f1d3c06691192ba613a4027928b0771029618680b5019e0b4400f8db9014a1ec4b5c859b227a1cdc0a98d2f2d0e465c3d680d7053a180caa941539e324bf4a63826102b232cc27b88bc814b1ec42cd80a5025a04bcb0d8152814b125c6618497014905ae13382ae819f007c16b82c5025a190c99c8cc30149014616887370b66237c97094d301aa1eb200fc30d016a1cdc02882d1003e1d443b280cf1f8a35c428181eb009e4b842758d02819f0c3405a8737003e266a05ec40317da3bd200fc051003e02f49a480cf0a7a153c58e40cf892e0a146288832817b1ec400fc30d0e9e02d43448051003e4d24a5d81cf09d2165c0278769077211c46d4406195362b741518b22803f0c343a780b50d12014416884970e6e018424c8cb3025a560c5f8801e814b0d3c5df85cc80c30c343a780b50d12014416884970e6e082c61b9263003e586c45e401fa8e6007c6b38061101e236a030cd670bd21eb46a84051861a02d439b80510ea21d943ba82d70e32140c3d8405180a20184b8394510f61018602882d7058a04b43d893392692330c1424051861a033c16b80bd058a04b438c830d016a1cdc028814d0f52007a028c30d05ae02f499c8c9d058a0b0c38b87190e9e02d4344873702d60abca39812d00c21d9c36380a514720ed402894d9006101863b48e231d62166486f86a909520ed403089691aa105ae05e82c50e2e1a2499c8737186e0ed4a39816b2f821b248ab882b01ea25aa0b5c7191aa2437c325816b14721d9c75848df8e3633f4adb48db9aa248ac2f6434d855e4a7c0808a4e867303548e240b5816a36e405a80c51b7e031c1a68025025a005c03680bb00fa01fc0ea90191d42355446d88df0672238a64ec0bb018a) (ReplayFast.packedGroup 6 0x111c3638c170b2645ac10894ed0b5a19246c2857490a710541788dda908f3cd46e281351dbd211634d8491267208241608dbf05aa0c3430e81990d324de47ab8c9a906f2be447f8ad6906b0ce4be244d7866a135a414c6892fe5209677c886d112221ac84286b90da64e9c14995292072450437a48238dea5a4c4474821a81e5a3a3e8d34f11c51e8e36986752b751e7672f8e9c81c303843d1479982fe3d923c9c30d21511a5ea3895e880ff1a3c03f465b8d163802323c38b0bf219bc77c886d10f119063448dce8c775c2494a463185da04b2315c1331b2918a6b81862a8bff40b41ff8dc68bcb17fc31744d78b1a1b0c3c144cd875a0e8434b44a196c60cec5bb423f847e564a246cfd10775115e60a9758814f34d40538d46859f15b4841420f8bfa053c103820f059e112c018443189c21c32203d43d1a5e56621ecc4e717c2285caa48658879f133489543cd8e7658221e0c33725fe2f2a1c9c11913dd0e4639388770c810c06180828e871b025c13743298b324d2a188c25b051d0ac619d8cbc84eb1b4419b8cbc849b160cac5420385460cc412490e9055e07fc6a48da883af0cf4a32419fa59a3634b0d8570833718ec579411182560444282417588325a1205bc0b7299103ee73c87d0816f02dc02390c9017605d407d842b07a63d6a0bac0b7008e432405d83991eb502de32d83cd008e01fc700841b07460e9c30f862702ea066c864830d30a602da0cdc4251682011c86491ef01863bcc1e085b50bdd05d6012802b079d02de0089775207d01fe39c807f016e0064278977f021e1c6c16b861f249102de03f97890e72482c3b180b702ea520466882770c5105d6bc3920b0ec602dc0ba8047219202fc185812882eb18c431583ab04ee02ec84840b780fe5e2439c920b0ec602dc21883ab074610cc25084d7017633447cd90910a2e438431540b780fe10c41cc920b0ec65e1ca9b852b0c560c2c9e28f5a80ff482c3b2873900fe02dc3be93632c164b3205bc3db24161d8c1eb8e010bfa4554779407faf0e1ce428a94c928fe380202ac0c5036232bc0184041893e1074876403f893e44b201ac4af01ad00463c980111ff2214c7ca80350bca3fec0348ff3177a10a420f8ffd1fea381c414882323de3b5c0208fdc806b3b5c4298f95026e4afc78f40118022019c3c9401194b200447f982770f25004652c801107da101c0378dbc8023395c22b83830962214c7ca8011006a015493e803e80ab36f402a824907b24b0a02ac8531f2a49f47f8848d1b7a0154070807514b201fc0b7924f0f32208415891b704ea0a2c43480b7033e066c7fd8e131e3e3dbc7fb810d0c8e4b3203fc8531f2a49f47f8848d1b7a015422b80e100ea296403f8845108620d4158827510d202dc0cf819b1ff6384c78f8f6f2eca3fda03fd0c10b9e075a01fcff100fe020404195cf1ede3fb41c8831112e900d60088dbd1fde395c01a84570f3a20dc42388a11c2a09347ff8fed0d5255f47fb40119cae115c01f8bc7002e011c7ee8ed7071a3ff430781751fde0234101879d00225d6a0bac457007e214c7ca848d02ea209427d839282eb115c07088531f2a1e74423924f097605bc0ba85cf06523dba1c6ca5900de10841c68ff4891b123c2468fff20fa3fea5e3ca5921912ef652c806e8f47115c3d1924e94b3214c7ca80f70f25214e0a08ed68f2736f40a18ed6806b1e4c01a482f90a635ac41783370b4637622c1cc692532160c18a8bc68b072f1c5de8c690b06111c363875f068229643688f030d62168c116911d23265f525decbbd253231a4363960524c90ec634483b09bfb1ccc19e86d328c9160e5668583158d368e0ae823d1b4537d68c491490676229445681bb100a207c936835d0542051c847940a9bb3000c3c64be182b613d49764bbd9562160c55b46118c2618440ff8bbc93f31b24139921b012e27e252cc7310ebe0d043b7925b11891e0606c8be287631b2c39d87812a6a17ec1d88be10e36041452c8df49b9f1cdc3a84db99ace1ea444091f5022d36d620892249b67083478b4dafae1237326d4c6bd1d72584c84b4da39dc6537a283c59f0a0d366e1e582c102b25c4ca2f96369b231d943b1809130123ada6a5cd4b2ff5362636784cb0f0e4efa6c2c1631fa135b65aa9301053a257a519c4e5146661526aac147100535065e8846d179534569388c148a1b40cc286902c9a070cf45564cfd8a4614ac278920c99eb0b0498d428f85820a3a657c7150e2e045a650d7891c0a1324aa8436786ce3b42229cca108a50706b9f81c09943328420083f91b6132867e684131b5d327e2aa85c2991f1cdcae04c7da992380402786c5041233d4a444c4baf5e5d7a61fd11b1463581402896fe9257047c39a889f0ffe168c40c95410be103ce39b8c9e809b1b342fe94dd047a1f7c079811d00991fd6baa87c08fb30834afa464d86160142228cc7d2a5507f6028875281fb323c57140cf8fb21394273871108a21a3406781d90f52359c2cb87750eaa073c07e880f21a640f41d790f703523d5c00f81f38e321c44b0b40fd8eea13942738da8819f167c28484510d1a1fd43ec8719019e0ce415780fd1ed20c848f240cf88a21a343fa87d909d224ac7ab83b9019e07cc23084710e860744879903c83e7167c22887f509d2139438c8715146250d40f940cf8d1a)) (q (ReplayFast.packedGroup 6 0x14d429f8bd9162e2d0c56994ab0eea0584858420385b624dc5da92c90b6a051c101880323b22b4c5a1830d2a22068c874844b1eb62cea162c5451669080e2ca931d26c6355456941fd8a6a2c8a0bec17d0ea5066e03f8b3b0e3e1ce419e819b166a44249f2876d0cda2c5c59f81fd29d6168c7028b09150610ec2c48f2f13e60cc4bda8aa483fb1db459f8739221219b43ba807f1676231443687e317e22c220cdc33d05b6066c45489f32236151458b419b96761c7c2d185a7165a13b43be92cd0ae24eb42ca8b09150610ec4f9417d86161db4bc48050814f16ec3bf8d308127029c0498ad703fa05f41018d0305fe014424b819b0eea166cc1391cb058a59e424c8837055e451c03142c58b9a4b34162818a8337029c10182ff00a2446c0cd42ff95ae080c681817d014e125c17f8aed0b3e446c1b6d1cd120631fc79c42ff89f2066c049817d03fe07f457c8af515ae080c681977d0f5a2bda101d605012505f657c80930fee2ab456b81fd15ea05f435c836d152a0f6457582030d920bfa1ecc36d152a3c5c053436d81261fdc556873115ae340c0be833105463ae46fe81d70af22bdc36887370c06080c57593832396004c16c97af0e9e6352101c0a70b12033457641fd95ae024c10187f715f22ab40fe8af706da2a5441b83ad866237f21b6c093014e080c3fb8aad15f205dc5768ad702fa36cc3668aeb0b121aec17fd2f726722b0a101c093014e05dc56b817d121a08441068a9506620bfc97382030cda0db43118af9106e5ae457985831142225457586d12919080e48680a704220bfc9738ad7041a2a54198809302ee2bb40be8c6f15d616243618761103e2be441b820330710bfe1068a950126029c0bb830b00a20bfcbc4858315f22b5c0be8d031d710bfe049830b03fa2bdc556820d152a2b5c336845115f105f605380930e3e1c8457a8aed02ef4b3c9688a850c4a1442053c177155a029c3fb809282ef2b5c4f1817d15e607240498731067a0eb457683d915de1ce4272817705fe559cacb85a310321bfc64e43d993c605f45798ad7196222a21d6cad713c605f457981c90b0e1c8414d817795ae0cf416d89e302fa2bcc0e4833301262be40bb86b903fa2bd20bec0930eea2b5c4f18333014e05f4576859707b22bbc1d68aad1a0624ac15d80510be50f660be93e515d905f64f18ad70386024c3ba83330e42162c08c853515de476457883ad155a559c14d88170d6e1f1c427876902fa5cc42cc845915d50eb6b4c8092814f029c1b68af50d722be21b6c20d152a1af457c40a793c6024c053866d075a0db457683d90a230c2c26fc05107e7447c3b2920a87b32b5c57c89e30666024cbc390fb09be2bbc57988b51f5e076cb5b872f1962161c1ab8d4f23910eb60e18ad686db2b5c053866d13c6295440b80932ace0f3455640a795ae278c0e189e303fe029c1068af50e3e2b5c19980930d920db483f91a915e615e49a5436d95ae0cdc19d92ff1585029e57c8ad713c60ccc54a80a711ee241436886d3102e2bdc3f5860306da2222053ca9513c62bac0438837055e029c431409395f6024c0ff95f4846b07fca4c409395f608d41ac83ad0d9208d457a8afb0e4a2b5c0498aeb000621ec4e388a511462014842838715860f0e19d8708875b2bec56b823515ea024c57586bf23022bdc3018a9506620d6415f8a250e7e16242bf871b15da139c578423595f61c9456b809315d61c743ec95f50bfa1b1454a8331075a19b40019255155a0e0c11a89e3116e20dc1e1913d03ae1b44b85932487872bec3ec86c50bfa024cafa90870fa10eb657d87d9152a1c9456b824f15f1083e163820f0ef1024e57d83d913c6024c1d6918911561e244538a9515ae1c7457c88371d461af445887a30da2160457b916b15e10eb60498a9507b22b5c57d871d121a000c2368d0315ea49548668af9116e0eb432483c31d71024e56b83d913c60ccc2888af315f61f640498af487b314445798afb15ae0f646d98af508da000c43d88a5114621b48428af901261ae41958611070e2b0a1eccad7152a0cc42888af315f61c744868af9106e024c35e87a315ea2bdc1ec8003219a1e5c556864915da562c2be8af087b32be435e8ad706621c9448691891b1656ec1f988ad09621b44561881f2a02523410d83372fe9024e57d860d10922be435c88bf07b22bb42be858b15e2278c1f9809315850f66306884915f62be435c88bf0d3652141ec89e30b022bc49a392ca87b346244519085114a21b457c86b9121a0fcc561928b058e1d8c9898aef07b22bc4ade86d10da6523457b873f0c0648bc9e143f395ae4624456881f1bea20dc8ca41fd8d120fccbd8876324161a2439b83f32f621d8c0fe43f3955a1cc41f9820d15ae20dc54a833d2e010fce39b85fb0d122434368866329a607aca0a83f2914312dc9aa487b80064622399c2a123191bce0a49275267918a6629972883cf03a40f343ef8bf21ae436988c5118e2324436887b0f123be431f83ef0de5114639986d311410fce36286030d1218a439b84512ebe198c1f98bfd2139228619e8a2a849f1d1c45288ab0fd61e24113c889044e3a8a11ac2352cbe093a448c399280521e66938cd88b630eb42ce801483d30cac3b0880d0e0a37cc99e85b103d20c1a43bc20f009918b633688d5000618b463e88488c93) (q (ReplayFast.packedGroup 6 0x4f9488d805507ea06d40d5830d02463b0c09b8f0a87eb4f949a484e50a064cc423487670b9245ec25583f529021ab21fac05501764cc4bdb929081eb015418693e5223602ec02a92d903b2120c09180f52dfe494207ad44707ea03d4921448383b24b64bdb92eb017e04a4a364101820213443678482882f518466b425b8eee609a0eac30d03b23ee4091cefb0346290a05dd33107520154272911b2692048c01280bb018a43240948a69017603140ea802502520c34a364123950a015410293312616446c27293a525e6105c091825b047a0c3439c871b0d4e0d3c0ec8161307a46bc7e34123950a08149988397261613949d283a900624d2402a830d223e1d9c1cb926f0c360fcc20c94812b5e048cbc2917b0d612a1699883a9072e40a48124a698e724f94b164417a662105c9b0842300aa0b541f9830c946700bc515c6c90c1608ec30d47bd80624014bfb4405880a024a220c0830881186e35791450d650156364874109ca0afc07296ed20c6182c2fe860927ca5814b6187bd0c360494165805528f228ac1848a330d625ff498b4a33853a45ec0b1954494574f04ad486b08f7b1394b768609057e03943de802514651ef627296ed057e039436482b88c37242c64895c483cb049427882cb0e82149c0d881e527ca4d24b1041e5824a13c4165861b003200ac012802d188a1d04bbf84171456149c0d891f903ca48dc13087bd0d8e1e5c0ec90d70d56450a0f2c025003213c4016812523e200ac0f28a5986165b0a515c41b2efd186e515801900560094016861b188928ae0168019004a00ac30f8c4487570eac1cc901507b61a2c2fd85bb14a5186e30d94c887bf1cf41ef4035835600d24f4c9e924a5288690a8d8d0be1285e347934c93d312ac94e868d21b525d606091a289fb24dc4f497b7247225d223ec47d0e0e13f249bc4e52d1e24dc29449fba59a31942954937821e24da4bac9752dc924de278802d003224dc99849f389da420a4f4c4e5266214a48a8852693c713c49b849a98c4a4d724bac019003a5b6409449378e36186c51647a589da1e94bc2852a9257043c44649118fae5a14201427380ce488413945ff870615e4280858280d703dcaa4806a81b717fc06d490daa2a29a20efc06701ee09dc0ef490582c260f43744903841a0b4a47fc32b20e123de54b82a315b122de64393ff13f522d62fe80cb1842614c6d74507a7ce141a458c15914f219643638c19265e1aba3cbc79702fe359a450c71f23d1227e347810890ef1624b5248758b2e4e3c284484f8d7e21b41c58cfa909b081413943ef8cfa0fbc9d347bf841a1fda30bc71109ca14f632687548527185c2c682930126470c5f991d90a7a27a2149c84d045612245f992d726ae48b41c1816105261efc3cdc4b10b4634ca244c22b0eea165c06693e721524d24ae982d118aa506c88c805f0f36578450294ad09321c5465281550912497435a4617909a1d6c3ba859712222c1c427822b160a17e49a48bf3019a574c0ff941b00be0e0c30b8a9723a22b6443a816103765972427c09323862fcc8ec853d15fd21363ba873724261d548e1864d23b22fca3dfc597240a1efa2a0c541012520de35c816090074e8c85495d305a207da3fac67b02c11f8e368895e8f7721b449086188ef31a3c9fe87bb23de1de23e8c7370d12442226dd603212105de1158176834315fc27185af09b654a4462886d10aa068477c43158b3e139c98f815d062a3b8caff47c38ec6316405541fd839a1fd20b0cae70262058455e4131826258145a1413197de04c40fe47ada7e221da3ccc77517911e5e0d287988eff1b2ca17477d804a366a3bcc76d1941029636480a48e130fb442646dd8c06288227ec58909f91b0e01296368d3b167cac743c986620f22318c4f3135118b61058f108c23043c31845f38afa4a8a2ddc60716f916e601394228b6706bc2d940218dba00822b2c6c90ac916c699c955689af13bca5b44598e62367a21dc6cb21b105e6199817887931af498443658c120f2217fc2bf25d10ae6301869c84070fb4a5741719b7e4c42098c1712d3204c20b8c17115ce05844328abc82e305c40fecabd02c22b9a0b8c30b168605c43e1419b840a485a0b8c30b271a2fac5a1413196861f0c5a18131168605c429f91891646497c31641718fb22a94afa820904221c744f98937114e135c2d88b088263152c58b872513e62cec0d1800310f62b9c45288ad03860ccc40f930d22920d9419b8ad305424bf499c8e0d2ffa46340988aa5165a16040c7416182c207340e18b3513e6066c58b8171271a2c8a0b8c19b162e080ca7588c70ffe05840e68b35038627cc2cd81bb067a0b6c29f873517b22d0c15c8ad30eea30fca9995d30bea0504267805f217a05c20cdc19b03f90b162a480928407168c0b081c313e6080c59185af165a5354569832b24d5080e0b081c313e607349c68b3482c305841018b3482c3058459193e5162e066e2a58b430a92066c049420382c22c8c2e782c5162e080c2d38b2d0b22447a101c8a9223627ca0b0c1610a762cd20b0c93702c22cb42d790c70a7a14d41988093162e506c5524161867a0b6c1018b23023e05841ec8ad305fe168c2dc889f05724e021ecd6f1222e33ca17fc16104062c8ca6a8535162d05861018b230b1e0cf44f983332ace431c40c85a30ffe) (ReplayFast.packedGroup 6 0x609a13bd7b504ed14e637681608a4b26244e08979133e27144d7838b0b1225fa205ce5d1d3618f47444277ad7209dc36396b900ee01e48e180930a4a151cb9b85390a861a8c7b9840b1b41151eb5c859b00ea06340008e710a9914e62cd877502fe5ecc7e489688a4b14941da4277ad72166c3ba876d0a7212242a395ff0c4209dc8df967a84ef166c03d8075031a00040e982770ba118863ba97cf06e2329488486c50e264f222a3c76d0a721224b0296b90b3601d42a3818b00024b3403a8621026e387a310c4fb122d153603d80750a9a1a8c2e8c1431ac9153603a8079028635722a3c07700f25cdc2a3817f0a861a8c75a81431b41151e2cd97b32e6e58149a997d700320b5c389910905fe04b4130454380ee01ec6d245398d8e5ae2292c7750c42189cbc4864d303e1d4a25ec40b012512ce496807700ea01e471685c5213a1aa47158e3f0c7a18dc71a841d1c790d6649f87312d990cd61e49651291d07de496807500f207dc19a8e551cb21aa431a8e6083ef24b40fb807500f239b4354879c866b01d431b86391d1a1aa473341f780f601d47488e5a83b7009401695690931038e07196051681038e0718aa315ca21ec456881f066207dc19b81db06b907de57295f503fe21ec45287eb057e0c8411688890261076e151813081c7000c0ed95f503fe038c3928747114642140fb838721361ae467341f7800657d40ff80e30e4a1d1c4519085070e271a071c0e303b61f64572800306b1076e3ec8b3910f622b440f88a3210a1c943678ae50006357c15f823d070e4bfcaae9593066e32f416b86d103fe1ac484d84430eba035c1ae80950e65038e0ed80e32bd9076e3ec8b39057e000c43d88a510da1f640ed81f700aa0cd42a58cc6866b213c58a41f7999a1afc2a58cef03ee141a0edc87b03b620bc59588a3210a1f8cade41db83b621ec15f8925066a2a345c28d20866b142c0ed892510f6228c842872500061d1415f838725fe0cdc16b877103fe16bc84d86b91a49076e5728003066a076c1acca8d19c24b4c19988bf0d7634aa19ac2bf10f60b5c10582051abe20bc82b8c47043a14cc67b41db8a1621ec45190850e4a000c3a2823d070e4bfc36483370a721dc465e85a30b5e1b44afa81ff0416271ca348cd32a22336a006c745001a0cd41ac81a2801b12f435f8167001a11b40ed8b5116fe1cac33f874711561e245d984b32be61be225ec16708da12f454b44d38e2a13ac27384e9146658e43d58030897b068c19a874506b3167c12d433583b62c44006860d0a8e0d620edc54d001a18341ac400d83b60cd400684bd03450cd60d18335097b1d143c94485a0f2225c171433583b60cd433d8c2489070cac563433583b6160c19a928708da284a19ac46d0346059c19587250e8e22944519085066a1214588848307ea25548c28c3289072d2cad58b94866b0cac19a8b8d07ea2b3219ac32b066a0fd4614852f18550cd65c3852f1711076e0d181670e8a076c35f83350906160c3bb87f5231222fc45288a3065642142428b1106562a6436483f528b625545e197411869121635f838b0a861eec5664483a236068a19ac1a322362b6c19a81a30e8a059c1fa9858866b076c35f838b1ade150c5ee8c81159a2f241ed8c830cf61e347a885a32a5d076e236816703b631845b380bb0a86316a0edc1a32236076c0b38335034611b454b8543198e2fd43389563067a22943c688050b46169c66085951b464d8c61481472ddd11a62ca89f917ce0f4219ac46d02ce0cd454b44318582209a19ac46d29c60cd42c187f5117d0cd60ed846d03461fd419a43f5858235b219ac6c90c0646244519085066a169c21895f8866b0cac19a8bc1105e2fda19ac33d223a54f42d186d10a4a5d6461641db88da059c3068b8d17f202ec19e858303b621e466e867b097a22fc368832b2eb22b320edc46d17f20cf40b389a3134a336c33895630f1a474c456849b0da61b6440f81db0eba0d7489080e9032e44fa0edc671117e460419581ff26722b320b3c1db0d821d140b383f5000621ec452886d2d8607fc19a43f582ce076c1248745061a38da0b3c1a30d821c9400183f504921ed48c5816713c2068c43d88a3210a059c4f689df0ba251d21fac1db02ce0fd40d1887b114a27840c7934914c5110614e823287eb076c39286c1267207fc3fa8747114a21b419acb7b0c310c5618a922c83b705840ed83312ac9076e33d8583034f1b0445f40998b421b1c77e8485013211020b3c16f03461b0419a8003117e05bc2c3983d15c221ec456881f291e0582091d5f503fe295c0d186bf0006048c0b383352c9d059e0918a5713da57d40ff86bf2302068c00182bf0b0a150c51293870f6a0cc4505872510f61cfc4e3889d0e0e4c8c51f4123abea07fc52b81a300061d1435f8123140e1c942c28543138e462c9c385f70f6a56745d041238346000c35f95f503fe163451287b50f660ccc3928543138e4e1c2fb959d0a762daa07ac34f177e4cfa003d3e501ea446c05d805509ca4cc49a497b707ea001c0b381a70a56048c23441a781764cc4bdb911b2692139402a80f527ca0fd40038128824734bc0ed836f093e0ee402795f50246531c5e841239c8e4164545400781a6134c9c58469259a048c0d3830d1a2e3b0c7da8fb71c8a3d9c0038fb288d314ac7e7852687eb)))) (q (q (ReplayFast.packedGroup 6 0x11345a4802d036205b4b7e8251036a08e40fb898c84730d941b8422581f601d43b58e8d0a26389a0dac0751d0239ec70e8513137e169c4dd41b1815e040400a807700ea38ec71f876b1c660ba471840af811e005486e80af01a606c40d581b50b8a49b486885c2815f023c080801504fe43742e2913726fe15a4015871b0b9201d403d80d5095e12ac30180af1259040600a8225020201dc03a8079017e034c0aa8e2d24da3e5ca634101802a01dc03a8079020209720b8c76b1c650406112801500ea01e4080831d2816398cb86949d1c8204ec70b41018472040406080d502e104060ac8015044a4a2c3638101277e24643e1410180e605646c4826f0b421184080918c84df1b1c039855927f10896112808f002a4bfc032823d1bfe16cc1378b49231a1cec9c4426fac0a34ba131c07500f239bc735876b1cc9097611e8e2c844b005403a807b00f208f473441e99d26056e3b58e8e815f4b6c1128e5a811f368c04786cf002a02bc0ab8ca900f601d42239605235e39f2057c595031502b60578992811f02b42ca801500ee01d403c81e904ba023c0c48e2d2e5638cc05783b70b8a01dc03a84b70892412c71c40af86762602047c0af02b6023a12ec58300ee01e44d28acd1622274c35d832b267a1c8491e41f786762b320f4c993063226320adc56b00e601d403d8079002a39a411b85bf0b2a055c75b80012f421742047c0af0d92165400a8073011e21fc11b825c811f02bcb6b844b0b2a0054364815b00e6097411d803113ee023a057c6c90b2a00540578c9903d21c54b5786ab04b907a60578c990b2a056c0ab80ad03d25abc51d844b00e600542ca86c904ba1aa406180c1304e01d475b80011b222e44b0c8487309a098cbcf82df03ee10b434a42638e6e37dc38d814d05d6358409a8e1a84bb27dc13741e9802a055c3648ca90b2a01ec03a856d1cfa3a3c07d91e100f601d42878e2081f7262419d8978815f055c2ca8015015d02b62ca8015223602b40ab80af09ce446c07d96af0b2a609c36480ad02b65f9c4fb8d91109a438a07dc0ad02ae165464c80af83ba0632056c595031252ac0d58a1a802b005404e8249015202b405780b100ee01ec03c80fb04ba098c1b2898d134a272456686bb0afe4cf40f4880b0dfa4c0a1b2c07700f601d403c81ef10760d92131c0152651097603b807b13a6264c4e683712632169c42d88cb29d625b4089c2c7264d03ee00a80fb013a16541bb825d132601dc03c8da313024cf440688cd0f82271488d811284bb024404e807700f2368c18c826307a23dd47c2825f04ba0a54b9789f887a301cc03b8079097212dc4ca8973267a203446687c1274e267c49685c10d1a1eda131c09d04c612dc1dbc33b12e5098e03b807b00f23e247ba826304ba1aa4a2d8f7b1f1e1bac7c0874f1f190dde70495d923590c6603b8079130625c497d883b22e6581418c895c81f7005404b809d134a274c35d8da30b2a03ec4c6807300ee01e4566832b267a0cec40688cd2d5224b4225860306ee3d4c06c85a317c63a9c4b343778d9201dc03c823b048234f47b8972f0ec252ac2c140fb931a01cc03b807b1a7e15d42b984f509ce13cc2d185830f7a1c1456640158a861d8c00a80fb02ae056c048809705721ab4359823b20160f42089c545136d03ee00a817f013a092403b807b00ea01e407d816d022607bc41d837106cb116c4c1897306ca26821b8c07700f601e44c98981139a0d96886933c83df01dc03c917303de262c99e897a83df442c03b807b2631044e05480ad015e02c403b807b131a26944e989c9159a1aec2bf81e91a8634ec0998d3881f700542a18763012e056407ac2b9029d0056089825f0a8651e4704876302fe024404b809d20ba0d9400a96a702ba055c2b683d10896112415c946903de438468a884b0e921cec3a5892d2b2a0efc07d84c12b96557c07a401586ca150c089825f20ba060c0488097013a0ddca3c825129ca01dc00a898f12fa272c4e0833b2c7d09460b690b30e72372c2968b4901a6527a00aca332166097c704876300e60dc449687370c0625bc12880150f621a34a8d437183fe18cc1b893f50a050dc639694e500ee01e429283710b52260cb66897286ef024404b807302aa056422b8f43301e4bfa1b8c07b00ea17e4439838b136e26bc0d089b086cb150c089825f20ba51e43b18091012e027412480a9015a02bc058807300ee26344d289d310f2274438f8365139228cc2bf81e9159a05540ac8457006224b46fc81a1137d0d964c6807700f25a9c0ae856d07a251a456690e10da21c8ca7b41138a861d8c04e807300ee01e41db8273022626344d2887913a22b3438f832b267a2024406883f0ec2160c269934484e7024404b809d1b4605540ac823d2842115c51982b91799044e039854328f238243b18091012e02741bb81131c121d8c016836508960dc489b854d04ba09cc216437780e6150c1db8e0902fe360c2a3802d0c12112c1bb913702da15343548621284a1012310d5250e9e5094a36454da34e5e422a3c0730a8651e47048763012e0274089c1132f22151c1e883390899151e048809d14563c1c0ab84491a2a42d2089c17f0306025c11d82370d5600c4aa2908d02261c6c39d91af20b10ede04b809d20ba1f7ca64823b06e21a3c82b83b6880b1a5420245438306) (q (ReplayFast.packedGroup 6 0x34bc2204001801e4ce4032815902aa0b04a998045001201cc03d80750002023c0bf972703ba50d4bd08cf501fe091487c80991692388409a8d64811f4ce416082d502b254cc039808f015e060c4b08659021a0c8494796870145043616082451c1a43e436287e91c0102be03d80751c4204cc725408fa6720b040ac807306fe3d6c04787d50f222d2485995ad018648846a887950125023e0ac82c106fe3d6c4b08e0d043622c46978b488003003c0328159058254cc022807300ea00040bf89610cb2242c057837f0062086c04784f6815f01d4000806700f63ab476481391afd023e1228d2f1162212a032c00f05820024a63935b2d0e465c03287670eca2584a164045801e581400ac2c11229003eb02800f001201ec03a8079069e023c00a894112b60cf48068e7d13020a8c80d828b233d0056004800f011e0d3c03b807b00ea01e499e833b101220347c18e7d0fda23340bf8ee91f7e02bc7538045002902be03b8079267a2034466880b10b601ec2d180af12ce4c643e089652dae258a057c07700f24cf440387ff06761cc415d9660811f01dc03d894312e226344ae832d068245fc405880d10b6233498c911d1d56262c2d196d71311003e0048077001e168cb02808f128625c44ae832d22fe464c753408fac0a003c2d1800900ee01d403c801512024cf4b6688090e621fb4022c3c912d9005603b807906b22502007c009002a01e4022808f001e01d4735817f1f3a02bc0e68970815f01e40478045015e58141a7895d0682403a057c009011e003c03a8079008a39ac0bf8f9d021a0cec057410d92a207344a1408f801201dc03c808f12a2250c4a0933d0203201440b9008811f01d403c808f159a25c42d3897b13020f243f7884125f6111c4b9408f8012005404785a700ee01e41968317101220fc057898b1326111c97d8982815f01dc03c832d062e20243f68075015b0f240b0408f815a581404740ad867a4692047c95d0676256a022c00f2a8e002435486a30d5601140478015015e05fc49c810120b202b41ab86e90bba41b2080c6a303061da40bf874f1f6e177482140af80121aa4022808f001e551c03a8e811d363a5405686ed055e39ca047c0450d561a8c354800f093a382403a8e9b2a8e3a04004909d02ae02b41598e730dd63a6404784d102021362047c07502b61074205892c808b1aac00486a9213a003c0578045021a023c0abc009002a055c79e837102b605b6369892c82b71cdca87408f893a1aac354909d293e023c39b86630d1a556c0fc408fa93e1aacaa386a9011e146c0b6937f0e361ce43b5979f0369023e496949f002a1aac33c8e750e721b4c047410d808a02bc0078009002a551c2ea80750ed639fa022c6ab0012003c70480150bae05fc03985d51d96050c09b8db130b60114b9b810d02da06b425f842681f71b4c0b040af80121aa40078015015e003c07d87390012005435586a900ea056c74b85d91c9e0694b93949f1ce9056e00780750012005435485d71c9e5c9c84041018182146c80340fb80ea002400a86a901f634dc08084b102b6393c2e9808f0b52252c37b898882b7002400a80fb0202127435586a9213a01d40c090812e5619e474284bf0a3637dc0b6979f0449040635480750baa3a5a07dc009002a1aa4057c17f1c12175c2ea8fd4811f16a44e2400f811e1aa4047800900ee01d403c86a30d56003c71d8f91020238247c589391efa1bb41b88993130216549b196cd0e5e2712007c08f0012427400780af05164ada057c0af1c12002c05980b100ee01d47158e3f1c7a38bc078d2590c6e46ea057c07700ea02bc7048e290bae0402057c009093a3824a98868d0965003e04786ab0d46002403b8075015e38e408080fb12723dec2eb8f6d01e2003c75f95d31f0e13ec3ee82a3130904060048014815f023c3558009002a02bc07dc3710b5216549b189c4815f176425b80fb015e260c2d3851b131503ee4a2851b0b4e2532057c07500f20cd2047c07700f23ddc6ff80091c123dd42ea801580ee01d403c898d159a254499e88090fda0f244e94009836200540b885c500ea01ec03c8e690202002473e92411ae5002603d817100ea0054004815b1d2500260d8808f020200540b885c502da02bc03d80751bda39f407d852b0a1601ec03a85c502da388403c8e69106202a4059807b00ea18cc32e80091cb503ee00a807500f605c408085c51bda39f4047816d1c4202bc747850f01f5056e057815a8363023c080801502e202bc03a807b00f239a406a85c501a644dc08a937f02da388474795451cfa06c425686a71d0e1c6c289873901f506c603d807503d105c60578101011e005403a81b101aa034c25484a506a607dc0b8816d26fe527c22186ab0e36094439d8737036a24b483a8225081506c60578101011e00540d881f71bfe08e403a80791bda3994131940b234e0972131c07900ea37fc0b68e171cd642cc1288e670a2603ea12ed137005a42ec9b7844c84730a448a141f7802a37fc08081f72336450a0fbc015015e098a0d8c0af0202023c00a80750d5206c439c873b0e6e0d3c496979f20ea05c4205816d03ed06c6080808f0d5206c498b817126fe527c7634171815e005403b80751c7605c471f41b18d5200540d885a1031600540d287d483ef08940da41b1815e040404780152166) (ReplayFast.packedGroup 6 0x26004800f8fd6241c03a807902c20f2447a4009808a4ce40228009040a5bfc03982c101ca3d5c0ff932725fe0cdc00087d9047a228c84288550e8a01940b1808f0e36180c496800f000e01ec33880010fb21d14003807301ca08147ab871b0c0624b439385f703fe271c89489a10b5e267a03dc0010fb201dc03d977b0ac2272a007c07301ca3d5c38d8603125a17dc00087d910da1d1403c8801001e0e0c1d084cd0006015430a8af50d0640441e289c0811f0bcc0074065adfe08f4160984301ca4bfc0398f4306ea0a740a5404592022014032400fa62a0002004c001008a023c004800f0fb226d2032c065120d003e0008907001201144ce846d11464214047880500ee01e4392933d057e25dc980823d066e003c4db400991464214022808f10aa01dc03d92f501460024056891d0d9200043a28073124a08141058e0f01b24bb499080af25aa1ddc990844700f601e42f185e721ae38347cc8f26815f111c36480010e8a02e42f09264815b2014483800100ee01e4392933d12e608f43168337001e26b2051c08f0fb20002047c85500e601dc03d808f0bfa002448b92f5014625144a68593183e047414b93970fa619243bd40a38fd6241c03a80790159023e48b808f0fd6241c03a8079015a01ec03b885525ea20144838079128a253499e89410fa6256446b86b914a9023e3f5890700ea01e44a983c913ad011645190850002023c057810d2bea1fac0ff80a312a601ec03b885525ea1fac0ff80a3129a113c402890700f24cf44a0804511ae295435d8958808b01cc022410d801201ec03b8855015e4bd4402810d120e0004039807700f21f6410583c113964aec99e86d112fa3d0c11e82c12865043603b8805120e000403c87d90e4a4cf44be823d2e520cdc00789d6815f1fac00089b52bea07fc05187d91291028e483807500f20cc412b408f907a023c48b409990f60002047c07b00ea1afc9a1404582a240047ad400f8ede4e9c368980112590026afa8001920e0004004800f066601dc03a81c3008a24fcab388170f8e05ec2c0858b129a4d244a440458012000449d830b008a309c4a840458012000449d830b001e01dc03c92f90f8a45cc99e96ff1281000600781c3001e0ccc03b8075000205ec2c0858b123a4d2448b40018f9a207400088f92ace003a000c00f0666002449d800100ee01d403c873b02c20a8c1e482af0fda206c1ae833706160afc7bc83052dfe4b52007c00111a5002600480a3127601dc03d800f008a26344e48581011e2c4404c87c90f8a1ffc88585610aba157ca6b89bf0b461c0c385873900aa149c4b3811b2655026600480450146003c4e48581131a0ccc03b80750265023e4e480991319011600780a31276000403b807b011e17f4057898b1326160402292f510b6232c3df8c371052598c4ae892d287625c2022c9930146262c49d877500ee0114350864102d902be047800f00f601e4057858102ae043409c86f309ba52ec48b41398d9224ec3ba800100e6609c9bb859712ee26bc11e804d23225e2445a820f0c9632da086c0af01330ccc03b807b00ea0262057c0a31239023e00780a3011e272c051898b06661b2449d8775304e0ca42cb89a1021a26c2047c93b0eea003c004807700f601d40478171015e0ccc09c98270b2e26d404cc4e1013104e6199858100ee01d409c8134815f01dc03d8075131e011435f92f5071602bc42c41718b0224ec3ba807700f601d42b08859107e609c2cb8157131e4d044c2415780ee01ec2718075066602660e18492811f023c2c0807700ea0ccc04c885d02731f3c099c1c302f5026603b807b25ea1b2449d8775304e0ca42cb899c808b26149f28988801f000400488ef0132216c00780448133028c00088ed00ee01ec97a856111ce4f94475404580022364364800911de2384051893b1016232c04c953d047a1b441948406801f028c00088ed008a216c007404580ee01ec97a856111ce0154475400f9016003a004c0a3000201dc03d800911c223b498c804510ba2364406800f813204cc49d4009814624ec004832f066625c44c592ff066e5814007895c8013161c051807700f601d4004898b263221743e781c502f50026051893b00ee01ec97c81c90f8a1f3488581ef103a4c64004813386165bfa004c00906bd028e0518906821b01ec03a86bf0716237c057c83f08b9028e051807700f202bc199858725f21f143e79173267a043409989ad026a26043d689d6826b1c7c78e4133821a01dc03c80a3015e4be43e29173267a24944c0410d80ee01e405180af25f21f148b9933d210a1f2c41f87cf0b0e0ccc49d800100e601ec03a845b020204344928c2f12fa256c2fe83b10ac904364b987ad134d040638f94fa815f028c000807b00ea02bc49288e511e2116c41d908505824bfc19b893b000246149d388eb125a1ce427688bc815f028c00088dd02020262051c6c91276248c3ba94368133000403b807911ba4cf4470408f9276260c61b898c80cb01dc03c933c800324ec13b8000808b0cf4007c07700f64c648c3974080130cf44b24001ac0a003c1608045001201cc032815905aa4ce404780010e721cdc3a5874d00a24a2c04c821919664f24a56804724390266160832119ea34bcb4386792442325a047c2c10b3e30fcae98c55149e0e5c32c832119ea))) (q (ReplayFast.packedGroup 6 0x2f46db8865004a0c2c0418dfb193502f6b838865004a0c2ca2780570106082430f804f000a0afc18493b7018e1c6c0f092a9022a1f5c23784730316027e3d482608107082430f804f057e0e7c0418309276e031c7ab85aa8107082415f8db71eae1c6a02bc86506160094a27804f2e0e001415f83730772015c23087d680af0afc02783730772015c10994ad03e24a3a02bc2bf26ba013c1b983b90b3a00a40cd4025809e0afc0129263004a21940028057009e0c2c109869b0b75015e0128029057e081402b97b721f1015e15f807b249500a602780272296084c36793d6804b219418582bf041200943f293f3133224f2012c61f000a1894b9682210cc2189c01280810106032493940258c3e0014312866104120afc87c91030c3e0014312972d04422194177820d0c4e5c1c15f9379022a1f5ca63920908c24274939401d800635a2002c029013e00741b794b9057e00140128db70bbd009600e836f057e52e404f8029000a0c1418596c302960782002c36f00ae52e415f8025003202f4002968521be030c06991350612195c62b9449077502f602b836f29720afc05e80d5226a0f84c1d40bd86de5b2400c8025057e0f942fd824700aa04cca074029803a0dbca5c82bf00525b8405e85192dd900a638a801d06de00a4b4280bd0bf6006451682468053007404f8125005242b41b783e50bf652e407983cd0bf61c5402a96552d8503ce1e682bf26ba5b0a014c36f29720afc0648028813f007415f809f03e20b5a05ec00501a604aa04fc02b004e006c02b836f29720afc485809f07ca0f8c10f906300f214641dd80bd03e65c1c3448dfb20ca57d414a96b525623c94031409f804e030c06984a52892363c363923880af015c305809f048a533a02bcdbf06de52e402b80192f7603cc91196c918ae0014010923a81e75eec00c836f0c0617f4a1c97fd281d02f6015801b091a577a04fc02b003636fc1b782bf07ca0f8c6ef821f09ca1464abc95df07760c2c4228fd080af36fc15f8029a1f2526200ec057005e00b415f802906f20074603837b03320fa4061806f2fc2100c02b82bf01e64aba02bc86500ae027c05e830b057e042c06981a9036e0f8c87685ef09ca33fa085c86500ae027c05e82f129720afc085810d021f07ec293410d8216219402b809f017a36dc18584f10d363d6cb61410b90ca015c04f80bd06160f8c06a884506a503162cd85ec817b52e415f80c507c60f9c6c980d3017a194432291a0818b015c432830b013e03141f08698818b03141f2409f86164fa42014057857e491c9538057018a027c1108138818b0afc87586510a32601204fc10d093e1364062924710ca4a9c086849f03ea015c04f810b061652e415f87630ece043c06b81270b7a601493f90d50be2197444094c725c608ca087d0b9004e020400b807d021e084c3d384d4818b2194086849f0616031406b814b8aa624f2062c865248e4a9c086849f00ae0afc0628127300a087c32b865f14a6145452c804b02ae06e40a592aa82af07d444082608217127c18582bf055211fc06b8127300a087c32b8a5304165b0a04fc09f018e4a7a04fc2af00ae4a9c923810d057e027cb768519300a088415a409f869a4a9c923849f057e181c32b9805024a049c018810b04163d2441a4057821a127c6db8c5310ca4a9c92382bf013e015c0ab81af293205a4099802b0c0e5074b7e4169855232a20abc865021a027c24f8db718a6491c0ab82cb239e062c2f4971682af04340ab886480af219408682bf093e027ca5c9247254e0bbc1788db718a6015c0a58157a3d607d4178826082970b5c3c781850b42610202bc019035e37b4b7e81650b2a015c0c68e4930a9027e15f809f00960b5a04fd247013e06bc24f8db718a64a9c18582bf27364a9423a84672d86444c0158133013a05a49648cfe8267294c2fd8212813f0c2c923809f1b6e0b2c018804b2d85027e24f8db718a6006c9cd8475013e11dcb8b409f8b72061c04f410da48e4a9c099810c82736014099c5190c065bb2087cd590405043607f81f504c103ce39d864f0d3103c6bff8b4081b313bc1e99526817334bc95c40b3869e5a1c18040b181e61d8cbd840af8a9e2c9a056c1c5038631d2054c6731655028e580838b161d0266690876d1a35023eb068a9c80f703947ab4079840a087c11d944a80ef1af40e49813001501d66078ab480af1c5427680570cc501ce176810f2419019634986990c4a10b2022d333074e502446d81cf245a347c2e18efb03b23c941578fa6801f0004412400b902e523a004c72124c100060008009114a21ec48388f90012002c022800f118a54f4368919111e9002e022800b0002241c47c8009114a1cac3a38675125a19ec00788c512a655ccbac4045920e0cc4004881711f24914005c8f9001223144528001120e1d143958747067a54f4368800b0c6618dc022975f20ea0c34008400b8012241c40b87fd0152002c05980b10db6221c40991750ff2085c170813b27220d8a022c00100122294ab18926801f0024452800112024624007807700f2241c000872529ee002440b91950dd625b2007c07700f2241c000872529ee002445287fd001602cc05882e3224a03c48c44009920e01dc03c880500124cf44804009801e00241fa80448013002404c40458002003c3ec81a3124d) (q (ReplayFast.packedGroup 6 0x1ae443d88ad103e0004621810311862a02091c1fb0362595c2bc8203000a048c3ec8745042e0864264821f172e01541d0820e843f020c595421991f6020c8ea8a7e842f07ec0d89657057e00140918745042e57d410582050d924f44aea94f505f5085e0fd81b12cae15e40918c67000a13243678bed021644ca107c6931379080e3ec8a7d000231040fd887b115a207c4618c7683f71f640fd41238fb2048c0fdc1a31651048e3ec800110f622b440f8123188229f468d8fe518ed048e091887b115a207c0008203015a5bc40fd8acc8407154453d41fb90f622b440f8fe51595048e0d881032b3e595a081c6b918f5000639281b11b7e000430681a3000621ec00288a3115a421440f81fb0d924bfc11e8387066e0d2c1a49339197a37640ff95cb0da2168c84d86b10d72080c0ec81230996110c06b810305420d7463d42039b7e3d6463d9581224107ee00081a310f622943f580050c1a06c48ac822d124207ec3ad820304a658345964203a7b208c450041fb8002068c43d88a503622284ac28bae83ef1f6454e86bd2bea07fc38e88630f462c04a9a8b2a800305840fa87250e3a06c40fb80012bea1f640ff808f15be2a741278da924be319a0fbc16116521c94afa87d903fe2b7c54e8ab50006093a0fac7250126001434081ef18122f6cafa87d903fe093c5a741ef81261a0439280012bea1f640ff8adf049e2a720d8cadf066627aa026c20d0099048eafa8b8f041636fc35f86b7057e4bfc11e9327066e376465e85a30da21ac47a18163297e42cca8e411da2222982074c123277902ce97f823d2d0e02cc6e640298c1600ac12282cd035a0474aac400185b6068c57181ef05b6068c3958745000203a419981b1005253ac86388a9118a231c0dd88050ffe5f4c07e8b310c06092436481f72ffe1b7c0fa94e913aa121456741f7845a08f483c8ace805307ec16d81a3000206c407480292ace06ec81385a306661d14be980fd0c06600411b81f683f70b6c0d1800101d200a4ab381bb204e168c0d883330e8a5f4c07e86030dbe07de59881f58e8a2124be988d50cda0cf416d81a30bde1324afa94d32bce081443a8d0114de0772014c33d0e562054b07802883630b6c07483330e56591ca3381d70da200a616d80e90346168c01485a30cda1d14be98849125e2f4a014c81f102e0ccc38e88af036200a20cbc1ed2be903a60d189ee800307bc19e82db03461cac38e874723a61e3445288a3115a229c36887fb103e00041ae8a09145e0cccbac8a8c800327bc13e85a309361b4419e83332ace065c07480010db61b9c1ee802983022c147818b288003204c43080290002016417041ef867a05840f4c675119d0786022800483bb1bac37795fa83b708dcb84914283830564b438d2f1f2e07020e2c1c307b106e69ef9018836f0a8cb9e41b58cde114204bc7510eb21ce432640918122025cb9482c718a64c9c8dc81590cb106c635d8438835b0b3477b41a58be641cc678419b83fe27e20c1cfcb012506062c0888482f7128c40741718bfa20cc63981ff0cda089a0b6c86722c904e609c809282af054c59081571e8905a64fe89b882af306c5e740f381e60012041c6d30cde17e435c82db10f60e44a9c87a3230232f445582a710fa1e248ba863f2b72122c0768082829717ec62586628273105c20a845308260fe43158d7c824f057442f85950f1d00763f3801c821b125cb83862e803b0be408683370bf61cfc00180050d16007417796f50cc504363ec95f5024e00143459535087e082415f85fb0e7e4de4086813927e2041209cc2bf0e8a2e9c17d96570f6a4bf41918b810caa04541414127800a1a2ca9a843f04120afc2fd873f0d6e251ca018891245e04140188be327160454a6388e2821b0afc9bc80052a6a10fc10485fb0e7e166cac893e3022a04144d9865a82170afc03c807a81e70eaca0140d5ab020d7a05bc68b016d00060009428810700049d4402980021eba012c00110d1007634586c527e20b2416a40058126009418593e9004a0c2c00e80051dea5b0ca45801d010600146a880f3005235ec2f581411b5900a60128029003a001418583ff01a900a600e80051dea020c012830b0b3200a434d86230c3a506408540f3803a001477a8083004a0c2c0e796c301e6166434d86230c3a042eb9d87e1193503ce012801d061600141f880d59dea354434d88350d0e03542a98f2481ab40846e14083804a0c2c00e88f3266233fa014c6690d35009600e80051b92125c950401d80520074002873f004a219417a949b28ad00a600e8005010600a495080d5010500a601480d586161a6a014c04f0e7e0afc1b989a90606076cacd80290061020e00e9821000a5c1c01288491ba20bd4301972c803b0afc16b82bf003a009443282f706e60014027935d00520ee42ce819b0105031e1b581c308c9020e02786952e0e48dca5684990e2a1f5c238808328d100762fe801d057e0b5c012936d05ee1834104892903c10076b838005018e581400e8dd0818f1a6431287f6817b595416b4057916e059c5214025a93221941859707000a0094388873f289e015c02187d7082a1d0c2f594bb22cd020ec298cbf094635dc8de4057841a189c432830b004a1cfca279707000a1f5c02b91ff24ca134202bc0050fae4aac1304025857e015c30f871b00ae) (ReplayFast.packedGroup 6 0x247c0008f17070207fc10582052efa414c6a98b2a8047008c5938b0f0a5e2c6a011c001014601dc000833d05b6446c2cf802283ef000403b833d05b615e40fb911b0146008e011864d06d907de2bc800f00ee160c0f7c775218a2c02007c001001e1624587844f0c1a141c91480a38d3a13ac88c400f801e2c6c35f80770e3e00040518acb065632ecbda8b268147000416d83f4801f246c0b086bf089e0004124873105b6446c05181ef001e07d60fa83f5159507d638f832b110a22cc3fe9173090907be58780770cda5e242a28b2683bb32ac1498b0e82e3160c71b911b25e204d6118864c82171b0435c8bae81c3024424a40858a9e024a03bcb2f010a2ad43958adf02c2038438e87d92bea023c54e81ff067a093cbfa8eb90d0201dc40b881b01262c3c3f5878902e232aa070c16116520384047960d165e021433d87250e8e22944518805210a1fec56f8ab52a7a40e43688485026903865978b290cf62cbc0428b290e4a1ae44cb87470da22294456886d103e03843d1810b232a04d656597591655042e3648001010a2cbc2368c790c06600496f97af2166600c3358c6d042a14cc56d40e195be2ad459787250e8e22b440f833d2fea2a72042cb2f01c202143ec8b28810b2cbcafa80e1011e0214597887b115a207c4558789114a1fac00181ff02162b7c8ca97f506620cdc5248253045a4bf459482271885042e070800500021b1c93293d109922ca42fe87e118e60e8ca9a843b094e0192042c005057e2cbc43d88ad103e228c842800116da2eac4a78baf232a17f4afa87e12c062d7400e8b9f01c658040f487a317520cdc042904f0435038611a860d165e21ec452886d0006000400280e10bf24e548c08615026a1adc1b48383081a4992070c2bf00022cbc43d88a5000603844e78d250e7e180c38d81350d92042c67c884f19aa1684932809d004206340ed8f60826b31ec456881f114a1fac0478baf232a1b04bfa83312c22310a070cb2f0e4a00141f6800110f622b440f88ab0f1222943f5800302de1ae484c8135011e54b437c86d5153a2b7caf2833101c209620dfc33f037d04d6597887b114a21b400186b90e4a42641c180010a0e04d405141d78a962b6a028c00500a106d61638c5306424b9419141b18986297a09ac09d0d8e184c30c85f70706076c4e1410396f204540c540f18da21b4c07840af896a024a056c389012502a638f94f8813315e48628a1080ef1a0403b40858d7a1aec5c54077a4be024a000c085000207744f581d70152026438f876d00ee2ad456f8a9d164e0cf436095968133026460440a9810a2ca405681d70362319c05440ad815a0004388913303ae01dc04281b1011e02bc63b8d231a4237f460440af83ae02ba056c1dd03ae01dc04280ad0ea219b4081816115be2ad459581b51539040e5d58c771a4634842288c08815b07743ba81d7010a06c45948a63015101de0ee800103de1db434681d700ee2a046058c7b1a3a409c67688a9102a040c6854077800201dc11881350d7207740f780010eda075c38f858313d602b456f829b156907be0ee81d7026a01dc0d880a9186e298a0ebd60503b904d60428b2880ef021403b8b28813318cc346809918ee409c67688a9102a3424081c5a3210a55cc49740778206284403b81b102c21ae438f8b2716022cac25b8a26820701dc0ee8775224e02be0d88bf301531c7c0b08adf156a53e4595407783ba00043b68a1116020774000876d0d1a06c409a881f15be27ac59383cd204e2ad2000c001165e01dc0498549161d01de03b866d02060014049808513d62a745948adf156a1b0438f80a90386486439b910914c501de0818005010a06c4157808f015e35244f58a9d02c22ca456f8b5f156a01dc0e1889928ce1e6c59340af812602bc00293e500a1048eb5e8b26811f023c59641038206021409180930e121cdc28887568247008c08181228047509424b8ceb0045048e09181d91ace30dc3ba85972f12480c9ba4123800a105404b877509be024cbc3812f219e3cf44884103923e021408187630ece447c34a864d1e29040e04281030246082c1028f570a0614143b282870e9a20b2091c20b040a3d5c925410385b2503c00280510e9a1d3c30b968f24f242cc16b94510e2e453c3564085820618140b08103041a0214af78103041a4f4c042877f05a6001409188290619048e08180850d9a048c19480af0125048e002869905f90216081812303ae024c00281ef03ea021458741f58d762c020f7c66d0cee5fcc59540858e4206c444288c502060774414808519a62fdc81c8c5e810b1c8425a838510ee117c1508085246907760008b2e83af00040eb807f165d075e58781030002042434785351a19040e0008b2f02064554081807f0456075c67c85351a15075e081822b00fe075c56d853518d9075e0478103045606c40eb8b8b14ba330435e954d1e95075e0478103036227ac35d822b161e002440f8f4a824752f4660858d14d5040e00081b100eb00145978161156a2b7c0478dfd0e62075c59586d10d121cdc0a540018246040c00081b113d6058454e86bd2cae22fc0d1807503ba2ca40fb81f48247048c0b08c67046200140f78ab482472fcc0fd81b12cae068c09188bf00022ca44f5816100ea07740fb41fb82062922091c1f502c1040e0fd81230406))))) (q (q (q (ReplayFast.packedGroup 6 0x540b380830b06023c0bc8a070b1a098c5c64179802a00340b380830b061d6c43d88a701d21c7418a800104c60962047c5830b0a15ec2c38001062a098c4ff408381061ae400a81670aa22eca041c015001a000c07488be802b3124047875b01060054b3e860d02f221ec1638d5f0e8222944369313032e06c41c1861903fe16c20d8c6c71abe0b1c2cd83cf036a13140d8844308f5065e04180152cfa023c0bc82c70eb621ec452886d262600042be857f0b9e09d20bcd11b01ab11b45a3872b02f1023e074808f0cf62932047c083002a59f43fa911b011e1c940bc408f802a01dc0418dbf0c1a446c160967d000203a443d8197041e229445686c70992413c0c7881f0f0e2e6c10d9281066e168c06a40338a7e333a00ac7f5010603a46df801510f60b1c45280ef000200cc4509585043900ce041808f1b7e0054077800110f6228c84288a510aa0b1c2e7857d0afe09d40198cf104ba2e52019c077209e1b1c2cd85af22520cdca638321028e055412282430ac23d6421b8033090109d65c3825d1991083e5b8825715b503be0ae8d6b01de0d248fb40158106023c392801502f31d1c453860d08da2e3c074871d00025d1c8c5857d15f9023e0418745011e1e4c03b408f84c618345c7808310f60b1c452886d1495020e04193e5011e00040d1887b114a03a4306871d02f2083cb118884832f2e3cb2b4179811e00040d1887b114a03a40bc8581114256142a58b9a82f3113c04785cf0002068c0748a0d2cae095c500825d172d023e04181a3058e50745da85f7028e023c9a381a310f622943e3886d00061834afa81ff0c261d6c35f8b992a06047408c81788107020c047819684c708c403b408f89ce165c0d1860d2bea07fc047873f10f62294436800301c629949b241978106183400b819722b1049e1c1974729a20002041c1a310f6229404196950d82049c56d8089031d020e041826284df000c50688be84c72a6429a8a9a8107173c03b84c9034604c422781a30106097603b83ed10f622b440f88ab0f12000c56d83c71d4641eca478289091e03ac25d81951086244c012408381d2068c3608257000201dc0d1808301c61cfc01491070c060e948da4259a5065d1c5c642578afa595a10ec21d1749049e07484f9034621ec45280892e9103a60748257148a096443d88a510da0afc00180e90eba18343a288652d8607fc24c8cb32302184c07185f70e7e1c6c12e84f70fa6049a12ec259000621ec452886d0eba07fc30985f7057e507400080772302038c1ed861907061c1c6df885501d21d7c3a2825d008e098ca638321028e0554121855b1e1e059c3bb928b0b4e0afc588884f1719098e12c873f2111097603b82590eba07fc8c080e307b6183465984991b7e47cc8a98275043509663a2830d2dfe03a412bc54b16b503a63ae860d00ee08c412b800d000621ec452886d100603a212bc7250c1a005c3fa934904ad005e03b8875002e084cafa425780ee1d74306801b0e8e229443688032bea52b48ac87b484a718342fb86031262184a128c6bf2c5107061cc85fd27e21b141048f5b02a2186c34b81c12bed05c62cf823118aa415c017860b02e109363ec8aa2848f0cdc9808bca847314c404942358462087a119c02f0b71089619e8d0484434a3439a421f800a3cea00fc005003d0866072958881eb056411e80f5029e1ac41c686032f290336ae980cd2232281491492f31925085eac991e2842b1c7c8ad420f8b0215f4ac342039aa210b404941fb96422c7c57f8a37161907be1188582833f0d2c16741698eda2c82063c23102d2031c9dd8c3c818f05a411880c7033e13242f781bb18d65bc440b8a35163227d429a97db0d7234620cfcb110a6a344a063c0c710f622b440f88a502d208c41c784c90bde06ec29f8a292de22b6c63882e7147905a6b0280c78c1a068c06380010b26067c1a781691c0a07645e481ef307a07de09b8f0c83df18340d180c70002164c0cf81691c0a2f240ec834f307a3b120b4c34f061a350479c81371dc1031e063834f03de38140ec8bc9307a3f0a063c55504620d3c0638e05162207640b48bc902323b1407c8cc2818f0d3c1868d41018e3eb4770921521cd07d629d856683df0d3c1868d41206507763bb927882fb1c5449a41778d92357cb94823d0c523d74671417183da186a091caab049e2a3a085d5f50b5a4cb2051c6b92ae1023eac6923680ef154c049400f81f23eb2000cadf001e000459440758e6e1dd40be4001800201dc04788290e8a2a7419880748003000403b817702160cf4398808f0fa217ec344882900fe31cc54e8123161e2c0452483310689023e0518ab502e22cac0b090390da623243c481dd011e0eb454e41dd80ee00046d98109113e2c043368a6d012505c60078b288217028c55a400f801e028eb028076801f003c55a40238d9208f4b948091062609c2007c0a30662003c0478023021601dc38f958b03ba4bc2051c00f1539008e000800f021601dc38f86c72d72429404780230662093471b911b0269008e03b80012d72008c368800f011e0b6c5d786d3175a1cdcbff92df045a5ebc89298d516ba1d3cb7f4023801e01dc0008a9d2a7a23140b8818e801f058400780770002008c2cd81ee80470cf4011809307de07dc35c800104921cc416d81f48047003c19e80231602) (q (ReplayFast.packedGroup 6 0x20403d403b80661ae433d802500ae57d40ff81a310f622944368619070600ec9dc87010af214040114083a6f62de202bc02500761834041802280770094011860d0e8a005400380330d9208f402b8c5d00760034665887b058e22b43bb83612566296a01dc01500661c94047803a80af00543648023004a1ca402b93d1011e068c2699118811f0054364802327a2165c11e8025058e564caae9327011e368c04884d301c20564519918d2b1a1a94a37408f804657d474f81ff288a426202bc0150d92008c3a2800d058e5ca43bb9327066e355c9598099028e58fc000403b87ea068a019c025004618343a28015000e00ca011c7f50076008c0d18015004a092402b872517f626ac6318747067a229445188ad23a61e3440287fb103e126c1fa8c312dde0b8cb789079232a06440f340578076009456c8023034600541fa9189115a207c45187fb210a229440286b90076008c0d18015004a1c745ea92bb0f1a1b442d18f0700ae2f0419596f1232a22140dd82a108d22d1a02bc023007600945ea81e90e4a00541248485158900ee01181a3002a0fd43a2803b0fea1c943a388a510da09440ff96c2807700ec01189550fea008c56d832b0e3a462445288a3115a229c4029085103e0a641ae80010542068c00a86c90e4a0f0ca3a89c70b46066a01dc54b158d008e2a58023004a2bf2011c0250076015c00a8d5f014621ec4519085114a21b4001802280af015c2418ada80af21ec45282bf004a028c436800300ae463c9b4405790f61c7445382990002009458a82bf002a03949f580570d862d9403c86a480af0afc43d88a510da000c00a81ff040a094c082873f162900ee01280a310f6229443688a70006005438e95f503fe184c9b485f70076082c10280570532261c4428001162216345b9863111d21e0202bd36b0077000c01280a310f6229443695f503fe184c2fb9369002a082c10280e30e7e46d4b31402580ee08c400a846d10f622944368745004a015c01d8383196a3be4a8f403b8c1a1a4c01d808f0b321324903408f84620e3a01dd79f00761ddc090842a8077132421780670075015e00a8233002a1b3c9e8846d00ee0e043068745004a1a4c15f800300ae00c4092808f26724bfc11e932702be0d24ae5815903ca2fa40ec8414811f005436793d108da01dc1c08745000621ec452886d004a023c0338095013a015c0188125057e05f430686931b721052047c6cf27a20e0402b8031024a0afc0cc85f70e82023c0ff88370c25023e15f828d105602948fe830880af0afc0724025802a11b415f80e5002a01dc23682bf0d9e4f4439f86030e3601e46a980570b32023c0188115264e264400a860300ee132436793d10e8a08c415f873f0e3601e401296c3018e10dc0ff800110f6228c84288a510da000c06a83832a0e097c06586d101d21ae4ade8a29121a595a074c00110f6229442a8b97034a16bc61d8cbc81ab186435c92ac818f1b3c947825f21ad023e2648599088a2f9202bc46d057e1cfc301871b002a1b3c3a2926500ae4bfc0a7819f264d015e00a86cf0e8a499403b846d057e4f4439f86030e3601e401285c30002137443d870d018d009653a8104802f15bc000401580ae03543fa808f10f622ac3c480151d46058200ac08f10f622b440f88ab0f12015c0b385cf002e113c03b83ed0fea035400a80e90292058483d82a30dae1b540e584bb037e210c47e802481ab015c0b3811d0002049c9a380d4824f03543a2807704625a7a08ec0d5011e03a43068263041d035602b81670b9e005a047c05702ce173c236801680af03a43a2871d00ee023c06a85cf001a21ec45288ad130e207c02b8a970462160c4428fe50d6e4994506405781aa173c3fa807701d218345b8805703de22fa06aca93011e1fd40749189067622b440f835d01d6035400b40ebabe62eca06ac0770462152c54c408f802a2a4202bc0e9001a059c5b7887b16ce261c4524017802e015c047887b115a207c4558789114a1fd415f80d515b6213c56c40d58fea058403b83ed01aa2a5c751907b078e523c24780eb09760a240ca8843121e009206ac015109e2a645ef83c6811f00543068083a7ce033202bc7f50e8a49eca7e883701d21c744428015069e183406a815100ae0abc3a2830d00ee404c81a86930f1a328c09680610a1e3ce202bd54b12a9005e02b81a301d2183403b8083002e08c400d95f5295a07fc0f8808f024e1afc08e412790f6229443680030e3a18641c1922d0302000208ec0150d6e1b04a8186af16b21b44158408f80ee020c118860d011e1afc08e408f8e3a03a40d1800310f6229c452886d010601dc11895f503fe186409389e48107020c4f08083002a276c0d1814913bd020e0d1887b114a00540478083031e162c563814990f622b440f833b078e04c2041c1a3010605242c58a9882930054047887b114e2294074860d0e3a08544428b6110f6228c84282b128ea1b442d18f03171d023e43d88a5002a2b6c2c5808f16ae45745ba408f800603a40d340838106068c0748c6704dd020e00081a301d2183410780010b0200540d1887b114a229c074818f042a00045b0887b115a207c4519085114a2014001814905624524a3a91951be64cf424d827d037a071c15e8957060d015e0d18003002a03a4306816716de2b3402b9148802b) (ReplayFast.packedGroup 6 0x4ce42638cb323de17b49e4811280af00dc36382c103a205640aa81471b7e023c3b1800300ba0b5cb7f821f2e0a07fc65981eb29760c340e788750e22524c52782d9047e0cdc0e981712efa2a240f44037848a0b5c79d800500f601749e8824b02b2015c0aa82450b36031c01b8cb303a617ac8f793c9036a0d4421a407b81ae061c11a80ef00ba06c400180c727a2035c360871f01c615f4855958b01d20cdc00284c900f5091638b824504960c7c3594245848a092e16081d0848b10dc04780d700061b0438f81470496038c0c3824484974f440ac805780ba0b0416b938d043e32cc93d8057297509162be90a0848700c412294690d6612a40294037aa862f9ca5682b928d20c84359829d006e458c254808306fa014a0e8c3270b3601744cd9338811f166c02e815d0582023c1934187866203ba07acfc92569039e02993ce81af017408140cb85460c9c191822d066e56ca063c15d1b7e093c3b480c70196035c38c8323064e0a549da40d7849e00042f381868197096413182e2818f093c06580c704c60b8c13a84af2add032e1218327064a1c5cc0840c7849e061c12780c705c606ac90040c7849e032c0d680d7017e039c835900500625a1c93b80c704a21aac15a85ca81cf1e3c99c40d781ae092c0d497570001032e129825d04e901f6afe878f0c5d017607a859b1b7e01740aa815925fe032c18d86c903a2096c1a4807d231a42ec5f3865929061cfc073802484b71b246df938922c60b9a0b8c1912d0605c20e8c6c91b7e09cc24a405d80ba531a089c4ab04050176089805d01ea07441a580f50b360624160832704be59d207ac0f5049e096a07ad32902a20fd42d382c701ea216c465930112be0cdc368877281eb051c98c84370d9203d2173c38d1e850b8e0ae824f04ed0b860a8854501c5039e04e85a10d9e1df41e580e700620e6c10f41eb8b2e31540f5803085bf034c06180c918390b662cb85090bea17c403497cb04c1005e126801685a75a1c69784d8859719b4be991090e760b2655d81610cde2ae215ec1ab29290ad63a080a481270fdc04942b387f6024a158c3ff01250aa62008092854f103c049429f87fa024a14cc4b901250a4e1f8809285231024049428d8822024a145c53701250a2633e80928507155427b427f8aaa172213ec555226d00062b8800084ef15cc00042758aea0002137c577000109b6223800084c71124000425d8896000212cc5b70001095e2da800082c7058c000415d82ba0002129c4f30001094627a8000849f1654000424d8b22000211bc58f0001089e276800082fb05f43dc421da10e0332048c37d0f4901f603e8090808b08ac02242158af61692108c5db2589081638f896a83cb20e41da41c58e5a07a20cbc005034906560f28205032e08c40028195023a059c08280ef038a03a20cac19727ca0652107d3490001081611a819683cb07949a4819782ce162c0714195832e06543bb88d083e7244404941f19f525d847c986391641007690e801c8007000c59e40f1800603c20f0c00303c10116001804483df000c25041e980062d020b9c00302e5079e0018c2283cb000c53341db800628d20ebc0031989072e0018d74838f000c50f41bf80062eea0dec00317ad06c60018f24834f000c5dc41a580062f420d1c00313b1067e00196708337000cad34197800656920cac00319bd06460018d18831f000c6424181800632220bcc003172505c60018ce882cf000c4fa415f8006283a0a8c003166d053e001893c8293000c5ce4127800634a2092c0031871048e0018c12823b000c56a410b80062c2a082c0031649040e0018aa681df000c57440e980062afa071c003163103860018d0681ab1b2c1ce85e481970c74aa340c7ad4e0002035c0930bd601ac3eb40b789ce0002052c2c70e350266364860b1e0e08ec0ed8036811f266c16b407b8d8e1e1c1ca821a80ef1b2430182372e121b7c14f405781de05c427b4033a7ee027408140258e3646e40a796f9029e08f4abb402383e65cbc295401d943a024a001c5510005005635e8160801b1f6c0004003801a005459895f50fb207fc00e800302c22a7c392800d1662093c570401d802a2b840068b310fb22a7cafa81ff0e4a01dc55b833d02c2093c0f4925f0049005603b80152bea1f64108820903fe058400e93f129ea008c01987270cea048c19e81e880670584012c6c52bea1f6403b871d0a964dcc54c8b1515620cc435e95352806562c0e080888047005403b95f5041208449f894f503ad007603b801502c257d410482110fb21c7443d88a511464214011801d12122a4c56094f50d7a0cb456d888504ae1624000810b15b1007643d88ad103e22ac3c4800300ee05843ec8025006654d400e868b250a02dc52486d12a7657aa019c24d27262b42012c87b11464214455878900065aa43698ea31521008e03b80152bea08241088dbf29ea075c03b95f5041208446df94f510f622ac3c488a50fd6000c0b081ff0fb217f411387e12d2900565c1800d802a0094011800d0e2a1c6427484e72bea1b24102807b0c3500360118745006649ec006403b8d9209b431d82708067008c01986bf000621ec452886d2bea07fc30c83830a0900ce019867b0d72009402b95f503fe068c43d88a510da184c2fb8023002a1b2401d871909d2139c30d8a3300f7))) (q (ReplayFast.packedGroup 6 0x7c81a407b811e009400a823100f5023e00a8231000e01440d888490d36476a041c0150462001c9f392ef00a20b5203dc005069d01e6003805080d703bc0128167023a076c0de80030e3e06543b0881f118501960d381d7000606c40b383370e3e0cec08e810b25fa08b412a406383623d2a02ec161032a1c7c75c80ee802f02dc00b405781c202dc8704033882a105c03186f102c1008e2c488b90f0621c4428847c804355d478d91f0802b0584071801502ce03bc00a81950232008401280230e423ae40814023866e531c0a38015032a017439088ba8043017452a881702e60ccc0e1835e802b005406b80ef00420cac08e4021804202f401980ef002a035c0b0806b00ba038c15f80e50e422214462811d029e5aa40f4853500460412019c0ef002a035c010805d029205e40f781b10e425a6a011c2bf010601e46a9401581de058400a807b0d8a0d1c0118eb906760472011c0210179005600a802102c20474198805d2726205c40280bd110a1bec37f81b7011e41da010c06b000a031c0b0805700ba1b1c9e892650992413c3c380652a6a00cc01082132931008605286c700ba01ac0b080c700ca015c9e8800524ca413c264878700662de4010802b04823d8404c83db0046145c2f740998d8e0a0c1368c172d85019600286c724ca13243c393d100ae472c032869301aa027404c9411031a077c2f3817d192d03560f497d303621b4c37a888f210a5aa40774065800a1b1c93284c90bfa0e8c8b48d2d0fc231cc21d979f00c9031e052811c806700ccac440a58d8e0052035c06b00f60472035c0ef01d201ac05280bd8216162407140a585760cac187834f034a01741868d4d110a46a43fe81bb01f21cc49ef888280d70c3c1a781a500ba01ac05281b1055e352a052c32b00ba09246d98003068e1cc40b088a1020223043fe8095901a1212035c30f069e06942c1806b0d9e36cc9eb830d296a548c34d8849206901ae0d88161065656d4892822d0d8e03c202ec16100ba1aec085405d8d6e068c35c800303ce36cc02e820d0bfa037c3bf916901aa20cca008a53003d01762fe8601040e08ec07a404d83a63ada025c12d01e5010e0ec890480533b3476786eb1d810096012918d047a3cecac994b32e520cdc16393272aba1b24026805d00520bcc85d8339279e0b3c05286030d265f4c429402990ca3cea012cf3b10ca3cec1639327047a564c36493d100ba009400c802d02c600a405080c301cd00a636493d11e76009401682c7264e045400c8b7902c65ca41788147066e08f4ac9955d009a01740ca809518a605dc22186b1094612b499a80290b3a16640cf819b0ab6216c465877080531b249e88b79066e609c903877700520eec021869100d6509442940298eee17bc8bc86932b99009611e805d004a00a453c94a2804b0b1c11e972905e61b2401286590096085a05dd4b12a6500060ae800080ab0b040634007817a037400180bb000e0a240b04007800e037405d80bd00aa1a6c0d882af061a405a003c0dd017a001c9f281dc82273eb46e3813f1dc103d6138846b0d65037605e8055061a02ec05e93e5266e071c06e40f383b251b2070c02b059a44040f698432f8d02ee272911926624ccc9f280bb017a0154070873d275e5954a0740e18d265f4c0ea40c7b0865f1c19340bd8e72015488f83f3266247043b3824d017a24dc063914f2c964b7a05ed33107e602f439c805509ca02ec20c96551041031e8e0933107e602f439c805509f902f639c8055045602f41f99331126e4a6c1d9839f0c4a032481240bd8d120fca02ac055017a08ac00240bd83c201563a0805509ca0afc05e9330811f08b4078405780ae167c2cd85a1011e1afc35d800327e217f40df80e1024e083482e8281047608bc2a0408f8b42042a02bc59b0b3e023c02b8adb0a8a063a047c59b0ece00542cf8acd0a8a049202bc33b00ae031c127859f011e1c84071408f8af245c40e28579116642148b88703011d015e2cd8057049d031e3b38015023a0cac2cf8adb0ece00542cd8545031e0cac566408f8af21d9c85187730da25fe203ec515040501ee00a86c5006d005606b818701de035c00a807d01e6048c02e81b1018e01ec071857d0e42023c06b40f380ba06c4063807b2c92038a047c2c12cea07fc6d4407d81ae061c163808f06460cdc063807b01c615f439093d1006e035c0798eb901ea072c2fe81ad0b42471c03e877703320a940c881b5088634b411c40f580f6038c39080c70afa0b1c0478323066e035c01b805d27a203cc0d890aa81e7060435e88b32a9e421456e93a701e607a2047c2c7018e01ec071857d0e42017401b80d7028e03d40479607000a0e64448862f03d206c40ff8113066236a4098411383020d0c56e40f582b20b1c9e884db006d023e0ac93d1006e023c0028f5b1065023e0ac82c7018e4f4401b9603048501ee2cf93d1006e0b04b0192cf25a207841cf820904c9015e2d38150806f00dc0a880570a76041202bc03722360b8201bc057271a00dc36382c103a205646df859b0ec6017410f808f2cea01ec8788fc9099e06d2047c0570b3600dc363821f271a0b040e881590ec6017416a830d00f643c42f882690319015e2cd80370d8e087c02b82c103a20554047876300ba03d403d964c81eb03d42f8407b9b7e0b042cd81d3036a) (q (ReplayFast.packedGroup 6 0x1b40378e713062001c39c8019018202fc0b282d70e3220ac0fc80331c8e39444ed403392aa42fc5a2811906cd00ae0018a310006010401582c1000a1ce4a9980328083000c015804105820014a99804900965e2402a805d008601ac0298c4d1eaa0aa47a740438006010402597890e72012416080052a6600ac2188dbf02c21b7466889e30cce010c7e885630829014e00182c10096014c3048ce480a7014c00283f480a7000c020804b2f1201ac700804900561ce416080052a664ce409c971f2e4e50d43cb93b102aa057413f80530a5a016c0b092e111ee158c423406b8006012c39c8c3f058201aa02ec0410056012402a80791bd6378c02e80931be101e614f807880f7073455b4079808200ac02480551bba01741538de680d70ed424892a880bb000c02580412f1213442d084731959015625e8291052637aa025ca310005010e16080051fbe5c7a019c52b0a525c5402a402ba672000c16096ff00a21ce495780412f12001c02480052a6610c46df802b14463d6c7f0803307c2010c329809700ba01acb8f97270f2e4c6c21e98d5009501ae1608049000a54cc13040638eca1d8c05595d717ce3834458824280bb1d0c79e84d909a24e8402a40438082014400284312d2100ce00182c12dfe014439c92af1b7e00ac51180412f120124002953307ca4a9ca1a82ad006500ae00196ff00820144bc482c1000a54cc278811702b200ac061849f095a0c04021402b80065bfc028873900560b049578dbf0032422c27883e50ca617ec099805d00060104028978905820014a9984f1022e05640ec8007009260f420a8161051200a41c98b1280bb0014188404185820014a998041267101564f9935a8083000c16096ff00a21d3426b80070e9e01246df89a900aa1d9c02082032942017438a84f11eb61a54113806307c2429402986ac80c7000cb7f805105821d34024800713520154020820300ba135c6df84f11eb61a54a50876700c6024496f4063809201542cc806280bb135c087404180061d9c16096ff00a21d3426b874f000a0174035859905a63cf4a6389fb13e60102035c4d12f8217849ad89f30a4d017600196b9214a134202ac0032dfe0b04028874d09ae1d3c6df87690c461a54ae8888d0e36288c02e806b014e0154945880f1c9901560018227058222343b48005086201545f8869f2c5e224a035c6c709a1017600182c12dfe01443a6874f0ed2188c34a95d10e36001c4d4804900fa34c400196ff00a2001c160874d09ae01244d482032942188c34a95d10e361d3c02e806383b2098202ec049000e4a2c04886b51c1a012e02d8c8c8093125c99c402580061a34944401f802a586c281401580061d94003859d0b2e167c12680250eb21d4438887130e461cdc39d8c9f03b2005400f84b1009619e4a618cbf27662e3c024805d00c616bc7eb8fa70dd63f62031c1d9111616bc0318d45042a320a031c5af1a8a431c10a8c1080bb2b74590805d1a22301419e816c80bb1b4c7ed8fab0cde2e8a024c5791486291c54388b700921c7c33786d3112a2b7200fc0030eca00943a887370e1e001c3b3805d003e10cc16f8c9680bb000c3b280250ea21c443ac859f002a165c0038737055e0144645805d219101265238a870da615e45218a87116e1c7c2fc86c10b5e012419891c8809316bc64f853b09c631845208bdd010e047c42b8e252a662b32012c0030eca0a1c0018765000e018c0129127050900960318fe300f21c6427584e90432000c2cf802500c61084214859d25b201242cb81d904561d94909824d000e01aa03cc003004a018c21084290b3a167c96c80490b2e0764115876524260934003801500d70abc05a8065971e018407e871f00ca222c9de81a1141501960b0983d11ee57cc25b821480c7000c0038049287e1d94012921300c60fac28287150ece0b7a031c59f0b2e076400380490b3a080caec811104c10126001874d0b3e165c012822b000e13fc90f80152caa0b5c0ec8048804b01e401240498c220982012c0030eca1d543888505000600943b387650eaa1c3c086873b0e26001c1268597193e167402586410b3e07640ba946d025e5e34a998e5301a202fc069804917924bac37080da804b000c3b2807928c5005630280030b2e07643b380250a0a4f5c126859d0af21d941c18007193e0054909839700c65c146b1861106460194034812f204a02fc06995d903fe028464b866d00d61c7c499886b10de421403d81f520b101ee43c8bc9159a1e0c723832b303501ae0ec824720b22cc2034d6050005019600180072c0a0a12031c0030eca0054909859703b2098403490c9243e43f402ed853008500562cb81d9000e5c1c00a82608097000c11584d0809341641458566804b322c28285030b2e492c26880030a0601242cf85970eca0064003801f004a14f201bd067056237ba012c003000e1cec3a6804a803f000c3a8873703e50056001859d2f6e58140964003802a001c001801f27a6011434393c700a2240a00fc015000601140f081b1055e087c18681971021000e0128003006e007c50280148007009402e8002804b007c035801527ce009202ec01f0379000e0eb80030e3e06543b0881f00ba057c03180ee804b009400f80cc80bb007c077800300ca017200fc07b011e009404180150462001c0cb88490d36) (ReplayFast.packedGroup 6 0x2c4a0392190da2052c5d840eb976603acada833d2b161b8c80f413386622a7a098c0a5017202c4570410d98222d4435e95e281d32b6c0868a98809f01a405280b9016203a4a9889750946127c027866481d301a405280b9055e02c4082802b026203a480f82a7203904c603c8161053257ca093c0e30a0657fc0bf80ce824b0284325817b0405048e0588224823b36ec25e8fe8822f34bc1aa9183053a1482005c6bd038629540054113813231ca088cadd2f2e2ffa05dc1b301760d3a087caa315ca0436151816082171fc42ff80a8820f00540038a50806f00bc01b85af0acd0416b4392bc81270454887402f805e0a340498dd4805f375c1589050803700bc013801b043503a6074854112a9040e05a800e820301a49064037806e0a340498de881eb001453840f3895601d600a800707d648c4b8c400380ea000a078c7d1000503be0ad800281b3036400140ed8ef2000a074c7990005039e244800280ff01fc00140cf819e000a072cc370005038e6b8800280bf017c00140e1af62000a06fd7b500050376884800281b75e2400140d7ad72000a06ac76d00050336adf8002818f4d2c00140c1a416000a05ed213000502e63a88002816b1d3c00140b18eea000a055c74d0005029e39c8002814b1cdc00140a38d12000a050c68d000502663478002812f000c03f978916610246001978902d1023e58e83db166502260028a72810f00144f34085800a2862041c00300fe5ff203ec069086101e60348079058254cc160807d026e04ec765813d026e356c6c0407d858201f46ad8d9702863aba03ecf1302823aba03cc069069e46bc03c8d791f8101e603e8f4700d244e403c407d826e3baa03ccdd702863baa037c2c5010a2c4200bc003049a02dc2808397000e484c4f4979f002d01b6003805180a2003a035c003001e001c09a405d802a001cb428ca680b7359c0d592b4800b2b6c002806900b62c446768ab080b701a4558800300b61c7c56d833d000a142c199800f00a2070c41b90c72352168c702808880b7000c002850b15b60ccc58981610fa2010c9b98dfd1629010e00186cd0eea003c028820d142d00363d490ba800b00142c1858100b62c32002cb0d0006010c0068b1300fe00145584043801a2c4c0b08b0d00062b6c0e18333067a559c8bb8815162a4214344953d2f121b445889285010900360018adb0e3e0034588804306162ac40e188370535016e00187390eea08dc113825723ad00360018adb03921c7c199800f0616016c6788c01218e0a6c2d185a70019016e56d81c90e3e1ae402d400d801a028a02dc29b1561016654c86c1162500061278000809f000c114814d0e2a5492025c299015e2c0a024c15d064500e65a98b12801f000cb02800e80232b94bbe8ae2801f003c01c804316660044003854516290046021800f00722c8429d8b32801f000cb20800f00aa012402d902b009200cc6e38011294a01b2008c049006601646e3400f80aa01240198dc700b2000c007804b000e012402a805b20560174008803900864a7c268847300d6323c0278049000e00cc6e391b100db0ac4816406b809239dc80982011fcd017600194d3044602c4c15405b80aa012401984bd1b8d012e02a80490066371c02584bd2055012e02480550066371c025902d0b8e016614690308097015402480330562371a01cc03900aa003c31982290022012402590372ea618dc15b9035264a1a52025c633009612b4370404b809200cc6e38633205a0acc65f90308073000c007863304520044024804b2f0e00e488a93592ea6108428e933e80734734001863300960164bc3807f000e003c11480110092010c81b975320660f5c210929b083a126c6e3902b206200e42ea8b1116620e2c6da405980061ce4285800f0452004402c80492f2a1b8465f80d31a5e0f5c2549031205e40cc80995370a461754076827913c6089cb7f819d04fa3dfa025c633001e012402d804b0dc234bc25784ad0a19012e02d800f0c6608a400880490086012c02e80b909565adc81b8fad0c6e051481a84211b8d0176001863300b6012cbcf800f009201741df94411efe40bc819855704de09dc388951280bb016c025800f0c6608a4008804900ba18dc0358f390a1e40ca035c00f2f3e010c697835507d606bc0d4837904de010482390411f6e10840a28a3880bb3d0428790488097003c3198229002201240219753288202e4025405b8c66016c007804900861b8458e8cbf1a5e12bc037405b96d2016c007863304520044024804301722c7481b97530c6e12ac81a96b7083a577202dc00f0c6608a4008804300b62c7402e806b0c6e175c82385dd083a410a035c5d720910176007804900d640dc02e8fba80d7003c31982290022012431b806b08421074036806f9b3240ca036c00f06aa06a4a36406b801e012481a8fb900bb06a41aa405b801e18cc11480110092010c81d8b1d2ea600442eb835503523ec431e8fba8097004481d850f020d003e025800e80ab00ac1a7400f80865c9c024800f0225012603496ff235d010eb7f8049235e010a029c053052612f46ea40539ba60ac482640438092010c025d6ff069d010e0218049ad32000a021c0030086539c16a8685267e47bc780404380061dd43f940418b5e169c58e4033a8a6000ca12800500560d3c02884970c86)))) (q (q (ReplayFast.packedGroup 6 0x47bc09b8f08805300b40148067172202e2016c007010d00a60038adb1622073407482af00d200040a187a10172024c6d34017800e005a00ec261189e5c146c6812f025a061482c802d2bb211cc00e401f807a458404640018002058400f806905821b2411e933925fe0fd45aa828f0f5202cc14e802901ca60f2010c007162214ec586401f803e001c03481610002008406d8003008603948d7804100ae14d401c8b151626183c3f84041800e036c020853515ba07ec1958ac88083001c06f80868043001c0208069008a2b345e4800102c200840038b110a6a2c72010c00716221c84195858300d2142c0608763156e025c15d80a90d72023c59992f725c20082022c0070b0605840e68545008a01fc003805906565bc440b88a1162501660038ac6808b001c022853b1865011600381fd1619009e910933880030584000801f055e009c06d80d5008a3b7c1658057023e14d400382af00d23a9462780ab12aa3b7202bc0db012219bc58f4045800e007c01380d501b602c400080e901fa0184087864717e223da013c027000e010656d802f8a8a2b82013c0070b0601a400080270e4200bc35c804105460cc4ad8958b00f501060138545153d00be39080fd1542001c2c186bd0662562c04095b0804f001c2c1806900022c440e68058803f001c00f4001800e000400fc05101b601ba000c001000e01fc00bcadd0a6a2b6a000c07f00d2058400b80270546000400f8dfd2b6a2c8436880a50295007e03f8ab28003001c0b08027002e0abc03480010a6a2ac2000c007054601fc19e8dfd28ce08842d185af0dfe3ae42bc85830162037407680f114421c4400f800116e5009e003807f02c2009c9b9853500c1009e00b807f055e01a40b0802f169a37f4ada802716421b4403e85fb01dd00be03f8069055e009c05596351d49009e1a78b451db9007e003834f023e3ca429a895480371c841608da9019615f40ae401780d201fc00b800706620ccc9c385351405005e70094c90746070200ac15d049e0622003c007002a140a003c027019a01a400a806d0a061c5428483970752083c02780071b7e4ce47ab80572202006c0aa8116800f01a400b85cf003e001c02880412ba6076200fc007002e173c032806d002e0d3c003801f008a41640179018808b001c0fa8016805f00540138429084a5a2c05c4017a35e001c0288007002e2b740138045017a08c4590802f00ba018c5668d0f1806332c195871f0d7e1cc407d93cd0afe02dc085938480bb001c02e8b1c805f005401784230a1100be00a802701721c442814017804e005c03680150a12140c21180cc802f005c017805d806e165c01385ed01e6001c028806b01ce010477680f7040500be00b834f006e001c0838075008201740a9802f193201c203ac015006e001c28080b7286a327c03a8152802f018c003801700cb327c1074017804e001c02880bd003e01ac566834f02a6005c03a80c9043a118c4f64063af7a009e3b2850900da0e5c1d480c70082001c034801f018608c40228765020602c41078503193e1c5438c84eb05ae084c8f992e1004e0194031821c80cb0abc032819302220312063c06d0eca1d8c9eb80c7075208cc90b40c78eca1422062c1f11f45030e03681030eca031c03a849f18aa030c05894352192031421a40c7806e1d9428480c5800e01a400f806d0836098204fc0fb0da22aec30180ee81030734606405f8d920b04a99805f047a2d544af95cb013d017ea109599260a08f49c48717308500d6040803730a60a5c4188267006a32fc6b380b10189016e571912f159d01061d48397006e017c02d826703b25ab411880410352086c10e4041802a140c00381d92d5a415c275812b2f42010410794352e1a005428184eb000e04ac15e8037018e064c07d8f07021d031e00380fb16410106003820f286a0af415580070081016e00a85030e22083c1188007006e02c406e8ca501ce016a039cd87026e367202fc397000e00dc1f5841900be50d2007c073001d02d6308800e815731440074077a99a003a027c0ab001d00fe168800e806f00dc050806d009e00fc01b80a11ce2028c1da82030ca202d406380771b820a3481140c7816a00dc0508e71007e028c02783b5024a031c6f085391bc9031e01b80a1007e0a3403c4077855e42ec9ea83391ed201da05ac037014602843cf804f809e07642cc86c7018d013e0078037016a4a2a01fc0ff006e028486180a5009e00fc0348cfd00a1013e00780370142013c24f9531016a2fc2027c0370142430c052804f00d233f2027c0370142014201bc0a5017202c464a80692e4e076401b82330446180c333809d009e0f7c1ea8050813b082c22a404f806e029405c80b103b2180c11997f3009e57243b29053242e432c52985ab0062014408a89910779013e05280b901620764a1a9727006e1d94b0c80ff013a22040c5403780d2029405c80b1009e041400394352d6e083c0ec87850eca038c28181271c16033c11883af07c6086ca1291bf006d024e05881d90eca477a027c0eb009e151456d404f814a02e402780b103b2572404980690b0606ec070805995322ac402c8a15243103862a280ea81271d943b180a501c217ec08988911eb6024cac840eb814a02e40589727276201a4082858303762c4439081310266043407580a50172) (q (ReplayFast.packedGroup 5 0x584008875d0d6e1aec8bb80d7039a2c0a008c0fb00020264001800d067a05843368cb91046060c05780df11ed003600181610002040c336801513c2005cb69800d002202640518ae51972471c0578ad88023001c56d8011003b02841624017800e2b6c398866d00560b04050809915ca2b8c00893670d720cdc16e889b09c2012200ac00715b6162c00a802b014202645728ae30022081419b92ff252d00560038adb0b161c84398804f2da62b0419782bb001a1d848b892690a6a1e2c2d18add05ca089c08d8526801b001c56d86b9001a2b8a001c0070006160c00a858b0b1201a44ee8aaf0d8e035a00ac0070029000e0038003002b01a4558400382c2000c390806915562a3c1988eb9054636a48d74003800e000408180030af201a45588589218a2aba001c00702c200040348ab100062ae4006c0990589000e0348aab00060cac1998aa907ea2772001c007156219b410290e51576028405640018002007401780db002d00060348015259a007ca6391af0002007408c8161001a01a400a92cd003e531c08d8003030a019c0a08021828636aa001c06913ba277c39882bb05ca1e2c3ff88cd10324e9cb7889f1000660f200fc069017500560068261001a000400e811900d2019c0198021003e46bc19e82c100fa4ce419192fd13ba027c00a8047028e15f4350808315650086034834f2d0e009a00fc00d000203e40fb400d82c201a4010800d05460094014806723de61fc99c834f235e00b403c86f11d06400c7f58bc503c6007a016c06923de4ce41a7803300ce0a840108037083e3924295815302ae018401a826a805300940b0800d054600dc034800114ee1bac378807901fe00b4014833d151e0424164402d91aa01a4697808b028601ca014c02508f20002012c06900490036006802923de00040348025008100a600680370376058400e806926720d3c8d78363203e205440f9085274e2aec568953d0656449416b86d10dc60024116871727062c1a012c09301824852010c03700d201dca6582d6801b0abc0348001192a003406d80dd242a1c4c01482d6803b001c000801d02122b6c034816115622854589833d005a00ac160807d267254cc0ff803901aa0094010402d800e1ae456d8ab1158e05041ec88ff161a036c2c1402981ae166c026816b2442010200ec00700d2000415780e9003a036c00180dd0e2600a40208067005a356c96e402d800e2b6c9c38085011237f407a4029800e02c40348a210b36021a00ec00701d20abc56d806900022c440e6802d00520294053871305ae00f400e92150083050c3d0401d800e2c440348261003a54cc4aa403d850a) (ReplayFast.packedGroup 4 0xec495823b252204a401880bf01a6469c877882b00f217bc04d804a800b000c0ff80010d2a1b3402885fd0fbe488c9b0933a8007001c001800d067a0b6c0b08001000a00ac050809900720024008810f1546002c4f8833100350046160805f25fe0a745aa4009800e0004002802b013228540b08003001a0cf40508039020619b422893a72efa2334550881f00120d7c0e681c3166227bc2cd9093260e483c091400982c2000c006833d000219b4228800500560264bbe8aa105b60ccc1fa89ee800b001c001800d067a0584000800902de00140e183330b161c84ab3917723522054842953d0da21b9403c801101461164568401182c21ae4000810315062ce409080128013000c16d834f001a0cf439881610002004400a8017001203ec9d3977d118e016c56787ff037603e415d81b88013001c19e80a10072285459c8ad10d720cac15d80a1067a1cc4081866d00120b9410881371666008c5f88b068013040c3fe878b2e9200242bc91cb160d005e00380010066014434a83df006e079480c811d00a600fc1f09226802b001c19e808713de5df400e89f08023001c000809900220b140434011800e000c006833d0002028c39881610206471c0088b1515a22c1c390832b0b121aec0048eb90f160252008c0010206471c001800d067a))) (q (ReplayFast.packedGroup 3 0x1a400181ff02c2000499c834f235e17340338033243e147c07c8421014201e4003800905ae01a48d7834f05864d845db94711ca22a4c8978a90800f001c07d86ed06b62c52004cf4d026e3bc2002c069000607fc00081030022609c1a791af0012001416b80b50b99001600181ff2052002c00280192c6d002e0008103304e00240348011235e0d3c2e64009800607fc0338cea800b01a40008011235e0d3c36480050142000c0ff902902c20404948812901b2034406991a723c620c411d8031013a0b5c17f85ef307a3f1a002c00303fe40a403481610002040c0158055006601448d78005006e0f7c80c98270c06) (q (ReplayFast.packedGroup 1 0x7ca6391af0006019c07c91391c8e06147cf827b13c1000e000801f00d24b34a6391af0006330c0108ec48007000400181ff001e0b5a000c005055e) (ReplayFast.packedGroup 0 0x16100d200141578001259a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37789 : (runProg 6 (evenMask 217) (s37789,get4 s37789 0) p37789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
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
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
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
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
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
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h63 h64 h74 h76 h84 h90 h94 h96 h108 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37789 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,Z7598,(R u1 Z4 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z4927,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1828,(R Z5470 u120 120),Z1828,Z1828⟩,⟨(R u121 Z2542 121),(R Z6890 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3799,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5033 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1974,(R Z5633 u96 96),Z1974,Z1974⟩,⟨Z2683,Z7006,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4135 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1387,(R (R Z5140 u20 20) u84 84),Z1387,Z1387⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z5776 u120 120),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u57 Z2939 57),(R Z7171 u74 74),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z682,(R Z4411 u120 120),Z682,Z682⟩,⟨Z1706,Z5252,Z1706,Z1706⟩,⟨(R u62 Z2358 62),(R Z6743 u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3326,(R Z7357 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3620,Z7705,(R u65 Z26 65)⟩,⟨Z961,(R Z4966 u96 96),Z961,Z961⟩,⟨Z1854,(R Z5515 u96 96),Z1854,Z1854⟩,⟨Z2598,Z6911,Z2598,Z2598⟩⟩,⟨⟨Z295,Z3854,Z295,Z295⟩,⟨Z1182,(R (R Z5067 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u71 Z2012 71),Z5675,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2751 117),(R Z7038 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z519,(R (R Z4162 u20 20) u84 84),Z519,Z519⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5160 u20 20) u84 84),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2235,Z5823,Z2235,Z2235⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7220,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z723 7),Z4523,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1749,Z5278,Z1749,Z1749⟩,⟨(R u126 Z2394 126),Z6767,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3378,Z7436,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R Z7756 u28 28),(R u1 Z43 1)⟩,⟨(R u117 Z1062 117),(R Z4984 u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1899,Z5560,Z1899,Z1899⟩,⟨Z2635,Z6934,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z321 71),Z3880,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z5102 u20 20) u84 84) u96 96),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2055,Z5709,Z2055,Z2055⟩,⟨(R u62 Z2790 62),(R Z7071 u74 74),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u44 (R u12 Z559 12) 44),Z4199,(R u44 (R u12 Z559 12) 44),(R u44 (R u12 Z559 12) 44)⟩,⟨(R u63 Z1566 63),(R (R Z5185 u20 20) u84 84),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u44 Z2253 44),(R Z6309 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u121 Z3060 121),(R Z7256 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u12 Z769 12),Z4599,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1765,Z5420,Z1765,Z1765⟩,⟨Z2440,Z6831,Z2440,Z2440⟩,⟨Z3447,Z7456,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3756,Z7801,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,Z5006,Z1109,Z1109⟩,⟨Z1951,(R Z5601 u96 96),Z1951,Z1951⟩,⟨Z2660,Z6970,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z338 7),(R Z4071 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1362 u28 28),(R (R (R Z5120 u20 20) u84 84) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2089 57),Z5738,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7128 u28 28) u74 74),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z641,Z4334,Z641,Z641⟩,⟨(R Z1630 u64 64),(R Z5232 u120 120),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2321 u61 61),(R Z6721 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7286,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z811,(R (R (R Z4908 u20 20) u84 84) u96 96),Z811,Z811⟩,⟨Z1808,(R (R Z5440 u96 96) u120 120),Z1808,Z1808⟩,⟨Z2482,Z6858,Z2482,Z2482⟩,⟨Z3506,Z7510,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,Z7641,(R u1 Z12 1)⟩,⟨(R u90 Z899 90),Z4931,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u44 Z1832 44),Z5482,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6894 u74 74),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z268,Z3823,Z268,Z268⟩,⟨(R u7 Z1149 7),(R Z5039 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),(R (R Z5650 u96 96) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2694,Z7019,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4140 u20 20) u84 84) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1393,Z1393⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),Z5790,(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,⟨(R u57 Z2946 57),Z7191,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4435 u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1726,Z5259,Z1726,Z1726⟩,⟨(R u62 Z2365 62),Z6749,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3335,Z7383,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,Z7730,(R u65 Z30 65)⟩,⟨(R Z968 u84 84),Z4970,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1863,Z5532,Z1863,Z1863⟩,⟨(R Z2607 u122 122),Z6917,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u7 Z302 7),Z3861,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1205 u20 20),(R (R Z5088 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2019 71),Z5682,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2761 117),(R Z7044 u74 74),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4168 u20 20) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1499 u125 125),(R (R Z5166 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2239 u108 108),(R Z5850 u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 Z3021 57),Z7239,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4532,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1753,Z5285,Z1753,Z1753⟩,⟨(R u63 Z2407 63),(R Z6783 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3385,Z7442,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3692,(R Z7767 u28 28),(R u65 Z65 65)⟩,⟨Z1076,(R Z4989 u96 96),Z1076,Z1076⟩,⟨(R u117 Z1911 117),(R Z5587 u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2644,Z6939,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z326 71),Z3884,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1276 121),(R (R Z5106 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2067,(R Z5714 u120 120),Z2067,Z2067⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7076 u74 74),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z609,Z4215,Z609,Z609⟩,⟨Z1590,Z5210,Z1590,Z1590⟩,⟨(R u44 (R u12 Z2257 12) 44),(R Z6493 u28 28),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3102,Z7262,Z3102,Z3102⟩⟩,⟨⟨Z774,Z4623,Z774,Z774⟩,⟨Z1788,Z5424,Z1788,Z1788⟩,⟨(R Z2451 u127 127),(R Z6840 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3454,Z7461,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3763,Z7825,(R Z189 u76 76)⟩,⟨Z1121,Z5012,Z1121,Z1121⟩,⟨Z1955,(R Z5610 u96 96),Z1955,Z1955⟩,⟨Z2664,Z6976,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z342 7),Z4084,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1368,(R (R (R Z5125 u20 20) u84 84) u96 96),Z1368,Z1368⟩,⟨(R u121 Z2117 121),(R Z5750 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2884,(R Z7139 u74 74),Z2884,Z2884⟩⟩,⟨⟨Z649,Z4350,Z649,Z649⟩,⟨(R u1 Z1663 1),(R Z5237 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2334,(R Z6731 u74 74),Z2334,Z2334⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7298,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4912 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1816,Z5446,Z1816,Z1816⟩,⟨Z2495,Z6866,Z2495,Z2495⟩,⟨Z3524,Z7531,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3610,Z7671,(R u1 Z17 1)⟩,⟨(R u90 Z910 90),Z4952,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u44 Z1836 44),(R Z5491 u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2581,(R Z6899 u74 74),Z2581,Z2581⟩⟩,⟨⟨Z287,Z3827,Z287,Z287⟩,⟨(R u71 Z1165 71),(R (R Z5059 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),Z5663,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2713 u120 120),Z7025,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4148 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1461,(R (R Z5150 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u44 Z2198 44),(R Z5799 u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z2956 121),Z7196,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4450 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1736,(R Z5265 u120 120),Z1736,Z1736⟩,⟨(R u126 Z2380 126),Z6755,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3352,Z7396,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R Z7736 u28 28),(R u65 Z34 65)⟩,⟨(R Z1046 u53 53),Z4974,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1868 u108 108),(R Z5539 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2612 u122 122),(R Z6922 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z309 7),Z3868,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5092 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2030,Z5691,Z2030,Z2030⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7050 u74 74),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z545,(R (R (R Z4177 u20 20) u84 84) u120 120),Z545,Z545⟩,⟨(R u62 Z1515 62),(R (R Z5172 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u44 Z2244 44),(R Z5866 u120 120),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7243,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z746 71),Z4559,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,Z5292,Z1757,Z1757⟩,⟨(R u63 Z2415 63),Z6788,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3424,(R Z7446 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3710,Z7777,(R Z87 u74 74)⟩,⟨Z1088,Z4994,Z1088,Z1088⟩,⟨Z1925,(R Z5591 u96 96),Z1925,Z1925⟩,⟨Z2649,Z6950,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4050 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1316 90),(R (R Z5110 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2077 u120 120),Z5725,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2825,(R Z7083 u74 74),Z2825,Z2825⟩⟩,⟨⟨Z625,Z4227,Z625,Z625⟩,⟨(R (R Z1602 u96 96) u127 127),Z5215,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6713 u74 74),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7266,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z788,Z4651,Z788,Z788⟩,⟨Z1792,Z5429,Z1792,Z1792⟩,⟨(R u44 Z2455 44),(R Z6846 u28 28),(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3472,Z7474,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3780,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),Z5016,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1962,(R (R Z5622 u96 96) u120 120),Z1962,Z1962⟩,⟨Z2668,Z6983,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z362 71),(R Z4111 u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1373,(R (R Z5130 u20 20) u84 84),Z1373,Z1373⟩,⟨(R u121 Z2125 121),(R Z5758 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2897,(R Z7144 u74 74),Z2897,Z2897⟩⟩,⟨⟨Z653,(R Z4371 u96 96),Z653,Z653⟩,⟨(R u65 Z1692 65),(R Z5241 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2344 u125 125),(R Z6735 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7334,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4916 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u44 Z1820 44),(R Z5451 u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2503 u108 108),Z6876,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3545,(R Z7588 u28 28),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,Z7697,(R u65 Z21 65)⟩,⟨(R Z941 u20 20),Z4956,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1847,(R Z5511 u96 96),Z1847,Z1847⟩,⟨Z2586,Z6906,Z2586,Z2586⟩⟩,⟨⟨Z291,Z3832,Z291,Z291⟩,⟨(R u71 Z1172 71),(R (R Z5063 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),(R Z5669 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7034,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4154 u20 20) u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1473 u61 61),(R (R Z5155 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2230,(R Z5814 u120 120),Z2230,Z2230⟩,⟨(R u121 Z2963 121),Z7201,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4480,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1741,Z5271,Z1741,Z1741⟩,⟨(R u126 Z2388 126),Z6761,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,Z7428,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z7741 u28 28),(R u1 Z39 1)⟩,⟨Z1054,(R Z4980 u96 96),Z1054,Z1054⟩,⟨Z1893,Z5549,Z1893,Z1893⟩,⟨Z2623,Z6927,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z317 7),Z3876,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,(R (R Z5096 u20 20) u84 84),Z1235,Z1235⟩,⟨Z2047,(R Z5699 u120 120),Z2047,Z2047⟩,⟨(R u62 Z2783 62),(R Z7059 u74 74),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4182 u20 20) u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1554,(R (R Z5178 u20 20) u84 84),Z1554,Z1554⟩,⟨(R u44 Z2248 44),(R Z6145 u74 74),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u121 Z3047 121),(R Z7248 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z754,Z4582,Z754,Z754⟩,⟨Z1761,Z5301,Z1761,Z1761⟩,⟨Z2431,Z6795,Z2431,Z2431⟩,⟨Z3430,(R Z7451 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3738,Z7788,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1102,Z5002,Z1102,Z1102⟩,⟨Z1943,(R Z5596 u96 96),Z1943,Z1943⟩,⟨Z2656,Z6964,Z2656,Z2656⟩⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R Z5116 u20 20) u84 84) u96 96),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2081 u120 120),Z5732,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u63 Z2843 63),(R Z7098 u74 74),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z631,(R Z4243 u120 120),Z631,Z631⟩,⟨Z1608,Z5224,Z1608,Z1608⟩,⟨(R Z2316 u61 61),Z6717,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7277,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4688,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1797,(R Z5434 u96 96),Z1797,Z1797⟩,⟨Z2463,Z6853,Z2463,Z2463⟩,⟨Z3500,Z7487,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3786,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5027,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1968,(R Z5627 u96 96),Z1968,Z1968⟩,⟨Z2674,(R Z6996 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4131 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1378,(R (R (R Z5135 u20 20) u84 84) u120 120),Z1378,Z1378⟩,⟨Z2136,(R Z5765 u120 120),Z2136,Z2136⟩,⟨(R Z2904 u64 64),(R Z7155 u74 74),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z675,Z4387,Z675,Z675⟩,⟨(R u65 Z1700 65),Z5247,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2348,(R Z6739 u74 74),Z2348,Z2348⟩,⟨Z3318,(R Z7343 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z854 65),Z4923,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,Z5457,Z1824,Z1824⟩,⟨(R u57 Z2509 57),(R Z6886 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3551,(R Z7592 u28 28),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7603,(R u1 Z5 1)⟩,⟨(R Z887 u20 20),Z4928,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u44 Z1829 44),Z5474,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6891 u28 28) u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3800,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),Z5034,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1975,(R (R Z5635 u96 96) u120 120),Z1975,Z1975⟩,⟨(R Z2689 u20 20),Z7007,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z386,(R (R Z4136 u20 20) u84 84),Z386,Z386⟩,⟨Z1389,(R (R Z5141 u20 20) u84 84),Z1389,Z1389⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),Z5777,(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,⟨(R u57 Z2940 57),Z7173,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z687,(R Z4427 u96 96),Z687,Z687⟩,⟨Z1712,Z5253,Z1712,Z1712⟩,⟨(R u62 Z2360 62),(R Z6745 u74 74),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3327,Z7364,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,Z7707,(R u65 Z27 65)⟩,⟨(R Z964 u84 84),Z4967,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1856,(R Z5516 u96 96),Z1856,Z1856⟩,⟨Z2599,Z6912,Z2599,Z2599⟩⟩,⟨⟨Z296,Z3858,Z296,Z296⟩,⟨Z1197,(R (R Z5068 u20 20) u84 84),Z1197,Z1197⟩,⟨(R u71 Z2013 71),(R Z5677 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2755 117),(R Z7041 u74 74),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨Z532,(R (R Z4163 u20 20) u84 84),Z532,Z532⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5162 u20 20) u84 84) u120 120),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2236 u108 108),(R Z5825 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3018,Z7225,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z725 7),Z4525,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1750,Z5279,Z1750,Z1750⟩,⟨Z2401,(R Z6769 u28 28),Z2401,Z2401⟩,⟨Z3380,Z7437,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R Z7760 u28 28),(R u1 Z45 1)⟩,⟨(R u117 Z1064 117),(R Z4985 u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),(R Z5563 u120 120),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2640,Z6935,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z322 71),Z3881,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5103 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2057,Z5710,Z2057,Z2057⟩,⟨(R u62 Z2792 62),(R (R Z7072 u28 28) u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u44 (R u12 Z561 12) 44),(R Z4203 u96 96),(R u44 (R u12 Z561 12) 44),(R u44 (R u12 Z561 12) 44)⟩,⟨(R u63 Z1569 63),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u44 Z2254 44),Z6325,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3069 u127 127),Z7258,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u12 Z770 12),Z4602,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1771,Z5421,Z1771,Z1771⟩,⟨(R Z2448 u127 127),Z6832,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3449,Z7458,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3757,Z7810,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,Z5007,Z1112,Z1112⟩,⟨Z1952,(R (R Z5605 u96 96) u120 120),Z1952,Z1952⟩,⟨Z2661,(R Z6972 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z339 7),(R Z4072 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5121 u20 20) u84 84) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2095 57),(R Z5740 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2879,(R (R Z7132 u28 28) u74 74),Z2879,Z2879⟩⟩,⟨⟨Z644,Z4335,Z644,Z644⟩,⟨(R (R Z1631 u28 28) u64 64),Z5233,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2323,Z6723,Z2323,Z2323⟩,⟨(R u126 Z3201 126),Z7291,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4909 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,(R Z5441 u96 96),Z1813,Z1813⟩,⟨Z2488,Z6861,Z2488,Z2488⟩,⟨Z3517,Z7513,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,(R Z7647 u28 28),(R u1 Z13 1)⟩,⟨(R u90 Z907 90),Z4932,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u44 Z1833 44),(R Z5485 u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6895 u74 74),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z269,Z3824,Z269,Z269⟩,⟨(R u71 Z1158 71),Z5040,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1984 7),Z5653,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2695,Z7020,Z2695,Z2695⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4142 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1424 90),(R (R Z5146 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2189,(R Z5793 u120 120),Z2189,Z2189⟩,⟨(R u57 Z2947 57),(R Z7192 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4439 u96 96),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1729,Z5260,Z1729,Z1729⟩,⟨(R u62 Z2367 62),Z6752,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3339,Z7389,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R Z7733 u28 28),(R u65 Z31 65)⟩,⟨Z969,Z4971,Z969,Z969⟩,⟨(R Z1865 u108 108),Z5533,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2608 u122 122),Z6919,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z3862,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z5089 u20 20) u84 84) u96 96),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2021 71),(R Z5684 u120 120),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2764 117),(R Z7046 u74 74),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4170 u20 20) u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u62 Z1504 62),(R (R Z5167 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2240 u108 108),(R Z5854 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 Z3022 57),Z7240,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4541 u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1754,Z5286,Z1754,Z1754⟩,⟨Z2408,Z6784,Z2408,Z2408⟩,⟨Z3386,Z7443,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3694,(R Z7768 u28 28),(R u65 Z67 65)⟩,⟨Z1077,Z4991,Z1077,Z1077⟩,⟨(R u117 Z1914 117),(R Z5588 u96 96),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2645,Z6940,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z327 71),Z3885,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1277 121),(R (R Z5107 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2069,Z5718,Z2069,Z2069⟩,⟨(R u126 Z2815 126),(R Z7077 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z615,Z4219,Z615,Z615⟩,⟨Z1591,Z5212,Z1591,Z1591⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6497,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3104,Z7263,Z3104,Z3104⟩⟩,⟨⟨(R u12 Z775 12),Z4627,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1789,Z5425,Z1789,Z1789⟩,⟨(R Z2452 u127 127),(R Z6841 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3455,Z7466,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3775,Z7846,(R Z190 u84 84)⟩,⟨(R Z1123 u94 94),Z5013,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1957,(R Z5615 u96 96),Z1957,Z1957⟩,⟨Z2665,Z6979,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z343 7),Z4087,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1369,(R (R Z5127 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u121 Z2119 121),Z5753,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2885,(R Z7140 u74 74),Z2885,Z2885⟩⟩,⟨⟨Z650,(R Z4357 u120 120),Z650,Z650⟩,⟨(R u1 Z1666 1),(R Z5238 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2336,(R Z6732 u74 74),Z2336,Z2336⟩,⟨(R u63 Z3231 63),Z7300,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4913 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,Z5447,Z1817,Z1817⟩,⟨Z2500,Z6867,Z2500,Z2500⟩,⟨Z3528,Z7537,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7688 u28 28),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z4953 u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1837,(R Z5506 u120 120),Z1837,Z1837⟩,⟨Z2582,(R Z6900 u74 74),Z2582,Z2582⟩⟩,⟨⟨Z288,Z3828,Z288,Z288⟩,⟨(R u71 Z1167 71),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z5664,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7026,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4149 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u61 61),(R (R Z5151 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2207,Z5800,Z2207,Z2207⟩,⟨(R u121 Z2957 121),Z7197,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4459 u96 96) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1738,Z5266,Z1738,Z1738⟩,⟨(R u126 Z2382 126),Z6756,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3353,Z7412,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3661,(R Z7738 u28 28),Z35⟩,⟨(R Z1047 u53 53),(R Z4976 u120 120),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1869 u108 108),Z5542,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2613,Z6923,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z310 7),Z3873,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5093 u20 20) u84 84),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2041,Z5693,Z2041,Z2041⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7051 u74 74),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u62 Z1516 62),(R (R Z5173 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u44 Z2245 44),(R Z6029 u74 74),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u57 Z3033 57),Z7245,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z748 71),Z4562,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1758,(R Z5295 u120 120),Z1758,Z1758⟩,⟨Z2423,Z6790,Z2423,Z2423⟩,⟨Z3425,(R Z7447 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7779,Z88⟩,⟨Z1098,Z4996,Z1098,Z1098⟩,⟨Z1928,(R Z5592 u96 96),Z1928,Z1928⟩,⟨Z2651,Z6957,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4051 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5112 u20 20) u84 84) u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2078,Z5727,Z2078,Z2078⟩,⟨(R u63 Z2830 63),(R Z7084 u74 74),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z626,Z4231,Z626,Z626⟩,⟨(R (R Z1603 u96 96) u127 127),Z5217,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u44 (R u12 Z2262 12) 44),Z6714,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨(R Z3119 u122 122),Z7267,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z799,(R Z4663 u120 120),Z799,Z799⟩,⟨Z1793,(R Z5431 u96 96),Z1793,Z1793⟩,⟨Z2458,Z6848,Z2458,Z2458⟩,⟨Z3489,Z7481,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z194,Z3782,Z194,Z194⟩,⟨(R Z1128 u94 94),(R Z5018 u120 120),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1963,(R Z5623 u96 96),Z1963,Z1963⟩,⟨Z2669,Z6989,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4122 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1374,(R (R Z5131 u20 20) u84 84),Z1374,Z1374⟩,⟨(R u121 Z2126 121),Z5759,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2899 u64 64),(R Z7146 u74 74),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z654,Z4379,Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z5242 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2345 u125 125),(R Z6736 u74 74),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7335,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,Z5452,Z1821,Z1821⟩,⟨(R Z2505 u108 108),Z6882,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3546,(R Z7589 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3617,Z7699,(R u65 Z22 65)⟩,⟨(R Z942 u20 20),Z4958,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1848,(R Z5512 u96 96),Z1848,Z1848⟩,⟨Z2589,(R Z6907 u28 28),Z2589,Z2589⟩⟩,⟨⟨Z292,Z3833,Z292,Z292⟩,⟨(R u71 Z1174 71),(R (R Z5064 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1997 7),Z5670,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7035,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z493,(R (R Z4157 u20 20) u84 84),Z493,Z493⟩,⟨Z1485,(R (R Z5157 u20 20) u84 84),Z1485,Z1485⟩,⟨Z2232,Z5817,Z2232,Z2232⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7203,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z719 7),Z4486,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1743,(R Z5274 u120 120),Z1743,Z1743⟩,⟨(R u126 Z2390 126),Z6762,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,Z7429,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,(R Z7751 u28 28),(R u1 Z40 1)⟩,⟨(R u117 Z1056 117),(R Z4981 u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1894 u53 53),(R Z5556 u120 120),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2629,Z6929,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z318 71),Z3877,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R (R Z5097 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,Z5700,Z2052,Z2052⟩,⟨(R u62 Z2786 62),(R Z7061 u74 74),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u44 (R u12 Z553 12) 44),(R (R Z4183 u20 20) u84 84),(R u44 (R u12 Z553 12) 44),(R u44 (R u12 Z553 12) 44)⟩,⟨(R u63 Z1557 63),(R (R (R Z5180 u20 20) u84 84) u120 120),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6209,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨(R u121 Z3048 121),(R Z7250 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z758,Z4591,Z758,Z758⟩,⟨Z1762,(R Z5310 u120 120),Z1762,Z1762⟩,⟨Z2432,Z6797,Z2432,Z2432⟩,⟨Z3441,(R Z7452 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,Z7789,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1103,Z5003,Z1103,Z1103⟩,⟨Z1948,(R Z5598 u96 96),Z1948,Z1948⟩,⟨Z2657,Z6965,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z335 7),Z4064,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R (R (R Z5117 u20 20) u84 84) u96 96),Z1341,Z1341⟩,⟨(R Z2082 u120 120),Z5733,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R Z2848 u53 53),(R Z7107 u74 74),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z632,Z4315,Z632,Z632⟩,⟨Z1614,Z5225,Z1614,Z1614⟩,⟨(R Z2318 u61 61),Z6718,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u62 Z3191 62),Z7278,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z4904 u20 20) u84 84),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1799,(R Z5435 u96 96),Z1799,Z1799⟩,⟨(R u44 Z2467 44),Z6854,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3501,Z7488,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3787,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5029,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1971,(R (R Z5629 u96 96) u120 120),Z1971,Z1971⟩,⟨Z2677,Z7002,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4132 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1381,(R (R Z5136 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u44 Z2151 44),Z5769,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u57 Z2933 57),(R Z7156 u74 74),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z676,Z4391,Z676,Z676⟩,⟨(R u65 Z1701 65),Z5248,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2351 62),(R Z6740 u74 74),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3319,Z7348,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z856 65),(R Z4924 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,(R Z5461 u120 120),Z1825,Z1825⟩,⟨(R u121 Z2535 121),(R Z6887 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,(R Z7594 u28 28),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,Z7604,(R u1 Z6 1)⟩,⟨(R u90 Z895 90),Z4929,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1830,(R Z5478 u120 120),Z1830,Z1830⟩,⟨(R u121 Z2547 121),(R Z6892 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z247,Z3818,Z247,Z247⟩,⟨(R u7 Z1146 7),Z5036,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1976,(R Z5636 u96 96),Z1976,Z1976⟩,⟨(R Z2690 u20 20),Z7008,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨Z387,(R (R (R Z4138 u20 20) u84 84) u96 96),Z387,Z387⟩,⟨Z1390,(R (R Z5142 u20 20) u84 84),Z1390,Z1390⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),Z5781,(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,⟨(R u57 Z2941 57),Z7177,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4431 u96 96),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1723,(R Z5255 u120 120),Z1723,Z1723⟩,⟨(R u62 Z2362 62),(R Z6746 u74 74),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3328,Z7365,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,Z7715,(R u65 Z28 65)⟩,⟨(R Z966 u84 84),Z4968,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1857,(R (R Z5518 u96 96) u120 120),Z1857,Z1857⟩,⟨Z2602,Z6914,Z2602,Z2602⟩⟩,⟨⟨Z297,Z3859,Z297,Z297⟩,⟨Z1202,(R (R (R Z5070 u20 20) u84 84) u120 120),Z1202,Z1202⟩,⟨(R u71 Z2016 71),Z5678,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2757 117),(R Z7042 u74 74),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z535,(R (R Z4166 u20 20) u84 84),Z535,Z535⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5163 u20 20) u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2237 u108 108),(R Z5829 u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7227,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z733 71),Z4527,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1751,(R Z5282 u120 120),Z1751,Z1751⟩,⟨Z2402,Z6773,Z2402,Z2402⟩,⟨Z3382,Z7439,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R Z7761 u28 28),(R u65 Z62 65)⟩,⟨(R u117 Z1067 117),(R Z4986 u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),(R Z5569 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2642,(R Z6936 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z324 71),Z3882,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5104 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2058,Z5711,Z2058,Z2058⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7073 u74 74),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u44 (R u12 Z564 12) 44),Z4211,(R u44 (R u12 Z564 12) 44),(R u44 (R u12 Z564 12) 44)⟩,⟨(R u63 Z1571 63),Z5208,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z6337,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3071,Z7259,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z771 12),(R Z4611 u120 120),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1773,Z5422,Z1773,Z1773⟩,⟨Z2449,Z6837,Z2449,Z2449⟩,⟨Z3451,Z7459,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3759,Z7822,(R Z164 u20 20)⟩,⟨Z1114,(R Z5009 u120 120),Z1114,Z1114⟩,⟨Z1953,(R Z5608 u96 96),Z1953,Z1953⟩,⟨Z2662,Z6973,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z340 7),Z4079,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5122 u20 20) u84 84) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2112 121),Z5741,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2881,(R Z7137 u74 74),Z2881,Z2881⟩⟩,⟨⟨Z646,Z4339,Z646,Z646⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5235 u96 96),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2325,Z6725,Z2325,Z2325⟩,⟨(R u126 Z3202 126),Z7292,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4910 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z5443,Z1814,Z1814⟩,⟨Z2489,Z6862,Z2489,Z2489⟩,⟨Z3519,Z7520,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,Z7654,(R u1 Z14 1)⟩,⟨(R u90 Z908 90),(R Z4934 u120 120),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1834,Z5488,Z1834,Z1834⟩,⟨Z2560,(R Z6896 u74 74),Z2560,Z2560⟩⟩,⟨⟨Z270,Z3825,Z270,Z270⟩,⟨(R u71 Z1161 71),Z5042,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1986 7),Z5656,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2700,Z7021,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4144 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5148 u20 20) u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u44 Z2194 44),Z5794,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7193,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4443 u96 96),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨Z1734,Z5261,Z1734,Z1734⟩,⟨(R u62 Z2368 62),Z6753,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3341,Z7390,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R Z7734 u28 28),(R u65 Z32 65)⟩,⟨Z1023,Z4972,Z1023,Z1023⟩,⟨(R Z1866 u108 108),Z5534,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2610 u122 122),Z6920,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z307 7),Z3864,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5090 u20 20) u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u71 Z2022 71),Z5687,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7047 u74 74),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4171 u20 20) u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u62 Z1509 62),(R (R (R Z5169 u20 20) u84 84) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2241,Z5855,Z2241,Z2241⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7241,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4543 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1755,Z5287,Z1755,Z1755⟩,⟨(R u63 Z2411 63),Z6785,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3388,(R Z7444 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3696,Z7769,(R u65 Z68 65)⟩,⟨Z1079,Z4992,Z1079,Z1079⟩,⟨Z1919,(R Z5589 u96 96),Z1919,Z1919⟩,⟨Z2646,Z6941,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z328 71),Z3886,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),(R (R Z5108 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2071,Z5720,Z2071,Z2071⟩,⟨(R u126 Z2816 126),(R Z7080 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z620,Z4223,Z620,Z620⟩,⟨(R Z1600 u96 96),Z5213,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u44 Z2259 44),(R Z6533 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3106,Z7264,Z3106,Z3106⟩⟩,⟨⟨(R u12 Z777 12),(R Z4639 u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1790,Z5426,Z1790,Z1790⟩,⟨(R Z2453 u127 127),(R Z6843 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3456,Z7469,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3776,Z7847,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1124 u94 94),Z5014,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1959,(R Z5617 u96 96),Z1959,Z1959⟩,⟨Z2666,Z6980,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z344 7),Z4091,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1370,(R (R Z5128 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u121 Z2121 121),Z5754,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2888,(R Z7142 u74 74),Z2888,Z2888⟩⟩,⟨⟨Z651,(R Z4359 u120 120),Z651,Z651⟩,⟨(R u1 Z1672 1),(R Z5239 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2339,(R Z6733 u74 74),Z2339,Z2339⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7302,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4914 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5448,Z1818,Z1818⟩,⟨(R Z2501 u108 108),Z6869,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3531,(R Z7568 u28 28),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z7692 u28 28),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),Z4954,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z1838 44),(R Z5509 u96 96),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2584,Z6903,Z2584,Z2584⟩⟩,⟨⟨Z289,Z3829,Z289,Z289⟩,⟨(R u71 Z1169 71),(R (R Z5061 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z5665,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2715 u84 84) u120 120),Z7028,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4150 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u61 61),(R (R Z5152 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2226,(R Z5804 u120 120),Z2226,Z2226⟩,⟨(R u121 Z2961 121),Z7199,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4471,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1739,Z5268,Z1739,Z1739⟩,⟨(R u126 Z2384 126),Z6757,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3357,(R Z7413 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R Z7739 u28 28),(R u1 Z36 1)⟩,⟨(R Z1049 u53 53),Z4977,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1870 u108 108),Z5543,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2619,Z6925,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z315 7),Z3874,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R Z5094 u20 20) u84 84),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨Z2042,(R Z5695 u120 120),Z2042,Z2042⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7056 u74 74),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u12 Z548 12),(R (R (R Z4179 u20 20) u84 84) u120 120),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u62 Z1520 62),(R (R (R Z5175 u20 20) u84 84) u120 120),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6057,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u57 Z3034 57),Z7246,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z749 71),Z4567,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1759,Z5296,Z1759,Z1759⟩,⟨Z2428,Z6791,Z2428,Z2428⟩,⟨Z3427,(R Z7448 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,Z7780,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1100,Z4997,Z1100,Z1100⟩,⟨Z1931,(R Z5593 u96 96),Z1931,Z1931⟩,⟨Z2652,Z6959,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4052 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R Z5113 u20 20) u84 84),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2079 u120 120),(R Z5729 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u63 Z2833 63),(R Z7086 u74 74),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z628,Z4232,Z628,Z628⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5219 u120 120),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2295,Z6715,Z2295,Z2295⟩,⟨(R (R Z3120 u108 108) u122 122),Z7270,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4666,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1794,(R Z5432 u96 96),Z1794,Z1794⟩,⟨(R u44 Z2459 44),Z6849,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3491,Z7482,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3783,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,Z5021,Z1129,Z1129⟩,⟨Z1965,(R Z5625 u96 96),Z1965,Z1965⟩,⟨Z2671,Z6990,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4123 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,(R (R Z5132 u20 20) u84 84),Z1375,Z1375⟩,⟨(R u121 Z2128 121),Z5761,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2900 u64 64),(R Z7147 u74 74),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z657,Z4380,Z657,Z657⟩,⟨(R u65 Z1695 65),(R (R Z5244 u96 96) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2346 u125 125),(R Z6737 u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3302 126),Z7338,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4919 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1822,Z5454,Z1822,Z1822⟩,⟨(R Z2506 u108 108),(R Z6884 u74 74),(R Z2506 u108 108),(R Z2506 u108 108)⟩,⟨Z3547,(R Z7590 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3618,Z7700,(R u65 Z23 65)⟩,⟨Z943,Z4959,Z943,Z943⟩,⟨Z1850,(R Z5513 u96 96),Z1850,Z1850⟩,⟨Z2590,Z6908,Z2590,Z2590⟩⟩,⟨⟨Z293,Z3835,Z293,Z293⟩,⟨(R u71 Z1175 71),(R (R Z5065 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2007 71),Z5672,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2746 117),Z7036,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4159 u20 20) u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1487,(R (R Z5158 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2233,(R Z5820 u120 120),Z2233,Z2233⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7204,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z720 7),Z4515,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z5275,Z1744,Z1744⟩,⟨(R u126 Z2391 126),Z6763,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3375,Z7431,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R Z7752 u28 28),(R u1 Z41 1)⟩,⟨(R u117 Z1058 117),(R Z4982 u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1895 u53 53),Z5557,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2632,Z6930,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),Z3878,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1253 57),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2053,(R Z5705 u120 120),Z2053,Z2053⟩,⟨(R u62 Z2787 62),(R Z7062 u74 74),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u44 (R u12 Z555 12) 44),(R (R Z4184 u20 20) u84 84),(R u44 (R u12 Z555 12) 44),(R u44 (R u12 Z555 12) 44)⟩,⟨(R u63 Z1560 63),(R (R Z5181 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z6245,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨(R u121 Z3058 121),(R Z7252 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z761,Z4594,Z761,Z761⟩,⟨Z1763,(R Z5418 u96 96),Z1763,Z1763⟩,⟨Z2434,(R Z6808 u28 28),Z2434,Z2434⟩,⟨Z3443,Z7453,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3741,Z7796,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,Z5004,Z1105,Z1105⟩,⟨Z1949,(R Z5599 u96 96),Z1949,Z1949⟩,⟨Z2658,Z6968,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z336 7),Z4067,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1352,(R (R (R Z5118 u20 20) u84 84) u96 96),Z1352,Z1352⟩,⟨Z2083,(R Z5735 u120 120),Z2083,Z2083⟩,⟨(R u117 Z2863 117),(R Z7119 u74 74),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z635,(R Z4319 u96 96),Z635,Z635⟩,⟨(R (R Z1628 u28 28) u64 64),Z5227,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2319 u61 61),Z6719,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u62 Z3192 62),Z7281,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z4906 u20 20) u84 84),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1803,(R Z5436 u96 96),Z1803,Z1803⟩,⟨(R u44 Z2472 44),Z6856,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3503,(R Z7491 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3789,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5030,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1972,(R Z5630 u96 96),Z1972,Z1972⟩,⟨Z2678,Z7003,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4133 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,(R (R Z5138 u20 20) u84 84),Z1384,Z1384⟩,⟨Z2161,(R Z5771 u120 120),Z2161,Z2161⟩,⟨(R u57 Z2936 57),(R Z7158 u74 74),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z678,Z4399,Z678,Z678⟩,⟨(R u65 Z1703 65),Z5250,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2354 62),(R Z6741 u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3321,Z7350,Z3321,Z3321⟩⟩,⟨⟨Z859,Z4925,Z859,Z859⟩,⟨(R u44 Z1826 44),Z5465,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6888 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3574,(R Z7595 u28 28),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,Z7634,(R u1 Z7 1)⟩,⟨Z897,Z4930,Z897,Z897⟩,⟨Z1831,Z5481,Z1831,Z1831⟩,⟨(R u121 Z2548 121),(R Z6893 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z267,Z3821,Z267,Z267⟩,⟨(R u7 Z1148 7),Z5037,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,(R (R Z5640 u96 96) u120 120),Z1977,Z1977⟩,⟨(R Z2691 u20 20),Z7016,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4139 u20 20) u84 84) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R (R Z5143 u20 20) u84 84),Z1391,Z1391⟩,⟨(R (R Z2187 u74 74) u122 122),(R Z5786 u120 120),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u57 Z2945 57),Z7179,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4434 u96 96),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1724,Z5258,Z1724,Z1724⟩,⟨(R u62 Z2364 62),(R Z6747 u74 74),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3333,Z7372,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z7724,(R u65 Z29 65)⟩,⟨(R Z967 u84 84),Z4969,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1860,(R Z5519 u96 96),Z1860,Z1860⟩,⟨Z2605,Z6916,Z2605,Z2605⟩⟩,⟨⟨Z298,Z3860,Z298,Z298⟩,⟨(R Z1203 u20 20),(R (R Z5071 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2018 71),Z5680,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2758 117),(R (R Z7043 u28 28) u74 74),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z538,(R (R Z4167 u20 20) u84 84),Z538,Z538⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5165 u20 20) u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2238 u108 108),(R Z5840 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 Z3020 57),Z7232,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4531,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1752,Z5283,Z1752,Z1752⟩,⟨(R u63 Z2404 63),Z6782,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3384,Z7441,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R Z7766 u28 28),(R u65 Z64 65)⟩,⟨Z1070,(R (R Z4988 u96 96) u120 120),Z1070,Z1070⟩,⟨(R u117 Z1905 117),(R Z5574 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2643,Z6937,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z325 71),Z3883,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1274 121),(R (R Z5105 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2061,Z5712,Z2061,Z2061⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7075 u74 74),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z599,Z4212,Z599,Z599⟩,⟨Z1574,(R Z5209 u96 96),Z1574,Z1574⟩,⟨(R u44 Z2256 44),Z6357,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7260,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z772,Z4614,Z772,Z772⟩,⟨Z1787,Z5423,Z1787,Z1787⟩,⟨(R Z2450 u127 127),(R Z6839 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3452,Z7460,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3762,Z7824,(R (R Z188 u76 76) u84 84)⟩,⟨Z1115,Z5010,Z1115,Z1115⟩,⟨Z1954,(R Z5609 u96 96),Z1954,Z1954⟩,⟨Z2663,Z6975,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z341 7),Z4083,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1366 u28 28),(R (R (R (R Z5124 u20 20) u84 84) u96 96) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u121 Z2115 121),(R Z5744 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2882,(R Z7138 u74 74),Z2882,Z2882⟩⟩,⟨⟨Z647,Z4343,Z647,Z647⟩,⟨Z1659,(R Z5236 u96 96),Z1659,Z1659⟩,⟨Z2332,Z6726,Z2332,Z2332⟩,⟨(R u126 Z3207 126),(R Z7297 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4911 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1815,Z5444,Z1815,Z1815⟩,⟨Z2490,Z6864,Z2490,Z2490⟩,⟨Z3521,(R Z7522 u28 28),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3609,Z7657,(R u1 Z15 1)⟩,⟨Z909,Z4935,Z909,Z909⟩,⟨(R u44 Z1835 44),Z5489,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2576,(R Z6898 u74 74),Z2576,Z2576⟩⟩,⟨⟨Z285,Z3826,Z285,Z285⟩,⟨(R u71 Z1163 71),(R (R Z5058 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),Z5661,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2706,Z7024,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4145 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z5149 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u44 Z2196 44),Z5796,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u121 Z2955 121),Z7195,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z705,(R Z4447 u96 96),Z705,Z705⟩,⟨Z1735,Z5262,Z1735,Z1735⟩,⟨(R u126 Z2377 126),(R Z6754 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3351,Z7391,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R Z7735 u28 28),(R u65 Z33 65)⟩,⟨Z1044,Z4973,Z1044,Z1044⟩,⟨Z1867,Z5535,Z1867,Z1867⟩,⟨(R Z2611 u122 122),Z6921,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z308 7),Z3866,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R Z5091 u20 20) u84 84),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u71 Z2023 71),(R Z5690 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7048 u74 74),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4172 u20 20) u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u62 Z1510 62),(R (R Z5170 u20 20) u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u44 Z2243 44),(R Z5860 u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7242,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z745 71),Z4555,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1756,(R Z5289 u120 120),Z1756,Z1756⟩,⟨(R u63 Z2413 63),Z6786,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3390,(R Z7445 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,Z7774,(R u65 Z71 65)⟩,⟨Z1082,Z4993,Z1082,Z1082⟩,⟨Z1924,(R Z5590 u96 96),Z1924,Z1924⟩,⟨Z2647,Z6945,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3903 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),(R (R Z5109 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2074,(R Z5722 u120 120),Z2074,Z2074⟩,⟨(R u126 Z2818 126),(R Z7081 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z621,Z4224,Z621,Z621⟩,⟨(R (R Z1601 u96 96) u127 127),Z5214,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z6557 u28 28),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3115,Z7265,Z3115,Z3115⟩⟩,⟨⟨Z782,(R Z4640 u120 120),Z782,Z782⟩,⟨Z1791,(R Z5428 u120 120),Z1791,Z1791⟩,⟨Z2454,(R Z6845 u28 28),Z2454,Z2454⟩,⟨Z3458,Z7472,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3778,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),Z5015,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1961,(R Z5618 u96 96),Z1961,Z1961⟩,⟨Z2667,Z6981,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z361 71),Z4095,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,(R (R Z5129 u20 20) u84 84),Z1372,Z1372⟩,⟨(R u121 Z2123 121),Z5756,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2891,(R Z7143 u74 74),Z2891,Z2891⟩⟩,⟨⟨Z652,(R Z4369 u96 96),Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z5240 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2342 u125 125),(R Z6734 u74 74),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7322 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4915 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z5449,Z1819,Z1819⟩,⟨(R Z2502 u108 108),Z6875,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3533,(R Z7578 u28 28),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R Z7695 u28 28),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),Z4955,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1845,(R Z5510 u96 96),Z1845,Z1845⟩,⟨Z2585,Z6905,Z2585,Z2585⟩⟩,⟨⟨Z290,Z3830,Z290,Z290⟩,⟨(R u71 Z1171 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z5666,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2716 u84 84),Z7030,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R Z436 u74 74),(R (R Z4151 u20 20) u84 84),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1471 u61 61),(R (R (R Z5154 u20 20) u84 84) u120 120),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2228,Z5809,Z2228,Z2228⟩,⟨(R u121 Z2962 121),Z7200,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4478,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1740,Z5269,Z1740,Z1740⟩,⟨(R u126 Z2386 126),Z6759,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3359,Z7421,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R Z7740 u28 28),(R u1 Z38 1)⟩,⟨(R u117 Z1053 117),(R Z4979 u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,(R Z5548 u120 120),Z1871,Z1871⟩,⟨Z2620,Z6926,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z316 7),Z3875,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R Z5095 u20 20) u84 84),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨Z2044,Z5696,Z2044,Z2044⟩,⟨Z2772,(R (R Z7058 u28 28) u74 74),Z2772,Z2772⟩⟩,⟨⟨(R u44 (R u12 Z550 12) 44),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u44 (R u12 Z550 12) 44),(R u44 (R u12 Z550 12) 44)⟩,⟨Z1553,(R (R Z5176 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u44 Z2247 44),Z6097,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u121 Z3046 121),Z7247,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4579 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1760,(R Z5300 u120 120),Z1760,Z1760⟩,⟨Z2429,Z6794,Z2429,Z2429⟩,⟨Z3428,(R Z7450 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,Z7781,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1101,(R Z4999 u120 120),Z1101,Z1101⟩,⟨Z1937,(R (R Z5595 u96 96) u120 120),Z1937,Z1937⟩,⟨Z2655,(R Z6961 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z333 71),Z4055,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R Z5115 u20 20) u84 84) u96 96),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2080 u120 120),Z5730,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u63 Z2834 63),(R (R Z7097 u28 28) u74 74),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z629,(R Z4241 u120 120),Z629,Z629⟩,⟨(R Z1605 u127 127),(R Z5222 u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2310,Z6716,Z2310,Z2310⟩,⟨(R (R Z3121 u108 108) u122 122),Z7276,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4683 u120 120),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1796,(R Z5433 u96 96),Z1796,Z1796⟩,⟨(R u44 Z2461 44),Z6851,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3498,Z7486,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3784,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),Z5022,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1966,(R Z5626 u96 96),Z1966,Z1966⟩,⟨Z2672,(R Z6992 u28 28),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4130 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1377,(R (R Z5133 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2131,Z5763,Z2131,Z2131⟩,⟨(R Z2902 u64 64),(R Z7152 u74 74),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z663,Z4383,Z663,Z663⟩,⟨(R u65 Z1698 65),(R Z5245 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2347 u125 125),(R (R Z6738 u28 28) u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R (R Z3315 u96 96) u120 120) u127 127),Z7340,(R (R (R Z3315 u96 96) u120 120) u127 127),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z853 65),Z4922,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1823 44),Z5456,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2507,(R Z6885 u74 74),Z2507,Z2507⟩,⟨Z3550,(R Z7591 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,Z7703,(R u65 Z25 65)⟩,⟨Z958,(R Z4963 u120 120),Z958,Z958⟩,⟨Z1851,(R Z5514 u96 96),Z1851,Z1851⟩,⟨Z2596,Z6909,Z2596,Z2596⟩⟩,⟨⟨Z294,Z3837,Z294,Z294⟩,⟨Z1177,(R (R Z5066 u20 20) u84 84),Z1177,Z1177⟩,⟨(R u71 Z2010 71),Z5673,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2749 117),(R Z7037 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4160 u20 20) u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1490,(R (R Z5159 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2234,Z5821,Z2234,Z2234⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z722 7),Z4519,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,Z5277,Z1746,Z1746⟩,⟨(R u126 Z2393 126),Z6764,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3376,Z7435,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R Z7753 u28 28),(R u1 Z42 1)⟩,⟨Z1060,(R Z4983 u96 96),Z1060,Z1060⟩,⟨(R Z1897 u53 53),Z5559,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2634,Z6931,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z320 71),Z3879,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5100 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2054,Z5708,Z2054,Z2054⟩,⟨(R u62 Z2789 62),(R Z7063 u74 74),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u12 Z557 12),Z4195,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u63 Z1563 63),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6269,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u121 Z3059 121),(R Z7255 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z764 12),Z4595,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1764,Z5419,Z1764,Z1764⟩,⟨Z2438,Z6818,Z2438,Z2438⟩,⟨Z3446,Z7455,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,Z7798,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z5005,Z1108,Z1108⟩,⟨Z1950,(R Z5600 u96 96),Z1950,Z1950⟩,⟨Z2659,Z6969,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z337 7),Z4068,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R (R (R Z5119 u20 20) u84 84) u96 96),Z1358,Z1358⟩,⟨(R u57 Z2086 57),Z5736,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2864 117),(R Z7126 u74 74),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z637,Z4324,Z637,Z637⟩,⟨(R (R Z1629 u28 28) u64 64),Z5229,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2320 u61 61),Z6720,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u62 Z3193 62),Z7285,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4907 u20 20) u84 84),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1805,(R Z5437 u96 96),Z1805,Z1805⟩,⟨(R Z2478 u64 64),Z6857,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3505,Z7503,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3795,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),Z5031,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1973,(R Z5632 u96 96),Z1973,Z1973⟩,⟨Z2680,Z7004,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4134 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1386,(R (R Z5139 u20 20) u84 84),Z1386,Z1386⟩,⟨Z2167,Z5772,Z2167,Z2167⟩,⟨(R u57 Z2937 57),(R Z7165 u74 74),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z680,Z4402,Z680,Z680⟩,⟨(R u65 Z1704 65),Z5251,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2356 62),(R Z6742 u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3322,(R Z7353 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z864,Z4926,Z864,Z864⟩,⟨(R u44 Z1827 44),Z5468,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u121 Z2541 121),(R Z6889 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z7596 u28 28),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37789 ok37789)
