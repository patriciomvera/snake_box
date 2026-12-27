import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31700 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064886734902) (lf 90117) (lf 90117)) (node (lf 103915728511141) (lf 100062672109608) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510330785989) (lf 981901274113589332) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056429) (lf 1044936278015803404) (lf 2056429) (lf 2056429))) (node (node (lf 385041) (lf 13422362664) (lf 385041) (lf 385041)) (node (lf 105015777091735) (lf 954857687458938924) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 1130491477332590612) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 828750302701420570) (lf 3440925) (lf 3440925))) (node (node (lf 50029725442067) (lf 136352864600136) (lf 50029725442067) (lf 50029725442067)) (node (lf 9445602264933595480224) (lf 954863182198292534) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121032807) (lf 1130514568553513002) (lf 8121032807) (lf 8121032807)) (node (lf 3375445) (lf 8781695110963702595632) (lf 3375445) (lf 3375445))) (node (node (lf 1351717) (lf 119852807700508) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 119853881704506) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 860209) (lf 855775192826560520) (lf 860209) (lf 860209)) (lf 3539327))) (node (node (node (lf 1597579) (lf 981890277923356683) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 105560230330408) (lf 4228243499) (lf 4228243499)) (node (lf 14967054487) (lf 1117012562812010586) (lf 14967054487) (lf 14967054487)) (node (lf 14093884496544365527102) (lf 6493974571253223391252) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2214731785) (lf 123156845821996) (lf 2214731785) (lf 2214731785)) (node (lf 16644513974) (lf 1035927976698888244) (lf 16644513974) (lf 16644513974)) (node (lf 6510338137) (lf 1130507970141470742) (lf 6510338137) (lf 6510338137)) (node (lf 3244331) (lf 8191210140623480274976) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 14630600794) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 900819989488533558) (lf 1613893) (lf 1613893)) (node (lf 61030211084363) (lf 138002266783818) (lf 61030211084363) (lf 61030211084363)) (lf 3318163)) (node (node (lf 10847144912193109426215) (lf 1008916274136809500) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7315496973) (lf 918839884214009920) (lf 7315496973) (lf 7315496973)) (node (lf 2056439) (lf 127555697704968) (lf 2056439) (lf 2056439)) (lf 14228217940))) (node (node (node (lf 13221601413) (lf 116556688949259) (lf 13221601413) (lf 13221601413)) (node (lf 12886352044) (lf 119853881704488) (lf 12886352044) (lf 12886352044)) (node (lf 16711885013) (lf 137998104625160) (lf 16711885013) (lf 16711885013)) (node (lf 3178761) (lf 7010510426915794632724) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 105565330604086) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705591) (lf 981890277923356724) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913024035) (lf 1130534358689366042) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 828755801064947750) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 112155286634524) (lf 1318945) (lf 1318945)) (node (lf 13758931077) (lf 8486511180285328752694) (lf 13758931077) (lf 13758931077)) (node (lf 892973) (lf 1130534363252768862) (lf 892973) (lf 892973)) (lf 3285391)) (node (node (lf 57727112224777) (lf 1035951066443415580) (lf 57727112224777) (lf 57727112224777)) (node (lf 7449731147) (lf 1116998268758081600) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 7453151215494289850380) (lf 8121147495) (lf 8121147495)) (lf 105562444922908))) (node (node (node (lf 1400971) (lf 475164) (lf 1400971) (lf 1400971)) (node (lf 1387172460461588500) (lf 864785690750566444) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12765696388194831515674) (lf 666609718919331852) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293455) (lf 1044936278552674324) (lf 3293455) (lf 3293455))) (node (node (lf 116558232961156) (lf 16643981370) (lf 116558232961156) (lf 116558232961156)) (node (lf 175926222913568) (lf 1008922871206674484) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616103) (lf 1130514568150859812) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440961) (lf 8560262118987189125158) (lf 3440961) (lf 3440961))) (node (node (lf 2617548835) (lf 119852807651356) (lf 2617548835) (lf 2617548835)) (node (lf 7047028745) (lf 1008916274136809530) (lf 7047028745) (lf 7047028745)) (node (lf 69826438324303) (lf 972858889278226440) (lf 69826438324303) (lf 69826438324303)) (lf 3506553)) (node (node (lf 1417261) (lf 1116987273641295912) (lf 1417261) (lf 1417261)) (node (lf 1745107) (lf 1117002667207360584) (lf 1745107) (lf 1745107)) (node (lf 141303956185273) (lf 7010483400919983849484) (lf 141303956185273) (lf 141303956185273)) (lf 136348770959400)))) (node (node (node (node (lf 155659) (lf 112155286781963) (lf 155659) (lf 155659)) (node (lf 130303739076749) (lf 112155286781992) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307415701) (lf 1008922871877861460) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105565) (lf 828744804740546580) (lf 2105565) (lf 2105565))) (node (node (lf 1187979) (lf 15033172008) (lf 1187979) (lf 1187979)) (node (lf 100617327796375) (lf 9150593961442522431532) (lf 100617327796375) (lf 100617327796375)) (node (lf 1576312652513886286) (lf 138001058529300) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 3178785) (lf 828753601236353050) (lf 3178785) (lf 3178785))) (node (node (lf 10404368996933625331722) (lf 126457528238156) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 6644342851) (lf 100062672142390) (lf 6644342851) (lf 6644342851)) (node (lf 66527500754985) (lf 1130534359763107882) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539285) (lf 972885284000301124) (lf 3539285) (lf 3539285))) (node (node (lf 11611185315) (lf 8456192028) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 123152416636986) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958547) (lf 1044926379994693640) (lf 958547) (lf 958547)) (lf 1138728))) (node (node (node (lf 873787397950750852) (lf 105560230330379) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449600047) (lf 1008916274136809512) (lf 7449600047) (lf 7449600047)) (node (lf 1728663) (lf 1117015861346893920) (lf 1728663) (lf 1728663)) (node (lf 3162371) (lf 7969714097152671875092) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 475188) (lf 270353) (lf 270353)) (node (lf 32439015923739) (lf 109955995090996) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401457315872) (lf 1130534358420930582) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457325) (lf 7969741127546529169444) (lf 3457325) (lf 3457325))) (node (node (lf 1279039888305586188) (lf 15033253984) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 11953832472922519257092) (lf 918834386655871030) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61030076801067) (lf 1130514569895690302) (lf 61030076801067) (lf 61030076801067)) (lf 3514795)) (node (node (lf 15436406946) (lf 1035940071326973980) (lf 15436406946) (lf 15436406946)) (node (lf 130305886822541) (lf 8486457142587358347328) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 1044953867785797640) (lf 2056419) (lf 2056419)) (lf 15033524320))) (node (node (node (lf 1188972292932182020) (lf 1117012562409111563) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1466419) (lf 1117015860944044072) (lf 1466419) (lf 1466419)) (node (lf 123709622493385) (lf 137999446966280) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 7453250299084138692628) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 119858981978166) (lf 14161207443) (lf 14161207443)) (node (lf 11732696719620923899950) (lf 105561572507700) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15504007331) (lf 1130500274231050272) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 8191147093527231856678) (lf 3359035) (lf 3359035))) (node (node (lf 53330676293649) (lf 7113867292) (lf 53330676293649) (lf 53330676293649)) (node (lf 1695945) (lf 100064014712886) (lf 1695945) (lf 1695945)) (node (lf 15906480301) (lf 720652908340805640) (lf 15906480301) (lf 15906480301)) (lf 3457393)) (node (node (lf 1400875) (lf 126450951569436) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 9150503904843137646664) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 8781316788803793485836) (lf 7986798647) (lf 7986798647)) (lf 123151744991243))) (node (node (node (lf 42333143932933) (lf 14227767324) (lf 42333143932933) (lf 42333143932933)) (node (lf 34638307581975) (lf 94566456180780) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675210) (lf 1130491476795719692) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211543) (lf 7453367392674450538516) (lf 3211543) (lf 3211543))) (node (node (lf 14228299908) (lf 116561118134336) (lf 14228299908) (lf 14228299908)) (node (lf 106115691389089) (lf 116556688949300) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108608643239) (lf 1130500274633703462) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178821) (lf 8560081977201117233194) (lf 3178821) (lf 3178821))) (node (node (lf 3422904355) (lf 864791188308672540) (lf 3422904355) (lf 3422904355)) (node (lf 15638143177) (lf 981896874993221690) (lf 15638143177) (lf 15638143177)) (node (lf 1958094) (lf 720660604922314760) (lf 1958094) (lf 1958094)) (lf 3375485)) (node (node (lf 24741897609229) (lf 112155286732840) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794259) (lf 981896876067078220) (lf 1794259) (lf 1794259)) (node (lf 1153058410315186360) (lf 8560027917512914272268) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 1116987274916986924)))) (node (node (node (node (lf 548899) (lf 119852807700491) (lf 548899) (lf 548899)) (node (lf 8707709976289488486540) (lf 126450682773544) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 972894631594852500) (lf 1035944470984310868) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1810621) (lf 6125012668180596998164) (lf 1810621) (lf 1810621))) (node (node (lf 1695883) (lf 1032232) (lf 1695883) (lf 1695883)) (node (lf 9076653869361651925142) (lf 94566456573996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321435) (lf 1130534358286712852) (lf 15101321435) (lf 15101321435)) (node (lf 3178789) (lf 6494001599448057430048) (lf 3178789) (lf 3178789))) (node (node (lf 86871821664394) (lf 119860995244116) (lf 86871821664394) (lf 86871821664394)) (node (lf 13624713411) (lf 8043645207327418089526) (lf 13624713411) (lf 13624713411)) (node (lf 7047028777) (lf 1130514568956166192) (lf 7047028777) (lf 7047028777)) (node (lf 3440987) (lf 1071975470918910040) (lf 3440987) (lf 3440987))) (node (node (lf 30239321546787) (lf 981890277923356700) (lf 30239321546787) (lf 30239321546787)) (node (lf 1679437) (lf 126452293746746) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 855780690384781320) (lf 974931) (lf 974931)) (lf 1138740))) (node (node (node (lf 2483101701) (lf 918844284475113544) (lf 2483101701) (lf 2483101701)) (node (lf 4362477615) (lf 1117004865827602472) (lf 4362477615) (lf 4362477615)) (node (lf 1777753) (lf 137998105485324) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 6493992585651732906004) (lf 3227907) (lf 3227907))) (node (node (lf 11879587985) (lf 14227767348) (lf 11879587985) (lf 11879587985)) (node (lf 11585104749883086422042) (lf 123151745237044) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1013431976714764448) (lf 1130496975293464602) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3309873) (lf 8560054952304818077732) (lf 3309873) (lf 3309873))) (node (node (lf 14966595743) (lf 136354877866086) (lf 14966595743) (lf 14966595743)) (node (lf 13758931139) (lf 8265096208204882935862) (lf 13758931139) (lf 13758931139)) (node (lf 109412288176133265261412394) (lf 1130534361105285182) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3457383)) (node (node (lf 26940786663461) (lf 981901273039798300) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062970472097464460) (lf 8265123235300205346880) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1859763) (lf 5903624713299868942348) (lf 1859763) (lf 1859763)) (lf 16644137080))) (node (node (node (lf 1188989886728896521) (lf 123153758814219) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 3959840803) (lf 819749693805723692) (lf 3959840803) (lf 3959840803)) (node (lf 1117015867454554312) (lf 138000520839176) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244301) (lf 7453277320681902964756) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 12885426234) (lf 1220629) (lf 1220629)) (node (lf 12886466718) (lf 109959619084340) (lf 12886466718) (lf 12886466718)) (node (lf 15906709701) (lf 1130525562998865952) (lf 15906709701) (lf 15906709701)) (node (lf 3506491) (lf 909828290939273254) (lf 3506491) (lf 3506491))) (node (node (lf 123708011454623) (lf 981879282806915100) (lf 123708011454623) (lf 123708011454623)) (node (lf 126457663258818) (lf 981890277923356730) (lf 126457663258818) (lf 126457663258818)) (node (lf 7449960527) (lf 1044912086343319560) (lf 7449960527) (lf 7449960527)) (lf 3424627)) (node (node (lf 90067113590792198824411146) (lf 94561490010152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6510190665) (lf 8265123239698251857992) (lf 6510190665) (lf 6510190665)) (node (lf 2023655) (lf 828747003226963980) (lf 2023655) (lf 2023655)) (lf 136348770959388))) (node (node (node (lf 81000834017446539126980612) (lf 868380) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437512784544503578662) (lf 900814491930394668) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956382669815962) (lf 1130500272888872972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326231) (lf 8781623037976501747732) (lf 3326231) (lf 3326231))) (node (node (lf 18656706583) (lf 12885770304) (lf 18656706583) (lf 18656706583)) (node (lf 106115557171377) (lf 1035951066443415604) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638257831) (lf 1130507971215212582) (lf 15638257831) (lf 15638257831)) (node (lf 3195211) (lf 855785096081817648) (lf 3195211) (lf 3195211))) (node (node (lf 12013838499) (lf 981884780365135900) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 112158642372666) (lf 50032947060803) (lf 50032947060803)) (node (lf 909421) (lf 747687700647411720) (lf 909421) (lf 909421)) (lf 3473789)) (node (node (lf 11068532859376786292748) (lf 8456142888) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1744981) (lf 9150593979034708475980) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 828755799320117260) (lf 2056315) (lf 2056315)) (lf 112159514787892)))) (node (node (node (node (lf 1335429) (lf 136347495383051) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 954868679756480552) (lf 3288719399) (lf 3288719399)) (node (lf 1777875) (lf 1008926170412744794) (lf 1777875) (lf 1777875)) (node (lf 69826438225983) (lf 7969687075554907602964) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1140957193) (lf 109962706092076) (lf 1140957193) (lf 1140957193)) (node (lf 136902151184567) (lf 918834384642424884) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967070927) (lf 1130494776001740822) (lf 14967070927) (lf 14967070927)) (node (lf 3309863) (lf 855785095008075808) (lf 3309863) (lf 3309863))) (node (node (lf 981871590588432522) (lf 136353669906516) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1728707) (lf 864791192469504054) (lf 1728707) (lf 1728707)) (node (lf 136904835915977) (lf 1130534360165761072) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162463) (lf 8560262138778398425162) (lf 3162463) (lf 3162463))) (node (node (lf 56628540203047) (lf 1116998268757737500) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 8265042170506912530496) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 1071953475719790600) (lf 811091) (lf 811091)) (lf 12885426187))) (node (node (node (lf 4630618117) (lf 1117004865827602443) (lf 4630618117) (lf 4630618117)) (node (lf 4362477609) (lf 116555346772008) (lf 4362477609) (lf 4362477609)) (node (lf 66526963769417) (lf 138000521404464) (lf 66526963769417) (lf 66526963769417)) (node (lf 3449251) (lf 8191093040436098662420) (lf 3449251) (lf 3449251))) (node (node (lf 1812111379) (lf 868404) (lf 1812111379) (lf 1812111379)) (node (lf 69823350956091) (lf 8456192052) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214430691488) (lf 1130511268944838682) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3473717) (lf 8781442902787499622436) (lf 3473717) (lf 3473717))) (node (node (lf 12819095703) (lf 16644030584) (lf 12819095703) (lf 12819095703)) (node (lf 14295834821) (lf 8265123229802647207990) (lf 14295834821) (lf 14295834821)) (node (lf 893035) (lf 1130534361910591562) (lf 893035) (lf 893035)) (lf 3441003)) (node (node (lf 57727649128487) (lf 1008926169741606940) (lf 57727649128487) (lf 57727649128487)) (node (lf 647243) (lf 8486511185782886891584) (lf 647243) (lf 647243)) (node (lf 958549) (lf 6493920523659648335884) (lf 958549) (lf 958549)) (lf 9328558108))) (node (node (node (lf 352267) (lf 327708) (lf 352267) (lf 352267)) (node (lf 29140480991253) (lf 94566456131628) (lf 29140480991253) (lf 29140480991253)) (node (lf 50033349713947) (lf 138003608223752) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 855785094202769428) (lf 3162383) (lf 3162383))) (node (node (lf 46732801187861) (lf 14630469690) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356162593) (lf 112157300195380) (lf 35738356162593) (lf 35738356162593)) (node (lf 127558517031076) (lf 1130496975964553252) (lf 127558517031076) (lf 127558517031076)) (node (lf 3309887) (lf 1071957877524906022) (lf 3309887) (lf 3309887))) (node (node (lf 1008911880453079184) (lf 3892740124) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933166948361) (lf 105561572507706) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523735119) (lf 747678904554258440) (lf 8523735119) (lf 8523735119)) (lf 3408249)) (node (node (lf 94569476931722) (lf 981879282806915112) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396644405983100600336) (lf 1008916276150272072) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 13872496543863466164312) (lf 6051252709085342334988) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 94567328481320))) (node (node (node (lf 918813498284261508) (lf 426024) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105015777091763) (lf 918828889097732140) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305045) (lf 1130525561656688652) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 8560262110191096102934) (lf 3277083) (lf 3277083))) (node (node (lf 12282159251) (lf 116561655005256) (lf 12282159251) (lf 12282159251)) (node (lf 141300197695665) (lf 8456585268) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040911015) (lf 1130500274902138922) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 1071957878195994672) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 1116992771199516700) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 116555346772026) (lf 58829979607107) (lf 58829979607107)) (node (lf 909361) (lf 1044925280483049480) (lf 909361) (lf 909361)) (lf 3383707)) (node (node (lf 97318390292621) (lf 918834384642424872) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544308436063486623764) (lf 1117004865827848268) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007675) (lf 8560081960708442816524) (lf 1007675) (lf 1007675)) (lf 9329000500))))) (node (node (node (node (node (lf 155653) (lf 864791188308672523) (lf 155653) (lf 155653)) (node (lf 97318390243469) (lf 100064014286888) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 9150566961834990714964) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056413) (lf 7969849200743446724620) (lf 2056413) (lf 2056413))) (node (node (lf 647185) (lf 13690830888) (lf 647185) (lf 647185)) (node (lf 101717107859607) (lf 981879283881033772) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701915) (lf 1130494775867523092) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473693) (lf 7010483408616565243930) (lf 3473693) (lf 3473693))) (node (node (lf 50031738724379) (lf 13422805064) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602263833815416992) (lf 981884780365168694) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047274569) (lf 1130522265135022122) (lf 7047274569) (lf 7047274569)) (node (lf 3391829) (lf 972881985465417790) (lf 3391829) (lf 3391829))) (node (node (lf 29139809902627) (lf 123151745237020) (lf 29139809902627) (lf 29139809902627)) (node (lf 120410416455883) (lf 1117012562409111610) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657385143260479536) (lf 882796790993436680) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 229387))) (node (node (node (lf 1335443) (lf 981890281211904064) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 105561572507688) (lf 7449468971) (lf 7449468971)) (node (lf 2023641) (lf 1035951066711900256) (lf 2023641) (lf 2023641)) (node (lf 17249018081) (lf 828750302298767380) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288473609) (lf 136350985551916) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261814) (lf 1116992771199516724) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018337) (lf 1130514567211335702) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 8781505950983259668512) (lf 3260715) (lf 3260715))) (node (node (lf 1279039888305635348) (lf 136354072559706) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734143692867) (lf 7822338321638029361206) (lf 46734143692867) (lf 46734143692867)) (node (lf 61030211084331) (lf 138003608961118) (lf 61030211084331) (lf 61030211084331)) (lf 3342687)) (node (node (lf 10847144912193109418018) (lf 1035937872303685660) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12249124496039062568972) (lf 9150503900445091135552) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2023651) (lf 130854232637448) (lf 2023651) (lf 2023651)) (lf 14630469643))) (node (node (node (lf 11074183301) (lf 1008926172627337306) (lf 11074183301) (lf 11074183301)) (node (lf 11879678096) (lf 1117012562409111592) (lf 11879678096) (lf 11879678096)) (node (lf 15101272265) (lf 137998641561608) (lf 15101272265) (lf 15101272265)) (node (lf 3211529) (lf 7969741118750436147220) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 109963377180726) (lf 14161191059) (lf 14161191059)) (node (lf 69823216705583) (lf 1008911876090232884) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892579) (lf 1130493677161185312) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 828759099599880230) (lf 3424567) (lf 3424567))) (node (node (lf 35736342732817) (lf 116553870016540) (lf 35736342732817) (lf 35736342732817)) (node (lf 14295801989) (lf 1008906379203444790) (lf 14295801989) (lf 14295801989)) (node (lf 7315497005) (lf 1130534363923857512) (lf 7315497005) (lf 7315497005)) (lf 3375473)) (node (node (lf 57727649128457) (lf 123152416636956) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 105561572851776) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 7969660049559096819724) (lf 8121147447) (lf 8121147447)) (lf 112155286536203))) (node (node (node (lf 1663115) (lf 12885426204) (lf 1663115) (lf 1663115)) (node (lf 1499191) (lf 918828887084318764) (lf 1499191) (lf 1499191)) (node (lf 104576584825607806998102042) (lf 1130484879725854732) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195157) (lf 1071957876316946452) (lf 3195157) (lf 3195157))) (node (node (lf 14228299922) (lf 1032250) (lf 14228299922) (lf 14228299922)) (node (lf 106115691421881) (lf 1035944469373550644) (lf 106115691421881) (lf 106115691421881)) (node (lf 108203214782563847118798886) (lf 1130525563267301412) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506497) (lf 8781695105466144456742) (lf 3506497) (lf 3506497))) (node (node (lf 2885984291) (lf 136347495333916) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 1035937872303685690) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438291535) (lf 999880487445102600) (lf 69826438291535) (lf 69826438291535)) (lf 3539321)) (node (node (lf 26941055131685) (lf 94566456066088) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 954875278302806092) (lf 14698586323) (lf 14698586323)) (node (lf 141303956054201) (lf 7453205258689818394636) (lf 141303956054201) (lf 141303956054201)) (lf 94561490010123)))) (node (node (node (node (lf 286731) (lf 112159514787898) (lf 286731) (lf 286731)) (node (lf 6936768500368374268044) (lf 116553870164008) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510330671253) (lf 9150593983432754987092) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105533) (lf 7969669061156398088212) (lf 2105533) (lf 2105533))) (node (node (lf 1302673) (lf 15435874344) (lf 1302673) (lf 1302673)) (node (lf 105015642742935) (lf 1008900882987483180) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913288357932669026382) (lf 1130507970007253012) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3244321) (lf 7969849208440028119066) (lf 3244321) (lf 3244321))) (node (node (lf 10404369013426366930954) (lf 13691076684) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 5570650179) (lf 1116992771199549494) (lf 5570650179) (lf 5570650179)) (node (lf 57731273269289) (lf 138001058758704) (lf 57731273269289) (lf 57731273269289)) (node (lf 3277145) (lf 1044942878038360132) (lf 3277145) (lf 3277145))) (node (node (lf 11611185285) (lf 900825483422728220) (lf 11611185285) (lf 11611185285)) (node (lf 981897982156300426) (lf 1117015860944044090) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958515) (lf 1071947978161569800) (lf 958515) (lf 958515)) (lf 11543085067))) (node (node (node (lf 1089541) (lf 105562445267008) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 981896874993221672) (lf 1450033) (lf 1450033)) (node (lf 2023647) (lf 1117019159479009382) (lf 2023647) (lf 2023647)) (node (lf 3187075) (lf 8191075026037589147668) (lf 3187075) (lf 3187075))) (node (node (lf 401425) (lf 12885426228) (lf 401425) (lf 401425)) (node (lf 11585104751532957909034) (lf 112155286782004) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 123710025212065) (lf 1130491477735243802) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178801) (lf 8560036937906308562980) (lf 3178801) (lf 3178801))) (node (node (lf 10805829787) (lf 136354475212896) (lf 10805829787) (lf 10805829787)) (node (lf 11953868503918762827780) (lf 9150503894947532996662) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 61030076604459) (lf 1130522266477199422) (lf 61030076604459) (lf 61030076604459)) (lf 3539297)) (node (node (lf 126456052375714) (lf 112157300195356) (lf 126456052375714) (lf 126456052375714)) (node (lf 1062970472097464516) (lf 954868681233039424) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056403) (lf 1071984262045827080) (lf 2056403) (lf 2056403)) (lf 15435874315))) (node (node (node (lf 1188989885118226436) (lf 119855223881739) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 3691421747) (lf 126450951569448) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930389) (lf 137999715434504) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326217) (lf 7969759133148945661972) (lf 3326217) (lf 3326217))) (node (node (lf 12013756563) (lf 123157516910646) (lf 12013756563) (lf 12013756563)) (node (lf 11732696719070832541742) (lf 918844280247222324) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15638225093) (lf 138001058627616) (lf 15638225093) (lf 15638225093)) (node (lf 3391803) (lf 8560081975002093977638) (lf 3391803) (lf 3391803))) (node (node (lf 1297071879269613584) (lf 136347495235612) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 1892553) (lf 1116992771602710582) (lf 1892553) (lf 1892553)) (node (lf 1957999) (lf 747674506507681800) (lf 1957999) (lf 1957999)) (lf 3482023)) (node (node (lf 58827831877675) (lf 126452293746716) (lf 58827831877675) (lf 58827831877675)) (node (lf 1827023) (lf 918844283602698312) (lf 1827023) (lf 1827023)) (node (lf 16712130791) (lf 6051225687487578062860) (lf 16712130791) (lf 16712130791)) (lf 123154631229468))) (node (node (node (lf 42334217805837) (lf 14630469660) (lf 42334217805837) (lf 42334217805837)) (node (lf 65425170161703) (lf 7527172396562072010796) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224371956933029675162) (lf 1130493675819008012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227927) (lf 7969876226739257507860) (lf 3227927) (lf 3227927))) (node (node (lf 1237015) (lf 119859653066816) (lf 1237015) (lf 1237015)) (node (lf 141300197744825) (lf 119853881704500) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040927463) (lf 101166210785318) (lf 16040927463) (lf 16040927463)) (node (lf 3195205) (lf 1044936280029069354) (lf 3195205) (lf 3195205))) (node (node (lf 6644129827) (lf 900819985864507420) (lf 6644129827) (lf 6644129827)) (node (lf 127557845983428) (lf 1008918473160097850) (lf 127557845983428) (lf 127557845983428)) (node (lf 16040902862) (lf 747685501624123400) (lf 16040902862) (lf 16040902862)) (lf 3391869)) (node (node (lf 26941055082509) (lf 116553870114856) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728707) (lf 9150566957436944203852) (lf 1728707) (lf 1728707)) (node (lf 1153058410315055288) (lf 6494001588452941152268) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 94566456066059)))) (node (node (node (node (lf 9518817198302440800260) (lf 119856096297018) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 8707709974640019669132) (lf 7114014760) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990909030104334484) (lf 116556689129556) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058959399813308) (lf 6272586620770541846548) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 1695903) (lf 11543150636) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 100059450884148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195679) (lf 1130488178931875862) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162407) (lf 828753601639006240) (lf 3162407) (lf 3162407))) (node (node (lf 981871590588432522) (lf 123159530176596) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 8265006136212335362102) (lf 14161584323) (lf 14161584323)) (node (lf 66527500509225) (lf 1130525564072607792) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473755) (lf 1071984267011932264) (lf 3473755) (lf 3473755))) (node (node (lf 30239724216359) (lf 1008911876090232860) (lf 30239724216359) (lf 30239724216359)) (node (lf 5167996997) (lf 8456585274) (lf 5167996997) (lf 5167996997)) (node (lf 974899) (lf 972874282441244680) (lf 974899) (lf 974899)) (lf 12214951990))) (node (node (node (lf 4630585349) (lf 1008916274136809483) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605737) (lf 981901273039798312) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287332425) (lf 137998776573974) (lf 53332287332425) (lf 53332287332425)) (node (lf 3252619) (lf 828752501322055700) (lf 3252619) (lf 3252619))) (node (node (lf 96767761850508) (lf 14630469684) (lf 96767761850508) (lf 96767761850508)) (node (lf 12953559213) (lf 126450682773556) (lf 12953559213) (lf 12953559213)) (node (lf 9445746397716005191840) (lf 1130500273828397082) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375413) (lf 828759099465662500) (lf 3375413) (lf 3375413))) (node (node (lf 10671579287) (lf 15436071014) (lf 10671579287) (lf 10671579287)) (node (lf 14295802051) (lf 954863183674900534) (lf 14295802051) (lf 14295802051)) (node (lf 109412288167125515646877738) (lf 1130534361507938372) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3539303)) (node (node (lf 22542605918217) (lf 1035944469373550620) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 981890278997311552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 6051198665889813790732) (lf 1728691) (lf 1728691)) (lf 1032203))) (node (node (node (lf 1138699) (lf 1117019160754192486) (lf 1138699) (lf 1138699)) (node (lf 12282388643) (lf 918828887084269612) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 16845832200) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 7969786154746709934100) (lf 3260685) (lf 3260685))) (node (node (lf 46731190509587) (lf 13422362682) (lf 46731190509587) (lf 46731190509587)) (node (lf 105565935550622) (lf 954875276826345524) (lf 105565935550622) (lf 105565935550622)) (node (lf 15637979301) (lf 1071944680097038368) (lf 15637979301) (lf 15637979301)) (node (lf 3522875) (lf 972878685722574886) (lf 3522875) (lf 3522875))) (node (node (lf 105563922088080) (lf 1008900880973791260) (lf 105563922088080) (lf 105563922088080)) (node (lf 1646665) (lf 1008911876090232890) (lf 1646665) (lf 1646665)) (node (lf 7449960495) (lf 693635708220506120) (lf 7449960495) (lf 7449960495)) (lf 3506547)) (node (node (lf 90068884478223274941366282) (lf 819749693805658152) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 630857) (lf 981894677043822664) (lf 630857) (lf 630857)) (node (lf 16577781943) (lf 7010456379322219577356) (lf 16577781943) (lf 16577781943)) (lf 8455946251))) (node (node (node (lf 112711552868493) (lf 16643981340) (lf 112711552868493) (lf 112711552868493)) (node (lf 11437512784544503578646) (lf 7822338316140471222316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 138001058463756) (lf 15101305051) (lf 15101305051)) (node (lf 3162395) (lf 8781695095570539806740) (lf 3162395) (lf 3162395))) (node (node (lf 152835740327954) (lf 136352327729216) (lf 152835740327954) (lf 152835740327954)) (node (lf 106115557171361) (lf 1117015860944044084) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911075) (lf 1130514568285077542) (lf 16040911075) (lf 16040911075)) (node (lf 3375437) (lf 882806693846089776) (lf 3375437) (lf 3375437))) (node (node (lf 15235063971) (lf 1008906378532012060) (lf 15235063971) (lf 15235063971)) (node (lf 58829040083011) (lf 981901273039798330) (lf 58829040083011) (lf 58829040083011)) (node (lf 7449976881) (lf 792723697592205320) (lf 7449976881) (lf 7449976881)) (lf 3506557)) (node (node (lf 11068532857727317475340) (lf 100059450884136) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933972369429) (lf 1008918475173527628) (lf 48933972369429) (lf 48933972369429)) (node (lf 1040507) (lf 7969759128750899150860) (lf 1040507) (lf 1040507)) (lf 116553870114827)))) (node (node (node (node (lf 1597573) (lf 136348770959418) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 981890277923356712) (lf 4228259887) (lf 4228259887)) (node (lf 14564352151) (lf 1008926171754922074) (lf 14564352151) (lf 14564352151)) (node (lf 14093884496544902529118) (lf 6051252713483388846100) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214731789) (lf 112161729380396) (lf 2214731789) (lf 2214731789)) (node (lf 12886417590) (lf 954863182198259764) (lf 12886417590) (lf 12886417590)) (node (lf 14967070879) (lf 1130496975025029142) (lf 14967070879) (lf 14967070879)) (node (lf 3457321) (lf 909828290536620064) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236565) (lf 14228111444) (lf 18143888236565) (lf 18143888236565)) (node (lf 1859779) (lf 7527172402059630149686) (lf 1859779) (lf 1859779)) (node (lf 16712016073) (lf 104465953628222) (lf 16712016073) (lf 16712016073)) (node (lf 3211615) (lf 8781623067663315697738) (lf 3211615) (lf 3211615))) (node (node (lf 10846928735012546469922) (lf 105561572507676) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 59928551710733) (lf 9150485886046581620800) (lf 59928551710733) (lf 59928551710733)) (node (lf 811059) (lf 107764488110088) (lf 811059) (lf 811059)) (lf 12886040640))) (node (node (node (lf 4630683653) (lf 1008922874092453972) (lf 4630683653) (lf 4630683653)) (node (lf 91880723694654925561987088) (lf 1117009263874179112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1549291054346960968) (lf 138001460928574) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3482023) (lf 8560027921910960783380) (lf 3482023) (lf 3482023))) (node (node (lf 1812127763) (lf 16643981364) (lf 1812127763) (lf 1812127763)) (node (lf 35738356211759) (lf 900825483422728244) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859683) (lf 1130514567479771162) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 1044936279626416164) (lf 3506485) (lf 3506485))) (node (node (lf 14966579351) (lf 100059182333980) (lf 14966579351) (lf 14966579351)) (node (lf 13490495621) (lf 981884781439172662) (lf 13490495621) (lf 13490495621)) (node (lf 7315742797) (lf 1130525566756962392) (lf 7315742797) (lf 7315742797)) (lf 3457387)) (node (node (lf 57727112241161) (lf 119853881704476) (lf 57727112241161) (lf 57727112241161)) (node (lf 778319) (lf 9150593972437638709312) (lf 778319) (lf 778319)) (node (lf 958517) (lf 828743704692031500) (lf 958517) (lf 958517)) (lf 100059182235659))) (node (node (node (lf 614411) (lf 11543085084) (lf 614411) (lf 614411)) (node (lf 1387172460461703204) (lf 7527091331768779194412) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12765696389844703002698) (lf 138004279394312) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3211535) (lf 882806691967041556) (lf 3211535) (lf 3211535))) (node (node (lf 46732801122309) (lf 15033172026) (lf 46732801122309) (lf 46732801122309)) (node (lf 175926223028272) (lf 1117004865827602484) (lf 175926223028272) (lf 175926223028272)) (node (lf 129757540286628) (lf 1130500274499485732) (lf 129757540286628) (lf 129757540286628)) (node (lf 3350935) (lf 7969849215037097885734) (lf 3350935) (lf 3350935))) (node (node (lf 1008911880453079184) (lf 109955995041820) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 57729259970569) (lf 918844280247222330) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523735087) (lf 792714901499052040) (lf 8523735087) (lf 8523735087)) (lf 3424633)) (node (node (lf 11544125578) (lf 1008900880973791272) (lf 11544125578) (lf 11544125578)) (node (lf 6107603027) (lf 1035937872572366920) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583272) (lf 6125039685380314759180) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 3489988619))) (node (node (node (lf 7527046280383705464964) (lf 12214255656) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107957927) (lf 9150503889449974857772) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305037) (lf 1130534357749841932) (lf 15101305037) (lf 15101305037)) (node (lf 3293467) (lf 6051252716781923729434) (lf 3293467) (lf 3293467))) (node (node (lf 12282224791) (lf 123158724870216) (lf 12282224791) (lf 12282224791)) (node (lf 141300197630113) (lf 136347898544180) (lf 141300197630113) (lf 141300197630113)) (node (lf 16577781927) (lf 138001058709546) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 8560145030894435418160) (lf 3211601) (lf 3211601))) (node (node (lf 12013887651) (lf 100064014286876) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 1117009263874179130) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893033) (lf 1071946878649925640) (lf 893033) (lf 893033)) (lf 3408255)) (node (node (lf 95119232770189) (lf 954863182198259752) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308434414017740820) (lf 112158642618444) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056411) (lf 855785093665898508) (lf 2056411) (lf 2056411)) (lf 136347495333899))))) (node (node (node (node (node (lf 286725) (lf 105557411708939) (lf 286725) (lf 286725)) (node (lf 103915728511117) (lf 105557411708968) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510599237829) (lf 981901275455766612) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056381) (lf 8560262104693537964044) (lf 2056381) (lf 2056381))) (node (node (lf 647215) (lf 14227767336) (lf 647215) (lf 647215)) (node (lf 135802102669479) (lf 9150566939844758159404) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701903) (lf 792714906532446228) (lf 69825498701903) (lf 69825498701903)) (node (lf 3490077) (lf 7453205266386399789082) (lf 3490077) (lf 3490077))) (node (node (lf 50031738707987) (lf 116561923440716) (lf 50031738707987) (lf 50031738707987)) (node (lf 1597507) (lf 1008906378532044854) (lf 1597507) (lf 1597507)) (node (lf 7047274537) (lf 1130525563669954602) (lf 7047274537) (lf 7047274537)) (node (lf 3424597) (lf 1071961177267748926) (lf 3424597) (lf 3424597))) (node (node (lf 29140078370853) (lf 7114014748) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410282221763) (lf 119855223881786) (lf 120410282221763) (lf 120410282221763)) (node (lf 974965) (lf 972868784883023880) (lf 974965) (lf 974965)) (lf 1138716))) (node (node (node (lf 1597587) (lf 1008911878976176192) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 918844280247222312) (lf 4228243495) (lf 4228243495)) (node (lf 1777815) (lf 1035951068054077536) (lf 1777815) (lf 1777815)) (node (lf 17249018049) (lf 7010483405318030360596) (lf 17249018049) (lf 17249018049))) (node (node (lf 139273) (lf 11543756844) (lf 139273) (lf 139273)) (node (lf 16644571321) (lf 100064014286900) (lf 16644571321) (lf 16644571321)) (node (lf 6510338081) (lf 1130525562327777302) (lf 6510338081) (lf 6510338081)) (node (lf 3309867) (lf 6494001601647080685604) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635340) (lf 14630764634) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 46734412161093) (lf 8043699250522946633782) (lf 46734412161093) (lf 46734412161093)) (node (lf 59930565173291) (lf 138004682702958) (lf 59930565173291) (lf 59930565173291)) (lf 3408225)) (node (node (lf 127005875298467) (lf 954875276826345500) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 8043735284817523802176) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 1044939574134423560) (lf 2023635) (lf 2023635)) (lf 14630871130))) (node (node (node (lf 13221666949) (lf 119853881704459) (lf 13221666949) (lf 13221666949)) (node (lf 105564995944592) (lf 1035951066443415592) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711950553) (lf 137998775795720) (lf 16711950553) (lf 16711950553)) (node (lf 3227913) (lf 8191102047635353419796) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 112162400469046) (lf 10403111059) (lf 10403111059)) (node (lf 11732417495893935570990) (lf 1035933474257109044) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1859779) (lf 1130494776672829472) (lf 1859779) (lf 1859779)) (node (lf 3473719) (lf 7010555472807673069606) (lf 3473719) (lf 3473719))) (node (node (lf 53328528777233) (lf 123151745089564) (lf 53328528777233) (lf 53328528777233)) (node (lf 7822338331541218279556) (lf 1008906380545622070) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941709) (lf 666609712007053320) (lf 1941709) (lf 1941709)) (lf 3408241)) (node (node (lf 10920940892388331929636) (lf 1117015860944044060) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1695947) (lf 1116998269160849472) (lf 1695947) (lf 1695947)) (node (lf 8523800679) (lf 8191020978444014092300) (lf 8523800679) (lf 8523800679)) (lf 116557561364508))) (node (node (node (lf 1155085) (lf 13422362652) (lf 1155085) (lf 1155085)) (node (lf 34638307680295) (lf 981879282807029804) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610245066955) (lf 1130485979237498892) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227925) (lf 7969849205141493235732) (lf 3227925) (lf 3227925))) (node (node (lf 116558232961156) (lf 109964048269376) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691421873) (lf 116555346772020) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400238713586335782) (lf 1130534359360454692) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3522881) (lf 828759099868315690) (lf 3522881) (lf 3522881))) (node (node (lf 6644080675) (lf 8456142876) (lf 6644080675) (lf 6644080675)) (node (lf 14564270277) (lf 109959619084346) (lf 14564270277) (lf 14564270277)) (node (lf 16040902862) (lf 1044916484389896200) (lf 16040902862) (lf 16040902862)) (lf 3187075)) (node (node (lf 26941055131661) (lf 100059182432296) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 9150539935839179931724) (lf 14295916739) (lf 14295916739)) (node (lf 136904835801273) (lf 7969714092754625363980) (lf 136904835801273) (lf 136904835801273)) (lf 94561892663307)))) (node (node (node (node (lf 286739) (lf 116553870163979) (lf 286739) (lf 286739)) (node (lf 8707709976289488486564) (lf 119852807700520) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990910679573217476) (lf 1008922873220038740) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1941725) (lf 5903651739295679725588) (lf 1941725) (lf 1941725))) (node (node (lf 1695889) (lf 868392) (lf 1695889) (lf 1695889)) (node (lf 7010591510958326464662) (lf 9150620983040286703660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1576329145255452750) (lf 1130514567077117972) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3277089) (lf 8560262112390119358490) (lf 3277089) (lf 3277089))) (node (node (lf 10404369013426299748362) (lf 136353133035596) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 6644392003) (lf 100064014319670) (lf 6644392003) (lf 6644392003)) (node (lf 8121032777) (lf 1130507971886301232) (lf 8121032777) (lf 8121032777)) (node (lf 3359067) (lf 1044946176573243466) (lf 3359067) (lf 3359067))) (node (node (lf 94569074278532) (lf 918839882200645660) (lf 94569074278532) (lf 94569074278532)) (node (lf 981896882577490058) (lf 123153758814266) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1007735) (lf 101166478606344) (lf 1007735) (lf 1007735)) (lf 11543863340))) (node (node (node (lf 872488965) (lf 105561572507659) (lf 872488965) (lf 872488965)) (node (lf 26941189365801) (lf 1008918473160097832) (lf 26941189365801) (lf 26941189365801)) (node (lf 1826967) (lf 1117019159881777254) (lf 1826967) (lf 1826967)) (node (lf 3195139) (lf 8560009907512451268628) (lf 3195139) (lf 3195139))) (node (node (lf 10805715085) (lf 13422362676) (lf 10805715085) (lf 10805715085)) (node (lf 11585104751532957909018) (lf 116553870164020) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 141302345441441) (lf 1130493676758532122) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244337) (lf 8781397866791225835556) (lf 3244337) (lf 3244337))) (node (node (lf 10805829783) (lf 15033417824) (lf 10805829783) (lf 10805829783)) (node (lf 13490495683) (lf 918834387998048310) (lf 13490495683) (lf 13490495683)) (node (lf 109412288176133265261609034) (lf 1130525565012131902) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3359079)) (node (node (lf 15436529831) (lf 1117004865827602460) (lf 15436529831) (lf 15436529831)) (node (lf 990904631520952460) (lf 9150539929242110165056) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2056371) (lf 5534689831825006821388) (lf 2056371) (lf 2056371)) (lf 868363))) (node (node (node (lf 9740205152083120300036) (lf 119856096591962) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 3959857203) (lf 136347495776296) (lf 3959857203) (lf 3959857203)) (node (lf 136903762026697) (lf 137999849668616) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178765) (lf 8560054943508725055508) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 12214681654) (lf 14161240211) (lf 14161240211)) (node (lf 105565935550622) (lf 1008916274136809524) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638225061) (lf 1130507970812559392) (lf 15638225061) (lf 15638225061)) (node (lf 3440955) (lf 855785095410728998) (lf 3440955) (lf 3440955))) (node (node (lf 1297089471455658000) (lf 819749693805658140) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1892547) (lf 918839882200645690) (lf 1892547) (lf 1892547)) (node (lf 7449960551) (lf 792710503452475400) (lf 7449960551) (lf 7449960551)) (lf 3359091)) (node (node (lf 58827831894059) (lf 8456585244) (lf 58827831894059) (lf 58827831894059)) (node (lf 1958095) (lf 8486457146985404858440) (lf 1958095) (lf 1958095)) (node (lf 2040055) (lf 6125012663782550487052) (lf 2040055) (lf 2040055)) (lf 7113768971))) (node (node (node (lf 80999653353768227677749252) (lf 15033171996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 65425170161687) (lf 900814490588217388) (lf 65425170161687) (lf 65425170161687)) (node (lf 9224371956933029609626) (lf 1130494775330652172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277079) (lf 7969903248337021779988) (lf 3277079) (lf 3277079))) (node (node (lf 152835740327954) (lf 123158187999296) (lf 152835740327954) (lf 152835740327954)) (node (lf 106115691323553) (lf 1117012562409111604) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777063) (lf 101166210834470) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227973) (lf 1071957877793341482) (lf 3227973) (lf 3227973))) (node (node (lf 11208532131) (lf 918834384642424860) (lf 11208532131) (lf 11208532131)) (node (lf 1663051) (lf 112157300195386) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 792721498568917000) (lf 16040902862) (lf 16040902862)) (lf 3416479)) (node (node (lf 11068262641749675245580) (lf 123151745187880) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1728659) (lf 981896877409255500) (lf 1728659) (lf 1728659)) (node (lf 1121531562716496056) (lf 828753600296828940) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 3892740107)))) (node (node (node (node (lf 1138821) (lf 7114014731) (lf 1138821) (lf 1138821)) (node (lf 8707709976289488437388) (lf 136347495383080) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 990910679573102740) (lf 1117009264277127252) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 69826975227999) (lf 7010456383720266088468) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 113260302041226) (lf 11543199788) (lf 113260302041226) (lf 113260302041226)) (node (lf 9076653869361651826838) (lf 864791188308672564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321423) (lf 1130491477466808342) (lf 15101321423) (lf 15101321423)) (node (lf 3227943) (lf 8560036935707285307424) (lf 3227943) (lf 3227943))) (node (node (lf 119857371897994) (lf 126458065109076) (lf 119857371897994) (lf 119857371897994)) (node (lf 15235326147) (lf 864791191127326774) (lf 15235326147) (lf 15235326147)) (node (lf 16712016103) (lf 1044931878425788464) (lf 16712016103) (lf 16712016103)) (node (lf 3490139) (lf 8191327250706466537534) (lf 3490139) (lf 3490139))) (node (node (lf 56628003282983) (lf 1035933474257109020) (lf 56628003282983) (lf 56628003282983)) (node (lf 7315497035) (lf 136347898544186) (lf 7315497035) (lf 7315497035)) (node (lf 1007699) (lf 999895880608120840) (lf 1007699) (lf 1007699)) (lf 475147))) (node (node (node (lf 1409392645) (lf 1117002668079775816) (lf 1409392645) (lf 1409392645)) (node (lf 3288703017) (lf 1008922871206674472) (lf 3288703017) (lf 3288703017)) (node (lf 66526963769429) (lf 137999045009434) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260675) (lf 7010501419716539875348) (lf 3260675) (lf 3260675))) (node (node (lf 1204243) (lf 15033172020) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 7114014772) (lf 1564735) (lf 1564735)) (node (lf 1153045214564941984) (lf 138001058578458) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391797) (lf 7969786163542802956324) (lf 3391797) (lf 3391797))) (node (node (lf 12819095707) (lf 16643981418) (lf 12819095707) (lf 12819095707)) (node (lf 117111747322053) (lf 9150539923744552026166) (lf 117111747322053) (lf 117111747322053)) (node (lf 109412288176132714901618730) (lf 1130525565817438282) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3359083)) (node (node (lf 57727112241189) (lf 1117009263874179100) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472097415308) (lf 9150566950839874437184) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1126035161941164210) (lf 6124985642184786214924) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 1138814))) (node (node (node (lf 106507) (lf 136347495776267) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 1008900880973856812) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905947) (lf 138001460477960) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 8560081965106489327636) (lf 3293453) (lf 3293453))) (node (node (lf 46732801122323) (lf 13690830906) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819284126) (lf 981896874993221684) (lf 12819284126) (lf 12819284126)) (node (lf 129757943185604) (lf 1130534359092019232) (lf 129757943185604) (lf 129757943185604)) (node (lf 3244351) (lf 999900283486847014) (lf 3244351) (lf 3244351))) (node (node (lf 123156108132496) (lf 94565113888796) (lf 123156108132496) (lf 123156108132496)) (node (lf 5973286981) (lf 105560230330426) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 720657306387382280) (lf 8523735143) (lf 8523735143)) (lf 3252619)) (node (node (lf 90068884532267570048622602) (lf 900814488306286632) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 794701) (lf 981894678385999944) (lf 794701) (lf 794701)) (node (lf 2023607) (lf 7453178237092054122508) (lf 2023607) (lf 2023607)) (lf 9329164316))) (node (node (node (lf 112711552835717) (lf 1032220) (lf 112711552835717) (lf 112711552835717)) (node (lf 11437512780695877238806) (lf 8043699245025388494892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 1130507969470382092) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 828753600967917590) (lf 3195163) (lf 3195163))) (node (node (lf 100615985488019) (lf 12885934144) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115557105825) (lf 123153758814260) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007335) (lf 1130525563401519142) (lf 15504007335) (lf 15504007335)) (node (lf 3457357) (lf 909828291610361904) (lf 3457357) (lf 3457357))) (node (node (lf 11476983971) (lf 1035927976698888220) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 1008922871206674490) (lf 58829979623499) (lf 58829979623499)) (node (lf 909417) (lf 101166075904008) (lf 909417) (lf 909417)) (lf 3539325)) (node (node (lf 97318390292645) (lf 864791188308672552) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 1035940071595622476) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007723) (lf 8560054939110678544396) (lf 1007723) (lf 1007723)) (lf 119856096297012)))) (node (node (node (node (lf 1204363) (lf 8456192011) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 1008911876090232872) (lf 7449485359) (lf 7449485359)) (node (lf 1827033) (lf 1117012562409242714) (lf 1827033) (lf 1827033)) (node (lf 14093884496544902529086) (lf 6125039689778361270292) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 3288473613) (lf 116559775957036) (lf 3288473613) (lf 3288473613)) (node (lf 136352328261814) (lf 981884780365135924) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008928926708908190) (lf 1130500273559961622) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162411) (lf 972878685319921696) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 123159932829786) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 8265042165009354391606) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093896) (lf 104465953677374) (lf 136355080093896) (lf 136355080093896)) (node (lf 3244383) (lf 8781695132953935151192) (lf 3244383) (lf 3244383))) (node (node (lf 10847144907794660253730) (lf 918844280247222300) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 7315497029) (lf 7822338327135587500096) (lf 7315497029) (lf 7315497029)) (node (lf 679987) (lf 111063023042568) (lf 679987) (lf 679987)) (lf 13422911560))) (node (node (node (lf 10000375941) (lf 116555346771979) (lf 10000375941) (lf 10000375941)) (node (lf 106114751766673) (lf 116556688949288) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272277) (lf 138002266234954) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 6494001592850987663380) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 1032244) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956087) (lf 918839882200645684) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 1130525562596212762) (lf 7181492323) (lf 7181492323)) (node (lf 3522869) (lf 8560262117887677497380) (lf 3522869) (lf 3522869))) (node (node (lf 14966841503) (lf 3892641820) (lf 14966841503) (lf 14966841503)) (node (lf 14295867589) (lf 9150566945342316298294) (lf 14295867589) (lf 14295867589)) (node (lf 7315742765) (lf 1130534362850115672) (lf 7315742765) (lf 7315742765)) (lf 3506539)) (node (node (lf 26940786647049) (lf 1117012562409111580) (lf 26940786647049) (lf 26940786647049)) (node (lf 909391) (lf 1008911878103760960) (lf 909391) (lf 909391)) (node (lf 2023543) (lf 7010429357724455305228) (lf 2023543) (lf 2023543)) (lf 3892543499))) (node (node (node (lf 1155211) (lf 426012) (lf 1155211) (lf 1155211)) (node (lf 1387172460461703188) (lf 7822239236948668891180) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765696389844703002650) (lf 138004682096648) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244303) (lf 909828289731313684) (lf 3244303) (lf 3244303))) (node (node (lf 10182981046450943836164) (lf 15435874362) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 175926223028256) (lf 112158642372660) (lf 175926223028256) (lf 175926223028256)) (node (lf 129757942939812) (lf 138001058660388) (lf 129757942939812) (lf 129757942939812)) (node (lf 3375425) (lf 8560145025396877279270) (lf 3375425) (lf 3375425))) (node (node (lf 123158188531856) (lf 112155286732828) (lf 123158188531856) (lf 123158188531856)) (node (lf 7047159881) (lf 954873077803057210) (lf 7047159881) (lf 7047159881)) (node (lf 69826438324327) (lf 101165002031112) (lf 69826438324327) (lf 69826438324327)) (lf 3449251)) (node (node (lf 94569476931722) (lf 1035922479140667432) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107586627) (lf 1035937873914544200) (lf 6107586627) (lf 6107586627)) (node (lf 1693419988264583256) (lf 6272613637970259607564) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 126453166161960))) (node (node (node (lf 918828891648401546) (lf 475176) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 101717107957911) (lf 918828890439909420) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832804045) (lf 1130485979774369812) (lf 14832804045) (lf 14832804045)) (node (lf 3375389) (lf 6125039693076896153626) (lf 3375389) (lf 3375389))) (node (node (lf 100066162565266) (lf 126457259802696) (lf 100066162565266) (lf 100066162565266)) (node (lf 9445602264933595545776) (lf 864791188308705334) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9076870068535266394278) (lf 1130507971483648042) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244369) (lf 7969903263730184568880) (lf 3244369) (lf 3244369))) (node (node (lf 15235113123) (lf 112155286781980) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 116556688949306) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315726385) (lf 792724797103849480) (lf 7315726385) (lf 7315726385)) (lf 3441023)) (node (node (lf 103915460059277) (lf 1008906378532012072) (lf 103915460059277) (lf 103915460059277)) (node (lf 12544308436063486509076) (lf 1117004866230616140) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 208915397509228) (lf 882806691430170636) (lf 208915397509228) (lf 208915397509228)) (lf 8456142859))))) (node (node (node (node (node (lf 548869) (lf 105562444922938) (lf 548869) (lf 548869)) (node (lf 103915460010125) (lf 109955995090984) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510599237781) (lf 8486511196778003169364) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105581) (lf 5682272796012252938260) (lf 2105581) (lf 2105581))) (node (node (lf 1216014783430656010) (lf 14630469672) (lf 1216014783430656010) (lf 1216014783430656010)) (node (lf 105015642841239) (lf 1008900881645305900) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451407) (lf 101165002874900) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522845) (lf 7969714100451206758426) (lf 3522845) (lf 3522845))) (node (node (lf 10404224881745549475850) (lf 123158993305676) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5033730115) (lf 1035927976698921014) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755017) (lf 1130531061228175402) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490133) (lf 909834889216999492) (lf 3490133) (lf 3490133))) (node (node (lf 10773096719422698307588) (lf 136347495383068) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8043708269824413548682) (lf 1035951066443415610) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958563) (lf 999890383049900040) (lf 958563) (lf 958563)) (lf 327691))) (node (node (node (lf 1597603) (lf 1035933476740448320) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 954873077803057192) (lf 7449468967) (lf 7449468967)) (node (lf 1827027) (lf 123153758896224) (lf 1827027) (lf 1827027)) (node (lf 17248821441) (lf 7453205263087864905748) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288604689) (lf 12214255668) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 105557411708980) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288929) (lf 1130531059885998102) (lf 6510288929) (lf 6510288929)) (node (lf 3375405) (lf 828753601907441700) (lf 3375405) (lf 3375405))) (node (node (lf 1279038238836817932) (lf 126458870415456) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926090784102505085681668) (lf 8265060179407863906358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 59930564976683) (lf 1130511271360757822) (lf 59930564976683) (lf 59930564976683)) (lf 3490145)) (node (node (lf 12215181474) (lf 1008918473160097820) (lf 12215181474) (lf 12215181474)) (node (lf 121509793800333) (lf 8265096213702441074752) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 1071961172301299720) (lf 2023603) (lf 2023603)) (lf 15033171979))) (node (node (node (lf 13221798021) (lf 119856096428122) (lf 13221798021) (lf 13221798021)) (node (lf 12886352016) (lf 123152416636968) (lf 12886352016) (lf 12886352016)) (node (lf 16711885001) (lf 137999044263944) (lf 16711885001) (lf 16711885001)) (node (lf 3260681) (lf 8560036929110215540756) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 116560447045686) (lf 12013723795) (lf 12013723795)) (node (lf 11732696719620923932718) (lf 1116998268757737524) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1859747) (lf 1130496975696117792) (lf 1859747) (lf 1859747)) (node (lf 3522871) (lf 7969786164642314584102) (lf 3522871) (lf 3522871))) (node (node (lf 53330676293661) (lf 126450682626076) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646787) (lf 1035927978309894198) (lf 1646787) (lf 1646787)) (node (lf 1941677) (lf 693631310173929480) (lf 1941677) (lf 1941677)) (lf 3441009)) (node (node (lf 10920940892388331913224) (lf 123153758814236) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14966972619) (lf 918844282260521032) (lf 14966972619) (lf 14966972619)) (node (lf 8523800631) (lf 8559955859918876213260) (lf 8523800631) (lf 8523800631)) (lf 119852807454731))) (node (node (node (lf 42333143965709) (lf 13690830876) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307680279) (lf 94565114003500) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245001371) (lf 1130488178260787212) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 8560145015501272629268) (lf 3162391) (lf 3162391))) (node (node (lf 116558232961156) (lf 112163071557696) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691389105) (lf 1117009263874179124) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638257891) (lf 1130496976098770982) (lf 15638257891) (lf 15638257891)) (node (lf 3547567) (lf 7969786166841337839658) (lf 3547567) (lf 3547567))) (node (node (lf 2886000675) (lf 100059450884124) (lf 2886000675) (lf 2886000675)) (node (lf 15638012101) (lf 954875276826345530) (lf 15638012101) (lf 15638012101)) (node (lf 1958118) (lf 1071938082556772360) (lf 1958118) (lf 1958118)) (lf 3219847)) (node (node (lf 59926672416811) (lf 3892740136) (lf 59926672416811) (lf 59926672416811)) (node (lf 14295916691) (lf 954875279644983372) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315186392) (lf 7969732107153134878732) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 1116987273641295883)))) (node (node (node (node (lf 548883) (lf 116557561364538) (lf 548883) (lf 548883)) (node (lf 8707655931444491223180) (lf 123151745237032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 990910679573217428) (lf 1035944469642133588) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1941693) (lf 6051225691885624573972) (lf 1941693) (lf 1941693))) (node (node (lf 1302667) (lf 16643981352) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651925158) (lf 1116987273641803820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1576329145188302926) (lf 1130525562193559572) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3326241) (lf 8781695098869074690074) (lf 3326241) (lf 3326241))) (node (node (lf 120407194820755) (lf 13691240524) (lf 120407194820755) (lf 120407194820755)) (node (lf 1614019) (lf 7822284278442500816950) (lf 1614019) (lf 1614019)) (node (lf 8121032745) (lf 1130511270421233712) (lf 8121032745) (lf 8121032745)) (node (lf 3391835) (lf 1044953873154637912) (lf 3391835) (lf 3391835))) (node (node (lf 1368103) (lf 954868679756480540) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 126450951569466) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974947) (lf 101166881308680) (lf 974947) (lf 974947)) (lf 425995))) (node (node (node (lf 1409359877) (lf 105562445430848) (lf 1409359877) (lf 1409359877)) (node (lf 35737416622121) (lf 112157300195368) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568621060246) (lf 136347898544234) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3219847) (lf 6125057704176870785044) (lf 3219847) (lf 3219847))) (node (node (lf 11879456909) (lf 13690830900) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957843482) (lf 119852807700532) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1153045214564942040) (lf 1130494776270176282) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260721) (lf 7969759141945038684196) (lf 3260721) (lf 3260721))) (node (node (lf 12819112095) (lf 15435907174) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 8043735279319965663286) (lf 117111747289283) (lf 117111747289283)) (node (lf 109412288176133265261609002) (lf 1130531062570352702) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3424615)) (node (node (lf 126456052375714) (lf 112158642372636) (lf 126456052375714) (lf 126456052375714)) (node (lf 1062962225558880396) (lf 954868682575216704) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859795) (lf 5682263784414951669772) (lf 1859795) (lf 1859795)) (lf 1138794))) (node (node (node (lf 1188989886728839172) (lf 123152416636939) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 3959873587) (lf 8456585256) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930377) (lf 138000118136840) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195149) (lf 828759098391920660) (lf 3195149) (lf 3195149))) (node (node (lf 7748434236364146507923) (lf 12214845494) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886466742) (lf 1035937872303685684) (lf 12886466742) (lf 12886466742)) (node (lf 15235326117) (lf 1130514567882424352) (lf 15235326117) (lf 15235326117)) (node (lf 3473723) (lf 882806693175001126) (lf 3473723) (lf 3473723))) (node (node (lf 1297089473536073744) (lf 918828887084204060) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 1892559) (lf 954868679756480570) (lf 1892559) (lf 1892559)) (node (lf 8523735147) (lf 101164465094664) (lf 8523735147) (lf 8523735147)) (lf 3391859)) (node (node (lf 58827831861283) (lf 136347898544156) (lf 58827831861283) (lf 58827831861283)) (node (lf 16040845519) (lf 954873080621727816) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 6272586616372495335436) (lf 16712130743) (lf 16712130743)) (lf 136347495137291))) (node (node (node (lf 81000833945388945089052676) (lf 15435874332) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437260579116744491030) (lf 9150485875051465343020) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9224362949183415074970) (lf 1130496974353940492) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293463) (lf 8560262109091584475156) (lf 3293463) (lf 3293463))) (node (node (lf 18656452626) (lf 126456722931776) (lf 18656452626) (lf 18656452626)) (node (lf 141300197744817) (lf 119855223881780) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577798375) (lf 138001058676774) (lf 16577798375) (lf 16577798375)) (node (lf 3162443) (lf 8560262121186212380714) (lf 3162443) (lf 3162443))) (node (node (lf 11476967587) (lf 954863182198259740) (lf 11476967587) (lf 11476967587)) (node (lf 58829174317131) (lf 1117004865827602490) (lf 58829174317131) (lf 58829174317131)) (node (lf 7449976937) (lf 1044923081459761160) (lf 7449976937) (lf 7449976937)) (lf 3441021)) (node (node (lf 11068532859376786292772) (lf 136347495333928) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 1008918473831350348) (lf 14698569923) (lf 14698569923)) (node (lf 1153058409375531192) (lf 8560036924712169029644) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 105557411659787)))) (node (node (node (node (lf 1204357) (lf 9329000506) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 8456192040) (lf 3288719403) (lf 3288719403)) (node (lf 14967054547) (lf 8486511200076538052698) (lf 14967054547) (lf 14967054547)) (node (lf 69826975227967) (lf 7453178241490100633620) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 900819985864507444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321375) (lf 1130493676490096662) (lf 15101321375) (lf 15101321375)) (node (lf 3260711) (lf 8560081971703559094304) (lf 3260711) (lf 3260711))) (node (node (lf 119857170497674) (lf 14227947604) (lf 119857170497674) (lf 119857170497674)) (node (lf 1663171) (lf 9150449851752004452406) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 1130531061630828592) (lf 15638257865) (lf 15638257865)) (node (lf 3539291) (lf 8560262132181328658494) (lf 3539291) (lf 3539291))) (node (node (lf 56628540153895) (lf 105560230330396) (lf 56628540153895) (lf 56628540153895)) (node (lf 5167996941) (lf 7822320312737077985344) (lf 5167996941) (lf 5167996941)) (node (lf 1007667) (lf 1044931877552914440) (lf 1007667) (lf 1007667)) (lf 1138746))) (node (node (node (lf 2483134469) (lf 112159515033676) (lf 2483134469) (lf 2483134469)) (node (lf 4362477613) (lf 1035944469373550632) (lf 4362477613) (lf 4362477613)) (node (lf 66526426865737) (lf 137999716098084) (lf 66526426865737) (lf 66526426865737)) (node (lf 3318163) (lf 7453223277486374420500) (lf 3318163) (lf 3318163))) (node (node (lf 1543675923) (lf 15435874356) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 136347495383092) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564909216) (lf 1130507970409906202) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3424565) (lf 8560081973902582349860) (lf 3424565) (lf 3424565))) (node (node (lf 14966579355) (lf 1032298) (lf 14966579355) (lf 14966579355)) (node (lf 13758963909) (lf 954863185017077814) (lf 13758963909) (lf 13758963909)) (node (lf 1941613) (lf 1130531063375659082) (lf 1941613) (lf 1941613)) (lf 3391851)) (node (node (lf 26940786663433) (lf 116556688949276) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 981890280339488832) (lf 1695823) (lf 1695823)) (node (lf 991349) (lf 6272559594774731063308) (lf 991349) (lf 991349)) (lf 94560953008139))) (node (node (node (lf 221195) (lf 136347898544139) (lf 221195) (lf 221195)) (node (lf 100067571941522) (lf 94565113954348) (lf 100067571941522) (lf 100067571941522)) (node (lf 52232909840411) (lf 138002265882632) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 8781442893991406600212) (lf 3326221) (lf 3326221))) (node (node (lf 46731190509573) (lf 14227767354) (lf 46731190509573) (lf 46731190509573)) (node (lf 1581121) (lf 1008918473160097844) (lf 1581121) (lf 1581121)) (node (lf 129757943185572) (lf 1130494776941264932) (lf 129757943185572) (lf 129757943185572)) (node (lf 3277119) (lf 1044936279760633894) (lf 3277119) (lf 3277119))) (node (node (lf 123158188531870) (lf 100059182432284) (lf 123158188531870) (lf 123158188531870)) (node (lf 4899512329) (lf 1116998268757737530) (lf 4899512329) (lf 4899512329)) (node (lf 7449927759) (lf 738671705165299720) (lf 7449927759) (lf 7449927759)) (lf 3375481)) (node (node (lf 90068884532267569981440010) (lf 918828887084204072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 794697) (lf 9150593976835685220424) (lf 794697) (lf 794697)) (node (lf 2039929) (lf 7969687071156861091852) (lf 2039929) (lf 2039929)) (lf 94560953106443))) (node (node (node (lf 774698310208405636) (lf 11543085096) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512784544503480342) (lf 8265060173910305767468) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832853197) (lf 1130514566540247052) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 855785094336987158) (lf 3244315) (lf 3244315))) (node (node (lf 10671546515) (lf 112163608428616) (lf 10671546515) (lf 10671546515)) (node (lf 106115288670369) (lf 126452293746740) (lf 106115288670369) (lf 106115288670369)) (node (lf 16577847527) (lf 1130534359494672422) (lf 16577847527) (lf 16577847527)) (node (lf 3490125) (lf 1044936280431722544) (lf 3490125) (lf 3490125))) (node (node (lf 12013854883) (lf 100062672109596) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 1035944469373550650) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449944113) (lf 972867685371379720) (lf 7449944113) (lf 7449944113)) (lf 3359103)) (node (node (lf 103915728511147) (lf 900819985864507432) (lf 103915728511147) (lf 103915728511147)) (node (lf 12544308436063486623812) (lf 1035940072937799756) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007707) (lf 7969786150348663422988) (lf 1007707) (lf 1007707)) (lf 7113965579)))) (node (node (node (node (lf 1335435) (lf 9329164346) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 1035933474257109032) (lf 3154468903) (lf 3154468903)) (node (lf 16577716441) (lf 119855224012890) (lf 16577716441) (lf 16577716441)) (node (lf 14093884496544902398014) (lf 6272613642368306118676) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 139277) (lf 119858310889516) (lf 139277) (lf 139277)) (node (lf 136352328261814) (lf 1008906378532012084) (lf 136352328261814) (lf 136352328261814)) (node (lf 1843297) (lf 138001058545686) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 7969849211738563002400) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 126458467762266) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 900819988146356278) (lf 15235375299) (lf 15235375299)) (node (lf 61030211084387) (lf 138001461477438) (lf 61030211084387) (lf 61030211084387)) (lf 3277151)) (node (node (lf 10847144912192706764834) (lf 954873077803057180) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5167947789) (lf 8265060184905422045248) (lf 5167947789) (lf 5167947789)) (node (lf 111830139851395718072385586) (lf 118759604551688) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 14227767307))) (node (node (node (lf 11074117765) (lf 1117009263874179083) (lf 11074117765) (lf 11074117765)) (node (lf 105564995944592) (lf 1008926169741606952) (lf 105564995944592) (lf 105564995944592)) (node (lf 14564368585) (lf 138003608412254) (lf 14564368585) (lf 14564368585)) (node (lf 3383707) (lf 828753600833699860) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 12214288438) (lf 10403094675) (lf 10403094675)) (node (lf 34638576148527) (lf 954868679756480564) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913024067) (lf 1130531060154433562) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 8781695104366632828964) (lf 3359031) (lf 3359031))) (node (node (lf 8191210140627843104918) (lf 109955994943516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 981884782781349942) (lf 117111747289221) (lf 117111747289221)) (node (lf 893005) (lf 1130531064717836382) (lf 893005) (lf 893005)) (lf 3539307)) (node (node (lf 57727649128485) (lf 119855223881756) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989323) (lf 1035933474525855808) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 7231790286609372577804) (lf 8523817079) (lf 8523817079)) (lf 105557411463179))) (node (node (node (lf 1269899) (lf 12214255644) (lf 1269899) (lf 1269899)) (node (lf 11363716796102272647188) (lf 819749697295401004) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765696389844702937114) (lf 666609718516678668) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260687) (lf 999900282278887444) (lf 3260687) (lf 3260687))) (node (node (lf 10000416900) (lf 868410) (lf 10000416900) (lf 10000416900)) (node (lf 1441187619047604256) (lf 981901273039798324) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1892455) (lf 1130507971080994852) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 7969876236634862157862) (lf 3408193) (lf 3408193))) (node (node (lf 1335331) (lf 116553870114844) (lf 1335331) (lf 1335331)) (node (lf 5973286921) (lf 981894675969933370) (lf 5973286921) (lf 5973286921)) (node (lf 61030076833871) (lf 855765297221763080) (lf 61030076833871) (lf 61030076833871)) (lf 3473785)) (node (node (lf 11476942986) (lf 94565113888808) (lf 11476942986) (lf 11476942986)) (node (lf 6107586579) (lf 109959619362888) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988130267224) (lf 828750301761896460) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 9329000488))) (node (node (node (lf 918828891447050372) (lf 12885426216) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091751) (lf 954857686116761644) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008927827197329612) (lf 1130488178797658132) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3391773) (lf 6272613645666841002010) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 13422641224) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545760) (lf 900819985864540214) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908841) (lf 1130511270018580522) (lf 1908841) (lf 1908841)) (node (lf 3342673) (lf 8560262124484747264048) (lf 3342673) (lf 3342673))) (node (node (lf 8338730055520019054755) (lf 116553870163996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 1008926169741606970) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 892977) (lf 101166210138120) (lf 892977) (lf 892977)) (lf 3506559)) (node (node (lf 130303739125901) (lf 1035927976698888232) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530389) (lf 8486484175180238897236) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105595) (lf 909828289194442764) (lf 2105595) (lf 2105595)) (lf 9329164340))))))
set_option maxRecDepth 524288 in
private def p31700 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22c0568a6e9497292c803c555149d40060e58a170aba28424eec9df13c615744ee4ff380321814300805d200a083454780769f47088c02c8d1119c2333c69a81e3014e0f0c7e0438d8c0a18041c68ff300ba3e8c0399001041a40160ba81dea00301cc6928fd185ce09fc16740739f46339467b807303663172039cfa319ca33dc0b08ff300ba01cc1c690011a3207e46848059043e40147e882d504c6066c34a87550cba02541db80869fa30e347f981f91a12087c02c813d1a823edc043865d0c661a547e282631fa140168008d191fe233540508c5c9fa33f4416750019f46339467b81611fe601741c681e10c0a1804115820d03be008c7f18cc100ae40047e980a719aa3ea469250019fe6017403983b71f6e025409e8d409fa708640438fc10cba0b5c31982cf0d2a098c0cd4fa39fe60e340f081fb0406342468c8059042e3f4c09e812f1a8233547db80a7010e197431986951f4633dc8008fc11f8a400e16b8263059d3f4e7f9838d040634640fd8d09042e01640f0900305a20b5c7de46939fa61a4a801cff3071a080c68c8fa319ee40060db8c5c9f4705b47d181a68c5718ac33380ee9fff1d943494ff39fe6023c8004ff398f60e347fe8ff119aa026c02a8fff1a123fcc800813d027204d46a08ca91982047405d8fb71fce021c10f8cf7034e098c07686670cd218ac31786890cea05340848107090607344e65001871a40047fe4ff3871a3ff47f990019fa20b427f9cc7b071a3ff47f88cd500463f8c660811d1ffe34243028601042605b467b821f004e026c02a85fb012604f409c838f1a8232a469c8fb70176115c7f94fff98f60e347fe8ff119aa026c02a81e10bf607d40ef8ce50046009c01b8fe319820474036864d0c5619cc7ff82d1012604f409c838f1a8232a469c80bb08ae04227ffc38d1fa23ff630286011ff7084410a8ff780c23fda039c38d0c0a1804044808b05a208f403982111ff308547fbc16f03bd01ce1c6808b05a208f468c82d7151e023404481e10c0a17fc2fd8073015a0e2c1818c5d1a7209fc02d8cf7043206dc7de4ff58ece196a7f9c1090cea18bc32d80869fe304bc17682d0871b0e346924fef8d1205327f3c0bb1fcd3fb62fd8fdd80be04527ddcfbb023a017463d438d871a346417382d1011608fa7d4c12f1f510e367e78d09071a078c67281e518f600fc02e82170bf6317403b808b151e0454131828104fe33046548cf70176059c7ee4feb81763fa60438fe78cba3f96319866b01dd3f8e09a8fac9fc302f407e4fdf800601227eec1b71fb703b40cd8fd98cda1d0434b4fd781da01247eac6671fa71d943204fd185ce34927e7c06103b53f3631b86989f971dec39bc76d0e6d3f2614080fc9f8f1a6404386370cc13f0e2fd8fc29f8b059c0cd4fc3818a04627e0c23b010e1aac7dfc7650cb13ef62fd80ab04761aac3158659010e0ee47da4fbb823604746488c7b1f7300f403b4fb78bf60efc7dacf691a710e361c682cf18ba21dc69282e71a3206dc0de8cf71e7f2a346724a8f81160b52546c16d034d27560db8876871b31741c685ff0b4227546a185e904fe33dc0dd887693ab0e3479f85e51a491d262c1863b8c761d221c6c38d114613fc79f84310be20ad44ea88a494df0c0c16849d58b7e187479585d8871b3cfc1c68d430c0216a426a836513a90e362d4860109aa350c2d0838d14de27842858a8d1f4613f21c6c7e90bf62a145478337065a0e327d9c01b004e06327d0c7770c7e1da63b485fc871b29ec1c683751a713cfe7d08f3e9f63180c2d58faf867210327d6c5fb1f57017c08c4f3f9f4617ec2d685ab0b420a4c217813d0796127479f8fa985d20b42796c5bf1e593e9e2d585a11f4b0d441e5842e9f4709fc6924fa1850234927cfc09305a10cd619a86c788fa103231ec63d0d8d3e0e7c186c89f3b11042f54f9b82ee05e42da4f998b82141c2ec4f978206048a7cac5bf0d6d3e4e3ac8f918eda1ad27c7c5cf0c4a0a642f54f8d82e600a27c5c5c70c3d3e2631f86dd05b93e1e16e82730dba1afe3bc86be8d6f17cc30f46398d6e0b7431c86e09f0b1ddc7c1c7790d653e0612e8f558bfa3d5435b4f7f8b6e17723a8c7510b3d1c163ae87049efb1c5439486d09ef71c04386c7790e193de631c86c304e53dde3408f758eba1ada7b9c4d51ee3183420649d58a1a143c4ea41d980c205bc0ec4f6f885a109c0674f6d8182037a7b5c3171e813da603183c5062e0e3a7b3c0bd01bd3d96045808d09393d8e2e685ec9ec30acc3094f5f8ba20d427aec7410cd93d6e1a88f5989ce13bc2da4f57812200a27aac75d0edd05ce0b881730b693d4e2e883c506a13d462e685e69e9f0f3c04a4f4d88f60ec27a5c5a30b5e10ba7a4c5cb0bd93d1e09681548e331d9438c415d88f60ed20abc15d0116055a7a2c0b11e870bdc1234f4180c60f141c34f3f8bfe180c25c4f3d98ae115c62c44ab8262054c0aa86270956184a79dc5fd05b61dac3b686de9e731de43b44f378bfa1aa43a587709e6b1524799c47b0c25118e2fb848708c60f0430d4f318bee0dd42304f2f89f23c82796c5db0c3a3cae3ab8f298ef21dda089c0cd02253c9e2db85130872177a792c5b70b8617721f3c3e507ce00a22a9c5510aa6021a791c5f9049e0adc1554f2182ea06ba2ecc5b70bb13c7e1e983d717e1) (ReplayFast.packedGroup 6 0x91a35acc47111a1ad465981b7195e070c65f907f09da159a35acc47216241dc85886b5186a421444685ad0b4243141488299126e237c49a88b9049a097435e86e70ec64182862c6b518fe02f444690c5195e06cc65690c78086037a862d085050632d2861c6410eca199c07850b1a1620b4409c813d197a32d484582a4a1831a943908654a17f32b485ec0af2177080c11f50b980ba02bc1019036a16f3fc465950b3a1121b8235ac8b921661ad485ac5f1126e237c47882b91f0542ce35a888d196a311c0de81b3196632bc7e890b1996e42be49b88df057223c235acc47210a32d414c80d1186a223449b88df0f5a22e449a86b50eda1d64830c50f21211ad61268c35210a098c44685f10d6a1b2c12d82ad0562060c0c281b30586074c65786a105061d54649866b20c142b645c90ab922e0364438509b9f86426a854c2030485429e2ed90a58bfa1d643b6876aa1473f9434550a18d721a6e3a5869aa10b237c84288cd058224da84fc5691981427630185ff0969426e0498137194a186484cc5691951425e0de8caca12b0b9c16750918b7e176a842d0851a3e0b5409a8cb4a10b421484882d4a1273f943505091a10a04d409c813d197a422c1505085a10a32dc7f682a101d604dc8458d2c8e1f1db4387508f8a2a135a846c5c30bb609c40dc82daa11712042fd85a10b5624dc4908483125211142174f8984720b6a364cf890d9142263ae875aa10f19840435085996e3f0c65050839f8632d2381c76d0e0542062dd824d04b941d60ef8cfca0e70b5c83a9073172541fe6608579196541f621e840ea0f741d45aa50799f8a066c8188cb0a0ef0b9c65a5075a0ea0adc1608bc2a0eb2d2415c8b14a0e70af4584456589be1592838c24d04b541be69483c11a6141b602f81daa0d704ac7f64fc382663f0a80cc05f0bf64062816c05f0bf600bc6459019817e045a7f1c24f05820ab23bbc7790eee3e52331c6630ece190a4ecccb10a5632ea3ebd0110fae3ea44ec8cef036e314a79ecf3d188d27667e789d90b4216b416a87d71f520a4c7e18a6f112a0b4416b90190ad13ea627c856693b70f3c2b449d98fae08ac0498139025e15b427c902c912b085c10c8ce68faf1f5c4ec89db1f5209fc44a8cae9f53404483282d493c70efc82649db826a3f8c16a8023002e09fc626818d037a335a4ecc7d7202241a42fd89d913c63ea430185ff01260f3c16a84b504fe276c2418cf4a0d315a48085067817e3f8a7e9c16d03193ee6045808f1f713e0e2dd8f8293ab02342b447d7a0223ea47e790470fae005c7f18a6f13aa3f4c0db9057189200fc0218c411886048442d4fc982723f223ebcfcf0fae3f8c53790111f52411c4ea8fd3036e311c44ac5fb113e2254081885a93ab27546274fd382ce418c7e947d7a0221f5c832c0930ad11f5e01190111f52411c10c82d105ae063482b87d71f82418e1db85689f0709347c1506181da02ec05b8c7e8ac7197c34b80870ac6068a82fc1d3010e3fd434f469d8eca1a72803c5fb20033da46804633843a021c32e86330d2a059c8178fd309be4004803505d80c2076c0ef81e102be3f4a82dc7550d2941660768c9aa0af06c40db8c4aa0ab1a2c829c7550c8941462fd8f6918ad41060db9040a057014c02b8059195e339c09a902aa09f17ec1e0904d9ed233ca824c0b5017641227c1c25b1f060ab2825c7790d9141267f18caea08f029c0518c48a08b15545e150438b76096c7c985daa08300bc024503f8b5a16840978fa905260b52327c7670c9d40f61318fc49e73167c2fe8f390e9940ee7d0861ea07316dc7d08f948c7f18fc3bb86b6a06f00fc03b50358ece1a7a80fd01f0d292e4632c87650c992e3e5c8854f171d40ce32e8086a063057c0ef502f82ce0672816c6050bfe16b42d0829306060b3a815cfad203b008c0ef4d0b84c60b3c1748d0aa01317ec1e08f691a213f0e02f8fc29f4701640f2809d2019277605d901a8c5f404431749518092000c076462f871a27746858ffd1f9e17ec13f8fa9059e0b540d382d7011e024c09e8135004e057c0b6838f0c5e33246598c7119b633e46898d11023a115c0f489508c5f40747d1862f03c607946354fa399c240247d1501d8bf631bc66c8cb1198e340468281eb023a115c4a849dd93ba05b4807901ca053408404350278eaa19aa812ca210a9e288a811c54f11214086335901f8eaa197280ec38d0af2342a80dc0870cba1ac6319866b01e518de31b86b0a01b08747e04ff38a56328a537c05700b232c24eec05d200a0e344ee82d105aa0b5c13f8a6f012a3fb47f9900d19f6342c65a822300ae40661db80ab1f814036685900d19b9405e02e8fb8a01b078c67d4a4b8eca199a4eec9dd00ba40141c6813d027204d4097900d00b2088c80c9017034e09fc525501999b6325c6568cc319c6029c1e18feaa02f0e3402e900513ba40341118059025e04f48088cc91a260f0c628901580620284809c0491f7f021c7df8640a02315e41c6500f84fe069a806c1a704fe33ea4eec6050c020174802820d003227747f9808b00ed402e3a08678a01306f40f18c570c5f088c02c85fb078214ac54181d30d3e18bc32d8087014e32ac22b8cd09fe70b5413f8cdd1497342c0de8c5293bb1814300805d200a08341c68ff304fe06944ee8a4b200233ea537c6050bfe)) (q (ReplayFast.packedGroup 6 0x4344095813521ce33f466380a1035e4344049822920fe34220d7c1af010d447e11082171a19439e09a8093014a06bc04390b18442088c83f8d30835f06bc873865d0eaa19ac0784d3fa1a206bc873812b026e04d46968cd11a0a028402c82211a7e021c32e87550cd642c269fc1370bf6446a0d7c18f025604dc09a85fb04c606bc67a8d2d19a24344682805904422a346718d3f202a446e88d911d9ed234d288dc093078241fc6a04d3f835e04dc131818f19ea2a3467190d11a0a03fc2ee8093011e17ec0e081a71a7e009c1b9838f1a82445e2958d34835f063c04785fb035e43de88b90f719cd44660de8fc0a22f063c07f85dd0126426c679852b21b10d6e019835b0095278e2fd89e2835f024c0d79115878615a47db50ed845234220d7c263035e43b454691018bf63da467050ffa1a22a3466c50ed835e43b287ac5fb220943b68688263025604d4049808f0bf6069c0d68027071e333c6948d0100b2088480a81c109e234da0d7d0d104c603fc2ee812b026a016c0d7852b19fa331c1148a8d19b243a680a81c1035a13c468341af84c643a487681af09f23cfe1318f3e835f024c0d7856d02da3392876c05b21a204ac09a809320fe34c466a8d0904424052874c1a7035a05b427c8ce509e207046a150e7831e03fc2ee8fc31932434464d909b194614ac8188ca8a13717ec7b45031812641fa816c08b0c320b24635c2d7048d0dce04984ed0ad9063e07f85dd025604dc09a8fc3011e17ec87a8c6b192a328465280a1044a43ec0c790ff2202021c63286590cb6197401687650ece1d54326862d0d2a40b40d98c97219a326c0b38372a05b023c7e2819b2062326a0c7cfc3026a31ac65082250256325405090f50b5a16840c7829701fe177430285ff060232740db82d91006426a635c12b18d640b40509047199140b663590f501fe177409b8093205a06dc0d98cdb21da1d04874502da1ea40b41128c809faf023c7e2819b2062331a640c9510e421a640cd800d000a3f5a635d0f5026e023c635902d044a320487389510e421a647e2819b206234124a8c6490cde2542640cc6b205a089487a812b01420264634901921b6320466380b71f8a44467ec80eca1cf31ac816822521ea024c88887410cbe1a5c0cd81a10016439a889c3c31f6d444687a90e8a03f407c0d0502da1ea04d4095902d199a0284861804898d7022c6358246a21717ec59f82b91605440e7b48ccea1d319b40784c6b825606cc85490f5026e024c04782d722060894885911119b2338c86d81df18d6057c2b4805521d2339430c82c8a22304dc8668d05219a024c04582430ad2080c6848c6f0786186402a910f810e0b2432f87410dad443666390cd198542a604580a10132330c8548c68a21743d407f85dd026e024c87687410cda42c2884c56919a942c604785fb2161440e87a80ff0bba04ac09b81350126023c2fd8ccd19be02848668cfd21da1d0433690b1a16203b287ac0ff0bba04d404985fb220609a487a81b70366343466f90cd19fa15a469891078a5644167b48d28a20703fc2ee812b026a3f0c30285ff192a3284050822522060c0487781b705b2426c40282c11059426e7e1812b192a04d465082d9026e329487d8fc103c241b464d81cb21362d62881cfc3220231940168137194a43ec09a8ca1044a04ac64a80a121fe021c32d87670c5a19643b286410c9a03fc2ee808f0bf601240c88373822e3f0c0958c950126023c2fd8025016a02fc1c7801318fa328c1b9812100dd44067e18137194a43ec09a8ca1044a04ac64a80a121fe021c32c87650c82406463e802f009206cc85c8c96a1ff016402a8c9b21fb436c63250fb8bf60efc87ccf69194543d6095813504d240b466680a1009219043b2866721e943de0ef8023022d43d609a9019191643ce05b80eea1e30eec04350ef9a1a09a464e50ed843e059c02c865f0d2e021c0d184df0abe15b487650bb812e028404c8cab18ce0bdc85d50ed9f6e35027fbd0270ced3fd600980871fea18b2352c7210d49336e66d8ff719f143ae0b390e9058a0b24153909f8c32427a874c6d50db21d5439086950cc2068c873c08709be0f0c2b58fb6a1c7438c66050cd82de4332872c38f19c1438e1538d08a1c30e3c68846ed8eaa1bb286fc0af21b6339c1108cf121bb0b9c12350db80ba07e40ed504f876e413c86cc56919ed435e5c88086a1ab00fc0fd816f0319434e67c82a71a1943460309004a19f42cc17050cd80c207d40ee500f82da403a865c09900da012c864d0530ca1431605d80eca16b0a9c0e850af826a0b4284ec05903a142462db9090822b017c2fd823f01160452845c2b905b5177635a906b0bb941fe27c856c8bbb1ad483f8137026a024c2ee82d71f8617ec49b8921213a42bc8458ca4a15f1ad402f85fb215e42c605a8116a15f02842fd89210f5a237c49b86b500be421413180ed0cce19b43b287410d12197c0a78483022e34b401282c3071e021c1dc8d34a13b17ec490893719a2422e241909d125141fe7f686b4a0c31dec365c76d0d9532fe050814b01da1d6e813868a8c3f1d0435145dd911a42bc47885dd05b606f485a88b88bbb17ec49088df126e1ad47e186030be217fc36f86e10dca1db43ae86e70d961d6c3c082ad0b16164c30f84812116120c49a89290bba10c42594c358116) (ReplayFast.packedGroup 6 0x347c68682f719ad278e0c78667196e0644666819f01d631cc4f1822f197e347c636818f143632da815c52b19f9286e2fd8f691a52115c50d4fa3844e028c043865d0eaa1a540ce854d208931b60c78cb700ae022c04782f721de028c10c90651a620f0c7e081e103b633f47d181e318ea40dc66f466781d6064463989e3033e063c81f8cab0cce31b40c78cab00ae024c66582e71992028c8848cc9078641743198cc68ccf022c0db8ccb21ba3322117c19101d6063c1178c730cce32dc81f8caa98e704c409e8ccc8ccf08bc16b819f032203ac0458c73036e335c81f866699af022c1238d0c98e703ac0c8822f13c60b5c0cf809318da31cc83a80bb00ae024c2fd80a50776021c32c865b0cba1d943b387550c8218b43788695033a137c7b48d2908ae335c18280071faf0d441a9804c99af022c047801306f600ac016839100f231d23a7c76d0e9e167a65fd07501763f6c0498c73844e15a46984c6d833e06440758093207e0b3c1318c6d044e4422636c0bb162344447eb49e39a5a40fc668422f833e03ac2d685a1056a0a5c11746af857227ca079c269044a03ca356c1e103a103ce09880bb011603cc33687410d2e3f5c0db8667848e3322322ccbd026232aa117c269117e0ae4467419f832203ac0c785fb0b5a16846578cc5207e04c414b8cf119ea067c11786318bf6442c15b82bd1709067e049819f21b1155e2fd8b11176e0b045a8419f832233140988cf501d640fc678818f195e17ec30c819f19ce0a9c5c2822f88ae41320cfc191198a04c467a80eb207e33c430c822913c6063c65780570126023c2fd81df03b6009c0b781e1071e335c6798457176e33bc17b8ce9014644620c8c22f0d5e06440cf855704c642546774557833e08bc3578191027a33d44f190492056063c65780a10126431465f866d023a1d04636865f21b6021c673822321b1067e357822f0322024c8348ce8832304f4050818f0126023c2fd819f18e6155c345868d0eaa1d0431886450cd6197c3338049036e064c0c88cb31a26015c05d808700260efc18290e08ccf000c077455798e604f4050814f0d5a199c33687650e821904355865f0d2e42fc024802b0002001401690930126022c04782190476021c0ce81e10aae01dc2b48c7aa17f04f40db9093894a344a356c6ad031e3f9c65680ef016a02dc8638c7e8d5b31cc050818f011e06cc64186410c8a1d943aa86670d5a3f9c6598219047607840f181db19613f9e05d80ee98e7067c131813d0142063c84a8cb51a4602ec6398cdd0c56320a639c18f196a015c05090cd19f63f9c10f90f0833f063c87b8c73196632d4173819e98e743dc05080570176431465f86670cda04743b28741033e190432f8697190642fc1738c72990706cc018804898e731cc85c8cdc8d5f08bc050818f0d5e320c87b9093196e343405d90c5197e199c08e876521be31d4320804b217200c466f509399061abc0508225190206cc87b80eb0b5a168414b822f031e024c2fd90930bba32cc65690cd0ad23304873cf6913b1424e0508225190206cc0a080930c0a17ec2ff80570176431465f866d0cd61d043aa819f0cbe1b541808087058a15a415381031a7e154459d4c838d5e063c11780a1195e33c405d90c521ce32fc3358c6d02361d5464186d51f7244846738221209f0a9c16246af828203ac0c785ad0b420a5c11780a1209e32bc67880570176439c63686af0236320c7dc81e12242339c11082a7224642e466b816321260742891c18f195e33c467382a70c0a17fc180907b16b241942a78cf6a243078486d81fb19d2335c10d9115837a00c411d804920a61ab2357d0e718da063c657822f0142023c0a588950d1a0afc153874119ce1abc0ef81db21b605bc0f08ce919ae06f411d50e7831e32bc02b822f0142023c08e814b112a1a34153874119ce194c0ed81e1005a01b244ac0bb00ae2252827c18f04d232dc02b80a101d6022c04790df21ce00ac0168031006631d466f8d2700ee01e485c81e1074a43bc69481b704320ee47e0422f814203ac0c7808b011e0b5c1178263059e413c1348cb700ae437c873802b005a00c40198c7519be349c03c90b9074a43bc69481b704320ee47df8050a1cf063c65b80bb0142012c315c62b0c8141d6047815f02ce41d286fc14101d6063c09f835f083a34aa827c2d7045e098c1678cf1056e0af44714895820e3f9433b422f85ae02840c7808b033e32bc02b90c50cce19b43b287410c9a190432f904f010e08bc66b8031009206f46748cef047e437c0f090e718d908be050808b011e08bc024802b005a31b485c807719d207ec44a422f831e32bc02b82d70142022c1178ce9217208fc63681e118e300b4873419f831e022c87b819f048e32ca0cfd0f7033e028402b90c50cce19b43b287410c82197c34b8c3518e242fc01681b3009143de05081b704323202873c11d00d934fe68490cd19c9067e050808b1a7e015c86286670cda1d943a086410cbe1a5c0cf81b70366091c85fc09319b6059c10f80870346402426f856d1a31067e05080931902012410c821f044e00140188cdb033e436c26f856d1a1134fe050818f1a7e320410c821f1966436c6584d3f831e06dc0d990bf196506be019804a831f023c2fd818f21ee024c8688d3f21ce44540d750e78bf6016402d9000835f))) (q (q (ReplayFast.packedGroup 6 0x43444f1818f0c0215642a88cc11a122984106816d01e643440c790e31982069c692826305060b1465486d501761ac22a8c18f01e643445378093011e17ec2a88fc1037a286c0d390ff20f6009c0b6852b21c9286e0c780f321a229bc2a880870cbe1d0436b86590eca1a242fd826305920b142a786b51766040c0a54559831e03cc8688a6f196e34c42a8808714363f022a8c5510ab22f0a638c0930ad208dc11a8c71204a34c2638c235046e281411a8237012615a40c780f321a240948714a1b837a197466f8a1b0eaa2a34650866b18db098c8624c339a5a04ec6504b118cb2021a530c2d9054e298250dccdf1a3e0a0c54649e3a23e086c67e40f3812615a4079469982ce155a333c2a716fd06462fd83bf220903ce07981390322067e0cf8227045233c20cfccf7044a34c20c8c0a501e604b409c8191031e023c0cf8cf7198233546988d411f6e015c04386590eca1a443338d0903be076c0af816f03c233940d98031030d199e0c78cc100ae3edc043865b0ece1a7c33a808b0bf60a9c0b381d103c23eec085856388ae3ed20cfc0a501e604e40c8818f0bf6067c67a8d2d197a158c68282a70cce0f0488e46678ac634140b3818f197a015c2fd80870cb61d9c34f81d70cab14ac88e4563831e32f402b8093011e17ec0ef802702be05bc1c78ce31a6a06cc01883c10ccd067e05280f3025a04e430285fb0bfe1954180819f0d32158c4f18cc519e233cc67486191435278e58889e3036e06cc66d4b118bfe181409c812d0602023c2fd815f02c241d40ef8cdb0c32331c6808a1b85b2115c5db49e38786015c043865f0e821c7c32e87550d2a17fc3028139025a0c042ab819b04c62c4430c89e31436333c22b863096230f0c69484570aaa123a4f1c61914360b644f186309437015c1e185fb176e3e8c4f1c4571a211a662ff860501e604e409683010786063c0478caf196e32ac6598cb10c3206dc16c81df105a057c7d1419f8bfe18140798139025a195418083c3031e01640cf8caf196e32ac6598167036e0b647d14655878602940c785fb0caa177465790e7031e024c04781df21b64334013815f18ce32b402a802d0366199e04386618aae196426f87650c823f5a32ac3c3014a03cc096813900ae021c32f87410e3e067c2b18655199a159466746558786029402b8087033e158c32f87410e3e19643b2864d01e604e404786550c32123c22b8d0103b6436c0f08c7118ed195602b808f19fa076c86d81e118e231d22b2c61908ae123a2b1c093011e17ec2a9c36d071e009c0ef9006833f02942fd80f302720f0c02b80870cb61d9c34f86f10cbe1d0436b8f69033d09ae2528b8c833f015c1e185fb0be209ac6789075187634a422b852b1702074c60f837f07020aa430a819e84d717ec2f88619054e2e141658b9308ae1154294852319e630f4132c26b04ca3ce2117c52b170103ce0c880f3031e023c6498c99194a015c11790fb0aa6326c0ef802702de325c0d990651952089c2b185570146026487e8c9c8ac7024c2d085ab09be138465383510abf0da421745579f8e06722a9c0f3012642640798c99043e064465290fb045e063c6498057186617ec2f8909b1946115c2958c1f1702185430c82a9194240fc64a80a1010e196c3b3869f0de2074c1bf8381033f150c185830d1e710646079813b193206440db8c9d20ca063c649813d194206cc64b90cd19360a9c1178057044a04c464a80a1033e32a42fd81d70d3e1d9c7b4865b19460f04043419f8bf632a429590f8832303cc09d8c99027a32840988c950126064484c822f031e324c02b82250142067c34c87210cc20ef4043419f844a066c15b82bd142d0646079813b193208bc0c78c9300ae04f465082250262325405085ad0b420a5c04985fb033e067426f85530ada32746548f6919460f0404386590cb61d943b3864d0d3e064464d82a70a56075a2a9c22f031e324c02b8ca10c0a17fc115830120f64194654855f1f4508be047815f02ce077c64d419f81e604ec09e8ca1031e324c0988c950142015c2d685a1052e024c30285ff0d321c84330819f060241ec2a99098833f04ec0798131192a02840c78c9300ae326409e8ca1044a1a643908661010e1a543aa86d50d42195404981911936059c15382c703ae158484c4191831e04ec649805702623254050808f03b6436c0f08c7118c903ce2d685a101d606440cf822f0cce0ad414b80f304d2158c2b280bb044a0ad4075818f13c604fc2ab81611fb5278e13482250ac6159405d81311621200e2fd83c1220503ce0c8819f045e199c13480eb0b5a168415a82970ac6159411580a320ca200c07989e31a8103ce13485630aca0ad430285ff02620c0407949e380ae08944f18d05054e27ca4f1c093011e17ec0ef81db004e07841c78fc1078234d2401c22504d2158c05190650aca015c0c7808f117e200c30c83c3221d200e7de90e303c2076a2b2c225031e024c047864520f21a543aa86d5213e0b222b1c269044a063c04981b70366158c6558645196a32cc65682f7219a42ec40190eb1961158e0d981b704d20894049805713c63324854910d02ce0a9c58682c50daa1b5c3aa87410d2a158c0d1856519a9278e0d981b704d2155e45f82a719b6278c17b8557020625a24f1ccfb219a3372333c19f0322199c66689e3036e) (ReplayFast.packedGroup 6 0x34a46458c750a5600f41bf839100f130fe2fd82a7170a2e047b48619222d1ab666a8d311f760a9c0f0810d001a074232ac5fb19fa341468486191249099e0c780f321a229bc04985fb0caa04b4097813119ae31cc6648d1f010e196c32f87670e8219d434f86f10dae41947b486ad18660a9c2f885511a6a30f422a86191726099c1654551854e17c4295845708b2079c5c981d503ae0df461f86170aa130ce652845719451ab66a0845719b9195607980930bf6195409e813b0d5a31cc6198c771ed241fc44ad06f054e225465483c1194531de868907f176531ce85890d119fa41fc36a4c338d5a195409d818f01e6434453780930bf6021c32d87670cea1a7c7b4907f13ba30cc083800d0176075c7f98ca89867195435689dd0cba1d54335813d090204141538c3293bb19743aa866b0cb21d94344813d01e6434467e89dd198d1ab63569065077a31a61dc8cdc9767401c1e08d088d5b195409e80f321a22ecc3568c658daa330a356c655027a04ec5d98103031e03cc8688a6f0116023c2fd80870cb619743b387550cea1a7c378866b10063da43568cd518e6333c0f3852b06fa07541c8806b03c201f463446ad8202040c09d8191031e03cc8688a6f023604740778c7d18ca42e43564803831e03cc8688a6f010e19743aa866b0cb21d94344819119fa401c6638c9b1a12200c85c90c519b2098c8744655831e03cc8688a6f1992347c32a813f17660e3411180870cb219743b287550d1219ac63b8c8d194a32fc6684c8d81e64344664818f0caa04fc5d9838d0446347c53785fb08ae3da47f58ca298ef063c07990d114de347c6648655027e2ecc1c68223010e196c3b3869f0bf6040c6478103031e03cc8688a6f0322347c6648655027e2ecc1c68223010e196c3b3869f0bf6115c7b48ccf023604746468c772172329c7dc4bb3a06203ca32ac0f31a3e4344664818f14de17ec09c8cd7054e08840438ce50cb61d9c33a869f20ca041c00681d103ae07845d986551a812ece0c780f321a229bc043865f0e821b5c0c8808b08ae337430c8bb3058d347e04985fb0ad2444c88d4ce581e64344664813919ae0884153818f14de17ec043865b0ece1a7c8328ce51a82323e6688f690236047469a8c8f18f214ac7dc81e103a9339666b82a708ae337430c88e299bb17ec7da4cd78bf634b47b484571a51332680384571a09330e67e82231a6130ce0778c32997f052c80190c4997b434453780870cba1d5433580ef193d123e30c848e994f07840c780f321a229bc0e881d502c633942959100992f1864252848a992b07841214c7188121142637c0310095099e291852904cd1ab664d8c65192e3ee40b186ac9873022c1214bb385ae08fa534c0f321a2063c50dc5dd13bf276466043818a560e024eec18f01e643444ee8cb0900703cc8688cc7031e32c4637811d100634144eec13b1936431444a82b70295200e2fd861908ae26fa36ac22121d919167e88d228ac7414c37e419181e6024c0c885631a1a41fc31745638322024c2b190090ad234622b1c0f321a2064467c8221031e32cc1538c3914de024c2fd85f1010e196c3b386750d3e1bc47b48d1103ce41fc68c852b17262e040eb81d506fa185c22c855182d605a4162c5431e71079e11082a7001e0044086837903ad064604985690aa2063c07990d114de17ec2f8862f13c606440f380f321a218bc4f18551031e18142ff86d50ac60b146558cc706020a9c5ac8b550a56286a2b1c3c110050b16098855101e618bc86889e303ce1b540c78a6f010e196432f87650e821aac36b89dd0c32191468282a7058a098c546856319c527760c780f321a229bc31789e3010e197c3a086d703ce0b2413182c70cb21d9432085510daa277487f8031037a01224eec18f01e6434453782a70bba072c546909720191b560c780f321a229bc66a8d0921c604c46a08fb7010e196432f87650e821aac36b82c51e7e158e0de81e30475079e07990d10c5e278c2a8818f14de17ec36a81e719823354871812d026232a46a080bb1f6e021c32d87670cea158c08641e7831e03cc2a8862f21a2278c36a85fb03ce2774291852b0a52200c50d89df14c33da465d4a1b8bf6186450d81312205286e2fd911c900717ec40183c31435277e15385fb170a15440c780f321a229bc2f880870cbe1d0436b82cb04c6277c534812d026229841338455223929a686886050c022a34661820d03c629a2530d09b1945099e13682671e71277e049808f0bf616a43008c3d151a0e2c1c7833109b5277653785fb198e32c41de8131010e341432f87410e3e159480041e794de1ad4839826303ce331c1de812d13ba326a0f3c08b011e17ec1538b930c2e18640f389df0d3e1d9c32d80871006286e098911c93bf07541198a1283cf17ec5c085f107821164043865b0ece1a7c37881d703aa00440b5816903c207940f3837d1e720e4403e8c308dab434453785fb0be206466398ccd196e30ec6988cfd1a5a04b40c88ca1010e02ec32d87670cea1a7c37890f50a56115c1c0830b183e0044086830d0c2a074c15481e71e71154607990d10126023c30285fb0bfe18040a085690c5e0c04638855105b208e46988cfd0aee34bc36a802702da0e3c1068d290a56277a36ac0f30ab313c40d4455181e6024c2b4862f0bfe18140a0830118e2)) (q (ReplayFast.packedGroup 6 0x1bc4080818f13ba0a9c1a48b5e831f0edc048810100ae123c0c78d350702341261fc6590eca190461f4c8d85ee054a61bcc1b0a9e3062333c5ff0c0612d408085fb1a8233544ee84a50ccd0406052810086ef15a444a4101986e0ddc6468569112a0ef4080862f1a1a087464b4101986e04042fd80f3093a180c2ff8c9d1fe2329e20e84b8993b0ddc61b8c8d0ad222541de8c73192d32362fd810101e630dc24e83770c0617fc6468895077a329c64c86a3085a107425c857900ae327405d8d0b2035329e0cf8c96993317ec24e86030b5a16842ff8ff105a20b5425c82e708420a4a64bc10106ee015c647c42d1fd63282646cc370ad131a6031838e986f0f2c0804b8f971e15545c946a3843a089c6744377814a0dda336c2690a562c220b5c6750d3e1bc40b546178ad233722b0c6430ece1bac19443778bf63da41bb455386ae0f621bbc553054e040402b8617076e0ddc2168ca3017603bc33687410d46158483f83bd1a71158665183b704420ad42d685a119e60a5c0b3826903ae2c342b085691a710dde2a98617054e0ddc46f4c3385b22d52618c05120aa053a30bc5530442040402b80870cb619743b387550cea1a7c378866b0c2e05ac2168fe71945185e2a9822100ae021c32e87550cd604041e5856908b33f9c2168ca884d7015c13541d5811a090a0b5c2a70442015c2f8845903ce14ac1be81d7102e07545c983910a8600340b1816b02d2078430b810700d63ce46188c37007e01fa2a9c101186617ec1e380630aa530ce61983bd186608a40808057010e19743aa866b18d2434463bc42d1fce326a634cc3302020dc46348c770201322e2168fe7193131f687780f1193931de03080f30c0a180c2fd85ff0c02076c0ef816f042a0f2c24e8095083a02b425c4c6980c204040798c3d8c0617ec2ff83cb093a025420e80b109710dc6114805719ce10b41b84c338202276c69c83b91a1201848028cf7056a067c02b842d04d632a24eec65d0eaa1a546848061200a33dc15a819f01e634fc0d9816103be066c011826304d203f4654464584d23202316c21b044a33a21b8cc9b04d702ec132c269203504062fd8f69014a1ab41328d411a6a0f040808d2d04d633d4322862e84d71ab41328d4106e2341402b855104d6344a2a8c0f313ba0b421b8c05701e601848028cf503be0b54113815f02de098c67181b31f8e066a080c6ad04ca35041e080570452021c32d87670cea1a7c378810121a2154468241018d5a09946a083c100ae08a4043865b0ece1a7c67a81011a0a14ac153816703ad040613286ad1a820f0402b8229010e04042bc8d128203018432d87670c5a19643b2864d04ca015c86d81db03be31e40f0815f005a14a403683710202004a5d9c5791a1929a618880af076909962fd8f6904c922561c68d308dd3021c32c87650c671ba41944529805a01c2165c2f71a410b1e046824684d706dc319426588ae02943568d3908aa444c02b80f3058e19846808223010e196c32e865f0ece1d543a0869f0cd61a5436b826504d634a416a8263112909ae69c82a70c32207c04a826b016215e4688426b8c0617fc25a826b199d099611180f319e6099469482d505a2098c5d9426599e6059c1118c3d00ae17c4153861903a2075c165853d0a520992330c061200a077c679802702be05bc1138ce1010e06cc0188660858f115c05286ad1a72444c02b80f3011a29a46808223010e197432f87550e821a5436b82c719ae0b541688263176633cc13f8d2097673f140db8d2105ce3442163c4571a72088c1538619058e0b5c2bc82471a2129a604886ad08ae34e4889805701e640140ef8cf30046057c0b7822719c2021c0d9865d0eaa1a540cd826301fa0b5461982691a5127761738d22912b0a2c8628c32831f40140ef8cf502de08940c78ce28217042c04346ad879a15a232ac1e30fad159626f83cd0ad9099e1e48568831f021c0d9803102171974829804c81e7029407980930bf6042c7b4907f14d1042e0c780f321a229bc0498267021604b4097813118e6347c043865b0cbe1d9c3a086750d3e1bc438f907f0bf63da42f885650322200c05d810d054e0aa461d8d2d1a5214ac1c0837f183e0044185830d0c2a0b140e9419199520644698456599fa401c68285651a11064605d82a70219042e133818f01e6434453780930bf6064409e813b18e6419432a8f690d5a042c33a87670cb62254043410b8212042c05d82a719411ab604980f3027a31cc0c790d114de2ecc4ee80868cab41940c8813d04ce17ec32a86ad1ed241bc1538b851702158463446ad8caa419404980f3032204f4639813b04ce063c8688a6f011617ec04386590cb61d943b386410cea1a7c37886ad1ed2200c05d810d054e333469490df070230fe003804a9007328465181e707011956832809301e6064409e8c73027643445d98802832303cc868865520ca024c639838d044606447e88cfa8cab419407981911a3e099c0c790d114de021c32a8fd102720e340c780f321a229bc043865b0ece1bc413385fb187e3da463b800f01760e046514c77831e32f40794c3f81e6434467d46558cb61d9c378869f0cea29bc2fd8655021604240078c3f054e34c47b483811a5130fe32f87410e3e33f46638d05192e342232ac08b011e17ec32a86ad187e33347b4811b023a) (ReplayFast.packedGroup 6 0x33046578cbb0616016c1e090cd21b632b46338161036602642a68556861701cc50d422f81221ab407985fb045e434436a830b0232008c05f81a91ed20dc21bfc087034e197413186b086e3434436a8073014a0edc2ee84f106e2016404386590eca19041bf852b0aea34da1bfc0a51922350c017836100950dc668485751a0d08be356819f014a024407985fb06163f0c08c8023016a077c7b483b700e617741178059010e19743aa866b06e214ac679828b19450dc6654828b19ed08be1db8091045e339c64d805b04d2021c8109058861702941db809100e617742fd8cc11ed2276465d90cd21b6076c02d8cad18ce07840438031072e2e44038428b84d203b2135c22519cd079e03980f30bf632dc67e805f03cd08be03980f30bf632ec68081e7a03a0462039c0a500e5064616c8b50831f018404386590eca1aac423855704c6057c31881dd03c208ea039c37100e504061538269160501ce0c786ad032218bc0398579031e1ab40c8862f00e608bc02b8ce9010e03cc32d865d0ece1d543788695020233e403081df05aa336c0af82630366066a080c5fb1ed2344408080570a560e041bf8a41060e06ec1e98d0f1a2e0d9c5e94191832215e4356826b21a2319402b810103220e34043865b0ece1bc434f86750cb21d9432080ff03cd09ae3568191071a06442bc828b00c21ab40cf8057010e19643b286410322337467b81b7061601341af8d3d084a09ac654430b80ae021c32d87670de204040158007000a00b41bd830b18f60e440f0807e85171ab40cf828b03210c2e02b80870cba1d5434a8101036e3f040cd82630c610a2e02b80870cb61d9c378869f0cea19643b286410d5a040407f857903cf337468490e303ce0c2c1e9837a8323063c356810100ae343468c828b04520184802808719d219743aa866b09160644689448b885a31f20c8c0570452021c32f87410e3e06421cacbb311290e362bc88948617040402b810d00060034026823503a10a2e2fd90d3186e3462117c19f0d4601ca0c7c18f045e0edc1de83b920fe3372117c22f031e03cc16a828b04c63f4415a838d21a215441bb422f871a063c080805701e617ec63980870cba1d54335830b0ad208bc44a8d2d1ed230f430b8d28845f434408080f30bf608bc63b82a7102630f2117c5fb1a0a35047b482a7045e34d2185c057071a063c63980870cb61d9c37890d1020217ec2f88395091630ec67e88951ed20c2c694448b871a063c868810101fe03cc2fd848b01620254409884d0c32438a245c65f0e821c7c240818f21a204042fd86670c322e1424582a7094a331a1cac569071b063c86880f3072a0b547e8826305160f341c6855180ae33ec11180870cba1d5433590c5193d123e3ad814e872b063c86883cd18ca040402b85fb0be2021c32d87670de2123c61d8cfd112a3da41e58d291a5a0c2e2958cbf1702307c1bf830b061a0aa430a83951e71123e0c790d1079a319402b80870cbe1d0438f81010bf6325c2478551054e30de5c0854f170915461e58d04831f30dc0c780f319320ad42a88376986f063c1e6838d012203cc61e8551987e3fc430185ff096a30dc2a84c3f81e60b441738ff1199530de08085fb094a30da423d01f010d200e10f8fc48c2f17ec030902b108d0646080848e831f0dc40c8818f00ae0f2c2b4819f191d11663b386f0832306441b8c3b7077a0ee430b4191831e040402b80f30c0617ec2ff8191093a15a40cf80870cb619743b387550cea1a7c378866b08b2322c7b4842d083a09ac40184b906e202c44eec06101291986031838a83230f2c0c7c10100ae17ec0c78661032233c47b48d290ad2067c44a80870cb2196c32e87650ece1d5432086f10cd632fc0078cbd06be34ac21280ef194119862fd83bb077244720c8c18f0202015c07985fb0ad2067c043865f0e821c7c0c88cf519ee1864426848b094a33140588094832317ec7b48057010e196c3b386f1020219841af8c3f13ba0a9c5c28c8d00ae040432d87670cea06442128d3c93bb197c3a0871f0cb61d9c378810100ae32744ee4c3f86a6015c043865d0eaa1a5432d87670cea04042fd8305001e00441a8810d09be068c16089248cc317ec7b4865b0ece1bc40808057187e19841538b8518f232361c08ca498f303cc3338c8d1a4919862fd8f690cbe1d0438f865b0ece1bc4080805713ba31e430c848b17aa1284664866107aa0dea664d0071a060dec1b2839319fd32360588c8c9987021c32c87650c8201340028556858b02c40aa418f8202015c2fd85f101220edc0c78d2d18763da41e68d29033e225404386590cb61d943b3864d0cea1a7c3788cbf000e003c008830b061a04346618cfd055214ac60f81d306fe18541624cc3a1b6076c63a81e1072e01c265fc38106f633f41cb90db18e932f62fd8f691a52001c183804d1a4e06ec0d98d2f09a6337a652c6191a69327630185fb0c0231e430c848b07a20dec5f6900721b60ec263ccd351a0a0dec86d839718f1063e08083cd076e015c0cf8087192e197c3a0871f193a063c1af83b704d6123c65284251a75325e32d87670d3e19d402b8cdd13ba079c64b4c9d876e33d42478cf6831f30fc0c74c978cb61d9c37883b7011a0244080805719ba0dec1c88393072e34cc63d804100f1063e2fd8f690cbe1d0438f865b0ece)))) (q (q (q (ReplayFast.packedGroup 6 0x17f234ac76f0bf9167e3a9859e8c6b1d342cf40138c6a004a314c629002519e62dd90708ceb17347ce467380863db21c3c063070d01fe02e807e80f7017403d438980c60e220eec06103b911ae2fd846a88db17ec236446f8bf611ba234c5fb08d101e602e807880ef017403b407d80ba01f2089c05f0225044602f8110822f017c08b44718bf611c2336c36d0231077e03081de8cd701cc828466780e6316232fc073189919760398c4a8cb701cc622465980e6310a318c073188118be0398c5a8c5b129c1af8c308c3f1ae430bc74b0d5118568558ab48be304b407e45dd8a9208322b2c4471ea10e561ca811d023637021cacde3023e389a1c7c21b014e0b6411d41d780b20a9c0eb81068617189c1598f34845f15241d541e7804a0d420ebc19103ad074624e83e908dd064630f8678831f1c8436c411982d6021c1738c3505a104063b2867281e7008c0d3408782d603cc835807318ae021c08090d1045e03cc02d8fc300e631448238c452032310c05b8fed026e31641df8fe8820303cc7e185ad0b420a5c2ff8605010e0c0414d4087820203cc7e1805f0bf616b42d080870256046401181a71e8a0a42043c087071d045610980af048d021e07980ff010e421408090d100e6315c6278fa90a563172043c10101e601cc62b8fa918ba01cc8688c4f0a560f04110805b0616021c32d87670d3e1bc40c7811503c2074c008816306fa312c1cb90bd1881063e32f87410dae0884039826300be0b5c164861918b204dc61e410181e641ac080416b80e6314a080c38f01e63f0c2d685a1052e03fc8428fc300be01cc2fd8c4d18ae3124622822500b609a40808c5d078214ac627906d219a436c0ef81e118963104011809b006e067c7d68375026e2cfc30c8c588203016c039830b0772021c32e87550d2a15940d1815f02ce077c62740f3891603cc0808fa90bb903ce07980b1048e01cc17b8c5281e7063c694810121a229bc0b5839503ce333468680a721a208bc043865f0e821c7c2b483cf01e634b20c7c07318ae04040b585ff0c0a0c04868807318a206444ed81d082d70e3c1b8810121a229bc0c790d118ca01cc2fd8c5d189e31241e0852b054e2e040b587670cb6021c04b809b188201cc8688c4f054e14ac5c784f10b521804121820309ad063e4ed8073031e31522a8c0870cbe1d0438f8488831f04048688073189e0a9c2a8410189160e3c080818f0bbb0e041c5c57906ed0e060398c5c83b7018430286011ff2076a0e8c07318ba313c624852b054e30ca0c7d0650c02181408081d100c2076c0ef816f042a0e04056862d00ae418c04a83cf06ee01840ef816f00e6313479e80ab20ae15940c743818202074403081db03be05bc0f0862d00ae01cc8318c5100e63134624904720ae0b647e041d1a0ca01cc0e88c5686ef01cc62842cb8cbe021a0c8c0730bf6313c6288c491e7a0a9c0c841d1820218b402b8073189a313c62880ab07720a9c0b380870cb6197c3b387410d3e1b5c0e881e103ca078c6208c4b00ba00fc16580ad00ed0b2e15380730c0617ec2ff8c490aa20b641e7849d209e12e4134842118890406080808f059632dc65d8caf00b6089483283811982433486d81db078232b463381e106ed0b2e0398c5500e6315c080808f0596076c0f090db219a17741c542cb8b5a16842f882970bba0b2a1c5c057071517c6080813b025a17742ff8603096a01cc2fd8c5d1e7a31646248619094a306a2eed065020115462ff8603096a01cc2fd8f3d18b231242528b7e859701cc62782a705950406080848b80e6311a080c101071f01cc62a410180ae1ab4080806103b6078486d90cd00e6315c1c5c07318ba0f040398c4d189631041128377806e0e5c04f819fa1ae01c2080c07306ee04041c0826b18aa16b42d08297033e0a9c1c58cf3194634e40b380bb04d22c34584855d071b44440d1438b854e16b42d08297059701cc6268c450cda3172080c073188e16b42d08377052e180c2fd85ff0c0209ac1e6856d09d6040461e849d00ba10741a583b109720b2c6948d2f18ea34ac1cb835d10610b2e2fd82a71002207c409881710160af41ba82cb100d04062d685a1052e01cc2fd8c4d188a315479e810086ef09ac35683770703277c35a437780e617ec62a8c5718ba0a9c2958b81085a3cf21b8c07318ad0c2e03980a9189109ae0398c4e833f067c110821f19e1067e1358cfc81e7115c252848880e7426c0798fed033e0c2c07982d504fe01cc65a430b86160dc405180a1033e01cc85b8caa861703cc1858fed033e03cc1688073195e086483b8cb286170dc4185819f056a01cc6598cbb195e0e041db83c106ed0e060db80731976016c0cf80f3010e417432e8cb10eaa1a5481e82d48617067c03980f30b5a168416882d505ce420c14941e7876e41fa0cfc19f00e60dc465b419fa1361ab40cf90d106e20c2a0cfc6ad033e079c1b8807319820c2c6598cbb195e016c1e081b7014601cc2ee80870cb21d943208381192609a42a68846870306dc0518073070202f48208c7e870301840398c83009232b4015803302de00a41878cb886e303cc7f6422fa23e278c67c41e780e617742fd86ad045e225488381e7045f1ab407986030bf61804117837121a23fb4185806307160e3c534809486e317ec7b486ad033e03cc7f680730bba) (ReplayFast.packedGroup 6 0x3de635e87089ee70f8c2374e7f848e082a709c6f10d9d1d263a4869e9b9f0174030805f1b9e39fc0908e129edb084404482469ea7130c2da4e6598f214ba41bc5390a7e20da6a1c5f90d4534d62fc8d349a83017402f8d411a85380e2e18f529bc3399408f8e029a833504712811f1bc13a0e7bc877c9a87350c7414da78d7a369a7a9c2731efe3d1631e87629e7f09347c04f3d80c6017c79cc3e908dd3cd6016804b219214a23a9c5c3049e09743a982729e5b170c12782b71f0d385600e808f01f937962e685ea9bc702241214dd38c761a7a64ccc990d290c0e30883029b4f1d8c2ed4d439c2a04846e94d41823604746de4d3f823e379269dc175035134e61ad8d379faa03b269ac53d03961da482582aa9a6705ec0be85b49a6305b40d44c33861e30ca697c05b077e1bba696c1c31dad34ae11290329a5312842464d27815e07e403d4d25826a0442691c5c50c393486058813101290aa62fc82a90e9d1dde3bb87569a3f0f6c22e4d19872e0e4c6df4d17846e3cea689cc650a5d34462c1863b0ebd09de31185cd088a0a6c2f5426f84de164c13b4d0f805a34361cb806e9a1307946844d0b80860392684c06d21824272683c4f90355341638386a89a0702941dc8fe888770fd421d466386b20fd4331804a9a0302dc05d8dae8cc7198c06e4cff80820ea42a3807a99fb1b7c16e4cfb808e00a267cc16303d2427267bc4db0a8a151c03f4cf5842e058c0f181d299af0f1466b477fa05203c2166c1350599163e37f877f0e261bc42a7852d0b1e186a679c0af00f533c67ba86e099d31c1c3bf4ce78c4a184a672c479081903a605f811081c703a400b80e299c7153c30e4ce18a36159266fc40d0b5e135266ec6f11949336e1f1840c99b3112c6644cd7862e0d4266ac687024d33462a38612999f16ec34f46f38de60e8a666c3110689332e37b86a8999311d41f1840e998f0f8483e4ca58a723292662c3e30825330615c82ae997f14fc34a4cbd867a104a298c53d0ed21b642984cbb8baa0a4265cc339196f0f842084cb58c4e12ba659c24b057a09ca658c3e1081d32be19e84da995b1b347ba908099570c8426e4ca9890211aa652c54f0a61328e34286a88de71b643794ca186723dca64fc4c7005132762ba861a9937120c22f4c998e0a0fe264bc5bf1efd324e84483f90b223dfa648cc9104b931062638c409923164c7bf4c8f87c611a2646c3e908d5322e85982dc98fb08dc0f84c7b81b2049a63cc6f10d3d31de2fe858d1efd31d63b4824d20960ac2639d0a50bb1319e12682b098cb422439c4c5da14a3dfa62dc05700aa31660a3812498af42247bf4c5587b61182629c05d015a0252628c0170319313e23b846e989b010403c4c4b8cc231a4188815c988f311c6c882291b3131261cc8039033d311e10e821b1b4d311624c83e908d112de09980c5022112c625b86090961310e09980fc988313140144c3f87d211cc2488468987b02fc095811089ef027c01c839f00e10c6e27984f70b690c6618d83190b691a4e349819c85eb0bec17a861298770f842064c3782c2320c349819a98670d9c1a84c318e42306e01180de97a70bc43094bb3805a0d5c1cf804b172343240374b8f827603f25a8c2e705992c465258fee956b088c8194a6f88fa184a534c13d1e9d004e0a6868d0025286e21f83e10669278e1e7856a8ccb199432849df8ac60f624edc24d055527661cf806e84133d7400942078412081c3094895899a16d2175c2eb054921361758612908f13ac2b54831a0961da2405c30f068920061af80508ef31bbc7f7477581de3fdc08447738d26200a3b8c3cd0e830c3c1a846a18e821a823b7c6e50bf9083e1e680948417083c307820a8edb3d74077476b9fb243123b3c65101763f923b2c3671eb51d7682980508eb717f437282dc86270c5418985b48eab01247ea90c48c5718ac02447538d7e1aca3a8cfa10c351d3602186731ece0a5a0ebc11f03ad1d2e05e90c68e83416c40142958baa0a5a0ebc0b903ad0a3614685a70529067e02a819e8e7717cc81d47359ea610ba0ebc22103ad1cc602c90b48aa702942a9472f8be640e2396c05521951ca62f98f2c8a53015429447278bf23e0a391c5f91fc51c86021818c8e3f17cc7c545358bea14d2298c5f50a6114ce2fa85328a5f17d4297452d8bea14b222fc5f708bd116e2fb845a820f015c083407180aa01c20e9c05903a5042602b8108821b015c086406d80aa01b21bec05b06f90dee02d837a80df0154037425f8b76097a12ec5bb04b909862dd826087fb16e41fe43fb8b720fea1fcc5b907f1096e2dd825a8bb716dc2ed461b8be6186a155c5f9055511862fb846088bb17dc22e42b18bf20ac2157c5f9055d0ab62fc82ac8bbf16dc2ef43f78b720fda30ec5f30c3918862f986208e2b1d743a8470b8eba1cba361c75d0d851a8e3b686a28cff1db433f46658eaa1992377c765162118a63b286288dcf1d9437746e58dce1b92369c6e70da51af637386bc8d0f1b9c34347078e521c9a37fc7290e291bde39487068deb1ca437b46858e521a12378c74b0e751bae3a587308db71d2c37a46358ef218d236cc7790e691b5e3bc872c8dab1b6c39146b58db61bfa358c7410e3d1ab63a0870a8d1b1d0434646ab8ece1baa2fec7750bf91aa63b985fc8d471dac2fe469f8ee2)) (q (ReplayFast.packedGroup 6 0x4242895c3c9225544b618f831109a905f60be816f09ad44ae0ef802718d1444e56f911315c943062e090c11f5143be280902121de1df27f6c5011fd944a628685d8a24f0cdc7da512586421352891c18109b544867bf90d38eb23e4438190d2a23f16741fc511d9a8e177a88dc6391ee544662f990e4a22f1d642ed5113a2262ba2822c6a30d2a1d647ba90450bb5436e86d83f8a0af145482b4ccb99960fea810c5c52041444e7e88ae0977f15545df51118aaa303a887cf7504c1443606c88749ef70f6c62a8f7b07ed442e06c8862a21316bc07c80cea20f03e41f680cea20b3dcc881ccf105c1440617090b30bb50b7e3b782dea1ff153460850fd8afe0b8287dc7771efd14d625e855d0a6943e637b85390d5143de6458f24a1eb0d04878c18b09b5397e72c8e630c32397a877d089212143b636690eb9eea0972874c5b70b722b9a691c5551a45439e0958094a1cb1a8c3ac9090a1c7036443650e185721c9a86fc5f30d461d647eb50dd8b7e324a63ccca50a7231e2632cc651949436e7bc8260a1b3051c09150d781b2051c71450d387f2432e2ce825c98eb17e463a50c98b72036466a50a58be616fc62e509ba14a177a57cc5f30bea2be274ac435117519ee10d867a8c5b02943164e919d223a52694c3bb1a51416601b90589fa3153c7e8458f8a72163a4ecc09f13b12ece04f8bb28e630884398472d805a1cb2394c5b70e510dee1dc837aa07f04dc81f506f826e41f27e3c03520dd3ea629c8fc698870af438f4c3b827a0b4a530c0c5188514a604c85288fef015c2fd805b14c11fae2fd8117004a3f740498c69026a021a274c4e921351f8e3118fa88fb710fc61d46a780ae016463341f183e21a9a3d6c5f30bee212a0f8c1f10f5914c6068826083e314dc0f8805b00b214c465285470fd514c629b85f50b7631e20f8c5f50b76016c02c853100aa016479b857903e11a9e35385470fc608d43ed46a78fee151c3f1853700b6015402c81f10d4e1b6465287fca18331947bf50bf9faa012a1c7c1e3071d42f61e4856ca1770f3c85bc13d093931160b38c449d0f3c34789852b1dd537862a08a7e9baf37847454d3f9bae34fc74350b588f2103a5eec0b109612f6e5ed8bdd0a9a2f7a5edc5550a9e2f6a858c3e308d542a609b80e8a13f027c1de819e86f70c1c1c9837aa13b13ac801503f878e40fa84dc5a30b5216bc84ccf9b0351425e02b80bb1fe942560aa8f6102a5424e23e8412a10b0f6c1fb50838c363cac7bf507f81a2331a83ec4671f55375e090811b1bad41ee0538fe8a0f342cc2ef50778a861a8a83ac23705c141ce23b83b0a0e30eec244506f8242026c03740dd806a026c06e506b8b5e104a834c45120c711f41f08412a0bb098c078505983d601c282bc4c309a92f4e24486d50ce10be617c8bd2a0a3176c7c9825ca09f028c0db82191fbf1bbc7f486411fbd40be10f902e986f06cc61b504d8eee4242824c3e119c9195632a826a9f3b3e7484050458b2609726cbc4c309ad36266cb8d88a083147426184daa07f119c24e503d844a191281dc47d1961037609080dca073292c076503787c211f465e4d698b7e186a6a4c2b91f29351e3ac8f9104b519963328d551a8a04746a946658cca352408f8d688ccb048408d8d4681bb01bc33280dca06300cc2b0804a9f73173c14c8fb8a05708e41705029836206cc6c950258d560c9a6f2c6251bc940862aa861aa03f0af438f901d85b6406637287809b2f06c46cb500d9f2209726b6c0b71fd135ae6b581b91ad93a460dd81c31d21402672a8d5b037638f2803cf7921013ace0db81b31d6540162a384dc9eaf3d5c1a85003879a0d4274bc4f11a613a5674b81b71d294006046856a9ff30c441c34d099f36069a33dc2a703ca19ec0838003001a342233dc67b20161a943298731000a01b2086c4570219342610b8d089fef030400c80de988b087c0d1438388ee0e0c62247758176046c3ba4ff38686010c26d4fef8352007c04a4fed8b8217627f2c3e11fc717542da4f618c4e3d827c3c5910b263e1a7edc3e919ae11a27e8c53909063f442cc85910a5a3f2c30d4fd1890614e42c78fd09faf16fc2ec4fb589863ed2666c4d709aa011c6664fd18906116a7e3c54d097a14b2196c32d067600a27e2c2bd05b93f0e020807e9c2b16ec70a4fc19d823b442958ed890a7214c28287e09f7b18942b24fbb8b963ee631285e88d271a4c0264fb78b6e10e462e4fb58a2e135269ac2c11a693eb62238de49a0b34142544fa9888a37922cfc59f0dee0fda7d1cf9121013e8612e8f9d8d7a1d8c7bf4f8b80ba01842a382109ee7092c12e4cc788f2331a79ece1b023a36ca70fc5b705821ca266accd50bf938567aa86789c0f1d647c886788ecb1d941504ddd8b86324e2db8c929b9f42243da4d4180c2373c6a0811d023e387a6a0cdcf00ba01846db811b1bb9324e85287b58a1e176a3d2c5b7086a1aa434a86f719251e4e1ed83f88ecb007c00e82570c4a1e4c00e801501be0244010844107c232c42e68cb70c061d942f347a180c6017c23a8f728f271e443d287928f231e143c880d90f411e963c28797003a005406f801f034e38543da824f00be1e443d2825d02061acc7038e11209609a415647b59e7a007400a80df011e02242398155011e0b543da82c11a813e1e1fc8f8384ba) (ReplayFast.packedGroup 6 0x164c35b524b8392276a773c12f2466056a757c063249537ce2fd924e9bcf379c7738df703d23ad26f3cde703c607ac6f94de79bce0794757525585720ab232ac377010e195432e5253854a0a3a928c2b71549493e6d28fe387d23f8a236c1d108d9493615a87288faf3f3c3eb81e504d5276601c89d8a3d316c40b891e898a3008c628524b862200a25aecb5d16c210dc5ba4b5d886a2d7286fc5b721bd49267a084c50622136a923c0090ddd19567e78654a48b14ac0e946398c72096a22ac6cb0e9e115415650e98b7643a2921c3cb06a149062e38cb2a4770ae416e51c5a38a33c433c522d854e21f283dc0bb20f53b262e98da50b69285e916923a940b0ae457f49f59406285c15b8a228d5f281435789f49d673b246ba8eb31d4d07160c281c496bb10e45ae5237830a19e2919c08b05a131762db8b4718b936961298da4a267024c1a84edd8b6e44ca764d2372465369612a80289b2b3bec6d281b71db9361e6ca8ec90386361a6cac1b903763652502c2bd05822812795c5bf1e5548fe7778f17054e3a32841c5bf210548f6152816aa4772d5c1608b16a46f06f40d88d7ea39b368477b81b71dad42ee1968be18baa0fb412a85b4893b2f8491b91cc852b42ec24e813b052931d62dd8c74a47310d45804b97972e2e6c5d6843317752e5e5cb8437086a2e625f0cbe1182a10cc6145237886e10d45ec522ba26e48ac30e5235856e238a919cec31d66363a918c04501c948be5a782c1161d48b615e922b85722c2a914cbb509062eea913c0c1018616d290fd21f1d8606ec6c75225849a092c58252239c0e4242910c2b91a45471e2ed9091238d487e0dc81c31afd487611c8748a437227421b8898a433245c21b88fea42f022c16952158902310a27ec5d309f9484e2f985f51825484615e82daa41f153c6888fd6a41b0a6c2f4520b890212ba904d0190c3945ee351917aa40f092c8a59205886247ec2074a75943629d2197c32f0825480e2ce845ca1f716fc87d5201887e32c28ffc70d1a3d477e8ef86b2a3fb018c04a51d78a9e475a8fdc0d11f0147e62208cb08a3314642b251f78b22117288fc6951f021c1488f45ed888e17b283ac6a30dbe41d28fac5bb0e76164c7c04a838bee17d454151f385ba47c6678825ca3df12f42e4854d23db065c2714fad85363eb28f5c42f079612728f4c4d5008e0632795cf7f1e56187239cc5c10e723ea28f3c36d075542962db90a49f7b146c7de51e5846a160a8f1c54f2341478611b8748a3bf1c3422e4be98bee17d45f451dd87ae2f1a8edc32d09a9476611b8582a3af153461251d58d461dec3105113878e0e22572c5f50d452b7e2a78237234118ce1258f808c5318a43194ad989861362539c5f52295295e52b85430a7629fa52bcbe30a7a29ca529ca5315b2295a569cad315be2b941ba9112a3a700640138344983f17d460f4c7798ee1af412d85970b263172689cd130bb547462e3861ca39f143c2808a44a39b303421c8bce9bc314e46f051cb846a07ba8e4c24b0b8609c25cbcb97174d471e2e08af6a38b08cc16d4b9788722e5a8e1c92b120210cc48c51c1a38210d421c88f8a38323ec21b8912968f16fc2e185c1168d2b2e1ea83d7159546fe2db86a2a37b12f42a6852e95d717dc2fa8aeaa1372b5c1e98acc9e2b16dc84d4ad98a862b62750c4a1094e3a8274fce9f094a3c52681c05b1a0546ee02e83b49f0316ec7c051b98bee17d460e4c778ec631da8dbc33d06220e228dac5bf1f4146ce2a78d68a36346c429d853d14f946c6548854317f5465e29c9196a35f14342ef51ad8a72150454151ab8a2a17b253cc53914f146a62a08a5ea34f407430e51a5830a096a8d1c4c709863d5a8d0cd11212146361f0918ca24f1514893519fa26e0af480e519d81b2436260fc5f30bee307a8cdc18522c9452e2e1914aa3331a8c36f82e0a32f1504548519586223d0253cc53f0a8229e28c9c5bf0b862d22875d0eb0b1a165c7d05191828e12a28c7c43119911a062dd86810d0e3dd42fe859704b94636220840ca317174c26485b4a31317d434a50eb8b6e43aa8c3c5b718b931ce2db8c72a203051c880518581a23dca875d14b0d2a164c8755183a29617044e54bf78b7e17045fb5181828e3f128bfc47507c6011c0218412a2fb14f435151618b761a8a7e5d1611f9645da3d2c0d90f4945ce35e9172a2f71dec8bb51798b82452a8bbc55d0b8a186a8bacf7522e7164c12d5171828e446a8b7c0ad00ed3e0e7c183fc8daf1b5c3ab4c9f89ba135c1a08c9ea2db17cc2df914a9ea717547a94d479a8e3c928b5c445095d45a60a388b4a2cf10d48a551658496096a8b1c54300d643228b0c4bd0aba14b2529c53d0a76294a8afc06b0745457603586a90dea0e8a8adc43522b303648905157807e01e28aac1470eb5454e21a91219f0e448288dc2bd223545462ce83faa29f03fc646514d8d761af437b85fd0b2a0fea8a5c5bb18b9452618b83c50711351e1258d46a28f130c8a2c5d10b693e4e7c985dea287164435b5141828e21c262bc6cd0b7e315a89fc2b319cd30f661e84b2a27b410426e4dcf8046077a39ccdcf0e7144ee0a082dca273188c30943eb87d600a2867d0cf1efd1d0e36c8742a26f171c15e861ca26b0c7c63451338bea12f42e0874f222d44c62fc8f3f8b763cfa897d0811f26))) (q (q (ReplayFast.packedGroup 6 0x6d46ba4d4d9d4e07046bf4d4b9aa235ac6a681b91a9535ae0dd81c31bd535466fc8def1aa1359e90f91cc9aa749944604d419d2235ac6b74d3fa21a22f2502c1b5037635ea429c2b9057a2c123fac88910fe051c42c478da0121e346b281b71c8d1fc606581108f1b1e340dc8d588bc7178c3fa8ea50fe2178c3fa8ea51ae520d615e8a0490272cdc5be82b7175d1fe62e684410bcd1fd62f181bf038206d46be47f1837235c23f0c0d922a23e02232c2b908c91ee60a38f968f230f848a2478981b23e02236c54508d90e563fa87b90fe21fe41ba83948cf734fc708439580c6017402f83950cf63a140908dd48cf7018c02e805f072a385a055c0ab0a1e1e22236c47d067a46ea224c5b7233109e622490b483a33f1462140ab81561ec2070c3390fb502ae010801d002a007c27f80ab1eae111c2b2860901c20f847d740e1811e13fc00a8021003e00740558f570122111c2b286250bfe113c3f082d101120564031856b00be18240e885ed01c21e446a0827925420a6c3c481a925e21e346c38d670c32357a055c5cb0fc2023c27f80ab0f4211041f085e723d6182496540ab802a0074070885301121f842e5805d00c2007c27f87911a8202ac2f486070c16091c977846c8157214c0448247015509e6031805f1c4a38ac70688131c4d02ae429829b0fc2005400e80e10f2235040448659011e056402e801f00be13fc236818d1f16182c7a884191ea609e413d87890f1a354c6aa8d5b0156357c33d8d448f1b06ec0e18e3c88db0174030820b0f1a20d42364d41811e02240ac8d410f09214e27f8fb90eca3eea41ac1e903ca38c23f0c4ff21ea214c1a588350a221f8268bc5411a2d386e12691f09c1f3cf47074dd99bb239ec08f8e1a9d4b06ec0e181c11d494bd604782d0a5e717e40a391989bb7047c6ed52f1811213fc1238fb910a54bbe108818c88db01740308db71b66078c6dc444f8122023c031805f0b9a113c2f3860908d94bb608e814c8cf7047433d40ab80ba027c0558d4c993f151464f52838a9e4a0a975c027004a095a974c54509a941ae23e833d20d632ba952c5f50a761a8a627c9dd04250fbe01283ef189e4a9423450f18a8e0d0c87852e7842602bc03c52e5898e062465752e38bea14e48c352098572482491d529185724a4491d52e192560f5448652df914e4b7646380d910bd32ee0978cbaa5b70ba461d52d98b86369c8b252d7814a06ba645c5c319154b5621a8926a5a709340e582b0a3db17248f64d13897a15342808d12a5a342840e244658bf23cea18ec31d08ca31a27c9c0d1210210c47c952c7a15211a2945d2c719613d162fb86949d97151c26b4eab88fa0cf42064d89879e34826bcc2c10b8614246bc8f45212135e60cb928a8bc7178c6c48d788bc7178c0db81b31d6d178e75581bd1d950bae2f182eaa59f085c16552cd8bf611d430952cb87c232c420680451ecd4b266638479087a4b1e022840ca583170c3da52bf8b7216ec4584dd1a5824afc6e852c58a8a1372961c0bf018611aa960c1211ba13736090811b1b99068611281a08ac300cc18383990ac247de04c804c8c37120c794870d23ee186a80cc47d08293f1680c8fc49c3b16e43514ddf9bbe36d2708cdc31c3204747144ddf9c22047470e4dd19bbe046c6e852bf823e3a026f7c1b71bdd4af62a38f60a57706b40d482851f354ae605d8108a56f34cc0ee52b5878e119c7fc52b3808a037a958d22701bd4abe3f5848aa55b00b40255055a0aa053a955c06b11454aa62189186a54f093c15652a5826e04428fac5f323e9123e24780ec9d43188c25c4e9f9d423a7a847c4c3211d4a8e0ba81a6a03b348c11c901ca54323d4496814710e94a7e163856a863f0c7c237846b09b209d618891128413082413a50f58c4643d22f6c5cd0bd90c7e2d7846b08de0c7c889427581de09d21c3c3c7070d4a162d985a7085d387e2aa85011c3d338e67182b5250944662db9118a49b153c92683010456468294ec0471d5d32763bd8c9c889f188c22785e69efb3df422e4a2f8a7214fc5174e838b8e3a0c38f529b9f3606aa3ecc06100ba082c3ec529989e230ca331c02f0cc54a4694886dea16311d485852978c8e012a8dac24d23694a567c29080a5270adc94652918d964a32947c0d91ee546168c28410a51b0934156528b849e09c282ad05500954a2607f8722a50f16c42d18292a50b08ac17e52838a1e08d42a091a0a5030ce47da527f9a66077a931c4f9035143d62e6927ea0b3152487a4caf8a8a32ba04ec09d20b1497e239925ea11b151c931502d8be6496a66dc47519b51a5e114902c875f16dc84643ad875e18341d641af86ae06ba0cec6970c8e0124002819c9fd7015c7f55103a206420293fc4450bcd49f611c8f3aa4f7036484052799f2e3dde7bb90809917322c2ed51f1a3e248ea7ebc5390a7e2fe23bbc7771fad49de0ef8212a4eb017c031846ea4e7335c1d5527181f23e92937c0f9052549b62d98cba90270a9c22b8812a4d7131419984d48f531ea421c879c9fe33fc404342918b62168c148526987b60fea933c4810965499615c88bea4c7131c0c484d682fb05f40ef52619d7a36a40d98ee083df072c0f7525f892232323ebc3770fae18c292ec24d24a947160c291c4a4b717e42fa8b92a4b317dc2fc8b84a4af0ccc1f28412a49f) (ReplayFast.packedGroup 6 0x3daa09dc15f1b8235d41dc83d88273114c24441338142012a07ac223248902066a280f506a6057c0408db501260d7c1ab83611b8636fc6e38c33083a137c27584251b8a37246d68693044e0e347f58dbd026a36ba097c1af1b7d03d607a83bb1b8a47340408db501ea0eec6e2813d1b7a04ec6d68269026236c409b8d0102be129c097848e81eb03d46a2412f81160b5c16c82471b7103d60af80811b6a03d402b8001001236bc09981351b5a36f485f828a81eb057c07a80811b6a04bc6e381bb0272330a097c12f1b62057c0408db501260c146e484eb186636fc1b982251b7a04f485e8dc5035e35d425289de86e7024c1828dc909d630cc6df815f06b740cc82981ae860b057c07a80811b6a089c8198cc320a606cc132c1af050a36ca097c15f010236d4096812b025e36b46d78d011b7a015c112826482bf02946a240f59a8a137c04980f502be0d4466b8305061e37046df805b1a3200cc37440f5810236d41128199032a36f41bf80f482bf137c0408db501260d6c6e186971b7e30cc6e381bb06e600040af4697810236d401981af02be19040cb8a4b0dde015c0048daf01da04cc6d6435b810236d41b483651b8e36fc0dd835b00663724085805b217a3702349c3c3077e37246e0831721390e3e2b58dc8827308946de813906ff3f540284373810236d40dd836300a219048298a4b1a5604e46de415f810236d480980571b5e04cc09a815e86b706ec113869282bf19146de413f8146351209cc139026a34e46d640f5827204d409f8dac8103351407a8081025a36c405081331b5e04e46de835b0116012432086490d3a18dc1b981a72546057c0b68db71b660e3c3988c951b710dce85a808081eb02040478c63006200cc6d98dbf02da06a40d385d3051203d4189408186b636b41b98dc91a8a02044a8837e8c5741046de40819b5a0d6c6a2837f014202046e180f11eba191c028804906c600c46e38e971b650dce931862b1b5a02041b98dc286ff36c40978dbd026237140958daf0c56069c93182631b9243141e182290cde0dfc0c780a30d2d18ae6d8812f1b7a04ac6d7835b02ea48b46db40819a8a0d6c0508d371b92498c0b68db3006201243208a4b0c5602046a84d399a0203ba69bcd4501420d6c69c89511a6e00040018031203636cc10e82231b723d0e8668db69a6f0d6c4a880a11e8601240048d369e870d6c05089510eaa404c6d78229026a36f2315c0ef026a34021adcd450c5634c40d48d3b035a36cc80a8db704c646ec6e48059044636b46dd827f06b636c491a80a50256340480d462b8efe351404581c1038636cc6dd8db9151a0a0c13f8dad01023d0c6d843739a8a05b46d98031202a0dcc6de812f027204d46d88dad1a02028431543739a8a05b480a81751b6e0dcc6d8812b245a36ba1b9c1751b6e0ad46a2816d202a36cc01880a10092191c324868d0c6e0e3c6dc906506e637146e3813b010236b2832c4a3029e13e416b929ea02b36cc0e08d5186e6371a69cc3c3083a371234bc6971b71254613181a7254605b46db8db300b2088c4a88d511a89254613181ad01021dfe2788dc686b702046e3835b04c613c40d6435b8102371c6a280a11b7a318c1b98dc9045213c40d48d3b1b6e10ac02c8dc507861dfa142c4d31b7d04fe8628dae810302048328dc8810348e46a280a1027e36bc09b8dc5078602040478c6312a207046d98dbb02da2a346988263050a09ec27a85b5019a0c4c6df835b1a72491c32049519b8a0f0c4a88263151a36cc80a92a300b236da4a8cdbd1b8a02844a8818f0d2d4bbe0fa8242827f050407580ff027e318c2158081077a0dfe05d805706fd02066a28081044608a410e8db71b7a36e40ba8139026a36b46d790cd1b6600c40e0875504c6069a6a8c12f027a36c46a88dc4a3e3088c6e482171b7213e48f85265a54636da91cc5771b710e36134800b2066406c82d800d0345002e004800b07191dae3b581a29f8b0eec7e251f19a8a02c46d8809723e236d491c9235035148e604b8d45016236c48f88db50352025c6a280b11b6247c46da817702f2009c0468c6306a23a141a98dc318de129c320864720a6292c34691c101e2053c6de826305ae485a91acc63077610ac6e251f180b2087c0d98c37202a40f413183bb1b7636f46e28c3b85ce30ea797d0411e5d403e6dd900f1b65473620e8dc2a387086c37751c180b2088481951bb836633ee6dd82831b690c4e1898cfa98d731ac0a7516385ce36ea8a8c5811b7145162ba8dc8a16b0a0c6dd504184fe36ea34cc0590d31402613182cd859a36ba6b7c4671ed11a4e27086931add3f162168dc48d27000400586928c8b19146d64faf837a36ca7a8c5791b913cf628b854720813cd61b3909c9d7747048e14ea58872244a748c86910da10d44394e85884610642da442b884e10ac7cd4e7b9aa648d447a4e2b912e239c455886322c623a26a9cd53119d389e50b8e270572214c15e92389c4f48bc21a8e1796260b045a94e11975e2ef421a8bc4829702840a54e0d886a2b0c21a80d9132537be5d6899901b22b1a6f5cd3f1235375607d8dd18baa10ba6c3c89d10b603644494d7d9ba2388a6bac39f072637026b9c0991e6935c601e80e69adf089c0dd8cc29ad721e444280d910b135461e190149a9b353475d8ed7036636826a6cd4d0376)) (q (ReplayFast.packedGroup 6 0x2602b90090011020e0108097025e3512006c04d1b5a008404b808d1a8a36f40418db504d20032041c0831b7a03b66a28a8d1b6600c40108097034e4a8c0bb8db72382414c1bf4083810636d40ce8d448107098c0268dad1b7a008404b808d1a8a003681e8c37037636cc6e380090dde40cc80d864120b600340d781a31b7e137c6194009804201346d680971a8a002407684d31eba36fc32381ae809b04ec6da813f1f8a01340108083012e351407981b31b6636ec1408dbd044a1bbc02c8f42821b07d412040f3827636d409f8263009a3ffc010809701e61e1c829810d1b7a068418284df2002372209fcd4502be36d413d85d1027d057e0108083016236c42168dc5077610946e184a71a8a0d7c5ee804d012e057c0c7834b14522c744198178831f29145a087ab02f3064c377415f8042020c0588db1084a370c253842d17ba3714026809709be0d6c6e08d2f032a06644fe413f98c610a4684404d9a8a318c09f8db504f617440268dc308363e6c0d3813f19f501360108d45027e36d413d85d10c82025c044800518c60d7c02681af1b6636fc546816d05120c4a09fc6410042025c6a280f3037606cc1328dc6825f06bc14240f38042025c6a28801084a370a041c4251b8635141af842d1b8a10946e18d451b7204ec6da81b70042025c09786fd077612841ec80f30b0234642bc8dbf1b8e37046e4817909d6020a09dc005010242d407e4021827636dc0308081012a00841e68f508277057c010813b1b6a08646a281b7027e016434c903309be414c0bc8dbf061e063c8018f50831f3514010813b1b6a0d4c097417980660d5c027415f87763714010813b1b6a086409f8d45036e3f143228dbd077a0ee46e48dc100c629a209dc021045604ec8a88dc6827713c40bc84f101020f347f740219a8a0e346e380211b6a13c413d40218102063c01083b9048500860c7813b1b6e087c02c8dbb02be36e401080812066416c6228263048e1d9404a4243a3fa37020c7c13b1b6e059c10f815f1b720edc1e283cd1b82372402c90870d4a090a09dcd45027606cc18e413b82be36e40108081031e277409d83b7078a0f346d98dc11b92058402d82270aad063e0af8db900420e346e380811b6e016410f902f1f9a063c04a83b7210d063e6db80630fba37042758dc90a561f7a09dd2ef1b710086123838f1b6a0e346e38d450102057c01083671b7e00cc0c78db700b2087c0b3813b1b8a0f2c04a805f00c636bc6e0842d07720c1c84b8dac82770d9c6df83691b860d4c09d8d44831f02041a489dc8043137c1c78db50102335c01083cb031e0f346e4418f9b8a37041dc805b02be0b5c11391631b7a1864843818f0592065c2a68a4e804302540108350871f137c13d8d44871b45140558081041d0c766dc92ef1b65090e12181e101e905e60bc855884f706b40cecdbb04c60a0c13f827b1b5a0e346de404d8062025c099804d1b6206f40588db8825f06dc09f875c81e70c3c2c08dc70af23cd46e440838c96335c1c780831b8903361878f34819301648688db68017032c06684f4800b03246d6800501e636d46dd82691b7a098c040800b16a236e2005c0c91b5a351400584df09d202d409f81b70eda0672079c00504c603ca041c57913c63722005c025001603246a2815f06a20d4c6d684e9016a03bc0418d031eba0ef46e086471b920c740d780511b6a36fc0dd8f351b8d020e012800b06a20d4c0648dad09d202d40778fe91eba000494b400b819236b427480b5076e0f146e0805b02be3fa2002c0c91b5a13a405a8005076e0f146e0805b02be406a002c02501060d4426f84e902be002c6e2841d1b863514315835f0cde3d740978fcd0c8e36d402580050345002e0af802501060d4426f83ed019236b427480b518c60eec80d8057001636bc6da80cb09e9020e041812f1b690c760648023077a0eec6e48dc51a0e09546b7831d019d04be01183c909f5020e6a2862b1eba191c3378fcd025e020c27d412f86a613a434981bb1b8e0d9c0974693809a00140cd462b819236b405a80ec89f703246d684e9016a009400e808118c6025404b8d4501da406c7ae80570002191c6d7804b019603341a983611eb6371a1e4c3bd24c6372216ac4f918da06aa064c081019236f407c82d4821b0a046dd40c9818a36bc05a802309f61a4c80580c9079e0f246e28dc1021a0a9c31540c989f603240638c6306361a5a358c1bb1a891a5e2b584fa8d27057c0628daf00ae13a47e282ca89f7057c27d462b83be36da27dcdc9018a36bc02b84e909f60b2c358842d084a37146e186191a5113ee06380c507863dbc6e244f589ea13ec2da44e989d2008c0d384e90d263724114862a8d2713a4011926289d336d410f8dcf1b6d0e3e1a984a10776057c35a86d505150d6e66b8d4509420eec0af835b1b8e0d9c6df81af0c82192c38c86b50912154c22983911ed50d6e1e28575071d04ee25083bb02be1bbc37c855302760e447b584530aa105e6631817702f23a146e18dc902ea36dc1118059077a057c27492991b7e0d6c6a244e99b920d246a2835f17b5123e829815f238236dc32080090dde08946da84f91a750e361b990c306ff057c631804b06c20d7c6e38dc309d23a121b9c15f0002000c01880ed1b66409c69884f91b920c161de822920650a2e1ec83910272) (q (ReplayFast.packedGroup 6 0x22e461389cd17262d24609824b028e036415b91f2994712dc2174c378902453a5f8c4f505252dbe15982a481bb0fc41f4903b2126331c21083a502ae0b3c0068e591d3239dc6fd80b701b9281656d89ad16de2e8c5f88ca317f9089611282211d81107e3088cfb067a0ccc1f4841f1992281412191132585107e29f8cfb067a182c308873506660fa43028431186e126c20f8d070b6a1fc48898f389a0f120419e84c31216243c48689090aba420a61bcc3719f60cf48a44cfb87d2184466d84131a0e168c20f8cfa9a0f1844070860b0e6a0fa42098d071a12344630290f125613426261851c9a0f05dc308860f09aa130c9218fda9a031cac4944cfba1e24b0c06f464987d21924646473581c20fa48c691f90ff211041a1833304863d9c28a92430e6933d694a8d4899d3046c91d4cd5857243ea661c42f06d20d9426a4cb9826a1fc2659cab11586352457a4ca9a542388a651c1471c35108621084b71919325630892c3140930f692f84911879323e07f8ca899074a9c1558fe71fb240ba640c5a70b5a16cc93f4c779f422ae219fc33f08dd31b6065811687df15048ec4385870a0fba0f7c53d03dd31a60db8d2c85df0d84177432f88fa0cba3ebcffd0fad318e31292f498c302649564c5f805a47da61dc43f197130de23a8c8e985f0f8496444558bf211522cfc5b90b3d0f3e1599276852b0f3c14a4c2d8b7631da615c5b922992f762fd8fe297a713148d14b5184a6462a544cbd321e529ee0568c4c949f16dc2dd8aec948b010c7c64a2981364bb2502c0df01c6011466d42ef8062070402742e585ca0bbc30949e388f6277e2a2833707551cae8a088f085bf17e416f44e989d21caa4eecce92321276e23a80e08983130431449a3835234c426384d692a306940bf492f9a22176a419c4c3195d20062e587df8a2a179a3eec57305b51dfe2a086948eeb03fc92f476da16648ea3b2c5151f711d762a091ca8eab14e49074731927e14144d146e981b2048a358cc210206273a352c54f0aaa30aa34ccc2d0a9a30ba34bc54f0aaa24ba349cbaf01b2266a331c05920bd192625b87348c8b4bac18c463f8a0a47ba12fc24d04bd18de84c82928c5711047c746198b7232622acc5c30aaf16dc853452f8bf2093c3a744fb8b7617cc351872f22da1b7c25182dc8093276c92a804919e913c62df824d0cf20fac31c86b3094618fa276c24d0be6184490244e98dca48ea20dce830ef61e047c886cb0dca106c840448f8b8e0af412585bb0be61a8c2fe873b1f021b0436f86d3090632cc20dd23b0eea49521f5ce07192d0f2621c8c96871f41646f9438d89da06b21bfc33725890dce7ca877b06b71b2c387920305590cfe0888117026e11a218ec86f0627245406c88b6859b0ed423b8c6907590b2605c86628513128c48e41598112023c0ac4285839602ca13dc0c307d509962978e130555090e9638f388477328c7cb412b817e04ac7d541f5815a07b601e807883d34a840ab8e9c835f285c5a541a39b1e0d5c77941a18bf2461a0cec53f223106662dd8f3a832b06547718ebf036636aa0caca051b1607047564193867e424a0c8c6090769063e2c8858d193105e62df892482ef009400d80de82bf2a241ea8a7a82970da42788cd6827f4b5448a4009801237e46f481e31be904ee4828907086a2432097c64d0c8214a41e991f6821b0f8475540f381b2401c1fe40ed8a864572064c1ed0c3e096a059c5392379020e2a384da81033e1438f404d9eaa466a024c191021100861d29194801b354c73d82bd05822342004c0091dd207a475b400983d607947584005800a098c0418db5009a36b40048021151a36cc8f89264800b003401080b3010636d4004804d1b5a00840248dbd000a36dc8f8900e800b01246de80831b6a02040268dad1a8a008404b800502ea34946d78755005600c46d981f50319012601080831b6a02040268dad1a8a0024042809704520dcc6e480490c82123c81c40839b76008400482191b7208946de82e7242e01346d68d450042025c0418db319061904525905c810700241128dbd043236e4173821f021a36da040c0091a8a02046da8219044a087c0d98db91b7a36dc6d98dbb05ce0432040c009010a35140418dbd033a03b2006c021016236e4004821b1b7a085c6db821d1b9208647978db48013013401080971a8a0024064800d025e0eec0408dc51b6a19146dd92db1b7900360798db91a8a06dc0068db4825f03cc0598020801b03cc6dc80091a8a00347d740f3819200240268dad0042025c0468d45077a37241dd80811b8a36d46dd8c3b1b7a40f435888471b8d0326004804d1b5a008404b8d4504c602046da83bd077237246e0831719021ac46e38f351b7e430c0d740819a8a0ef46e484f904f500360b683c8801300340048db50102020e8208d45035a2a346d981c10efd02060048db50192020a004c009001a008404b8d4518be31840798db901020b5c09786410c8e192409d868d0c6e36c411d814b0a821bbc02b8cd4825f002401080971a8a0124000812e82770ba46dd4081801a0204168412f81e636e40268dad209e3512079c009001a01346d68021012e35146408dbb04c60b9c04180570599020e0268dad0042025c7ef8d448013003401080971a8a06dc35881b31b72371c6d98dbb05ce002437786410105) (ReplayFast.packedGroup 6 0x1fe407f842100ca081432488ab11d2432443146498c921fd443e8891252221e2324c56702ae038c324854b254208e434b8e568c934afc8168deb063a45ec856454b9c5a35540e18e208843119c3079072883f21bc4388fcb10e90e1677885791e0909b628a826c859b0fa4324426d8c22033c69642078b7603643548f810dee167412683f916ca10cc5c6414b81b23cfa09dc5b90b7627aa067c60b19c1020650f8a2322ee2882005c60b001633840a584910902107c29f82b3019e020409d854b09fe09b410382cd173a2d9c4d281470841081e5cf820716d50b3627f826d22b62572040c0cf0016052c24884810102107c29f83e90c2249d4159908d070a0b3227ac53917c512662d8825523b50b3609d895d09ea2fdc7bf87610e0e0b3447343858c0a183c7da8f5304aa0cb2166c20723222daa103c77719aa0cfa067c6110016052c248841f0c1e0cdc10384db07560ed481f80750b620fa493a8c41085a038c067420780160cdc3028611070a052c24c860b0c1e081c166438f8c221814305860f066e0dfc10383b483470ae480e400b8346052c24d80810baa0acc302860b071e12dc3f8811117ba0c64921800b09ce0a4c2f382a4871f184479c91490c223ce404083e924ea0e141c784c319ad25764be898d12ba26bc4d6824d0b7e33547d08b6701b225f23bbcaab19aa2b720d1c14b0922107c0d184508e3f2ea42ae8baa8a9726b427acbe515b6036450244218eda0cfe5f989af22b62f9a136cabd15562b7456d82b90eed068e308841f0a7e0fa4159860f04da009c012801b098a0e1419f8ccd1d5e179426d8201110623dc4738239034509b620f80e30296184421084310102175429f83e924ea0acc302860b0c1e09b46d28df318823d4c31b80cf0bca03fc23384f50302081c26783b30a7222e45d08b6d21c22fea27ac60f09ba0c8429c88b910e2245c07988de84db1844210814b010217541f486050c1e005c0c5833f211e09b42d88637222617941a092c484db052c2488611010214fc1f49275071e241c1eb88f6829702041f4861124ea18143078c8d08d212dc6e883170296111c7ed8f530a96423a0a5c26d07d218442348081191a12dc6e882b309ea052c152828c89eb0fa43088469062e49d4302860f09ea3d4c6cb854b8316369227ac3e90c2211a464684b7078a0c5c2ea82b30c1e0d4466182a5052112a662b925c8837181427a829684db184464682b3215d02060408431083e0acc136854b0e3e106c15b82b912f6204c06c9121035e1114071815725420a6c711441b8c22182c25481410836124425a46cd981a051c4db441b89520acc95084a90e3e152c159841f010209b41f484530c221b340a38bc3251a03fc23584810836217a5e1c54b10be1b2c36f86d30f021f7489b46cd849a114c465841b0902323407f92930d9a1b4c7ba86c30f0209749209137161f0f0c54444a98566107c040826d0e3e09342a5843107d2114c30882dd0dbe1b8c7c886cb0e0e097494680ff24be11ac24084a9161e03644e3841b12e52c3e606841b16611c7e38f88a68edb1db464b471f8566107c040826d08622c3c38f88bc961f0204587844511752c3e1598157116a2174040854b028e0acc20f826d056e0b3c14d8e988a970acc2a588aa8e3f171c160861121f63dfc2408759191a1b2c944454b8566107c040826d08620fa4308871f0566152c46049698a2a48322a5c2b3083e02041368b0f0a9611145e28a1712d1152e3088b0f191a03fc20f82b3010209b4167854b175e266c88692a117273ddc374454b85660b042e387230da61e0430e854b17252efe06c88e89727038c14d8b171cbd2c3e20f80e30566020413682cf09220a6c58782c11cb22c5e88588e8961f055c5d7910d195125a6159841f1bde2c5c1268611191a03fc87692a68e3f1c7c4b49159161d1c7e2e18f7f1f3a1d643ab86930d963ca41608723191e1c7a136c611084209b446848bf8bca38b2136c26d117e22a25c4c98916fa456c5ca48bf91c60e0c45f88db22e22182136c2cf0862111414f826d15262c045858a0387064482136c8a901c6092c1c18e091cb209b415e8c7717290e0e43080d911ad020620f82b3140602041c1860b0c22341c5c486158a7218525c4c7270a722e4c45c917113091c9e29c8b88870714e45aa408194060acc308841f0a7e183c6948bc307060b045ce8abd131a1c9c06c8481010242021c1ca030566107c6948bc305821844167860b070a0e0c6838d2b06a20acc1678d2b0ace182c670829d1e0a153c5df4d2d87060e141a846498c9211a2695c2b30c16174489387df053a2e5c7814bc38a722f0a694c41f0c22280c58a84530c1e0adc39384810836124429c8b9288370adc127841b1885349629c89cc8e4f0fa4646846901fe12dc393842f1e96060418b83c51ebe342626d836709ad280e5018b158a7222e2501c41f1a12182c5018b0112ce456c5858ce107ae2bfa501c2b3083e342458a8b37163225ec06c8147220608e45014b158566349429c8b149a4b107c68482b9049a0fa43088d291a56051c06c929105ba03fc36f86dd08d61b2c7948481166634941554d2b8a7225da694c2b9049a097470d86b3028e3ca482582ad055603fc235848112ee349629186209a1318443058d070a722d0a683c491095d33ee1dc901a9727)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273c6148afb178a2e540a385bb049a17e4682818f886247ec664410f81ba0124159800b021e063c479820707d2238427688ba840f17cc30883e908d6120402482b30016081c15c838f0b0a16ec35b8af313ba258a1c7c5f312561a8c392919110e5063e2f9861107d211ac02482b3001643a434a8f75031e0b7e1c78b56831f002c0248481031e238487485f30572475443990e9028e15e416f418fa1d217cc34a8f7518162bcc5c5927b138904967ba838e821f17cc30883e901ba11ac240800b0b6e16fc351818f0566043c1e48125086a23a21e4c10f0566234400583c901a2332421890a48793043c15988ab049a17cc0058f80831f327486f4125856623b4087c10f0c220fa406e846b0902002c45482b90e5d043e30883e901ba11ac240800b0e5e446415c810f0a1e283a087c3e90c220374235800b090216dc2f986a30eb21cbc2df83c922ce0ae408780e111ad043e15c88d281bb0acc00580ff01ba1204854810f0b6e04942f986a30e4a1dec0c7841f083645b4218911919922d741a58449086a14045c344498a022dda20dccb312b24644218843519922ab20c7c00b021e16dc15981250be6037424090a90d461dec20d818f19664294218843519922afa20dc993214a10c421a8cc9131d063e092810f001617cc2df92a90566002c02480dd2152043c0928481031e16dc2f986a30ef635a42df8cc9230e2e5c21a834b0e3d063e2f98b53049a1e24852918f174d05166a4906124b90496471810f0b6e037424d8111016a119c8548481096e03fc02482b3001617e43b4904b024a2ef45648c75251a08840a28431254234120a2c82d177a266c2db86a90d0a33245d78e110d261ba48a58e0b1cda051467d41258016043c2db85f90d461c9406e90a90902049457a8965232210c421a8cc915d104962fc810f0b6e037424082b30016049421892a11a0a24b2092c5f90016043c70a81810b6e1da482580ff251a0ad463a81c9049a037424d87f1215212dc1f48cc9024a271c0c789b7086a106c8c141258b6e1aa434287890d9a049422480650456082a087c0dd2152120407f80490566002c08789cf18522bec5e28b95028e16ec2fc8d050d5210c43428cc90dd23052087c0dd2152120407f80490566002c087441f857217cc3b4873b2096164c92a410f8be61a5c6648431040e107c0878ac6883f107c57989632322051c274441f857217cc2dd841e840f2e2c5ab8987156e051c10346978be643a435186950ed21aa43bd8f7520961a1434b8b8b16ae261c55b919d16f51a5e1c782b9249e49521c7cdef21022b1a06ec4b701fe0124159800b07d210bc06e843f071e052c087814b0be62adc3b08ae68297273c57d8b95182a17e40a5438f87d212dc21780dd087e0acc0ab84310092002c85292a1054a038c6f58e22821f16ec2f98769209623cc92e88e081bb184425b8fdb01ba0fa402482b3021e0a94102410f87d21844234914901ba18147ed8b51062e49d43f880cb1b4a32040458075021d0e1604d8070848f258c8528964821f0acc308860f021d08163028bf0821f0ed4123929d041503761f4861108d2452415982cf07d2184423484b7078a10bc024860f01ba0d941a5856d053e0ed4102800d070903761f480dd021e184423484b7062e0f1421780490c0a0e3c7ad825725ca11421c7c6111fb60fa406e810f08d20c5c93a860f071d06be34b8b0b035e4a3234bc6970e464a4c5e24697972a2d5c8c089868d0342948a58b0c8b170adc953438f993e130c846929d09a903761f4861108d245241f484b7085e03741b4838e81bb0acc024829f07d21844234839101d212dc21780dd08a1107e418928c831f0ae415b897a80930124091c5cd07d2497c2488445194501263058611031e1cd400582b30092048c553895915722ab455885f31c3a051c36f82e10472279a091c2b30016063c024860b0c221cd4430841f16fa16ec30586110e6a002c2f985fd0d0e0acc5a78b75028e0e0c09180ff22923ce220fc049083e2d341ea8b52883f182c02488610b76107c35486f70fc2162c5b5832519c22d822c5c5bb0bfa1b940a3902b10f9107e06c86810be6165c5b88b8d04ba051c615839f0251012630586110c1e01220d1cb9f064a2e62024c735009221742fc841f0346162c70e86df0d2e2b7456883d115e91a5e8b4923a8b1717e45748ae10572051c91d875b0dbe1b742c2858b0d963ca435b8c3724a9068e28c869715c62ba40d189ea8d2f17e42dc8e1d0dbe1dec34b8af124422bd234bc14725e648ec11c89f0883f2af456183d119c22aea024c735009109b64c5843313250126229824d0b7617e402487890d2d0126434824d0b7617e470a87690bfa3e043bb8f2920961b9406a831d221a171443182b90c3a422c2ae8048831f173400582b30c16183c13687f90bce43d4218902d031e107c38387610eef38540c0908e8ec3387436f885d116a22f421088aa8e0f22c42dd86979e7e17f4372864990d237ac47489130843051c91d441f91ae22a42dc8383223d063e305826d0ff2002c06785cd0bce184421890f51fb612042108f3906da063a103c5bb1a09063e2b3902d083e063c45e82071235063e95f80e30d2e192418e89151ce638740c78c9c8c9340847e5877b1c3a245a210c26d21ea184430582b30016033c7ed8481205a) (ReplayFast.packedGroup 6 0x125c62982d1003a054c69080c120920f8424f808504a209a40868ff8810b025c4ea80851c0a16046fb4085833e021462383970a52195c35a83d906c2156c78e42699dfa15e478d42518c0a0c6c2b5419f833e364c2c08da8833f00b40ae4105833e10b408242078c22182c25c412f922203644594105833e125c02482b30c22182c082923302a612e2082c00b033e125c7ee849501c6052c082804905661844302860b0c1e078425c9095012e02b40588dd704a238647058e531ac20014103802d1c8609a40db90c5149604ba128c24705722efc4554247870622a2103c6051c32382c7298d61000a086c016815d1cda081c84f85291ce21944813842b05a9081e1c8839f1ff239aa0aec39702b9067e024818e82970124308860b095e0124308860b0972002c24b88bd020a012415986110c0a182c3079095015a052c471415d8772067a0a5c49705a2307c7ee849511ea09340a0814b01c637ac0029279180a3e0407983a1064205745f6414b82820f846728c2f198e037c0688f670182081c7458103029630842e690f5028616d2103ccc701a20f84672824d056e49e459f85d5052e4a643fc8c2102f23e82082c10510b906be96581ae820b012400582b30c22181430581048287139c619410590d6218443a8863020a173487a814325960f848c691f9185e06be217817706ce037c1e580c11eb5050e87a82b9049a16ec434810f0286050491d86dd1e521454691886e82870ae4259848102861b7c845823910b1050e43483db0bee1b2c38786a30556116c29390ac820b218c439876d19aa03760a092668093127c0058445088610f402480dd028606bc10385bf1efe1d643b1886b10d221843c18865048e1b2c38186e5021e421406d824d05720fac3b6908b020a0c8c009c0a70025081e4de81a1136a043c4c341af8be6258c4ac85bf230e3dfc15c87631e561b942b9908a828703740248445087a002c0f08207116622a445d82b902060dcc24385bf05721db40d78f7f1e56050c3ac86cb24aa0abc12882230a46198a103c207034203641c184a902062442103c207123246d446b4207a242248c4708793049a040c380904b24a9037621e844501ba22f448d80d9224224e20a5c2dd0dbe1b847c89089192103764b28445087a002c4db886b01ba280c4c340dd821e03740d0410fa00e1e4a06ed10d2241004e15581630025012621e844500160acc0248863087a2b2406e9159175d03762228bc480930acc0f088ab11e6218c2f990e90b7e23ac47488d102060f6c06c83f919321c043848f290e1a412c34386bd08c2118c9468f9718f6097c161839b006e026c0cf400b8566002c02480dd0922052c0c784310c16184408788f50be643a434a8f75214a0b7a0c7c6110c1612ba0a5c0dd031e10c43058611021e497c07f800b0296081c0d78deb09520e0a103c14b031e10c40058206848f21d442e84a910c1081e87581afa14a22f20a5c0490c16184406e810f031e110c92f84910566002c1f4814b035e17547ed82a501c612dc10287f1026a0a3427c81a11cbd06be07182cf053e285c72c81a1923221cc06c88ba831f182c3088d0701b9043e21e8c3d198d0376159804900160fa430880dd0b7a1754167810f035e06842f98247031e106c1038449240e259a224c4ed2149081e2f985b7059e3edc10380e11069106e2db90a50872106c10382bd05722a4a20dc0e112b5063e0d082b30016012406e85d5021e06bc2db85bd031e42945538a9508620b0439d8cc9090232520c7c5f307d218440c7920715f9091e0d082b30016012406e85d5021e06bc2de824703420acc005804901ba17540d785d10835091e30885f307d2063c9038b0483430acc005804901ba175408781af0b7a068457a818f1719068606e85d5056618441f4800b0092043c0d78e7b048d063e2fc824d031e06821c7d2511571091e2db82cf048e25941038ac8848f0e3c5ac824716310e3e2db82cf040e26244bd82478bf2481a103d155053e34720d7c1af139e30a457d8bc5172a2d2c0a385bb071d06be4958a170be60b3c0d7820711e617cc8aa848e840f258c8aa8ac6835f0a7c68d410f81ba17542e885bd00920acc0058207021e43a412381af09f613a422444fb9332123e4c3848f12f111262f98449086a3172224c4fb131d06be2f986110d461da436f904b089213a439d8481191a03fc0d7928d18ba10d45a744e98be6285c7138c5c889317cc35186df22aa108450b8e270d01091e2f990e90892091c8aa8a171c4e4292123c963048e10d44af4449958e429421a8abe840f0acc005804901ba16f42e885d5021e081c579841b95e22ac470f8a9e840f03742ea82b30092002c2de85d1021e17cc912820713061e245ba420781ba175491282b30092002c2de85d1021e17cc1038789138a27044b98d791289081e06e85d50566012400585bd0ba2043c6058c07166235e451a410f821e2bd44e38b8d181a48942fc8788821f052c874810f0bf22e2455c410f821e266c56487a5175d043e087896522ce26da087c14718ba1d6c21a881281bb0acc005810f01ba081a1e4c1bf0bb5081e1038deb0791081e55c8ae90bf21d8206ec10f0c220fa406e846b09020124159800b040e106c21892a1125a16dc92d8d048837332406888bd079344c4471438f8bf20adc3ad42078902)) (q (ReplayFast.packedGroup 6 0x3e4435f904b0ec61b7c8e483af0a02320a0cfc0130c161844024843104ee02040cf82510b86081c11d8ab904964144070850d16c908ee2578481057a3e54826877b1f2214340708f731551081e04080130c161844024843104ee0acc0ae819f04a2002c30790e90476038c1034251972a2adc88d8f7302821acc2598f29242908ee2e18c1f057a0e3c4098b8504960f6c7b990510d661aec27f86350dee12ec89283fa840f09dc0cf82b302ba0b3c14e8e58833f020402482770026002c60f80d1198e067c87482bd0b8e08ec103861d0e521dec3c086a30dca15f49084207857a081c240901f0aee4132103c4310c22182c259820702821d6a11dcab704a2261a103c4310c22182c2598141028b15bc645401384ee0574040804900160acc009814501a2331c10341458092182c3088431095e02040ae82b30016012413b801315262c2c5818611161a307c3078481028a35a418687591f22432c11d430d961a16fc3da89f28477120454985bb0e1e1a8c22d8521161105163bd877d1f221c0c844825d04c242442ce818109fe13746cb8321160e0fec2838b0101c22bfa082c57d05b5004e60f8105057208ec2408145002633d44bc8b3d02060e8492e40138572051424f80d1198e004a0a2ca9d12ae09a455140138026036420d8b3502360512009c24d21d20ae44b887bb12f225bc2df8d4907b6035406d877b0efa1e0438a8f910d961c3c372825b08b648ec845830d002508ee15c860b0c2210c460f84b3028208ec0688cc721d2229c20d8979062a16fc904856f0eb5106e06c8b2f02064a4211dc2b91c362a744ab8aa302063e5c2db85bf0cfa08ec794904b0c3a330429188b8820b2cfc4bd8aa5020a040c12690810d66412c00682ac820b034466381048587093c7c886cb04ba4a9c0688103198e0b0a13bc15d056609da1d8c5391c390e8636886d30dfe1e048a1845c86e708e484543238afa413218ac2dd21664242161cc0501b22bba157c2b91c360b7436f86dd0cfe3ca47ca81af95da3e5c4b1418f8afa41420aec15d01020124218800b0c22182c0d782c3031e37ac257848110ea249448d82af1179063e0058049010205740d782c3062a06840c7848105723e543c086e5211641342be872e831f0124218818e862b0574040800b009206bc21886110c16482c15c8315057242043598f911e521b7c310908b0ae647d2161c5d508620f846178cc701a2037c05e842f09020b0c19185bb19ea248c1b988730206107a1b9c53f021a2432191c2b9062b22ec42e826911650b0e45e8431198e0344308860b21021aec3428875124a3e5c0a084b8835f012421886110c0a06bc6178cc70586081600e80de835f002c3058611009210c4257848102ba06bc45e8deb10ea2494157891a835f182c3088049086212bc24090f502ba020428a82b9035e07f442c8879111649ec7c2902083fb0ae411c901d21160c7445b81f79f461b7a0d7c915203a22120aec8e311520204305815d0c0a1844024843121ea1e5c1618247095e1254071860f040a07dc0fe832309720ec40a083730b7617cc0d783150d523e045058a090dee16746ba83fa86e714542b5432380163da218ac5bb0be640ac0d7876e858743d42ea83e1185e331c82492cb085e05dc1b384951b4a3d6a102c60b0092184410285bb0be6182c0ae90f5009210c41598611095e12e424b849502a648cc05680b10416060413086bd058606bc2fe42c38baa038c3a692992091081621884af092a15a20aec15d1036081429c8816840b02ac88c881e835f15fc2b88e56833b16c4884415d96de012421886110c16057424b80fb09664a1465d415d8baa18140ae83e1185e331c0bb80df1b4a02f4102863682bb182c30882b3009210c425784950016181430781e101c6091c6ae84b9212a029491980ad016239640028e4f043600b40ae8c4b1cb9020630282b30586067418a83230c1618440058049086206bc66380d1185e020412e86b30d7a412c3b183a108360dcc4cc441b84ba1af43b186bb0d0a1acc386909113362edc7cb8103028212cc240845d0b2241421d0cb5921222d5a191c249049609341d04081862a067416182b30c0a0c8c040824904960e867f28afc81030b0c66380d1033a020412e4373976a2f14081928d142e2f8406f43238586331c068819d210202063598f29015613fc18a860b0c0a1844159804908620b0c0d79049198e30bc307908d09ae0ccc01482010ce62f841528791095e06ac2408d6701010c5626182c3009210c482483150c220acc0058cc7185e0c8c2d183e101c2310405e8fa48647017c04880ab0f82201c411882f104e20ac2b681030aba132c747431b8a723e020cec2b30c0a18440248431058606bc5638ac9033a14340708aba833b06740868abc835f41246638c2f07c217340d790f48587012421882c3031d0b7e08180d917250b5684691da8587002c159848111d623a443188d107b6040c22e87111eea49ec45542af82060f6c8ef9080853f040c1ed8f7d254d09a6081837284a303645bd42079526259c06c8b00833f2ae44c480d916f90416552897b01b22cda042cbb715922ebc349810e809304146638c2f01be030402490490c22181430584af092a0214619814b89ce1e42042c2b303c2002c0248105198e081c3058611029630bc06f84af092a) (ReplayFast.packedGroup 6 0x6748998fdc82930ac40cf814908bd0376159808501ba23a20cfc527175505262418bae81bb0acc005808501b226441ed80131c1a012412685f90c1e03740c0814909fe177c3ac8703210a0c8404184c3132e3b744ca414989ba365c26b8321132a12ec2e0859e81bb0acc04280d90026383402483eb133502160a480d90026184406880852402012400685b7033e350c3ac80dd04a22cc206ec60f010a01242fc800b0c220344900819f1c2a06040d781490b6e350c3ac80d925e603740818bff0b820f24519419f82920364009861101a202149008049001a067c0c086790d7a3e443b186df03a209442108dea84a3004c41d8a3502ca301c11dc5c10a12176a0e8c0d9166227ec0dac1472055067e3078085033e06be28b8d96833f052406c80d1010a1844900819f0a7228e42848c0e833f184490080130a7228e429c819f0dc242242ed85c1181d067e8158539028e30220b2c517035d052606880130c2205242188cb102ca271c21a89b682cb034430884311962012400582b902ca10d42788943033e120c4d8419f8572352482687810dca06fc84541658b7e012415c8013010a093400685b712e61f2c4a28165212213fc28481af138105962fc87590eae1b2c3518f290556187429189c28293012412685f90b6e004c00581e10292067c4e382b90b7e1db466a8c971e56121c1f587590ec61b2c35184550dca0aac0b2851f2116085c0538662833f002c009804902920214006815d0faa25ec0cf85df1efe13fc2e089cb035f1814307908d1f6a130c85d419f8092002c009814902ba17e42db87590ec61a8c37290fd00260acc9504149849a1f1c4dc89bf05721db466a8c97090a12a40a487590ec602e408486cb0dca402c15592cf211505762418cd4828b144c4a240dd8bf24bcc70a85fd18ea08ac0c086870392082c0328c58810b03442eb80130c2202142188cb11d7502160a280dd009209342fc800d01a2002c308860510d6217c432808510d2057418e84c310b23c9c2898759223a1c0c0c090850642020a0aec3db0a0e3b7443840858f0a0f842099257206e0d0c4338da51ea621bc0428870828b034400680490bf2037406c800b028a051c159801302ae175c308860502ba067c26182a51d3a11441f092570f2243c46368e811afa040c02e8ec91191067e0688313206e0f44484415d8eda03447cc87630dca0f4448790370c91051630886050f3a23e44619257206e0f8420988f7068636947a988fd010a23fa06ec0490026002c48e886d020612a449640818a723c52024c00b0c2201240688081196210fc0a283e101ba104a0a2c5f711b10376469850d1e2a14fc19e88d48103002c0408aaf0bee004c55880490b6e185434a908907aa0f5c7f68aab1552449c55940818092002c04080d9130217dc49e850f1e2a14e44c240858a7645e2040c2b311a201244bf801316ea051c505850f20f240aa024c0d10c2210c4658801300920e0c5564049886a260c06c8ab0801b0124430861105660124468826301a2004c12388db1962051c218800d21ed01262e185b70026002c15985f90092020470680dd06a6461c7bf92e30a7e1d64381808501a6036406b8ac10fde2af41ed9085224e14bc18484c11589037615980130092020470685c325c6021406c8ac307ae2aea042c2b3132d0206009800b056601242fc85c301a218440ae91870a7e02141f080dd010102161318ba7174a263c0a2808482bb184415985b7086232c40ae8759258228620aec6a30a722eaa0a2d22f090609a206ec5c31efe1d64365826301ba003495340dd820623aa040c98f197a2632024c24f0b86078415b80491e4a380c3ac875721e61b2c35f86691e4609c481a821f02ce4b8c0e94049856e093c2fc85c301a216dc009861103c210c465880491f221b2c3518f23254e020464582dd1e5a1b8436e8fe70d8619a41389035043e059c0e985250c6a0fcc06e81b522ca22c206ec00b1286040c5194081856e012436592a70bae046c7484049856e093c2fc85c30b6e1b0436f8759075e09c413982db0bb614042be88311905004e0058049010209dc60f8013033e03740688cc721d204140ae8431056e0c34308860b0d4605140a084b309020c8c80f41458b860adc0a2920882bb0344663810502ba34fc4db415d983e034466390e902ba0adc12782c301b21b0436f8759075e28f20aec2b708621844305815d12ca2bbc5748103053e4a9c24086cb09661b7c89d415d8b860adc218849f061a1b2c79192a702ba257c4b083db0d460aa429288b882bb170c081811b241207445878f2c820b034466381a081bb004c040819f056e093c3058611009210c40ae82770016041406e825d0d663e4479486bf20961b7c79192a70d4e1ac42e38e1b2456310c920908b0786088c83d40dd95f62bb44b181030e461b4436986850f0206bc06e8c42820b004c040819f0016182c30880490862307c13b85b7040e0944082823b0282482c157423b8b860adc1278431096612046a4877d0f02422436186e5075e140411d430d8c22182c36f877b05ba03746a44105856e25945778103254e1b4c36585fd0dbe0412128c5c3056e322c2ed81410eb21d5c25986cb1e5212049538d4912ca040c577423b849e1dec3be86cb0d8609c46418272840f170c15b824f0ea6097482886b30d7a))) (q (q (ReplayFast.packedGroup 6 0xe4067812502ca051c0819291123505960a382df01b2051c0ab80e31c4603640a3887d11ba338446984330a1622fc86b4125821e182c30880850296216443081fd10e9033e005886b0c161844042814b0016244401c810f0016004c042815d056603640a3860b0c22052c0ab80e31c46033c09284331c521794716891f0a16221a092c0d9028e2d7c70d8bd48073002c0098085021e05740f0891d0c1618440a588db10da244c08183db01b20b7c93d86b30d761c3482586850dee315422e925d18f60fec1df839900720e1424687190c99043e0ae8085001a004c00582b30c22182c307810f16a62ec44c98bbb0206052c5d38ce124f603641ed86b30d761c3434286f718aa31ec1fd836d00ca0c841d981a2821f043c00582b311d5043e30882b3001a043c0928bad01c20f5c5cd41258c1618441598085021e052c474410f80260acc0ae860b021e0494468816519c209b20b2c10305be49ec25191ff0d6504961f8800d0026002c1598b571332040c0b28d1f024a1c42087c2b302ba2344885810e83a33de43c9415d856622ac042801302ba21720a5c14b0ff105760ae8878833f22b445a84331161057611c815c829747e48c6814b02ee0d9c921415d915222d445b814705c21b7479492211179052e2e683e10882067a08bc1171fba0094899409b88820432042c00d0026002c04d814b15e62bb4042848315f50216006809b02962adc042800b15da040c1598ac700262bcc0a3815d06b633f20aecab7158e0ae457d414b80260034005809b010a0acc307814b16ae2ed4081815d1bde2eb40b28d1f0e223dd4382825f0f2606040d78b9682cb48a45e2415d8566003404d814b16ae02140058bb50206004c5dd85d1178a059429f8ba302ba40da0b2c2b316ae17e42dd8c750d521da437f861b193614ac5e0414b810a002c006809b1246238408180131256051c0a2d2911271026e2e8860b028a07440b2808501360acc30886050c1608040a580d101b247e4474414b821e23a43cd91f9231a1fe40a58177008a03047fb80288403026c04281d102ca004c15982012102040c35986bb20961a1492e92a11f2d080604281650026184406880d923f2244c30880d123f2059404280d90c1614641eb88f883a3004c30588db0a320f5c469419fa59610ba0b2c60b0a3222b4009814987ae22d20a2c4310fbd037615b86c90b15026e00582b311d60acc009860b001602140ab860f123a221c0a38515211e1fe410080e3025e152a042c01310da182c0068085013614643e8816481370f5c4324085801a21cc30582b30ba225a2024c5c320a1003604d8049010a09342fc800d0026002c84086b30e1a412c0a280dd029244bc828859102f2040c7c08c6708c2149c61341498a1a026a06ed0810d7a1d8c06e414580920034042809b002605240a2912f138d0526024800d010a420435e87630136037621c91ae81370124042800d0016184404d80dd0292067c0708864833f42047c886df0d761a1421087b917aa184407041498092003404280dd21021aec342809b0016067c3dc8148833f0034024809b01ba454c042820721021af43b187c5133e25bc0b289b30476250a0a4d15321023e4436f89b10842301206ec00b0566026c0248085001a184406e80e111c903768a990810d66412c386824d0bf23e045d2898f0206052204dc049010a0934006801300160acc30881e101ba2e645d8899301c2040c5d383db033e2c4c84082df0d661aec386904b0d0a1bdc62a845d055a049c1fd83bf057e026c624419f8566004c0428825009200340b28bb90b82093415990510a12287206ec01300920214006800b21021af43b180dd033e040c5e88843040e2ce40b28c17047628fa0cfc049001a021484086bd0ec6004c4d087cb040e25cc0b289c10476251206ec049001a021484086b32096004c92e819f01ba271a0cfc049001a021484086b3209609342c5801300162f444218179167241440b291ce81bb0124006808521021acc825824d24ba1aec342870d0bf2004c3088f81024e01945ec80e101ba0e6c62a8c0c81bb0124006808521021acc825925d00261844070833f0c22183c19b83b4810b03740248013010a002c5bf85f7001a18440708b610a1a1c9c0c7c5b7208903760248013010a002c5bf85f7130600343078b7522422d7406e8517170e283c2e087271925037639385b70d2a3dd438282610fc206046554085801601240068085033e037421a8b7312fe17dc0a381d11602170c1259105031e3e020e8c19f010a003402480dd086a25fc0e88b770b82282c284823922010746042800d0092004c0cf80dd086a203c0b28b5c81bb44844bf814701b9067e0428049001a0acc8a98b4e833b0c3c921408585660214468415d89863442042c861009200340a3808501bb037417090cf0dbe164c80640dd8afe43aa042c61108720384469404990ba004c00582b3001a22a445988b51156040c86c86850dc6108445e400d801a021400580dd009204bc4b040dd810a003445840498026021445a80490bae0acc74a88ab02ba22f2006c6050c220acc005801301a20034042815724020f842099257206e0d0c06e8395033903769008a9f152e0f4454c4085801a034400582b30c22181404280dd07c2104c070925706861e6c460819d87c236947f28f531882) (ReplayFast.packedGroup 6 0x49f23e0cbe707a62f3a3c1c4cb0f063102284c50912051eee446887711160a1443e449b893610dc52b47b98c4e107a3dac53923511e967208d5f036638d23cec5410a7e298a3cdc1bb1d8d04fe09f8f148f07023c030808901223fbc3c1479780c21e0e055805d0f0504fe19a813e8f0b018402e80891cfd1e0e00485e30fb11dde4918375121901ae4a58a3100d627823b7c929124e1b5c4654203807e080a3b6c0d1206d1b5e96086d70c7d03760a380dc8ec30f54433475d8a8214fc4eb47538a8247823a8c5390e9b153428946a583ea12e213dc02904f602f421744f58d4a13d23a1c3b5007a01dc1d5808d22691cee110821f1db51cd619a911912651cbe86f8c730e4f17044994725a3ce4302391cf150e3f10e449642b7856e214c70b41fd83fa2fe2380c70110e51c5638a854f22210ade5c68bbd056e2d1238ad0ff18251c462f987508e1f15045404491a5ce0832166c49105991c1e409922f05720af458046a99e3e1aa2380c92b028e23ca20fc5fb083d1ba692192848b4f116c477448d8be612322afc5a70b66157a371c4290525125624a84b084bf097c7e046c18d8210ba34bc8c5032e24222c2c6970b091b865ed86dd8ace0652295cf190a563bba366c2c110e908ee11d866485b70b6c3c646c9832e21ba361cd751a3239a20d8cd5703623562360c0931fc11ade1eb83d314591ac6206860d09b51aa65e483d517ad13d647b83d511f508ee11d81b309e91a961eb83d3120d1a6623c8f608d2f0d7c1aa8d828d2721941e98866855b0ab48148d77036e3ad2156cec7055a3aa22c2cd8506ae3b7a12fc25f036e161212fcee504be3be2295c52b1e391a065188375148519fe0e585128cc714547dd44519882114232bc6d70bb519362df88bc8c9314fc5944635a4ba33a484046218976448a30ecb1b08722c9a30dc95501b229fa30ac0610c1f01747b645f9864a0c8a2f6d2130aad074e835833d25ca062c0e945a580c20174109459f897a15748f645918a7246fa2c5c5d70a3916166ce8da30a5636322bfc5f522f915de29c85568ab7156c466855b091e170c47885db0eae1d8c79486e5126e44dc90885732231156e247855b0a7215da2bec539223115de88c88ce8adf446459b455b891e14be2fa85390ab1149e4588435116914962db85238a722b92290c4c30f2102062fa80808a3f17d42ac44d9a2d221720a8c47302a1110e2618442899316ec95241c7813e071a0aec53902b9069626481a4826b04d47ee42738a3609ca1f2c4c509b10cbe1f2832e8a3316ec6a145138bea3992053c0a72385113e2fd844e878f028c88a43898bf23852121c8e9086e2392074c2430712024c07483c68a1310dc48d4507a05a3c5227ec54f0e8a1dec67185828407080c67944fb81b2321c3c444f59bbe37346ed8e7c89e317e42fa8a12891b17d49098435184d05460a8848c89db17cc2fa8b4888ab115410644e981b23e0a273c0ad0421126e24d8a6b0a7629b224dc53d0a862f1a237c54914dd11a61f0847508d211bc201849b0fe10016071800489b30cc497444c1815e07b2259c53f09e912be1f6845c87df0ccc1f744a9a29230fa24bc5390a7e2fd2247c50f092e123a251cd0b2462136224bc34b0a1a2202231c02708c5124e26c84dd0b5e3dc216ac54705a9123e280888a88c7009400d8fb30a8e118a171c2e310990fbe261834307dd123624984b4890f117406f43fb87f6021a09ec7db087e11d409e842e890b361c29e90ac88c702ac27f832d1882135209ec13d23d511762ea927088b721bc0a3892688ab455c10844519b4a3f92226c5d507c2103a224c5b123d2135a221c4c5019d10ae7e1836a8843036430c441f88e6184a20dd26d21310f1e85883c704870f8c23a824288270f8421f8410881f16d4301840e880717ec1f185b487f704643eb43ef87ce3b221f5c00b04250f2621b88ac876719e4678908a875f15f42b7919e873712041cd43a1887a41221cdc479087a12ba18cc3191eb5054e046809302a50e661cc8397072637f21cccf07073e37fa1c7c1cb0a9a02cc3a183ee822b0454106431b84960c6a1c2c86501b222b21c1c3231e290d762a4913e86b7185c3ae433f886a3c5219ac5c10aad0c8e2fa85f317bd0c4e26585b4861b07d406f80e301860cd20d2c1a509f90c2629f8f1485bf38f46ad81b31c610b7623a8cc485b735040908d4a858714042e085390a9a24ba024c24b00910afe23c80e0856311e425742af897e1302156c1bd1b090aae2e085c313fd0aa61eb83d516b50a7e127824d153d0976615825d0b2e167466542778a360ce422685e70c0e182466f42738b4616942268ca084db489c2018a4482db131c0b684d684d30e5c294423b8476383a12fc52b1de9094602f90e684773764090811b1b95081e035800484030804658860d1b2d08061a285451b2d07f62a78bfc83a70f9c20941c7806a047c68641a38c4645aa0b2c3a7189905762e08d128297059c10f81d2828b146c2f64125a14a0d7488c410f80c23d3a067d2431e9502161f4842e80731a9434c4013a142071a006ceab0b5e32ba005c00d007221cc009800d007224ac006803911c200e4006800b124605740878103028e00340a28039821e0574042801305661844305814b0072033c092816511ae182c1598013010a057408786110296)) (q (ReplayFast.packedGroup 6 0x29e4247857f066a24ca0bec083098e077a074c40301d208f42eb8547227a3134159808102fa13d4201822b091e4864284853923c503a620184f5086202042eb840105621ea47e780e9092511761f0833308ba126a249c5d507c230e40ea91eb01f2124c26186d7069a1ac41a18028892714741a883330925126e1a1833308a10ac6200840308f2189c27a84311bc607541588d210971100e24d80810bae1a4c2a382b3041a085430e8d9700c2130c2e98f3d21e20ccc6268da5011a100c33087388d27126c27a84310102175c34987a907c21a643aec4c30eba1ac234cc3e1090e1474306849309ae49ac1a1845d0f051a4e040849b198e30bc1d0864901be00743ae449b8802151c159821509ea123c2eb8ebb243214243138539249a29ec89e440189ea126c24791190a1105f62a38213080214740be42c389660b0c58a45ed8b821dbc5fb44f58d3202043c884c3101e08f40418c4d09ea10062a382b30426018426180830ba643c41998da5079e43442019249023234cc20085ec89eb203c2a3848f09ea0acc3dc8c1f1e2a12cc58a833f0d251e4634c85d7101e151c159823d227a1474626817d04251dbe1ea8c248ebb0d0c19985d30986369420191950caa0fbc7e786d68d33020434c84c3101e151c159820d042a020c7c58c4d0082023425a8333236e369439cc9d50f220ddc8088086896b474c0ef4417896a105c25c46d784a6254235bc34d00511a662eb880f0c3b151c159861d0419121e1f08cb12516121a324ccc7185e0f8421e848782ee121a30ec51d211a077a2f6c2e505f20a3a2bfd09122321d6452b8a530f3a1d747c8927b246e216a2bbc5390a7e2db228fc33910490cfe06c82c39f0e434c2ec42ab8b2a3c52040c081091e0b0c19f82ab09da107c2ad848f0a3e15bc4f28a991172123c2b7857714a24a0c55245778566151c3dc8a9d06ea15dc39c8aa08aef151c0d783d3152d15be06c818e8a3f13b420f848f0b6e25dc4ab896d1276147c4a686950aae06148ba451f8ab60acc2a387b912e20dd428f873912e9147e2a381af07a625aa19fc2c3083e020419f8b3107aa2c8a20fc5390c910cfe20f82c3091e147c54f8af9067d147e06c915b031e17d45a1441f858625b41ea89728587020424785b70b86176c84482c30966484c34a42c3891e170c2ed87591f220b0c94785770586123c2e185db0eb23e4494790890b6e107c8c48948883f0b0c24785c30bb61d647c8928f0ab615bc3139089049616dc8d2851f12aa0acc2a3841f1e8a26ea28fc48f0a3d15be24785c3010215bc25985ec8adf123c2e185db0eb23e44161928f0ade15de29c853f135515be161848f0b86176c3ac8f91251e1d7c375824b0ade25044d389ab234a18fc4a789a90a8e06bc1eb899c8adf0b0c24785c30bb61d647c8928f211216dc8c483d513850b0e45c8539091e170c57c855685572c8c29f856e8103187419c88250d32123c04087d107aa2312040c5c30556187419c80810862336c24785db0eb23e442bb82c30b86176c3ac8f91233629e454185568aef170c19c843119b6123c45c8aeb0aed0aae04084310c3a0ce44128699091e0aac2ed87590faa201c4178f910672123c41182c3810616bc8c240818c3a0ce44128699091e175c2bf80830b5e16a42d1929b1056209c11585df0eb21b5c16186b701020f5459446b78d6e2c9a161caa1058622e236bc76f106a1b5c1ea8908906b0f544854831810222e2415c699091e177c3ac87d5100e20ac417c9f909922802415c48f0d32177c3ac87d5100e1f7c539888c900f0f544f4457f891e201c2bf48258a2e2b622bfca790b6e177c3ac88250afe20ac52f84c914b515fe528857f117120964e9857f1401201e30e83390d32123c2e185d90eb2208c2e185d90eb229e4412880710560f5444d482785423aca412c5b7104a20ac54384c914ed209656b92a51171208e7c885c314f216dc4118f730aae03442fb85f5104d1f564f6883514591f462db8b27105e2d0c3ea85da8d6f13245a1461d8d32123c41886b70c3a0f5429f911916891ade4188431104a1a6435b87e1091e170c2ed87591f2216dc7b980d119921f4235bc6b70a7e170c1e98323192520c634c883110762c9c1eb8b1a907720c4412883b109a0f5c421484d87ae14e45e3483b8b8620c434c92e317dd20c62478699109a20ec418484d8a7e20941e988438646452a3eac53b0fa920965658824907714fc1e88382904b1a6484d46b78d32123c35b8323144a14fc41248358992291a418c3d3163920be2e085c3168120ae0c28c2c900f294c403482785ba2902412cf150ab227f421c89f690472be44e8907713d11f6606f8cc68faf151c10a469988f203842eb82a108f2156c3138699056605ac66846998d32156c3138431091e1f5c074c0e919911f5e53c8c1f0fb21f5a409d11911211a662ad880f0566151c34c87b9249216a40438083151e31341b8866d0429203e53c848f0a0d201e57c8f1481d305dc07447e18a7214fc5e3843917dd1f7e29c853f12151f5e3ef85b70d4615643bd87d716591f7e2ac8b288fb3307c2db87d90ab21a8c3bd83d30fae2c823ecc55907a62c7a3ebc39b23651f5657287588fa32fa435147c18b6e1a8c86f85f517f5089e113909e87ef0fdc52b90df0f81045669d81148f97077c24847c58a7e) (q (ReplayFast.packedGroup 6 0x2c4487943858af23b621b1c3571afd0d66046884686830d641b18ecf0663033476b40bf823a3a2405f907c813b35cc04e81e10563079475381d91d81099e6308d7e844f31a42698eb2834f05b40d341879226051c43440a38d12028c2538239029d05861c288f88063151c84680211b2e4b142838031063a42b42fa800b0c2606a41d382130392159c273853901660654378813b0d3d03ce0ca929f0bc500c628380e31d9612ec96285471b2e423401080310566184c0d483a704260724079813b111a408c11340f38dc2144471d8d650366391a018c54700423b2c6cb92c50a0e038c19085a30b5e099c13182b10bce10c407985471b2e423471d8d65066238ec6b2803103c206a47238161030e1a447ff880303be3932198c1b31346391a079c3310a2214143988bcd16c603cc5674331827613c4198838b068228dc2818a26871724fc2818946868303cc1fe90f911710cc6503850314210ac63c292c506823b2c2d785471b2e0f948468021054a0ac2133c0e325360a6c2ad8d4d0bd228544f78a4d1476252c39c853909f5089e29c851282bb12f43a8403783420c740ae90ac804316a40108ecb006e42e41bb85810c5d00de2fd8f6907f500863018547004200dc26981fb076900de01090d10c0a17ec2d685a90b4216ac1c8854703c2180419b83310cba197c13382150c62046401b912b044e0e02133c1f906ee15e484e8380804316a482c86050bf6151c133821319ee1774010811884cf180c2a384d3076a151c30184d307560e2c1338380871742e41c5425d8b7209720e9c47d03a5180626d86010b690e1e23383868f07006460d476f80b22ad23aec4e7034237ac242848f23411ce6126824f13c9172e2e591aa8e6b15048f2472f8bfa45cc2ab472982ae388a393c505046a065c968919a84cb0b0413241ef846607ba391c48f2231187e29c848f23c507be0c281ef0c3e48da388c6e50d7a1b4c31a46d78316062401442918be637ac643417d8b4616c40be82908d93171438846b1814201420dccd950372070c0dd8ec4837336440dc8d808d5f02b48ab41918c0e064234cc60b0c0e090461a8c4e8d27145476540dd910e21f406e810310b1192624782428c3b08e41d9422f8a7208bc29645f9891e176a2f6c885086a22222a9c3b90726154a2e9c2350472225a2bfc92d124e4074476456f8d5e27d22aec6c910bd15660dc8d928a3f151479940dd90f621fc43e885901ba2222283c33d258904fe835813e8607182418144f5891e1ca2273cdeb0aaa0c7226cc567070112d625a832c85ff151c93b42fd85fa0bfa262c5af0b521314158c5d51b4a0ac401444b583520fda259c54703160d0c89e44af8a8e131c0c484da87cf16bc87883e688ab139c22a44958bf611dc1ae448782ae121c24a43f78baa0fda24cc255220d081e21e810c80fb228c48680e3034201f41038872892f15046e991e4892b159c2dc871519a5121e2dc85bb09b22afa23ac5b90b762b4a17ec2c505f9106e8eb89288803173c20d828c87ef0954937432f82ee0cba117c36d045d0fbe2aa87108423018402e82108793168430943838ab22cda19ac955067e29fa0f4c1e924ed0c362f9869486130f2445842ab804a12ba0a8c62702a109ce1398276847b17ec7b48ff1010e0f2c85b85ff0c06329a09ec3e1027900f601e830c831f094c24c417da5760a5a074c437067d020e81686a28103175c04080e9027e05f40c784c321e2020c19987851b4a48f4290418f827e130c0be80830a8e06bc00591d324ee010425a849082fb04fc0be851f01d2123c040813f02fa29e44078431047a307c12083e10eba1ea466380d12232063c3ff423d8bf61e841f18cdb16a20fba0bec13f069603a42478a79047a29e40be85df0eb21c0c15583f6858714fc53e42b181f218da147c01f1ead090e2df8556847b4864121850915be486a0f4c03d0f9504fe19a81e9027e020424785b7047a0a3c61d89db01a2307c0c786a30eb2471a147c431091e1ea4243860308ea117460f8cb701a244643918400847b02042ea813f07c20cd40f4843101d2175c24784970b82176c3ab8f290fc20ce435885b1098e06a415282b1051d07a6184813f05860cd407485d7091e177c3ac8567087e1f0424b8157054a07a4788823d1d390c2609f82c3091e276c60f830885870cd424782c30bbe1d643e0853923ba2fba161c335091e14fc1c1849505861cba24ac5f30e5d0cd609f847901c20cd409f4401831e2b4219ac64901010b0e2fa83d1184d0ac615a8400827f123c3ef813e847b1574680413f847a04fc2c685970bea22e48559050847b12a460f85570b7e17044e58af70ade30420becf150b1a17643ac8c730f8217e4909415382a61252074c17d01d20b0c19c84b308622094158848f066a151c041823d0b5e131c20881ed079d0cd619a87590bb642442f6417d858603a419c8825091e05f43ac84b98bb6424439344b381d20b0c24783390bbe1d640be880f091b151c041823d098e0f3c0f68c3a82fb03a41618339066a151c159817d04190cd681685b708050b0e074834b05620b0c246848f06690b0e158848f0a0e12cc58a82c322b21d8487144938aaa2732201ca790d45100624b85390a7e348c5fd42b181d20afc158834b01d10ac624782b10a8e0acc3dc8c1f066b1f7c39a42b1a05a) (ReplayFast.packedGroup 6 0x497c8588c8d068a1834023908f01021aa2077c41d06be3b4a05ac0031c7e047c05c86410202042204ed0f31ce901b61c88397068a01046f64051815600042ba820f1db1003e0018e3f026204dc7498e8902360532003d2d70ac6154a001c003001e0e8407140038006102c05a9230800735fc0038ded016a0c3c036800f00060e441cb8ed100c60f147b580511db215d476b83670599014600080cd1dae1604761809502a230d2001c06d1da60d7c630864b0d6a191c34686430c9e0264007849f07b20eec1dc8ed51da241bc031809d1d123b0c51480031d25001e0368ed30002405c0f683a507223b441dc8d7f014a0d7c09586fd0df6414c22c8c6f009601447538007217207ec1be8d67019a097a05ac0b5017a39d408e8ded01de19c435a8d7f025700040f6806d1da6003c24f80a506be03c2019c35306ce35fc76b80a501e21bf482980510066487a08ec0bd1cea02d40368ed301de3d743238d7f06be3182036c06d001d042e96b8d7e81e30e441d282b107b1032e6bf835f07f9030e5d98d7e8183318404c8b90817f107476a4033a1723532007c0e3001e3b4c01983e511f6003c7698001094e12847498ed5014f04c40aa40979daa128447d4033814e003c50d835307e200041b38d7f1d9e336c01992d71ed607b43218ed107321aac04b40a7801e0ce41b5400f887e003c22080a6801f1024767836307e235fc01992d70c82190c52586ab064e003c21280ef1ce9029e2048ecf086203441ce8d7f06ae22b4875890081474b5c1c98307204a190a04bc307064d01c607180df01861032036c43d01c5000e1de83bb1db2362476a400186b2000476a80031d26129409c4003817e02340458c53016237b4761800303c20794760817b03b9000e0368651011602346298ded1afe00b4001809709ee09a40388ecf1da20e447fc406d8116023462982171bd9000e00080bf0b66114c001806d1d1211ac306861108ee028c6f6811d023e3a4c71f80b11d86029c02180451d663a9c10a8ecf03d60e7c4eb40a7817e114c001806d1d12028c6f6811f1c7e030400090b101cd028e00080bf08a601b48588e89000602b4749811b1c7e03046b8406d817e022c3f8400380023b541dd8143012e000c6f680a71d2602c46bf8ec30196128476984251cea01b495c80a31d1101b601680550cee402c82986530596317c116806c814702c47618d7f0286028c39640cb812e050c0008ed50776000c6f680a71d2635fc0588ec3091200b438e871b20a6193c62f823500d9029e0008ed50776025c25284890daa1a3c0a6400380023b540568e93094a02bc7618d7f012e02340a6868b20a64b5c00185791d9e30cc2758ed8814707840f280a6800302fc0008ecf1afe4b5c320864b14961b9c35a841d085a3b4c73a8fe71d1243cc0658e3f01463a4c095845308ce0dec76840a3894e154c8378ed0800300041de83b91db23b44066842d1cea3b5c046808901463a4c690838a814f41b476040a38006190452580ef1fce02d48378e88800735fc0a18c610d6237b40578d668003000420e8ed28003000405f8d7f0006028c73a400382163a4c25382b50286025c6758ced000619c48138f5d0d6a1a2c32383d9029e1f14358400382163a4c0a1809701e203bc1318003059e0b5c053410b817e050c046808b18a637b463086411496042c73a8fe719723a22085c0bf01470a1c0638b8e800302340448ecd000237b40518e931a423b0c10d8d7f005a3b0c02a8143012e089c08540a39d9a35fc0008ded00aa050c04b802d083a3b4c25380a7026619043238a4b0dde1a3415d8a2901e23a2425b8e748003050c04b80af015a35fc7618e9305b21074769862d014e000405140a7894e4152051c0a7014502fe1ac82750112023409a80bf1d2634847618d7f02860a2c6b942b187723b4213ac39104ea04d205fcd7f005a0ac476981350286129c09986430c8e192c327868d0d6a28a474483191d9e02fc1c8839705dd02fe0a1809701163f1c03783d91c7e0ee405f43199afe0ac4769802d028604cc32586b50c86193c253813501160e7c4ec85531f8e0ed213ac3971da20e7c13a8ece85df4ad476842b1883a04d60468cef1daa04d425284a11d263b4c0588ec305620da4211841906310ac62c08ed6851707840f582b0827335fc1dd8143012e023414586fd0e3a0f641c88397073e3b4476781391ff10a2e0a1905318c104d609a8358842f414c10b8d7e826b3b541c28d7f026a3b441dd8143012e085c320864b0e321ad414542178286318209ac3bb02860cc437e86fb20a61bb422c81351d8602bc1338dec826b050c10d821d042e3b3476c82ef1bda04d476780cd09de35fa09ac37b08a6115c09a8e8889df31a462f42ef9d8235fc2778ed705de435475344ef9db2050c0668ecf00660e4c18383288663050c04b83d9072e0e4c6f68ecf015e3b0c10e8330870b0e141accded015e0d6476143fd884a3b4a1acc5790b023b641ac8ed6866316041988ed8870b3b5402a83bb0286025c37785510df2114c1ec8391072e0e120a1c1431da60f961af8d7e876b38fc05fc0bf1da1050e0a18ed706c235fa1c5c5811d850e167b58ed0828702344238097011a33bc20e8ed506c63b3c619814309de109473a83851d8602bc0588ded1d2612941c58e3f0812489c918438b8242))))) (q (q (q (ReplayFast.packedGroup 6 0x104248404b9fae293451886810a9a1bcc296404180ca3f5c0e481f90bc6293451880b30e7a1bd41d1836d0d0200ee1ea8c3f149100d62a3908d00163b2c26181a9010212ec7eb8213039200d451d85b9149a1d34498403580721b72004c06100ba00242a383ea801302ac02e80611bc600243f4402f80161f5a003ca790d3e1bc40af8497149a1a047d44003888e159430485cd0006001c0428c8d005e2982019cd850ab236a2017c0030aca182400385cd088e021464680c5089e3d8c13e8bdd098e00d2003c0030aca182c30385cd0c4a111c7b18007056a00cc21792851e960fb426b84d5005e0cec14d8fd3052d00ce01984290aca182c2ff86070c4a17342238f63050603e413e85b5098e00ec03080150112183c11f818d0f2d00ee2638447006b0cb41b54007806a1594312800721ea055c001834b088e159431290f51d3e15fa01ac5650c4a001c223860706963da400190f50b9a09dc7b1860b0c120b3c140827f1dce038c2178f4b07da00bc4ef824108560b6c3b0857e80671594312844705363d8a017c61505a9001e2b28625183e0d2c87a85cd04ee00bc2e682770276000c2238f630aca1894167828118c610bc7a583ed05aa001a017c5670fea055c0718ea309ce3892001c5650c4a111c7b180030c0e17342ff860b068e109c1b5833b099e16d48f4829b001f18546d24003884e10b4240834b0692111c7b185650c16182430385cd04ee189487a84dd000634241bf85b1001e3d9485b8c4d0d3206a414b85e301b9003e18f80ff205a0a6c243800f022a29e471584030ed21b7c36c87bb0ba60b849508d0108b6153c364400fa15e0a5a003c8771a2e21fa001c4c71a1100060198ecf00763b4400083971bda01041c880c0800335fc0008353000638fc01780331d9e0294025864b0d6a00ec76883b906ce3b5c0038ed3001e3a4c1ec84a11daa04c40374033800e3b4c0008353000638fc6bf802f00763b441fa80a2800f00041a98d7f00763b441b28ecf014a0e4c1839030800335fc0008ecf06ae00047678d7f000e02747ae864725ad001e0008ecf000638fc7698cb7013d00060018e3f1afe003c749803b1da2016c0008033019a3b641e080a5000e109473a809d016e19a48138d03060a1dbc327821d1d9a3b0476182ed047e07840fc82691bd9001e0038d7f1da60d7c04b8007001e3a4c00080a6800f00d4019803b000e13447a64007806a11ec01d8ed10066033476c83c10082127c6bf800f1d2633bc8b7800700160d7c66884ad1da500d601980cd1db20c3c01d8ed10006331c3f1806d09a602040fe40339dae003c74980331cea04b402840339afe3b5c1b080031c7e00bc052804b0c82292c8794007801e3a4c01d8ed1000638fc01780a5000e012c767864b0d6a0f641c8839714f637b2007c00f094a02a401d8ed1077e016c0018e3f00661de408d8e89015200ec768800f077e016c0018e3f096e35b473a4033806a37b40508ecf008200cc02e800f0902000c0008cef016a39d40618ed9043a02fc76140c3861e1dc406683cd0ba213cc04a8425085216d46ea80f7040205c412b40b5801e12940548001016a3b0c06190270d1631aa061c00321e638fa05fc0351bda02847678041000233bc11482231d9a3b0469381f907520e9c1728244816b000c71f80b7001e129405482312146053a050c00f094a00ec0508ed08067003c252803b1da200cc76780a1800e35fa019c0351bda003c252800100663132007c03b1da20ee405f8ed301963b6400783411afd003e0658ed9016a3b3405f8ed31daa00ec768805b000638fc0008d7f005e028409980c30c8e0894346810f094e003a065c0bf1da60f9405a8ecd045200ec768805b000638fc6bf802f0142030e7df8132816b02fc7698ed500763b440018e3f000200d405484a71bda01745348ed91afe00bc003835f02663b3c320864b0af2010434e86b51d8603c403d8d27040607847608ea702c603d2037c0ab000215d47a78ed8807701bc767803b0c82042a01dc03b14960272037c03b01de032c6f6403b807602d476a403b80de37b406183a51d9e0e440018e3f1da60fd401d83551afe4b5c32186ab0655030e061801b2225030e0378ded0183000403c40b586da35fc05280c080df0db40618ed51afe3b4c0378d6f1d1101be18b8099000638fc08f82c9016a01bc7674035800638fc0908034818735fc04c80c19da63b440018e3f1afe00bc1af84a10096191c35680c3018210ec76740c3878a3b42060ced3094235fc1af83bb000638fc017804b0c961ad41ec83911ff2114c6bf8ed306be000c71f802f0096190438c84a120e1027e1fa88f8806b000c71f80350186027c0378d7f018204061c89148813f027c76980031c7e00d476883971afe0d7c060409f813e35fc0808ed11a1e1944813809c8203032c061c0c31d9d02d60018e3f006a318406083911ed60e1c22980b51d1102760018e3f084a0272077c3a52291032e0018e3f00de109473a90f31eba191c133406f80de03bc6bf406f9daa01bc1e281091ed6114c0018e3f00020eec0658e7515120f440808c4d1bd904261e28391074a37b408080cb1ce904060018e3f000243cc33482510c9e3f1c749406f9afe03bc1a980031c7e00bc744810107220e940658ded013e39d408f876700dd040666b83111ed6) (ReplayFast.packedGroup 6 0x4743bd877d1f221c2c31f88fd026203c208dc8c30236234a079c0f309fe040447282390a720474191851511fa15342c1874522c200da079c10111ca08e429c812b11fa14142a685830e8a3e4401b80f30263060433c88d281e7151c4d180f2825723944818037023a03c40c0810104720ecc46941258a7a040408e83231f7200dc01a88c2823b2404191811d120504860068080823b14e4324411b85824742087ceb3020104268fc86090ce904060808109057e10f4086888107a6220a084c10f111e123c0848812821f22142dc8109020243d428a888b000622041e9888308f6068c44884810b8a0fba084c53911190406444810100060f5c4404101911e04040848431021a020424781811122223c01b922310f904264478101006e042c0c08109110614fc6164109911e040401b810f0eb23e44084410f891e177a085c0810a0e20cc006843f0a390426298833d203210fc8344101911e17b408088830102060429f888f185a00da080c8910a8a223c2f6888907ae22048938337111643bc241888708ee1c9444640ff83a23dca05ac623016900b62e3802c81ef0e340d340f58a86457a078c4c30d2503be23681d281db14e427e40dd8672117206bc3a10279034e2a08c7c819b47e430487f8819716dc39740c58b761dfc0c2910e8187123c84840a787c2331c21e8c2f1ece10ba034c239014d004629c8ddc801300440618af3018a2b0c0348a551172236c3b28a9f053e002457a401180d229544f688b915e2141446d82850e6e0042062ca5513da22e40628af10a0a0e3c46d40c593da030c57980c50a22000c56640c59172295403489ed01862bcc28a82d7048208d42fa8d15092d01a603488b88187295445c853d0e462bd2034c54f15e9019e1ba853b0206420435c86b30d761bc4386904b0d0a3cc422f8c67024e16641ee83df039a073c03480670a5a0f0c7fa40c18abe147205fc90f0c3e242a009c235030a004c8d240b58c4a0ada052c5bb006d028e65780808143216c11d8876806f028405488bb006e028c0524037815222ec0508391067a00dc45683d7074222d2054c0a104e6026c05440b384721192050c0b3000621e405088af0a7e22f42f990dd117502ce05080a9915e0f4c45640a18152000c05040a9814202a495f88bd033e43d431184ff0a2a22dc43c85550166136428f40b3917a17cc0058497112502a605080a9115a000e28d80028153028495f8149117a22e42a785450be611ec22290f509fe14542b388791a7a125c054913881430e4445888bd0be622ec2df8037115a02848948759076222e2054c00b1125029e2fe86e505c2050475040a5915e0f5445a40a3915e14fc15f88ad024a22f2050c431021a0c2201bc8af0a8a449c19b88b7014600dc39288b8806f1e3c2eb8353115e449c45b80a10b82028c2ec87590e6e11f423b88b30e0622c43c9908510ba035c06985b70bee0f6c157874f117200dc7d4837902d218a2051d127116e170405085db0ec61b942188a1b0a4e11ec45e90ef090232d425888791156050481540a18a1a14044569127116d027e06c825c813b1ddc49a4097808630c204ac5c5234d0226048856c80df150c34a406d921a4aac439406b8baa494a004cd350b0e0022028c5b90b762a6a002c1a10009013e0cb8000809b38e472281b31ac5012e1d78314808f170432b84e28073123c01c404188f644e201fd057211e011c405403b86ca415a01cc4f521221d8c37287dc806b16ec026402d84660af48d3402b8a72150454340118e8a1cd2004c53d0396093c13240078012001c1a9826307ee05ac0008035007e00442318041007600e46f88d4f100600b47ff80290c8200ac027403b8022002400080030696123c49884e1037600ea020c00907ee001c01a801108c61b5c0ec403980120d2c008848f0006000449884e1007200ee6d183490ad500e600880090002000c1a5848f1262138413183530072159c776402d8baa05c40164011807e0024000826306a6368401d80111c0200e4775403f82d60024003803507ee175401f8c4105aa3ecc0c68da5005b1b8c0b9401180763684004834b000e00d4000826306a605bc86a84b51c023c2c0168c5f219a158432086431dee3c347ff86ab0432066c0088101065100ee01d816b0baa001c020842902e5010601a800907ee0d2c00380410316131416a404180120d2c01a84b51e1600ec6b38007031a0754021856b18763984789871507ea1094787403b801200046d081b70696001c01a83f70baa000c943829305aa094c0c7818d0c1a010c070875d1cc100e63b98c5e806b01840558063006a3a1c3d7403581220d2c2b54009869634c4003c37f0102000c003800909ba18340708a3b0b7229341a589310a9a12f401a89e11fae19fc50a400980060dfc0408007149a0d2c49885f5006a27845188321067228ec2dc8009129603b41b6803a80130c8452684bd00d6012a003c34b06fe020400180070bf60fa401c8567032a06b42ea9098800f0dfc04080030072001c2b38040800f0dfc0408003237224c401a8009187207542b58195070206b404a89a30baa02c4303860d2132038420b84750a0a001a020c04100a236ac0de8ebe80a3070c0df8d7a80833c046cc81c11d7100d6001837f0102423400590051d96151c190833b0672130c49881a9006a)) (q (ReplayFast.packedGroup 6 0x3c2d8854709b6007426a90f109fe060400d83a104aa092406f8cb708621aa42ef87591f22005a00ec5b121e2095406f8c3a8037003c12a82530052037c831400f84aa16b4007805d0935003e00d82550fb2003c12a82530b5a002c2a3849b067249dc05584d3003a185431587a90f61003e204903704a6095400d8eaf0b621754007800b081211a42d6843108820bfc2a38181093602ac1ca8211106e0e24115881f10361d5440b402980160f842a480750326010c93b400f801e006e2d890f0801f09542d6802f001e126c1d0400f82ae16c42a3802f04aa16b424d84db0016003c23786af04a600a4935862b1ff602c4255801b0d6e0302017c00b011e00bc2a382c5042100be2d6800b001e11e4668400f8016181c01783a10c4e0c3c007402f8c0e002c0178da504220bec0ac402f8c12181c2d6800b02ae0bd41978c8108a9006e07d828704fa0bf200bc25b006d004e08080b91f7a18947c785cd0bce006c068804d0026134c65b831d02c24b7c0cb85848027034431285cd0bce13fc7c78013002e08ac057802f063a42b429c854d0b061d143a3870b0c7e0144041402fa3f2059465b40178026034431285cd0bce3e3c031801723f232dc0b2808b01fa031c042401780c60134009802f1f1e0c7496f80eb0c4a17342f38de5001613fc7c781970b92197c00b8301056a3f2413783ed018e1b142da86eb0976139200bc00b015a17c47a38017008a01e40ff804080c700bc00586250b9a004c02680d11f1e018c18e803725ba065c12585c90cbe0194399863d04e2151c2218cd1056a136c18083a714f501962e680d100c60c747c7803725ba18fc856402f802603447c7802f063a361c01b872725b900be65b903b1f85004e06886250b9a179c27f8f8f002608ac017806500c60c746c38037014a48dc35c869b038a1c9c03b855c80cb004c0178f8f1872075408f402f8a8e00bc1e786250b9a179c7c78023095e03f40498c32805f17340688063257e0c742a383eb039205748564013805e03442e68f8f0026072403280631b0e00dc0c2835b0d72466c96e407781b2231a032c0130b9a076c21492b68027013406886250b9a179c7c7806514c201dc05280910be200dc01680130141024606885cd010a361c0b08013006d02161f680bd196d01de06392eb0225019606886250b9a179c0318d8702c200dc05280139bce13fc126835f0025018e1f08cb7033a10ba026cf8f0359006e7c781ad0035011603b80790016177200dc5cd1f1e006c012c17701c60d4492183e10d81006e0228cd7013218942e685e71bca3e3c65b8659010a2984214842d08e2006c09680250016018c03c806501220d7406780370aba11ec17390b903f21e9402680a521021aec3428129024e0a9c08182891c95018e7c786250bce00945308cd708e219640318023018e16d426682fe80c718947c785f119a20eb4258847e804b196401280fd012619141a84025804a31441a881d500c504b6045808d023f079c07e401b802e006c089d13301f9033e32c806306023f2406388948123196417b812d0be202b40318155002e31441858078810b3e3c04c855d0cb201142e68cd7010a019436183ad0d2d021601b80a521021aec3428645248602140938103123e065c46440458c4a17342f38de51f1e30cc1878091011a024c1e580450cb2033c07e842f010a044c269806305e20bdc17387a5014a047c11d816519fe339a08fc6cd10bd033e1f6842f018e0c4a022c783008a09ea04cc5cd019e197c187811f01324aca08fcd591c86041e1af802c819f161401640bd8996103a05cc6251001026605e80cf244d022684088da80c70b7c0d881bd036e38ba030c85b112e051c450405f830e23a2029c67911b50076787826300be018402e80631d1a3bbc702801d1cf20a0c1408ee11e2e48fc0b380531cde02e408f81d7020e14ac33b905b0112137c62240539e1e007473c80611dde0a0c140873b00be48fc02e8e0504c61d2c7708ebd24c21a8467c401d80ba38140308eef00be3a3400e8f0f04c643143349035026239bc029827f1e2e48fc1108cf9218e3af2029c05f1d1a43143378fcd0cd2193c81a80bb00c63c6402e8e0500c23bbc029801f1dc2087c40192610e4207846d4814b013214a41b7901a8263098c02f8e8d218a19a432780631e3201740e38e04814b01c446d80a502570f5c01640a580060492038c12500e2146c87a812480e301c4091812480e304ac23d8125014a112c006c33d206e00340218070814b218401b88d911be00b405288e30be6235c12383db0a721a54210870506aa49a2095c02d07a62352092c8e311c203c446f411d8b2617e208dc325005903ce84485f881e314942df848f222d01c60388414805b00b447f40358a8200d2076c5bb03320e242fe822b03021b4c925820c805b04040768899023603c446180f311ca00b448140f381e613fc0768125113103ce07888c30236040407688990e6a1d147c8919b006d03c608d80f1023a0404076889909fe3ee4472803703de234a078c10101da226411a811d064603c447e85150eca23941208d150ea503c6076889902021cd43a28737050a234a076c539023a03cc31282b3006e03c414c8fb90eca13fc469890311fa171428c80ec81e303c408dc54f120503c6078811b120503c646180370202) (ReplayFast.packedGroup 6 0x1dd4026806d121a21cc01b85bb126a14ec2fa85fd0d0e4324093891901a20f8c13c805480af013448683a1067201561e9802c809b0494082804d114624d429e8051a26200da026c10508f600f447982b30a92013407187b9007a23cc439892302064af43f58c7e809b152401e88f3056621cc313846f259a1fac49181030915010e0218f750099010e0c08043006d013601b89350a7216ec1868938808719e4052403d9272049444782b9006e00f448688730c3a40747c4818112621b7c7c8883324f6246201ec53f006e16ec059401b803600f42fc801b0b7e1eca01ec759007a010c3ac803d1171010e3ac86cb0d4e205201ec6cb007a1ff4353881c807b006c02d805918ca030a00dc03d0f32010c00d878a80871e1c0268043006d01360c28036808716ec11b805500b203242cb80648037014402b805b00aa01c442587d30036210462a87170d0e020a00dc04d00ba01c442886230086006a038c05d0f4e0144038873f0da600f402b805900ee01d4410407780a2013431187ad00e21cf437f80770db2015c02d84610b1214e43b44071809a188c028805b00b201c4652807780ae016c4228c5508be0e6c41e40718e2e1b4c01e805700b201c4042882880e3016c02c8ca4803711e400d405d80e21f4c3e6805100ba1f1a038c0770f65017602d8fd080a3014440e80510fa60144026807100f2214466c80d100b901e6028805700aa210403c86d10d0a020e63d87fc80f30144041407180a201c462d867d2096020a038c03d1059014602d805900e201dc3e6805100f101de02b805b00b201dc62d86830cfa1bc48258ca5010b330440a4077807a015c02c8805105214e403b407180e2021203cc03d00ae01643de8cc10f7d01c602d8059194a1cfc3698071007a01e2038c05b00b2329439f86d300ae330403888da810b0134091884e80bb01743fe40838d4e1ff203cc8050d4e1fba03bcc750fdd01d6660881080cb015402c80d30a823cda021c7eb0fed00f601e804300c7111400940438f9e2154021883f0ff614e42fa805700aa4322021c7cf00c61f9c42a853903e2015c02d805500b21fec40c92d30d9e185c36d86f1008607cc310853280c707c401e862700ae016c15987b91092018c37f806508be20fc24084790792029a031c85500b6016439e806280cb1f3c02b80550d0a31ec3fd4063994a215a01ec03d00c6215c01e87a700c6212402b805b1936120c42a805b0b1d018e00987a300c611043cf406383e2004c218805700b6016462a8f7b0e260c84378806311721ff429a90570f55018e02d805718aa1c5c36986a70f29017665686a6807b0134009803d103a17cc02e806308822032031c7ed00ae015486487bc80bb150429f87e5092a202201ec05d006e015c02a80590d4e1b443428c7b0f920f5463a854100790176009805b00b2017435386cf0de2110441e8ca51081017600984410fe5014666e86ce809b1fec2dd88570be6016c02c8c7910a9010e190805b01ea0cf441c403d8f8612543db4015802a0812017c03721020292014c089006d00761ab802c8037002c6684017867200a421f8013005e104c00e8673030203443ed800f06960f8466d801714360a840d68303007a3dac1b5839909fe13342da85bd183e010c35e87630bb6006c4984043921a01042ab402f8826003c21f8cdb143608ac260802900260a847b5802e8083098458a402f873202fc4864029887e336c3ed8609001e0e8450d8fad1ed60a8c0ab855b013a1c0474d401d8fb61824007802f1f5a003c1a587db0c1a286c209802909820fac790802f087e336c7b584c101020072017c02914361232014c00b0fb61834304800f069610fc1068f21021e00a400982a1021d00a67d682a2803b0a744988399003728c40278b2a802f10fc7d8400f803a00a401785470016169400780f90936006a007c00b001e00747f28029002e131c1f091470baa110c020840519a206a41758296808300a401785470037006c89e402f801e00747f284cf031600a41f09147005e0b745e98117093100be00b802900360a94007801d1fca0f848a385470baa1d2c221840705c634c414b4029801e00747f283e1228e175461d833900521d2c06b817c805330ec50d800f003a3f942638547001607a200bc00f003a3f942638547001600a450d8c3b002e001a014c5d5001e0f8400e91470c6e03e47f2801b09662f4a00ec16b005e007421e801b001e0104043827f0502008413183710052196c1fd865f0232016c83381f506ee122c82382190176406c80883b70ad50106017860301c200842fd854700363d0428e912c805f007421e860301c200842fd801b001e137c7b5816b04c6021c1b8828104fe19b432d865f06ee08640148c7120ce12bc24581df0ed6059c135402982d6021c13f865f06e219b41bb82190502196c02d85fb04c6196405b82a505d2411c80d9011077e0a54333401d8c0603842d480210bf617fc00783e1089a10341999195010e00740b58281069e374411e90b70d4a3ff200ec02902d5006e220801b067a0ccc19c801d0bfe17ec33a8801232a00a604382811f4d00762a3801b0882003c00583e11fca451c26785a501b9006e220800f0baa002c1f0918d0d8e32dc30686090c06179c7f28783002f13340f4400f8b62095400790f1002e110406f8cb6802f))) (q (q (ReplayFast.packedGroup 6 0x1d201cc039091e42443ac8f91020244640448b15246e015489785390c3500e601c80210102060424790910eb23e4404191188073123c2df85f30aae123c84887630dca1d643658f91162a14e4025803900d6015431a88e880d715dc1038b788073123c84887630dca14e40258b150a8e1d647c885bf01d2036493d802d008241442bb8b55224e0604124800b022a175c2ad806b0071015e50d805680d3175c0854057801e003202ac67903020154040402b805601e2025c949139a26141b98996802b16dc351911924b5003602e801518a200341d083430fb1003600a800d0096015a00ac5d7054205ac006805d00d2134c28e80150a4216cc208843100ad00560c480150ce60f9c7ac4069891e00b46d0835f00ad003602e85d70a8a0cf423e9037001a19cc1ff82a102d6451c939405780ba060401b848f0bbe1d647c88d4700ae13b420f855680cb00b421b870f07050176040805d1066162c283405d891e00b402e80650bea10dc2ef83b10eb10196016848f00ba01942be8a3c80cb00b4040805d0ab6019459b928300da008452e4065805a123c297805d8ab6020424788b92326176c3ac8f9100ba2ccc51c919b14fe0084036405d891e464c2ed87591f22156c0408437067e25dc4a4919b066a00841eb89c280b311dc00240578b2616fc2e1825b1549012e2db802d08721c7c45089070be616fc079806e80930ae40764005814e012401b88eb0096015c00285bb0202016448884790896307c0344059806e21ac06c91310149015e02e80090eb216dc02b85231375015e02b800900b21d642db85231801016624780a90096456402c8437030200b40408f6913c50176024855a80af00dc025847902f201f402e846d067a03bc97283e7091e034475584310bbe1d648288737124a24842cd854f045d015624781211f2641aa025c04911d600dc48e886b124a051c2dd85f300ae015402580650131012e2dd85f300ae2e0c532804b22b62c0c0078b7280cb14fc29c82b91c36019418a8a8501562faa032c48f183901560a380550a6e14e45c0824d0572024431c8181211e247a02ac5bb0be6051c04c86a30dbe06d4506404b857a17cc0a3804b22a901260328055007a01240048759149e148a032c0ad00ca015401e89250be601240048759235a02bc051406580ca015401e89250be601240049089149e00840588cbf15a902c602a803d00ca008402ec081030224942df848f00b901960328055149e012401e80090eb2148c60c40af80aa00f403ec9250b7e123c02e818100fa0202032c0ad093e04ac02a803d009200243ac8a4f00ea148c2a0853f009201940078a7480cb0154032803c815b015401e80a9924a16fc2f9848f162a155a02ac055006e0294488886b183e09343c480a78a72248202ac62b0093029c0248aed167a293c02a8a850a82290c8cd8f75061a249202ac925014e01240548beb0a7e151c5768b3d137a293c186870b015a03646018a43183a18fc498928100a902b6053804901522fac29f85f315da18cc59e40a9814e01244de8aed015602a449240ab81a203640778c02815317cc0538049167a2bb418d8c1c809300dc49285bf0be6029c52780490156143c51580f3197d012602480a9124a008424785bf0be6155c29c8064809302a449285bf0be6123c055846d08fa03bc19e92e507ce0344206843118e614e401b8049167502ae04081810aae14fc56a92d9164902a624789250be6227c2a080a7149e4392053c925002611047de802d086202a44358911119204bc080824b0be64a3c27486330d721aec19085370dd61bdc82b83f9123e1664285855523d9028e70e8c00808f12fc02340a19226438c01b409d86aa00b2000c1b30001026615c875a812f065c02785e51c8d024691087110f01023e247843522b620c2035c2b500d5022e21b8ea48113150429c8a66810b2c543514083962a19e42bb407fa06e025c03e402b805610d46f0407d8a8a20cc051847d027e0cf43a1405380a600da03ccb151a8e1ed2026cf810b3a1862019c04d0065008623d8021257901d60048759091e16dc351911924b1002603e8009091e177c21882070242060403e800f091e424403a8a59058601c203ac5f90c9a17e42c685b700ea1dfa004c07d001e123c2ef8431212201e454581210a820604038800880f3123c2ef843900fe01f4007848f0bbe10c42fc858d212216dc086812106962f2c0c08a7100f22b4203fc48f097101f62fc85c1091e4244499848f0bbe42441a5850880f301d40374077a2fe114203acf752112047412d4071819616342cb904280db0f5c489401b80360822033c2a911b5001e28b800680cb30644dd915b180101762ed87591f220194130876d00b901962ed87591f2219e44c0805916e5017624785db0eb23e4433c8b8109922da202dc5050e69016606c826102f2369a02bc541028e41d2026c04d036e070c770404d8f363bfa021c27d018e17c201ec00525c20014495803d08fa003421f812a807b24d429c8037034244c409240058086013402c809d007a228c03680570342038c03e8005011a01fc05786610032394471b81dd03c6392201ec04d00b20274021803d11e6016c23c8547257a49241b8405b80360164491804d121a21cc49a80370342019c092405988e617ec01e88f30c4e01641598cd080b3) (ReplayFast.packedGroup 6 0x17a019c6090c0e131c00c8fcf02fe134c1d5807b00cd00a600b8027001a0d440498057035a02a40198028801b005c00a800d211a181c01d816d00b200ce0198100802f131c011806b002e423403884a30076181c0b684d70302040405280370f1a12141c440178032009c00f8da500d601e42638023002a0d4466b8093015202c403a808700da16d474b8175000a005c0728055008a00b4095886c80eb009c056835080db01ac14b8087085216d2014c02900e9019e00c801f00463104036860709b606440c0803700ce29e41c4406591b600dc4a28953238a019203cc08d004e01e41a8407f8146022c03f8021055900c6014803080f3005404680790ad2069203cc02900f100ce0dc80330156008403f405f835a00a408740018002017a058c00102a502be00085a6815b00047cf400d90020032055c0b50019018600080608153000416340a79ec60032051c0010add026e00085d28133000461a40978b960032047c4010019022e00082b68113000458b4085828a0032041c0010e55020600087f480ff0004383407d80024a8203ccf49001901de223800c80eb17bc00640718bce0032037c5e1001901b6311800c80d7173c00640698b9a0032032c0011325018e00088e880bb0004168405980020b3a02bc00105a50156000815a80a700040ab40518002239a025c00110c5011e00088ec80830004478403f800223d201ec00111dd00ee0008240806b179400640318bd60032015c001112d00a6000829a804b43d400640158a2a0032001c0030019004e15c80a48013003400087e30e51000600780090002241401583d512250006006854500020a64004800f118e040401b85bb002601642fb8035113a00c40c091650d7a17f429c89168027003400980010bca0092004d02d006e003c00a800901b200a43b080a0805300540808029001a003c0008299006e4b7c01a8d86805300540148037006206041c480a48053003c01b8539215500560068001053200f42a08539002a297c0068537002600042f28037086203fc53c8059004900560068001001e004c2f280150a6e44fc21880370a7214fc01f80ff01c6016414c908d007606ac5fa8029145d00fe0068037002610c401f80590f261c2435e8261030200c6006800100261794312837f006100fe006800105322ca201ec00d002610c4026803680770034007803f001a00ec0094001801a3ef40068101001e004c2228001005f04ac0504001801a003c0718013005e357464486250b9a17a400e8e5b0832134c7199099000100e63f1800c805f198c006402b80c60032014c505012d009600680151f72003c31282e305f2339c17980390202009496f801b005237aa012c00d002a0be47dc800f01c644fc080802505c600e4017803d001a086c007801308620b5c01b801b046a3594739889d078e15cc015403d9cce070c6af40399f7a0032017c78d1caa356c0e08a8d1c61009607b878c802b003400a8013083a19ac3338457255d003e006802f04e61734220800f004a1104009800f05360422017c5cd0882200428a84c3069a181c2ff80cd1fe6135426b820504d900b633d81070cc9003e00682730882003c04d802d074232dc0688a7900a2019a016c00d088200b413985150556003c009824106860ccc2698cd70caa0a3c228402d801a11042ea800f07c2179c06686070bfe1824224918d251608147a980dc805701342ca90da801341fc004402986020acc6c382351df60b04052400980c60022010c4330059006e288802c802f114c7d5400587d2001200ac5fb000900460718290801300240d0400d807a00260068011001e0044004806900221e842fd800d18a23ecc03b40098012005c006804b002e01fc0084009983e003400487591f22004424780690302090c00a876d0081005e006800f00210036008800d002e006c5a38011001a286c040818114f200ba00dc01106960032008c0370042006c008802b0a8e00a40c0848f0a7201c2015c5470052060424791931172176c3ac8f9125b2098459980d912ed00a60d7805c8023008400d801100520d2c02e88b90302123c0158070805317d400d8011091e14e4078834b0bae127478a401b8036004424785b7005212e43ac85231392023c611401ba05a0084008848f020200a425c87590b2222e400d88db1686387c613401b891e12e43ab86bf168e10d48a9915b01b603544bb89c90926351c0cb824b0306011c00d402f891e155c0388af88053123c25c875f0dd6159c38a8021091e04042eb80e30542398c18e90ad1bd6167c96f4021802200243ac8f91091e008401c802f011610d4016805311b600a41a5825924f60fcc4e08edd138500e6004875900423e442db852316f242b4840402f80121d64010848f0b6e0cfc017902d1a4a1a8a017c0090eb2008489080f12159008681685b7010900560408181010500460088207007200548cb8011020216dc01087591f221a8c2cb85f51522469457c4021891e002425c85db0bbe449c2c68064802b0044010855b00121d642478015002200842ad80090eb23e4402b80390b6e349458a805501b200ba02ac523182500462548081030200e40808c1f00aa004429f806b1bba2a92035c53f00d50046596801117f501ae24780ca80ab00243ac80390b6e01542918bfa80ab14fc03a404ba362)) (q (ReplayFast.packedGroup 4 0x153c29c81010006006c90e400d806e02940078089226214e4020400180de0002004c0350001001e02980e3000e01846c3854a800f00dc0f080070202002411980e3007632140624009800e040401b803f0be60312003c0171ad642b401b81ef014900162a6805a800300e400680010012001402e828c800b00140038000801300140008011000f001c00284f90011004600280150132359c0078018801b10940064009801a10c400780e3002204ac01b8913014201342b88e62800b001400680770ace368c095841a800b01cc00680770012109400287408013003403b801d001a01dc00780e3005e396a002c001015a023a000c00f0072007c042802f010a006c006806901c610c40048c891cc2000400a80af006e04ac46580ff009e001494d401f8072006607180531ad602047114017811200da006c085012e005c007800d0351005e0428019002e029c269810e802f02140548097002d006600c809d020e366a00ccf09003a367a00bc0171b3e00743a08f08802f027408387411b350036013800d2486007c37480170962010c01c4017804e00349218019003e05ec0b8801706a2024c02b81ad015201e4011807f01ce044402a8045005a3a7c1058064803f005c03480310052005c006802706a206b40548cd700f2008c00f80330dae) (q (ReplayFast.packedGroup 3 0x342aa803e8003003c000806301b2008400580470cb2147c028853f0236027a009c04b00230404008887500264072008c037020216ec00384ff0472004449b80910149004629c8010800b005c4528037002e04040c28541000a00dc35c825b0b2e333a002c63b000a24da00bc1010aaa005c04d80130129005e00384ff0aaa17cc01b85bb092e00aa000c001000d00462fa854d0e9100362b38e70800f0094003800d0a7224da006c00f001a001c95f81010472496c03e9198800f003c00881010076001a008c00d0022003c01b8929002e038c02990ad010615ec71640178016151c2f980490149004600785f3257e) (ReplayFast.packedGroup 1 0xe005401b8101000200f44998239014a000c0fb908a8007003c18e40018026003c01b801100c603640038009000a000c26f80e30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31700 : (runProg 6 (evenMask 217) (s31700,get4 s31700 0) p31700).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h3 h12 h15 h28 h30 h40 h46 h56 h64 h68 h76 h78 h84 h87 h90 h93 h99 h107 h114 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u35 := (R u99 Z1765 99)
  have u104 := (R u40 Z2030 40)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s31700 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4316 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1113,(R (R Z5098 u84 84) u117 117),Z1113,Z1113⟩,⟨Z2167,(R Z5764 u117 117),Z2167,Z2167⟩,⟨(R u126 Z3197 126),(R Z6999 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1373,(R Z5276 u127 127),Z1373,Z1373⟩,⟨Z2401,Z6112,Z2401,Z2401⟩,⟨Z3454,(R Z7297 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z606,(R (R Z4847 u12 12) u76 76),Z606,Z606⟩,⟨Z1656,(R Z5421 u93 93),Z1656,Z1656⟩,⟨(R u56 Z2671 56),Z6472,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3707,Z7732,Z3707,Z3707⟩⟩,⟨⟨Z864,(R (R Z4971 u78 78) u93 93),Z864,Z864⟩,⟨Z1897,(R (R Z5562 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u56 (R u40 Z2897 40) 56),(R Z6809 u68 68),(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4439,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2222 107),(R Z5837 u127 127),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R Z3235 u64 64),Z7071,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4777 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5322 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u40 Z2459 40),Z6200,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3521,Z7458,Z3521,Z3521⟩⟩,⟨⟨Z663,(R (R (R Z4879 u12 12) u76 76) u117 117),Z663,Z663⟩,⟨Z1712,(R Z5453 u127 127),Z1712,Z1712⟩,⟨Z2722,(R Z6548 u28 28),Z2722,Z2722⟩,Z3756⟩,⟨⟨(R Z942 u3 3),(R Z4995 u78 78),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u40 Z1940 40),(R Z5604 u117 117),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u121 Z2954 121),(R (R Z6846 u28 28) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4587 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5168 u84 84) u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2271 107),(R Z5956 u68 68),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3351,Z7098,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4800 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1566,(R Z5344 u90 90),Z1566,Z1566⟩,⟨(R u57 Z2522 57),Z6292,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,(R Z7568 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z758,(R (R Z4910 u78 78) u84 84),Z758,Z758⟩,⟨(R u114 Z1757 114),Z5489,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6708,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3823⟩,⟨⟨Z986,(R Z5037 u78 78),Z986,Z986⟩,⟨(R u7 Z1993 7),(R Z5648 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6895,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4072 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z4737 u12 12) u76 76) u78 78) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5222 u93 93),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2320 u46 46),Z6031,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3388,(R Z7135 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R (R Z4824 u12 12) u76 76) u93 93),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5375 u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z6380,Z2620,Z2620⟩,⟨Z3616,Z7628,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4944 u78 78) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u40 Z1837 40),(R Z5525 u93 93),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2839,(R Z6744 u68 68),Z2839,Z2839⟩,Z3863⟩,⟨⟨Z1076,(R Z5071 u84 84),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5707 u127 127),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3115,Z6937,Z3115,Z3115⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4379 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1121,(R (R Z5104 u84 84) u93 93),Z1121,Z1121⟩,⟨Z2177,(R Z5770 u117 117),Z2177,Z2177⟩,⟨(R u126 Z3202 126),(R Z7043 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1381,Z5296,Z1381,Z1381⟩,⟨(R (R Z2423 u15 15) u43 43),(R Z6132 u28 28),(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨Z3469,(R Z7322 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4854 u12 12) u76 76),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u1 Z1669 1),(R (R Z5427 u93 93) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2675,Z6492,Z2675,Z2675⟩,⟨Z3715,(R Z7744 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u114 Z897 114),(R (R (R Z4978 u78 78) u93 93) u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1920 u117 117),(R (R Z5568 u93 93) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2936 57),(R Z6816 u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4455 u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1149 7),(R Z5131 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z5852 u127 127),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨Z3317,Z7078,Z3317,Z3317⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1464,(R (R Z5328 u90 90) u93 93),Z1464,Z1464⟩,⟨(R (R Z2477 u46 46) u64 64),Z6232,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3531,Z7497,Z3531,Z3531⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z4885 u12 12) u76 76) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1735 u50 50),(R Z5460 u117 117),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2732,Z6580,Z2732,Z2732⟩,Z3763⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5007 u78 78),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1969,Z5612,Z1969,Z1969⟩,⟨(R u121 Z2958 121),(R Z6879 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4024 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),Z4643,(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1235,(R Z5176 u84 84),Z1235,Z1235⟩,⟨Z2279,(R Z5972 u68 68),Z2279,Z2279⟩,⟨Z3357,Z7112,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4805 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1578 u15 15),(R (R Z5351 u90 90) u127 127),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u121 Z2548 121),Z6308,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,Z7585,Z3589,Z3589⟩⟩,⟨⟨Z778,(R (R (R Z4917 u78 78) u84 84) u117 117),Z778,Z778⟩,⟨(R u107 (R u99 Z1796 99) 107),(R (R Z5505 u117 117) u127 127),(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u126 Z2818 126),(R Z6716 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3829⟩,⟨⟨Z1023,(R (R Z5047 u78 78) u117 117),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z5661,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),Z6900,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4095 u78 78)⟩⟩,⟨⟨⟨Z265,(R (R (R Z4741 u12 12) u76 76) u78 78),Z265,Z265⟩,⟨Z1358,(R (R Z5234 u93 93) u127 127),Z1358,Z1358⟩,⟨Z2342,Z6044,Z2342,Z2342⟩,⟨Z3424,Z7146,Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4828 u12 12) u76 76),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1638,(R (R Z5381 u90 90) u127 127),Z1638,Z1638⟩,⟨Z2643,Z6408,Z2643,Z2643⟩,⟨Z3632,Z7641,Z3632,Z3632⟩⟩,⟨⟨(R u1 Z828 1),(R Z4953 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 Z1852 99),(R Z5534 u93 93),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6764 u68 68),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,Z3873⟩,⟨⟨Z1082,(R (R Z5077 u84 84) u90 90),Z1082,Z1082⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5728 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3119 u122 122),Z6957,(R Z3119 u122 122),(R Z3119 u122 122)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4391 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1126,(R (R Z5110 u84 84) u93 93),Z1126,Z1126⟩,⟨(R Z2186 u122 122),(R Z5782 u127 127),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u126 Z3209 126),Z7055,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1390,(R (R Z5309 u117 117) u127 127),Z1390,Z1390⟩,⟨(R u107 Z2428 107),Z6168,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3488,Z7412,Z3488,Z3488⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4860 u12 12) u76 76),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u65 Z1692 65),Z5435,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2685 56),Z6512,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3737,(R Z7765 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z919,(R Z4983 u78 78),Z919,Z919⟩,⟨Z1924,(R (R Z5580 u93 93) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R Z6830 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z3988 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4472,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 Z1191 56),(R Z5146 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2242,Z5878,Z2242,Z2242⟩,⟨Z3321,Z7084,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1472 u30 30),(R (R Z5333 u90 90) u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2502 u104 104),Z6248,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3550,Z7510,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4896 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u114 Z1744 114),Z5466,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2743,Z6600,Z2743,Z2743⟩,Z3789⟩,⟨⟨Z971,(R Z5013 u78 78),Z971,Z971⟩,⟨(R Z1974 u104 104),Z5625,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2962 121),Z6886,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),(R Z4671 u127 127),(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨(R u57 Z1253 57),(R Z5193 u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2294 u76 76),(R Z5988 u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3375,Z7122,Z3375,Z3375⟩⟩,⟨⟨Z440,(R (R (R Z4813 u12 12) u76 76) u93 93),Z440,Z440⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5362 u90 90) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u114 Z2598 114),Z6340,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3595,(R Z7591 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z794,(R Z4929 u78 78),Z794,Z794⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5513 u93 93),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u56 Z2828 56),(R Z6729 u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3837⟩,⟨⟨Z1044,(R (R Z5057 u84 84) u90 90),Z1044,Z1044⟩,⟨(R u40 Z2041 40),Z5680,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6922 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,(R Z4116 u78 78)⟩⟩,⟨⟨⟨Z270,(R (R (R (R Z4747 u12 12) u76 76) u78 78) u117 117),Z270,Z270⟩,⟨(R Z1363 u28 28),(R Z5257 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2347,Z6060,Z2347,Z2347⟩,⟨Z3430,Z7169,Z3430,Z3430⟩⟩,⟨⟨(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43),(R (R (R Z4834 u12 12) u76 76) u117 117),(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43),(R (R (R (R Z518 u3 3) u12 12) u15 15) u43 43)⟩,⟨Z1643,(R Z5398 u90 90),Z1643,Z1643⟩,⟨(R u99 Z2649 99),Z6416,(R u99 Z2649 99),(R u99 Z2649 99)⟩,⟨Z3663,(R Z7688 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z845 65),(R Z4958 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,(R (R Z5541 u93 93) u127 127),Z1876,Z1876⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z6793 u68 68),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,Z3877⟩,⟨⟨(R Z1100 u30 30),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2136,Z5736,Z2136,Z2136⟩,⟨Z3124,(R Z6972 u28 28),Z3124,Z3124⟩,(R Z4272 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4415 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),(R Z5117 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z5819 u117 117),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨Z3231,Z7064,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4772 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1427,(R Z5316 u90 90),Z1427,Z1427⟩,⟨(R u107 Z2438 107),Z6184,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3505,(R Z7444 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4866 u12 12) u76 76),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5442 u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2700,Z6532,Z2700,Z2700⟩,⟨Z3750,Z7838,Z3750,Z3750⟩⟩,⟨⟨Z935,(R Z4989 u78 78),Z935,Z935⟩,⟨Z1931,Z5591,Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z6838 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4547,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u56 Z1200 56),(R (R Z5153 u84 84) u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2259,Z5910,Z2259,Z2259⟩,⟨Z3333,Z7092,Z3333,Z3333⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1557,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1557,Z1557⟩,⟨(R Z2506 u104 104),Z6264,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3568,Z7521,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u114 Z1752 114),Z5481,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6672,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3805⟩,⟨⟨Z977,(R Z5029 u78 78),Z977,Z977⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5633,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6890,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4060 u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z4733 u12 12) u76 76) u78 78) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1296,(R (R Z5207 u90 90) u127 127),Z1296,Z1296⟩,⟨Z2313,(R Z6020 u68 68),Z2313,Z2313⟩,⟨Z3382,(R Z7128 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z459,(R (R (R Z4818 u12 12) u76 76) u93 93),Z459,Z459⟩,⟨Z1614,(R (R Z5369 u90 90) u117 117),Z1614,Z1614⟩,⟨(R (R u114 Z2610 114) u122 122),Z6356,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3611,(R Z7596 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R Z808 u78 78),(R (R (R Z4938 u78 78) u90 90) u93 93),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1833,(R (R Z5520 u93 93) u127 127),Z1833,Z1833⟩,⟨(R u56 Z2833 56),(R Z6735 u68 68),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3859⟩,⟨⟨(R (R Z1072 u87 87) u117 117),(R Z5065 u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u40 Z2052 40),(R Z5692 u127 127),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R Z3092 u64 64),Z6932,(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1368,(R Z5264 u117 117),Z1368,Z1368⟩,⟨(R u126 Z2386 126),Z6092,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,Z7288,Z3446,Z3446⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4839 u12 12) u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1650,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1650,Z1650⟩,⟨(R u99 Z2658 99),Z6452,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3689,(R Z7696 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),(R Z4964 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,(R (R Z5547 u93 93) u117 117),Z1888,Z1888⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6804 u68 68),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,Z3881⟩,⟨⟨Z1105,(R Z5091 u84 84),Z1105,Z1105⟩,⟨(R Z2159 u46 46),(R Z5748 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6990,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4300 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1114,(R (R Z5101 u84 84) u127 127),Z1114,Z1114⟩,⟨Z2171,Z5766,Z2171,Z2171⟩,⟨(R u126 Z3198 126),Z7005,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1375,(R Z5288 u117 117),Z1375,Z1375⟩,⟨Z2404,Z6120,Z2404,Z2404⟩,⟨Z3455,Z7298,Z3455,Z3455⟩⟩,⟨⟨Z609,(R (R (R Z4848 u12 12) u76 76) u127 127),Z609,Z609⟩,⟨Z1658,(R Z5423 u93 93),Z1658,Z1658⟩,⟨(R u56 Z2672 56),Z6480,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3708,(R Z7737 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z866,(R (R Z4972 u78 78) u93 93),Z866,Z866⟩,⟨Z1899,(R Z5564 u93 93),Z1899,Z1899⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6810 u68 68),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R (R (R Z3975 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4440,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),(R (R Z5126 u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z5843 u117 117),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨(R u126 Z3302 126),(R Z7072 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4782 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5325 u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2461,Z6212,Z2461,Z2461⟩,⟨Z3522,Z7460,Z3522,Z3522⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4881 u12 12) u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1714,Z5454,Z1714,Z1714⟩,⟨Z2723,(R Z6560 u28 28),Z2723,Z2723⟩,Z3757⟩,⟨⟨(R Z943 u3 3),(R Z4997 u78 78),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1949 u46 46),Z5606,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2955 121),(R (R Z6847 u28 28) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4019 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4624,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5170 u84 84),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2273 107),(R Z5960 u68 68),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3352,Z7103,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4801 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1568,(R Z5345 u90 90),Z1568,Z1568⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6296,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3575,(R Z7578 u28 28),Z3575,Z3575⟩⟩,⟨⟨Z772,(R (R Z4911 u78 78) u84 84),Z772,Z772⟩,⟨(R u114 Z1758 114),(R Z5490 u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u62 Z2792 62),Z6712,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3826⟩,⟨⟨Z989,(R (R Z5038 u78 78) u117 117),Z989,Z989⟩,⟨(R u7 Z1997 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z6897,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4079 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4738 u12 12) u76 76) u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,(R Z5224 u93 93),Z1341,Z1341⟩,⟨Z2321,Z6032,Z2321,Z2321⟩,⟨Z3413,(R Z7136 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1633,(R Z5377 u90 90),Z1633,Z1633⟩,⟨Z2635,Z6392,Z2635,Z2635⟩,⟨Z3618,Z7632,Z3618,Z3618⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4950 u78 78) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,(R Z5527 u93 93),Z1838,Z1838⟩,⟨Z2842,(R Z6745 u68 68),Z2842,Z2842⟩,Z3864⟩,⟨⟨Z1077,(R (R Z5072 u84 84) u127 127),Z1077,Z1077⟩,⟨(R u121 Z2115 121),(R Z5713 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3116,Z6940,Z3116,Z3116⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4380 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1123,(R (R Z5105 u84 84) u93 93),Z1123,Z1123⟩,⟨Z2180,Z5772,Z2180,Z2180⟩,⟨(R u126 Z3203 126),Z7049,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1384,(R Z5297 u127 127),Z1384,Z1384⟩,⟨(R Z2425 u15 15),Z6136,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3471,Z7366,Z3471,Z3471⟩⟩,⟨⟨(R Z623 u15 15),(R (R (R Z4855 u12 12) u76 76) u117 117),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1677 1),(R Z5429 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2676,(R Z6496 u28 28),Z2676,Z2676⟩,⟨Z3729,(R Z7746 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R u114 Z909 114),(R Z4979 u78 78),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1921 u117 117),(R Z5570 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2937 57),(R Z6817 u68 68),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4456 u117 117),Z35,Z35⟩,⟨Z1182,(R Z5140 u84 84),Z1182,Z1182⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z5864 u117 117),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨Z3318,Z7079,Z3318,Z3318⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1469 u30 30),(R (R Z5329 u90 90) u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2484,Z6236,Z2484,Z2484⟩,⟨Z3545,Z7499,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4887 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1738 u50 50),Z5462,(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2735,Z6588,Z2735,Z2735⟩,Z3764⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5008 u78 78) u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1971 u104 104),(R Z5613 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2959 121),(R Z6883 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z4647 u127 127),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u57 Z1239 57),(R (R Z5183 u84 84) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2280,(R Z5976 u68 68),Z2280,Z2280⟩,⟨Z3359,Z7114,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4806 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1579 u15 15),(R Z5352 u90 90),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u114 Z2589 114),(R Z6312 u28 28),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3591,Z7586,Z3591,Z3591⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R (R Z4919 u78 78) u84 84),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5508 u127 127),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨Z2825,(R Z6718 u68 68),Z2825,Z2825⟩,Z3830⟩,⟨⟨Z1032,(R (R Z5050 u78 78) u127 127),Z1032,Z1032⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5662 u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z3046 121),Z6918,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4096 u78 78)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4743 u12 12) u76 76) u78 78),Z267,Z267⟩,⟨Z1359,Z5247,Z1359,Z1359⟩,⟨Z2344,Z6048,Z2344,Z2344⟩,⟨Z3425,Z7148,Z3425,Z3425⟩⟩,⟨⟨Z493,(R (R Z4830 u12 12) u76 76),Z493,Z493⟩,⟨Z1639,(R (R Z5393 u90 90) u117 117),Z1639,Z1639⟩,⟨(R u99 Z2645 99),(R Z6409 u28 28),(R u99 Z2645 99),(R u99 Z2645 99)⟩,⟨Z3633,(R Z7650 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z830 1),(R Z4954 u78 78),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5535 u93 93),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6780 u68 68),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,Z3874⟩,⟨⟨Z1088,(R (R Z5078 u84 84) u90 90),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5730,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3120 u122 122),Z6960,(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4392 u93 93),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1127,(R (R (R Z5111 u84 84) u93 93) u117 117),Z1127,Z1127⟩,⟨(R Z2187 u122 122),(R (R Z5785 u117 117) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 (R Z3210 u122 122) 126),Z7056,(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,(R (R Z5313 u90 90) u93 93),Z1391,Z1391⟩,⟨Z2431,Z6172,Z2431,Z2431⟩,⟨Z3498,(R Z7413 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z647 u78 78),(R (R Z4861 u12 12) u76 76),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1694 65),Z5436,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2686,Z6524,Z2686,Z2686⟩,⟨Z3738,(R Z7768 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z922,(R Z4984 u78 78),Z922,Z922⟩,⟨(R u40 Z1925 40),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u57 Z2941 57),(R Z6835 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4487,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1193,(R Z5149 u84 84),Z1193,Z1193⟩,⟨Z2253,Z5886,Z2253,Z2253⟩,⟨Z3322,(R Z7085 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R (R Z4791 u12 12) u76 76) u90 90),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R u126 Z1541 126),(R (R Z5335 u90 90) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2503,Z6252,Z2503,Z2503⟩,⟨Z3563,(R Z7512 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u114 Z1746 114),(R Z5469 u117 117),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2744,Z6628,Z2744,Z2744⟩,Z3792⟩,⟨⟨Z973,(R Z5016 u78 78),Z973,Z973⟩,⟨Z1975,(R Z5628 u117 117),Z1975,Z1975⟩,⟨(R u121 Z2963 121),Z6887,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z194,Z4704,Z194,Z194⟩,⟨(R u121 Z1276 121),(R Z5197 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R (R Z5992 u28 28) u68 68),Z2295,Z2295⟩,⟨Z3376,Z7124,Z3376,Z3376⟩⟩,⟨⟨Z447,(R (R (R Z4814 u12 12) u76 76) u93 93),Z447,Z447⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5363 u90 90),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u114 Z2602 114),Z6345,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3596,(R Z7593 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4930 u78 78),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1818,(R Z5514 u93 93),Z1818,Z1818⟩,⟨(R u56 Z2829 56),(R Z6732 u68 68),(R u56 Z2829 56),(R u56 Z2829 56)⟩,Z3840⟩,⟨⟨Z1046,(R Z5058 u84 84),Z1046,Z1046⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5683 u117 117),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u121 Z3059 121),Z6923,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4119 u78 78) u127 127)⟩⟩,⟨⟨⟨Z289,(R (R (R Z4749 u12 12) u76 76) u78 78),Z289,Z289⟩,⟨(R Z1364 u28 28),Z5258,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),(R Z6064 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3441,Z7172,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),(R (R Z4836 u12 12) u76 76),(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨Z1644,(R Z5401 u90 90),Z1644,Z1644⟩,⟨(R u99 Z2651 99),Z6428,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3671,(R Z7689 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R u65 Z847 65),(R Z4959 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1877,(R Z5543 u93 93),Z1877,Z1877⟩,⟨(R u56 Z2882 56),(R Z6795 u68 68),(R u56 Z2882 56),(R u56 Z2882 56)⟩,Z3878⟩,⟨⟨(R Z1101 u30 30),(R (R Z5088 u84 84) u93 93),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2140,(R Z5737 u127 127),Z2140,Z2140⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6978,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4416 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),(R Z5119 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2219 107),(R Z5822 u127 127),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R Z3232 u64 64),Z7068,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4773 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5317 u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2440 107),Z6188,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3512,(R Z7447 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z653,(R (R (R Z4867 u12 12) u76 76) u127 127),Z653,Z653⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5443,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u114 Z2706 114),(R Z6533 u28 28),(R u114 Z2706 114),(R u114 Z2706 114)⟩,⟨Z3752,Z7839,Z3752,Z3752⟩⟩,⟨⟨(R Z938 u3 3),(R (R Z4990 u78 78) u127 127),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1934,Z5596,Z1934,Z1934⟩,⟨(R u57 Z2946 57),(R (R Z6840 u28 28) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1203,(R Z5155 u84 84),Z1203,Z1203⟩,⟨(R (R Z2264 u12 12) u43 43),Z5918,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3335,Z7093,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1558,(R Z5340 u90 90),Z1558,Z1558⟩,⟨Z2507,Z6272,Z2507,Z2507⟩,⟨Z3569,(R Z7529 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4906 u78 78) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u114 Z1754 114),(R Z5484 u117 117),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u62 Z2780 62),Z6692,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3806⟩,⟨⟨Z980,(R (R Z5032 u78 78) u117 117),Z980,Z980⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5636,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6891 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4063 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4734 u12 12) u76 76) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5211,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2316 u46 46),(R Z6024 u68 68),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3384,(R Z7129 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z460,(R (R (R Z4819 u12 12) u76 76) u93 93),Z460,Z460⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5371 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6360,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3613,Z7601,Z3613,Z3613⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4940 u78 78) u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1834,(R Z5521 u93 93),Z1834,Z1834⟩,⟨(R u56 Z2834 56),(R Z6737 u68 68),(R u56 Z2834 56),(R u56 Z2834 56)⟩,Z3860⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5066 u84 84),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R Z5698 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6933,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨Z296,(R (R (R Z4753 u12 12) u76 76) u84 84),Z296,Z296⟩,⟨Z1369,Z5266,Z1369,Z1369⟩,⟨(R u126 Z2388 126),Z6100,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3447,Z7293,Z3447,Z3447⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4842 u12 12) u76 76),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1652,(R (R Z5417 u90 90) u127 127),Z1652,Z1652⟩,⟨(R u99 Z2659 99),(R Z6456 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3690,Z7703,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4965 u78 78) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z5549 u93 93),Z1893,Z1893⟩,⟨(R u56 (R u40 Z2890 40) 56),(R Z6805 u68 68),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,Z3882⟩,⟨⟨Z1108,(R Z5092 u84 84),Z1108,Z1108⟩,⟨(R Z2161 u46 46),(R (R Z5749 u117 117) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6992 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4307 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4371 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1116,(R (R Z5102 u84 84) u93 93),Z1116,Z1116⟩,⟨Z2173,(R Z5767 u127 127),Z2173,Z2173⟩,⟨(R u126 Z3199 126),Z7032,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1376,Z5290,Z1376,Z1376⟩,⟨Z2409,Z6127,Z2409,Z2409⟩,⟨Z3456,Z7301,Z3456,Z3456⟩⟩,⟨⟨Z618,(R (R Z4849 u12 12) u76 76),Z618,Z618⟩,⟨Z1659,(R Z5424 u93 93),Z1659,Z1659⟩,⟨(R u56 Z2673 56),Z6484,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3710,(R Z7740 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z875,(R (R (R Z4975 u78 78) u93 93) u117 117),Z875,Z875⟩,⟨Z1902,(R (R Z5565 u93 93) u127 127),Z1902,Z1902⟩,⟨(R u57 Z2933 57),(R Z6814 u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R (R Z3976 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4444,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),(R Z5127 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 (R u99 Z2224 99) 107),(R Z5846 u127 127),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨(R u126 Z3303 126),Z7073,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5326 u90 90) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u40 Z2463 40),Z6224,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3524,Z7490,Z3524,Z3524⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R (R Z4882 u12 12) u76 76) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1723,Z5456,Z1723,Z1723⟩,⟨Z2726,(R Z6568 u28 28),Z2726,Z2726⟩,Z3759⟩,⟨⟨Z958,(R Z5002 u78 78),Z958,Z958⟩,⟨Z1957,Z5609,Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R Z6854 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4635 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5173 u84 84),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u107 Z2274 107),(R Z5964 u68 68),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3353,Z7104,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4802 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1574 u15 15),(R Z5347 u90 90),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6300,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3577,Z7579,Z3577,Z3577⟩⟩,⟨⟨Z773,(R (R Z4914 u78 78) u84 84),Z773,Z773⟩,⟨Z1760,(R Z5493 u127 127),Z1760,Z1760⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z6713 u68 68),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z3827⟩,⟨⟨(R Z992 u28 28),(R Z5040 u78 78),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5652 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 Z3029 57),Z6898,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4084 u78 78)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4739 u12 12) u76 76) u78 78),Z247,Z247⟩,⟨Z1352,(R Z5227 u93 93),Z1352,Z1352⟩,⟨Z2332,Z6036,Z2332,Z2332⟩,⟨Z3415,Z7141,Z3415,Z3415⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4826 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1634,(R (R Z5378 u90 90) u117 117),Z1634,Z1634⟩,⟨(R Z2637 u35 35),Z6400,(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3619,(R Z7633 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u1 Z821 1),(R (R (R Z4951 u78 78) u90 90) u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u99 Z1846 99),(R (R Z5531 u93 93) u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6746 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3866⟩,⟨⟨Z1079,(R (R Z5073 u84 84) u90 90),Z1079,Z1079⟩,⟨(R u121 Z2117 121),Z5715,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3117,Z6942,Z3117,Z3117⟩,(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4383 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1124,(R (R Z5107 u84 84) u93 93),Z1124,Z1124⟩,⟨(R Z2183 u122 122),(R Z5773 u127 127),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3207 126),Z7053,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1388,Z5305,Z1388,Z1388⟩,⟨(R (R Z2426 u15 15) u43 43),Z6148,(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨Z3472,Z7393,Z3472,Z3472⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z4857 u12 12) u76 76),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u1 Z1678 1),(R (R Z5430 u93 93) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u56 Z2683 56),Z6500,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3733,(R Z7757 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z4980 u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),(R (R Z5571 u93 93) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2938 57),(R (R Z6819 u28 28) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4467 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1183,(R Z5141 u84 84),Z1183,Z1183⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z5868 u127 127),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨Z3319,Z7080,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1470 u30 30),(R (R Z5330 u90 90) u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2499,Z6240,Z2499,Z2499⟩,⟨Z3547,Z7500,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u114 Z1741 114),(R Z5463 u127 127),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2740,Z6592,Z2740,Z2740⟩,Z3784⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5010 u78 78),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R Z1972 u104 104),Z5615,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2960 121),Z6884,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4648 u127 127),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u57 Z1242 57),(R (R Z5188 u84 84) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2282,(R Z5980 u68 68),Z2282,Z2282⟩,⟨Z3372,Z7116,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5356 u90 90),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u114 Z2590 114),Z6316,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3593,(R Z7588 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z4922 u78 78),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5510 u93 93),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R u56 Z2826 56),(R Z6720 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3833⟩,⟨⟨Z1038,(R (R (R Z5053 u78 78) u117 117) u127 127),Z1038,Z1038⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5667,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6919,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R (R Z4107 u78 78) u117 117)⟩⟩,⟨⟨⟨Z268,(R (R (R Z4744 u12 12) u76 76) u78 78),Z268,Z268⟩,⟨Z1360,(R Z5254 u117 117),Z1360,Z1360⟩,⟨Z2345,Z6052,Z2345,Z2345⟩,⟨Z3427,Z7159,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z4831 u12 12) u76 76),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1640,(R Z5395 u90 90),Z1640,Z1640⟩,⟨Z2646,(R Z6411 u28 28),Z2646,Z2646⟩,⟨Z3635,(R Z7651 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z840 65),(R Z4955 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1871,(R (R Z5538 u93 93) u117 117),Z1871,Z1871⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6782 u68 68),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z3875⟩,⟨⟨(R Z1097 u30 30),(R (R Z5081 u84 84) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5731 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R Z3121 u122 122),(R Z6961 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4407 u93 93) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1128,(R (R Z5113 u84 84) u93 93),Z1128,Z1128⟩,⟨(R Z2188 u122 122),(R Z5788 u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3228,Z7059,Z3228,Z3228⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R (R Z4770 u12 12) u76 76) u93 93),(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨Z1392,(R Z5314 u90 90),Z1392,Z1392⟩,⟨(R u107 Z2432 107),Z6176,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3501,Z7421,Z3501,Z3501⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4863 u12 12) u76 76),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u65 Z1695 65),(R Z5439 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u114 Z2694 114),Z6525,(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3739,Z7791,Z3739,Z3739⟩⟩,⟨⟨Z924,(R Z4986 u78 78),Z924,Z924⟩,⟨(R u40 Z1927 40),(R (R Z5586 u93 93) u127 127),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u57 Z2943 57),(R Z6836 u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4508,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u56 Z1195 56),(R Z5150 u84 84),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2254,Z5890,Z2254,Z2254⟩,⟨Z3323,Z7086,Z3323,Z3323⟩⟩,⟨⟨Z387,(R (R (R Z4792 u12 12) u76 76) u90 90),Z387,Z387⟩,⟨Z1553,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1553,Z1553⟩,⟨(R Z2504 u104 104),(R Z6256 u28 28),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3564,Z7518,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1749,Z5471,Z1749,Z1749⟩,⟨Z2745,Z6664,Z2745,Z2745⟩,Z3801⟩,⟨⟨Z974,(R Z5019 u78 78),Z974,Z974⟩,⟨(R Z1976 u104 104),Z5630,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6888,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R (R Z4048 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4715 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5201 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2308,(R Z5996 u68 68),Z2308,Z2308⟩,⟨Z3378,Z7126,Z3378,Z3378⟩⟩,⟨⟨Z450,(R (R (R Z4815 u12 12) u76 76) u93 93),Z450,Z450⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5365 u90 90),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6348,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3609,(R Z7594 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z4933 u78 78) u117 117),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R u40 Z1829 40),(R (R Z5517 u93 93) u117 117),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u56 Z2830 56),(R Z6733 u68 68),(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3854⟩,⟨⟨Z1047,(R Z5061 u84 84),Z1047,Z1047⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5686 u127 127),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6926,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,(R (R Z4120 u78 78) u127 127)⟩⟩,⟨⟨⟨Z292,(R (R (R (R Z4750 u12 12) u76 76) u78 78) u127 127),Z292,Z292⟩,⟨(R Z1365 u28 28),Z5260,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),Z6068,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,(R Z7217 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z531,(R (R (R Z4837 u12 12) u76 76) u127 127),Z531,Z531⟩,⟨Z1646,(R (R Z5402 u90 90) u127 127),Z1646,Z1646⟩,⟨(R u99 Z2655 99),Z6440,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3675,(R Z7691 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z849 65),(R Z4961 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,(R Z5544 u93 93),Z1879,Z1879⟩,⟨(R u56 (R u40 Z2884 40) 56),(R (R Z6796 u28 28) u68 68),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,Z3879⟩,⟨⟨Z1103,(R Z5089 u84 84),Z1103,Z1103⟩,⟨Z2151,(R Z5743 u117 117),Z2151,Z2151⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6980,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4284 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4419 u93 93) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),(R Z5120 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z5833 u117 117),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R Z3233 u64 64),Z7069,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4774 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5319 u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2451 u127 127),Z6192,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3517,(R Z7449 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z654,(R (R Z4876 u12 12) u76 76),Z654,Z654⟩,⟨(R u65 Z1703 65),Z5447,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6535 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3753,Z7851,Z3753,Z3753⟩⟩,⟨⟨(R Z940 u3 3),(R Z4991 u78 78),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u40 Z1936 40),Z5598,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u57 Z2947 57),(R (R Z6842 u28 28) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4004 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4575 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1222,(R (R Z5156 u84 84) u127 127),Z1222,Z1222⟩,⟨(R u107 Z2269 107),Z5930,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3339,Z7096,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1560,(R Z5341 u90 90),Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z6284,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3570,Z7562,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4907 u78 78) u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u114 Z1755 114),Z5486,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u62 Z2781 62),Z6700,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3808⟩,⟨⟨Z982,(R Z5034 u78 78),Z982,Z982⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5637 u127 127),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3018,Z6892,Z3018,Z3018⟩,(R (R Z4067 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R (R Z4735 u12 12) u76 76) u78 78) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5212,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2318 u46 46),(R Z6028 u68 68),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3385,(R Z7131 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4821 u12 12) u76 76) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5372 u90 90) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z6364 u28 28),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3614,Z7603,Z3614,Z3614⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z4941 u78 78) u90 90),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u40 Z1835 40),(R Z5522 u93 93),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2836,(R (R Z6738 u28 28) u68 68),Z2836,Z2836⟩,Z3861⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z5068 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2100 57),(R Z5701 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6934,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R Z297 u78 78),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1370,(R Z5267 u127 127),Z1370,Z1370⟩,⟨(R u126 Z2391 126),Z6104,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3451,Z7294,Z3451,Z3451⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4844 u12 12) u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1654,(R Z5418 u93 93),Z1654,Z1654⟩,⟨Z2661,Z6460,Z2661,Z2661⟩,⟨Z3691,Z7719,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4968 u78 78) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R (R Z5550 u93 93) u127 127),Z1894,Z1894⟩,⟨(R u56 Z2891 56),(R Z6807 u68 68),(R u56 Z2891 56),(R u56 Z2891 56)⟩,Z3883⟩,⟨⟨Z1110,(R Z5095 u84 84),Z1110,Z1110⟩,⟨(R Z2162 u46 46),(R Z5752 u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6993 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4372 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1119,(R (R Z5103 u84 84) u93 93),Z1119,Z1119⟩,⟨Z2175,Z5769,Z2175,Z2175⟩,⟨(R u126 Z3201 126),Z7037,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u15 15),(R (R (R Z4760 u12 12) u76 76) u84 84),(R (R u7 (R Z317 u3 3) 7) u15 15),(R (R u7 (R Z317 u3 3) 7) u15 15)⟩,⟨Z1379,(R Z5294 u117 117),Z1379,Z1379⟩,⟨Z2415,(R Z6131 u28 28),Z2415,Z2415⟩,⟨Z3458,Z7303,Z3458,Z3458⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4852 u12 12) u76 76),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1666 1),(R Z5426 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2674,Z6488,Z2674,Z2674⟩,⟨Z3713,(R Z7742 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R Z887 u50 50),(R (R Z4977 u78 78) u93 93),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1919,(R Z5567 u93 93),Z1919,Z1919⟩,⟨(R u57 Z2935 57),(R Z6815 u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4452,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R Z5128 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R (R Z5849 u117 117) u127 127),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u126 Z3306 126),Z7076,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,(R (R Z5327 u90 90) u93 93),Z1461,Z1461⟩,⟨(R u40 Z2472 40),Z6228,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3527,(R Z7491 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4884 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1734,Z5457,Z1734,Z1734⟩,⟨Z2729,Z6572,Z2729,Z2729⟩,Z3762⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5005 u78 78),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1968,Z5610,Z1968,Z1968⟩,⟨(R u121 Z2957 121),(R Z6855 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4636 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5174 u84 84) u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2276 107),(R Z5968 u68 68),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3355,Z7105,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4803 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1577 u15 15),(R Z5350 u90 90),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6304,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3579,Z7584,Z3579,Z3579⟩⟩,⟨⟨Z774,(R (R Z4916 u78 78) u84 84),Z774,Z774⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5502 u127 127),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z6715 u68 68),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,Z3828⟩,⟨⟨(R Z996 u28 28),(R (R Z5041 u78 78) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u71 Z2018 71),(R Z5659 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3031 57),Z6899,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4091 u78 78)⟩⟩,⟨⟨⟨Z262,(R (R (R Z4740 u12 12) u76 76) u78 78),Z262,Z262⟩,⟨Z1353,(R (R Z5231 u93 93) u117 117),Z1353,Z1353⟩,⟨Z2336,Z6040,Z2336,Z2336⟩,⟨Z3422,Z7143,Z3422,Z3422⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4827 u12 12) u76 76),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1637,(R Z5380 u90 90),Z1637,Z1637⟩,⟨(R u99 Z2642 99),Z6404,(R u99 Z2642 99),(R u99 Z2642 99)⟩,⟨Z3620,Z7639,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4952 u78 78) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1847 99),(R Z5532 u93 93),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6747 u68 68),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,Z3868⟩,⟨⟨Z1080,(R (R (R Z5074 u84 84) u90 90) u93 93),Z1080,Z1080⟩,⟨(R u121 Z2119 121),(R Z5716 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3118 u122 122),Z6955,(R Z3118 u122 122),(R Z3118 u122 122)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4384 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1125,(R (R Z5108 u84 84) u93 93),Z1125,Z1125⟩,⟨(R Z2185 u122 122),(R Z5779 u117 117),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3208 126),Z7054,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1389,(R Z5308 u117 117),Z1389,Z1389⟩,⟨(R (R Z2427 u15 15) u43 43),Z6160,(R (R Z2427 u15 15) u43 43),(R (R Z2427 u15 15) u43 43)⟩,⟨Z3475,Z7397,Z3475,Z3475⟩⟩,⟨⟨Z638,(R (R (R Z4858 u12 12) u76 76) u127 127),Z638,Z638⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5433,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u56 Z2684 56),Z6504,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3735,(R Z7764 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z917,(R Z4981 u78 78),Z917,Z917⟩,⟨(R Z1923 u117 117),(R (R Z5577 u93 93) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2939 57),(R (R Z6829 u28 28) u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z3987 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4468 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1187,(R (R Z5144 u84 84) u117 117),Z1187,Z1187⟩,⟨(R u107 Z2238 107),(R (R Z5871 u117 117) u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3320,Z7082,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1471 u30 30),(R (R Z5332 u90 90) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2501 u104 104),Z6244,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3548,Z7508,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,Z5465,Z1743,Z1743⟩,⟨Z2741,Z6596,Z2741,Z2741⟩,Z3787⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5011 u78 78) u127 127),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z1973 u104 104),(R Z5616 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2961 121),Z6885,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R Z4659 u117 117),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨(R u57 Z1248 57),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2285,(R Z5984 u68 68),Z2285,Z2285⟩,⟨Z3373,(R Z7118 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z436,(R (R (R Z4812 u12 12) u76 76) u127 127),Z436,Z436⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5358 u90 90),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u114 Z2596 114),Z6328,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3594,(R Z7589 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z4926 u78 78),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z5511 u93 93),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u56 Z2827 56),(R (R Z6721 u28 28) u68 68),(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3835⟩,⟨⟨Z1041,(R (R Z5056 u78 78) u127 127),Z1041,Z1041⟩,⟨(R u71 Z2023 71),(R Z5671 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z6920,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4115 u78 78)⟩⟩,⟨⟨⟨Z269,(R (R (R Z4746 u12 12) u76 76) u78 78),Z269,Z269⟩,⟨(R Z1362 u28 28),Z5256,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2346,Z6056,Z2346,Z2346⟩,⟨Z3428,Z7168,Z3428,Z3428⟩⟩,⟨⟨(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R (R Z4833 u12 12) u76 76),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43)⟩,⟨Z1641,(R (R Z5396 u90 90) u127 127),Z1641,Z1641⟩,⟨(R u99 Z2647 99),(R Z6412 u28 28),(R u99 Z2647 99),(R u99 Z2647 99)⟩,⟨Z3661,Z7683,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z843 65),(R Z4956 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1874,(R Z5540 u93 93),Z1874,Z1874⟩,⟨(R u56 Z2879 56),(R Z6791 u68 68),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z3876⟩,⟨⟨(R Z1098 u30 30),(R (R Z5086 u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),(R Z5734 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3123 u122 122),Z6969,(R Z3123 u122 122),(R Z3123 u122 122)⟩,(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4408 u93 93) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2216 107),Z5818,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3229,Z7062,Z3229,Z3229⟩⟩,⟨⟨Z334,(R (R Z4771 u12 12) u76 76),Z334,Z334⟩,⟨Z1393,(R Z5315 u90 90),Z1393,Z1393⟩,⟨(R u107 Z2434 107),Z6180,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3503,Z7442,Z3503,Z3503⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4864 u12 12) u76 76) u117 117),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5441,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u114 Z2695 114),Z6528,(R u114 Z2695 114),(R u114 Z2695 114)⟩,⟨Z3741,Z7792,Z3741,Z3741⟩⟩,⟨⟨Z926,(R (R Z4987 u78 78) u117 117),Z926,Z926⟩,⟨(R u40 Z1928 40),Z5588,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u57 Z2944 57),(R Z6837 u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4540 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u56 Z1197 56),(R Z5152 u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2256,Z5898,Z2256,Z2256⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,(R (R Z5338 u90 90) u93 93),Z1554,Z1554⟩,⟨(R Z2505 u104 104),Z6260,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3566,Z7520,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R (R Z4900 u12 12) u76 76) u117 117) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u114 Z1750 114),(R Z5472 u127 127),(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2772,Z6668,Z2772,Z2772⟩,Z3803⟩,⟨⟨Z976,(R (R Z5020 u78 78) u127 127),Z976,Z976⟩,⟨Z1977,(R Z5631 u127 127),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6889,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4055 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4731 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5204 u90 90) u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2310,(R Z6008 u68 68),Z2310,Z2310⟩,⟨Z3380,Z7127,Z3380,Z3380⟩⟩,⟨⟨Z458,(R (R (R Z4816 u12 12) u76 76) u93 93),Z458,Z458⟩,⟨Z1606,(R Z5366 u90 90),Z1606,Z1606⟩,⟨(R (R u114 Z2608 114) u122 122),Z6352,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3610,(R Z7595 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z4937 u78 78) u90 90),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨(R u40 Z1831 40),(R Z5519 u93 93),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u56 Z2831 56),(R Z6734 u68 68),(R u56 Z2831 56),(R u56 Z2831 56)⟩,Z3858⟩,⟨⟨Z1049,(R Z5062 u84 84),Z1049,Z1049⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5691,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3071,Z6928,Z3071,Z3071⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1366 u28 28),Z5261,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2382 126),Z6080,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,(R Z7248 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u107 Z532 107),(R (R Z4838 u12 12) u76 76),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1649,(R (R Z5411 u90 90) u127 127),Z1649,Z1649⟩,⟨(R u99 Z2656 99),Z6448,(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3677,(R Z7695 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4962 u78 78) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,(R Z5546 u93 93),Z1885,Z1885⟩,⟨(R u56 Z2885 56),(R Z6802 u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z3880⟩,⟨⟨Z1104,(R Z5090 u84 84),Z1104,Z1104⟩,⟨(R Z2157 u46 46),(R Z5746 u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6988,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4420 u93 93) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),(R Z5122 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2221 107),(R (R Z5834 u117 117) u127 127),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R Z3234 u64 64),Z7070,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4776 u12 12) u76 76),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5320 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2454,(R Z6196 u28 28),Z2454,Z2454⟩,⟨Z3519,Z7457,Z3519,Z3519⟩⟩,⟨⟨Z657,(R (R Z4878 u12 12) u76 76),Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z5450 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2720,(R Z6536 u28 28),Z2720,Z2720⟩,Z3754⟩,⟨⟨(R Z941 u3 3),(R Z4992 u78 78),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u40 Z1937 40),Z5601,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u57 Z2948 57),(R (R Z6844 u28 28) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4583,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5165 u84 84),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u107 Z2270 107),Z5942,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3341,(R Z7097 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1564,(R Z5342 u90 90),Z1564,Z1564⟩,⟨(R u57 Z2521 57),Z6288,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,Z7566,Z3572,Z3572⟩⟩,⟨⟨Z754,(R (R Z4909 u78 78) u84 84),Z754,Z754⟩,⟨Z1756,(R Z5487 u127 127),Z1756,Z1756⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6704,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3809⟩,⟨⟨Z983,(R (R Z5035 u78 78) u127 127),Z983,Z983⟩,⟨(R u7 Z1992 7),(R Z5643 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),Z6893,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4071 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4736 u12 12) u76 76) u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1312 u28 28),(R Z5218 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2319 u46 46),Z6029,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3386,(R Z7134 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5374 u90 90),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2613,Z6368,Z2613,Z2613⟩,⟨Z3615,Z7608,Z3615,Z3615⟩⟩,⟨⟨Z811,(R (R Z4942 u78 78) u90 90),Z811,Z811⟩,⟨(R u40 Z1836 40),(R Z5524 u93 93),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2837,(R Z6739 u68 68),Z2837,Z2837⟩,Z3862⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5069 u84 84) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2102 57),(R (R Z5704 u117 117) u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6936 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z298 u78 78),(R (R (R Z4755 u12 12) u76 76) u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1372,(R Z5273 u117 117),Z1372,Z1372⟩,⟨(R Z2396 u78 78),Z6108,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3452,Z7295,Z3452,Z3452⟩⟩,⟨⟨Z599,(R (R (R Z4845 u12 12) u76 76) u117 117),Z599,Z599⟩,⟨Z1655,(R Z5419 u93 93),Z1655,Z1655⟩,⟨Z2666,Z6464,Z2666,Z2666⟩,⟨Z3696,Z7728,Z3696,Z3696⟩⟩,⟨⟨Z859,(R (R Z4969 u78 78) u93 93),Z859,Z859⟩,⟨Z1895,(R Z5559 u93 93),Z1895,Z1895⟩,⟨(R u56 (R u40 Z2894 40) 56),(R (R Z6808 u28 28) u68 68),(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,Z3885⟩,⟨⟨Z1112,(R Z5097 u84 84),Z1112,Z1112⟩,⟨Z2166,Z5763,Z2166,Z2166⟩,⟨(R u126 Z3195 126),(R Z6995 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4312 u90 90) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31700 ok31700)
