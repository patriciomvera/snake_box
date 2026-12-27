import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s37790 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10470088732) (lf 96768029655088) (lf 90117)) (node (lf 30239321546787) (lf 1116994970222805032) (lf 30239321546787) (lf 30239321546787)) (node (lf 99740291179273090748661770) (lf 1117004865827848268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 8781343808202534502408) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 1026920779659116598) (lf 7969903260431649685546) (lf 1663115)) (node (lf 3288719403) (lf 109962706092076) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 1130514566271811592) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 7453151215494289850380) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 1117015862219309152) (lf 8781560010671462629438) (lf 1220629)) (node (lf 34638576115739) (lf 123152416636980) (lf 34638576115739) (lf 34638576115739)) (node (lf 17248821471) (lf 1130494776672829472) (lf 17248821471) (lf 17248821471)) (node (lf 3457325) (lf 999880487445495828) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 102265050841116) (lf 103914386137229) (lf 103914386137229)) (node (lf 5570650179) (lf 1008908578226700346) (lf 5570650179) (lf 5570650179)) (node (lf 7047028777) (lf 1130534360165761072) (lf 7047028777) (lf 7047028777)) (node (lf 3440993) (lf 6272640667264605274138) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138823) (lf 125353386082344) (lf 1071965573972082758) (lf 1138823)) (node (lf 57727649128487) (lf 112155958018088) (lf 57727649128487) (lf 57727649128487)) (node (lf 15906480269) (lf 1117015860944044122) (lf 15906480269) (lf 15906480269)) (node (lf 7986798679) (lf 7010510420318724866056) (lf 7986798679) (lf 7986798679))) (node (node (lf 7526974222789667537028) (lf 1026922978950807610) (lf 891809487940780080) (lf 7526974222789667537028)) (node (lf 35737416605713) (lf 9150611975841031946284) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101272265) (lf 1044912087619141644) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 855774098549620748) (lf 3195149) (lf 3195149))) (node (node (lf 12416360585) (lf 868363) (lf 8781650089261079969866) (lf 12416360585)) (node (lf 12953559197) (lf 7527136373262611120182) (lf 12953559197) (lf 12953559197)) (node (lf 107598678076773038304280644) (lf 96768030105648) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473723) (lf 891800691847462934) (lf 3473723) (lf 3473723))) (node (node (lf 6375858207) (lf 918820093004709916) (lf 6375858207) (lf 6375858207)) (node (lf 1630279) (lf 1008911876090413120) (lf 1630279) (lf 1630279)) (node (lf 61030076604459) (lf 1130522266477199422) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 855768596159643674) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 94567060389932) (lf 891813892429758502) (lf 4630618117)) (node (lf 102815948431523) (lf 125351439925288) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 126459138850916) (lf 16040714443) (lf 16040714443)) (node (lf 141303956054201) (lf 101164197117960) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1695883) (lf 1035937874786959432) (lf 972881985465417790) (lf 1695883)) (node (lf 3959873587) (lf 12482723892) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961290) (lf 137999849668630) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227927) (lf 7969849200743446724620) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 10469310492) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935583390) (lf 12214517814) (lf 105565935583390) (lf 105565935583390)) (node (lf 65428391780391) (lf 137999849914406) (lf 65428391780391) (lf 65428391780391)) (node (lf 3162439) (lf 909823886718533654) (lf 3162439) (lf 3162439))) (node (node (lf 123705863954589) (lf 125354795368476) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035937878814244998) (lf 8486421118188385828936) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676941) (lf 1130534362850115672) (lf 15906676941) (lf 15906676941)) (node (lf 3424633) (lf 7453250305681208459296) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122313) (lf 125353386082356) (lf 7969885243834116915238) (lf 1122313)) (node (lf 130304007577771) (lf 819749695953223724) (lf 130304007577771) (lf 130304007577771)) (node (lf 123158994157712) (lf 137997836271624) (lf 123158994157712) (lf 123158994157712)) (node (lf 2056429) (lf 1044909887320522760) (lf 2056429) (lf 2056429))) (node (node (lf 10805715081) (lf 126452897726550) (lf 999917876880851032) (lf 10805715081)) (node (lf 65424633159703) (lf 112156226453556) (lf 65424633159703) (lf 65424633159703)) (node (lf 15034212558) (lf 765696606900404250) (lf 15034212558) (lf 15034212558)) (node (lf 3277089) (lf 7010456383720266088468) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 10469408796) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171361) (lf 105565599039546) (lf 106115557171361) (lf 106115557171361)) (node (lf 9076870067985174806694) (lf 909820591472197674) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359063) (lf 999907975236206614) (lf 3359063) (lf 3359063))) (node (node (lf 12013838499) (lf 109955995041832) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 136352864600136) (lf 13490512009) (lf 13490512009)) (node (lf 7449976881) (lf 7969660047360073564168) (lf 7449976881) (lf 7449976881)) (node (lf 85770966990876) (lf 792724804888559654) (lf 85770966990876) (lf 85770966990876))))) (node (node (node (node (lf 286727) (lf 9060122664) (lf 999895885306118192) (lf 286727)) (node (lf 88858040197222780681601030) (lf 105559156588584) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 927853687049044106) (lf 7114276950) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 747687707224096776) (lf 2056403) (lf 2056403))) (node (node (lf 42333143932933) (lf 100064618692662) (lf 8781695107665167712298) (lf 42333143932933)) (node (lf 3154468903) (lf 9150503889449974857772) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 137998104707084) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 909804095509020684) (lf 3350935) (lf 3350935))) (node (node (lf 10537312403) (lf 1035953267681312868) (lf 972886377069330500) (lf 10537312403)) (node (lf 11585104751532957909018) (lf 1117018059967332404) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17248821409) (lf 1130507970812559392) (lf 17248821409) (lf 17248821409)) (node (lf 3260721) (lf 8560181044298291658772) (lf 3260721) (lf 3260721))) (node (node (lf 846763051944411276) (lf 8265006121918684200988) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235342531) (lf 1035930175990972474) (lf 15235342531) (lf 15235342531)) (node (lf 136904835915977) (lf 138001998348358) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375461) (lf 7453232287984164061210) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204363) (lf 126453166161960) (lf 1071984265669754984) (lf 1204363)) (node (lf 1333122667058085896) (lf 1117004865827602472) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 6375989323) (lf 15301640282) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 828755799051681800) (lf 16712130743) (lf 16712130743))) (node (node (lf 139275) (lf 12482723851) (lf 7969885249331675054128) (lf 139275)) (node (lf 4362477609) (lf 11543593004) (lf 4362477609) (lf 4362477609)) (node (lf 1777865) (lf 1130491477332590612) (lf 1777865) (lf 1777865)) (node (lf 3162383) (lf 999889286625738764) (lf 3162383) (lf 3162383))) (node (node (lf 14563942537) (lf 16643981323) (lf 14563942537) (lf 14563942537)) (node (lf 35738356244535) (lf 8486403093894271664182) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474425509) (lf 16845668420) (lf 128108474425509) (lf 128108474425509)) (node (lf 3277119) (lf 96768029491222) (lf 3277119) (lf 3277119))) (node (node (lf 12819095707) (lf 85769021210652) (lf 12819095707) (lf 12819095707)) (node (lf 56630687899719) (lf 105560230543424) (lf 56630687899719) (lf 56630687899719)) (node (lf 109412288167125515646877738) (lf 138001997414468) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457393) (lf 909811792090791962) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074084997) (lf 94567328989228) (lf 1044936279760633894) (lf 11074084997)) (node (lf 102266058326154) (lf 15435874344) (lf 102266058326154) (lf 102266058326154)) (node (lf 13893214409) (lf 15435907174) (lf 13893214409) (lf 13893214409)) (node (lf 1153058410315055288) (lf 999900281473581064) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 927828394321723526) (lf 112159514902604) (lf 118759604551748) (lf 927828394321723526)) (node (lf 12550824083) (lf 105559156588596) (lf 12550824083) (lf 12550824083)) (node (lf 6510321755) (lf 138001460477974) (lf 6510321755) (lf 6510321755)) (node (lf 3162395) (lf 7453376395475658784780) (lf 3162395) (lf 3162395))) (node (node (lf 85232590831888008332066826) (lf 8264916049926136627228) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 100062672404534) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108608643239) (lf 1130514568285077542) (lf 128108608643239) (lf 128108608643239)) (node (lf 3293511) (lf 111063023042582) (lf 3293511) (lf 3293511))) (node (node (lf 15100813469) (lf 136349911810076) (lf 15100813469) (lf 15100813469)) (node (lf 48933166964805) (lf 13422477384) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960551) (lf 630578716099051528) (lf 7449960551) (lf 7449960551)) (node (lf 3539321) (lf 7969849211738563002400) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79791760605864921497911300) (lf 425991) (lf 8191264187117543702566) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 7527109346167288709164) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 747672312786239496) (lf 6107586627) (lf 6107586627)) (node (lf 1941693) (lf 8560181037701221892104) (lf 1941693) (lf 1941693))) (node (node (lf 1319057) (lf 1106006) (lf 1071984267011932264) (lf 1319057)) (node (lf 855785096552530086) (lf 1117004865827602484) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 123160269275294) (lf 1130507970409906202) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 7453205263087864905748) (lf 3260711) (lf 3260711))) (node (node (lf 51129505521677) (lf 8264961085922410414108) (lf 51129505521677) (lf 51129505521677)) (node (lf 141300197695649) (lf 109963645616186) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121032807) (lf 1130531061228175402) (lf 8121032807) (lf 8121032807)) (node (lf 3277145) (lf 999917870841004054) (lf 3277145) (lf 3277145))) (node (node (lf 15235080355) (lf 125351036878888) (lf 15235080355) (lf 15235080355)) (node (lf 15638143177) (lf 13690912844) (lf 15638143177) (lf 15638143177)) (node (lf 202317522370608) (lf 855758700152012808) (lf 202317522370608) (lf 202317522370608)) (node (lf 85771235524636) (lf 909818395200405542) (lf 85771235524636) (lf 85771235524636))))) (node (node (node (node (lf 548883) (lf 102263909990440) (lf 118759605174360) (lf 548883)) (node (lf 88859811120685952352403462) (lf 1116998268757737512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263322349706) (lf 125351439925334) (lf 113263322349706) (lf 113263322349706)) (node (lf 1728691) (lf 855774098281185288) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017446539126980612) (lf 12214919222) (lf 972878686393663536) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 11543429164) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348809) (lf 1130494775330652172) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 828747003226963980) (lf 3383707) (lf 3383707))) (node (node (lf 10256632915856606773254) (lf 126453166194790) (lf 999917870841004100) (lf 10256632915856606773254)) (node (lf 9224227824150620029082) (lf 16643981364) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181492323) (lf 909815093914058784) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 90170288455702) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 8265042150715703230492) (lf 2214846487) (lf 2214846487)) (node (lf 42336097181763) (lf 136351925076026) (lf 42336097181763) (lf 42336097181763)) (node (lf 128108541542600) (lf 138003608961118) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539301) (lf 828755800259641370) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597587) (lf 1105960) (lf 8191120071929467584550) (lf 1597587)) (node (lf 32438613270563) (lf 123151745499176) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449862223) (lf 16643981402) (lf 7449862223) (lf 7449862223)) (node (lf 13872496543863466164312) (lf 8191120055436793167880) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 385035) (lf 105560230330375) (lf 8191264192615101841456) (lf 385035)) (node (lf 105564995944592) (lf 918834384642424884) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711950553) (lf 1130500273425743892) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 7453232280287582666764) (lf 3293455) (lf 3293455))) (node (node (lf 118757994430600) (lf 837755296490520604) (lf 118757994430600) (lf 118757994430600)) (node (lf 96111964126363120197550110) (lf 918834385582129206) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 127558718603428) (lf 127554355683432) (lf 127558718603428) (lf 127558718603428)) (node (lf 3440961) (lf 855775192826560534) (lf 3440961) (lf 3440961))) (node (node (lf 1318945) (lf 1116978477548650524) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 9150611986836148224064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742797) (lf 1130522267014070342) (lf 7315742797) (lf 7315742797)) (node (lf 3391859) (lf 8191327230915257237530) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1105927) (lf 100064618266676) (lf 7969849215037097885734) (lf 1105927)) (node (lf 59926403964941) (lf 837764092583641132) (lf 59926403964941) (lf 59926403964941)) (node (lf 13758963857) (lf 138000118751274) (lf 13758963857) (lf 13758963857)) (node (lf 1007723) (lf 7305766411889671651336) (lf 1007723) (lf 1007723))) (node (node (lf 3288473613) (lf 1117004867103031372) (lf 972886383511928902) (lf 3288473613)) (node (lf 169332575739924) (lf 12885426228) (lf 169332575739924) (lf 169332575739924)) (node (lf 6510321693) (lf 111058929401878) (lf 6510321693) (lf 6510321693)) (node (lf 3293467) (lf 8781559983183671934988) (lf 3293467) (lf 3293467))) (node (node (lf 6862900449933387776138) (lf 864776894657495068) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1441187619047604256) (lf 1026920777712959542) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608413863) (lf 1071947978631921702) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244363) (lf 909831583300042774) (lf 3244363) (lf 3244363))) (node (node (lf 8265006124671624773776) (lf 1008900880973791272) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933166964745) (lf 1008916274808094792) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449927727) (lf 7305541231908302716936) (lf 7449927727) (lf 7449927727)) (node (lf 3391869) (lf 972865486348386336) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1138699) (lf 837769595577647158) (lf 7010555475006696325162) (lf 1138699)) (node (lf 103915460010125) (lf 864785692495446060) (lf 103915460010125) (lf 103915460010125)) (node (lf 1769682) (lf 101164197568520) (lf 1769682) (lf 1769682)) (node (lf 17248821441) (lf 8560199052099731406856) (lf 17248821441) (lf 17248821441))) (node (node (lf 1812111379) (lf 126453166162010) (lf 999903577189679166) (lf 1812111379)) (node (lf 1107989974287311014) (lf 125351037157428) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 53332690018337) (lf 909811795379175450) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 7453232284685629177876) (lf 3162411) (lf 3162411))) (node (node (lf 10478164980977407000588) (lf 100066027552796) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9445602264933595545760) (lf 9150503897146556252218) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273269289) (lf 138000521003056) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391835) (lf 7010483408616565243930) (lf 3391835) (lf 3391835))) (node (node (lf 125905692565637) (lf 837769590141796392) (lf 125905692565637) (lf 125905692565637)) (node (lf 1044953874296258696) (lf 8412724216084984234060) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 974899) (lf 972852292208476168) (lf 974899) (lf 974899)) (node (lf 900805696709787676) (lf 101166479605802) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 1138821) (lf 9060401192) (lf 111061680865348) (lf 1138821)) (node (lf 1035927981061849222) (lf 1026930672914726952) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601153092) (lf 16643981398) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 958517) (lf 972867688593031176) (lf 958517) (lf 958517))) (node (node (lf 112710479093893) (lf 918836587893719098) (lf 7305766433879904206896) (lf 112710479093893)) (node (lf 35737416622121) (lf 1008900881645305900) (lf 35737416622121) (lf 35737416622121)) (node (lf 12691900407449987498056) (lf 1130507969470382092) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260681) (lf 7010483400919983849484) (lf 3260681) (lf 3260681))) (node (node (lf 84023517546408279781031942) (lf 15436177510) (lf 8560199086184591867974) (lf 84023517546408279781031942)) (node (lf 12953559227) (lf 8486340043499488362550) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 1130534359092019232) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 855768595756695574) (lf 3522871) (lf 3522871))) (node (node (lf 4228112411) (lf 918820091662532636) (lf 4228112411) (lf 4228112411)) (node (lf 11953832472922519257092) (lf 109964048269376) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61030211084331) (lf 1130512370872401982) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359083) (lf 7010555466210603302938) (lf 3359083) (lf 3359083)))) (node (node (node (lf 872488965) (lf 819749699509993516) (lf 7305703377987562766374) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 1026943867054456872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1827023) (lf 1117015860944126048) (lf 1827023) (lf 1827023)) (node (lf 136905775456473) (lf 7305703361494888349704) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187975) (lf 12886040640) (lf 8560262124484747264048) (lf 1187975)) (node (lf 105564995944592) (lf 12214255668) (lf 105564995944592) (lf 105564995944592)) (node (lf 51133398212635) (lf 1130534358286712852) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227925) (lf 7453277316283856453644) (lf 3227925) (lf 3227925))) (node (node (lf 972878685320413320) (lf 85767947091996) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115691405495) (lf 112162400469046) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029942616135) (lf 792724802137096230) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 101166478606358) (lf 3547567) (lf 3547567))) (node (node (lf 87046201075363972919820304) (lf 1008892085552283676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127007486189767) (lf 136352327729216) (lf 127007486189767) (lf 127007486189767)) (node (lf 892973) (lf 1130522267282505802) (lf 892973) (lf 892973)) (node (lf 3539315) (lf 909817295420342304) (lf 3539315) (lf 3539315)))) (node (node (node (lf 581639) (lf 112159246352436) (lf 891803990382641190) (lf 581639)) (node (lf 1351139264859291660) (lf 94564040212524) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 1008919579920498832) (lf 138003608412254) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 1007725) (lf 891787497708224520) (lf 1007725) (lf 1007725))) (node (node (lf 9731940489) (lf 123154362794070) (lf 972888582535184458) (lf 9731940489)) (node (lf 30239992635415) (lf 1008916274136809524) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690034767) (lf 138004682096662) (lf 53332690034767) (lf 53332690034767)) (node (lf 3522845) (lf 720657306387398676) (lf 3522845) (lf 3522845))) (node (node (lf 837756402512576650) (lf 85767947190300) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115691389089) (lf 136351656640566) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870068535266394278) (lf 1130507971483648042) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391821) (lf 108856349327382) (lf 3391821) (lf 3391821))) (node (node (lf 6644097059) (lf 1116987273641295912) (lf 6644097059) (lf 6644097059)) (node (lf 57729259970569) (lf 9150611991234194735176) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040902862) (lf 828743704423596040) (lf 16040902862) (lf 16040902862)) (node (lf 3506557) (lf 8191264183819008819232) (lf 3506557) (lf 3506557)))) (node (node (node (lf 614411) (lf 100064618528822) (lf 7453340383171314171946) (lf 614411)) (node (lf 8707655931444491223180) (lf 9150449846254446313516) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1769620) (lf 891787500862357512) (lf 1769620) (lf 1769620)) (node (lf 3195139) (lf 8781650052977196253192) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 737287) (lf 8560181067388035842110) (lf 10403094675)) (node (lf 16711622839) (lf 125351037190196) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457348640) (lf 1130525562596212762) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309867) (lf 909828289731313684) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 837755298638151708) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 12482953274) (lf 1597507) (lf 1597507)) (node (lf 66527500738601) (lf 1130514568956166192) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539291) (lf 792723704705843226) (lf 3539291) (lf 3539291))) (node (node (lf 125355399856260) (lf 100062672109608) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979623499) (lf 1026932872340865100) (lf 58829979623499) (lf 58829979623499)) (node (lf 811059) (lf 6493947543058389352456) (lf 811059) (lf 811059)) (node (lf 1026906486276390940) (lf 972870989006962730) (lf 1026906486276390940) (lf 1026906486276390940)))))) (node (node (node (node (node (lf 155653) (lf 10469212171) (lf 891809494249029680) (lf 155653)) (node (lf 30239724216359) (lf 12482723880) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385855918090) (lf 13691076684) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 738678308946051080) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 1026920779927552054) (lf 8191264189316566958122) (lf 1155085)) (node (lf 3288719399) (lf 918828888023990316) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470535) (lf 1130525561388253192) (lf 52232641470535) (lf 52232641470535)) (node (lf 3285391) (lf 693631310174011404) (lf 3285391) (lf 3285391))) (node (node (lf 10182836931262867980292) (lf 15033491552) (lf 8191327250706466537534) (lf 10182836931262867980292)) (node (lf 34638576050203) (lf 1117015860944044084) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321377) (lf 1130496975696117792) (lf 15101321377) (lf 15101321377)) (node (lf 3522861) (lf 7453376399873705295892) (lf 3522861) (lf 3522861))) (node (node (lf 720662262378037388) (lf 7527136358968959959068) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 6644392003) (lf 123157785346106) (lf 6644392003) (lf 6644392003)) (node (lf 66527500509225) (lf 138001461477438) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490145) (lf 828753601236353050) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204359) (lf 125353654517800) (lf 999910178957279306) (lf 1204359)) (node (lf 57727112241161) (lf 112156226453544) (lf 57727112241161) (lf 57727112241161)) (node (lf 129756131049612) (lf 15033172058) (lf 129756131049612) (lf 129756131049612)) (node (lf 7986798647) (lf 7305658325498614562824) (lf 7986798647) (lf 7986798647))) (node (node (lf 7527046280383705464964) (lf 102263910383674) (lf 909823886718697520) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 125355869110316) (lf 4362477613) (lf 4362477613)) (node (lf 16711950553) (lf 1130534357749841932) (lf 16711950553) (lf 16711950553)) (node (lf 3244301) (lf 891802895568650252) (lf 3244301) (lf 3244301))) (node (node (lf 14563844233) (lf 1138794) (lf 8781695125257353756746) (lf 14563844233)) (node (lf 12684992669) (lf 105565330604086) (lf 12684992669) (lf 12684992669)) (node (lf 13134604257418583777378) (lf 138000521789488) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3522875) (lf 909815090625380374) (lf 3522875) (lf 3522875))) (node (node (lf 10805829787) (lf 112160655638556) (lf 10805829787) (lf 10805829787)) (node (lf 43435608825923) (lf 105560230510656) (lf 43435608825923) (lf 43435608825923)) (node (lf 58830516477995) (lf 1130525565012131902) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375473) (lf 7453340374375221149722) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630683653) (lf 94567328858156) (lf 909828290939273254) (lf 4630683653)) (node (lf 94569476931722) (lf 1117018059967332392) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966972615) (lf 1117018059967381604) (lf 14966972615) (lf 14966972615)) (node (lf 136904835801273) (lf 891813890416492552) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1302663) (lf 109960491778120) (lf 999903583229689918) (lf 1302663)) (node (lf 12550856883) (lf 900825483422728244) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961242) (lf 138000118136854) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3277079) (lf 891789696731480076) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 774704901304713244) (lf 50031738740763) (lf 50031738740763)) (node (lf 105565935550622) (lf 1008906378532306998) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029808136231) (lf 1130512369261789222) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211591) (lf 999895880608120854) (lf 3211591) (lf 3211591))) (node (node (lf 12953329823) (lf 1035913683316555804) (lf 12953329823) (lf 12953329823)) (node (lf 1035941177416278150) (lf 918844282260521032) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906676909) (lf 1130534363252768862) (lf 15906676909) (lf 15906676909)) (node (lf 3449251) (lf 7453277327278972731424) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926016521) (lf 126453166161972) (lf 8191246172719034187814) (lf 40134926016521)) (node (lf 95119232770189) (lf 819749697295401004) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1130488177992351752) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 7453376393276635529224) (lf 2056381) (lf 2056381))) (node (node (lf 11879456905) (lf 126450683002891) (lf 1044953873154637912) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 1008918473160097844) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269275294) (lf 1130496975293464602) (lf 123160269275294) (lf 123160269275294)) (node (lf 3162407) (lf 7453178241490100633620) (lf 3162407) (lf 3162407))) (node (node (lf 51129237069845) (lf 6863008536317934354460) (lf 51129237069845) (lf 51129237069845)) (node (lf 106115557105825) (lf 900822186095870010) (lf 106115557105825) (lf 106115557105825)) (node (lf 1908841) (lf 1130514568553513002) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 972888576092618774) (lf 3490135) (lf 3490135))) (node (node (lf 15235063971) (lf 112155286732840) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906183) (lf 112156226535500) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944113) (lf 8191020976244990836744) (lf 7449944113) (lf 7449944113)) (node (lf 85771235426332) (lf 101166211170342) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 548871) (lf 9328558120) (lf 1044931881579905072) (lf 548871)) (node (lf 88859811084653856798556166) (lf 1008911876090232872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 927853687049044106) (lf 737366) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056371) (lf 765702105733611528) (lf 2056371) (lf 2056371))) (node (node (lf 42334217805837) (lf 100064887128118) (lf 101166881472560) (lf 42334217805837)) (node (lf 4228243499) (lf 94564040491052) (lf 4228243499) (lf 4228243499)) (node (lf 65427317907479) (lf 1130488178260787212) (lf 65427317907479) (lf 65427317907479)) (node (lf 3449251) (lf 738675010679554060) (lf 3449251) (lf 3449251))) (node (node (lf 1286293) (lf 125353654567012) (lf 1044943972181000260) (lf 1286293)) (node (lf 11585104749883086422042) (lf 15301640244) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1153045214564909216) (lf 137999447261216) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3375413) (lf 7969903248337021779988) (lf 3375413) (lf 3375413))) (node (node (lf 846764701413179532) (lf 105563585773596) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 14161633475) (lf 126456320278586) (lf 14161633475) (lf 14161633475)) (node (lf 136904835899593) (lf 111063023394890) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391845) (lf 8191102050933888303130) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335435) (lf 9329000488) (lf 828755801064947750) (lf 1335435)) (node (lf 1333122667527872520) (lf 13690830888) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 7449731147) (lf 126450951569498) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 7010528434717234380808) (lf 16577781943) (lf 16577781943))) (node (node (lf 253969) (lf 12483387450) (lf 8191246178216592326704) (lf 253969)) (node (lf 3288670225) (lf 136350985551916) (lf 3288670225) (lf 3288670225)) (node (lf 2040025) (lf 137999716352020) (lf 2040025) (lf 2040025)) (node (lf 3211535) (lf 1044925282899525644) (lf 3211535) (lf 3211535))) (node (node (lf 14564139169) (lf 16644137080) (lf 14564139169) (lf 14564139169)) (node (lf 35738356244527) (lf 900819988146356278) (lf 35738356244527) (lf 35738356244527)) (node (lf 130307766132901) (lf 138001998184518) (lf 130307766132901) (lf 130307766132901)) (node (lf 3309887) (lf 111061680865302) (lf 3309887) (lf 3309887))) (node (node (lf 14966579355) (lf 10469687324) (lf 14966579355) (lf 14966579355)) (node (lf 47834057990211) (lf 12885639232) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941613) (lf 138003608223812) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 7453376403172240179226) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 1116987274916986924) (lf 1071957877524906022) (lf 10000375941)) (node (lf 1417261) (lf 868392) (lf 1417261) (lf 1417261)) (node (lf 15101190349) (lf 136354877866086) (lf 15101190349) (lf 15101190349)) (node (lf 1121531562716496056) (lf 1044936277747367944) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1187857) (lf 1008918476045942860) (lf 122058139484228) (lf 1187857)) (node (lf 837769598262853778) (lf 1008911876090232884) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869901) (lf 16844881942) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 7969903243938975268876) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897477251082) (lf 774704904928591900) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1441187619047604256) (lf 12214550582) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407277777095) (lf 1130522264866586662) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342663) (lf 118759604551702) (lf 3342663) (lf 3342663))) (node (node (lf 123708011454621) (lf 94561490010152) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729259987013) (lf 1008916274136957000) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960527) (lf 738667313829609480) (lf 7449960527) (lf 7449960527)) (node (lf 3187075) (lf 8191210140623480274976) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205152082650513412) (lf 1105972) (lf 8560199068592405823526) (lf 9740205152082650513412)) (node (lf 130304007577765) (lf 837764094731173932) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107586579) (lf 1130494775062216712) (lf 6107586579) (lf 6107586579)) (node (lf 140754267504828) (lf 8781541966586139164680) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1450129) (lf 704523) (lf 891817184522174526) (lf 1450129)) (node (lf 9076653869361651925158) (lf 13690830900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14966964382) (lf 137999044608026) (lf 14966964382) (lf 14966964382)) (node (lf 3309863) (lf 792723704303190036) (lf 3309863) (lf 3309863))) (node (node (lf 51129237020685) (lf 8412535038512355262492) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197630113) (lf 918836584605384762) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047274569) (lf 1130534359763107882) (lf 7047274569) (lf 7047274569)) (node (lf 3293529) (lf 1044957166320730134) (lf 3293529) (lf 3293529))) (node (node (lf 15235113123) (lf 126450682724392) (lf 15235113123) (lf 15235113123)) (node (lf 14564270217) (lf 1008918473160212556) (lf 14564270217) (lf 14564270217)) (node (lf 202317388120112) (lf 74771354271752) (lf 202317388120112) (lf 202317388120112)) (node (lf 819740903148535836) (lf 972868789983707174) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 548899) (lf 109960223064104) (lf 122058140057694) (lf 548899)) (node (lf 127005875298467) (lf 12885426216) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 15301640278) (lf 1679437) (lf 1679437)) (node (lf 1126035161941164210) (lf 90169080840200) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 81000834017453136398098442) (lf 12214951990) (lf 999900284157935664) (lf 81000834017453136398098442)) (node (lf 7449600047) (lf 1008900880974168108) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769431) (lf 1130496974353940492) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 7010456379322219577356) (lf 3178761) (lf 3178761))) (node (node (lf 10256777031044682629126) (lf 1117019160754192486) (lf 1044953867785797700) (lf 10256777031044682629126)) (node (lf 9224227824150619963546) (lf 7527109351664846848054) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6913024067) (lf 1130514567882424352) (lf 6913024067) (lf 6913024067)) (node (lf 3506485) (lf 747682203089190934) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 8486403079600620503068) (lf 4228128799) (lf 4228128799)) (node (lf 55530505183301) (lf 900825484362317888) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355080093896) (lf 138004280049768) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359079) (lf 7010528444612839030810) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597603) (lf 1138728) (lf 8560054953404329705510) (lf 1597603)) (node (lf 58827831877675) (lf 7114276904) (lf 58827831877675) (lf 58827831877675)) (node (lf 12322920488879339946054) (lf 1026943867457142880) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1693419988264583272) (lf 828759097586614280) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 385055) (lf 1116998270033264704) (lf 8560199074089963962416) (lf 385055)) (node (lf 12886352044) (lf 100061329932340) (lf 12886352044) (lf 12886352044)) (node (lf 16711885001) (lf 1130507970007253012) (lf 16711885001) (lf 16711885001)) (node (lf 3326223) (lf 828755799320117260) (lf 3326223) (lf 3326223))) (node (node (lf 118759605141652) (lf 864776894657396764) (lf 118759605141652) (lf 118759605141652)) (node (lf 11732417495893935505438) (lf 8265060179407863906358) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 129757741858980) (lf 130852890517614) (lf 129757741858980) (lf 129757741858980)) (node (lf 3473729) (lf 891803990382395414) (lf 3473729) (lf 3473729))) (node (node (lf 53330676293661) (lf 10469720092) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 125357211287616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742765) (lf 1130525565549002822) (lf 7315742765) (lf 7315742765)) (node (lf 3424627) (lf 8781650062872800903194) (lf 3424627) (lf 3424627)))) (node (node (node (lf 73735) (lf 100064886702132) (lf 8191210143922015158310) (lf 73735)) (node (lf 59926672416781) (lf 864785690750517292) (lf 59926672416781) (lf 59926672416781)) (node (lf 15101173905) (lf 138000521404464) (lf 15101173905) (lf 15101173905)) (node (lf 1007707) (lf 7453340364479616499720) (lf 1007707) (lf 1007707))) (node (node (lf 2214731785) (lf 13690830859) (lf 999907981276201030) (lf 2214731785)) (node (lf 1499191) (lf 918844280247222324) (lf 1499191) (lf 1499191)) (node (lf 6241755165) (lf 138002265882646) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 8191327223218675843084) (lf 3375389) (lf 3375389))) (node (node (lf 711654513434574986) (lf 900805692213329948) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926222913568) (lf 125356540198966) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726941383) (lf 1130534359494672422) (lf 135805726941383) (lf 135805726941383)) (node (lf 3260747) (lf 972881979022753814) (lf 3260747) (lf 3260747))) (node (node (lf 1335331) (lf 1026915279751708712) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 9150593976835685220424) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076833871) (lf 7453115184498247565320) (lf 61030076833871) (lf 61030076833871)) (node (lf 3416479) (lf 7453376406470775062560) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106507) (lf 864791188308672523) (lf 7453277332776530870314) (lf 106507)) (node (lf 130303739076749) (lf 8265006130714777223212) (lf 130303739076749) (lf 130303739076749)) (node (lf 14497235092) (lf 138001058430984) (lf 14497235092) (lf 14497235092)) (node (lf 141303889002688) (lf 8781559980984648679432) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1812127763) (lf 7114276871) (lf 7453376422963449479230) (lf 1812127763)) (node (lf 1107989974220161190) (lf 136347495612468) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332555800609) (lf 1130514567479771162) (lf 53332555800609) (lf 53332555800609)) (node (lf 3195179) (lf 7453250299084138692628) (lf 3195179) (lf 3195179))) (node (node (lf 10478164982626875768844) (lf 7084387479601361141788) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 9445602264933595480224) (lf 112162668904506) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8121032805) (lf 1130512369932877872) (lf 8121032805) (lf 8121032805)) (node (lf 3440987) (lf 7453205266386399789082) (lf 3440987) (lf 3440987))) (node (node (lf 94569074278532) (lf 900819985864507432) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 1008918473831350348) (lf 1663051) (lf 1663051)) (node (lf 1007715) (lf 999873890375352328) (lf 1007715) (lf 1007715)) (node (lf 918820095219302428) (lf 855777398695116842) (lf 918820095219302428) (lf 918820095219302428))))) (node (node (node (node (lf 1204357) (lf 9328836648) (lf 130852890460228) (lf 1204357)) (node (lf 126456052375686) (lf 1035937872303685672) (lf 126456052375686) (lf 126456052375686)) (node (lf 12249124504285601153036) (lf 1026943867054456922) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8121147495) (lf 1044925282631090184) (lf 8121147495) (lf 8121147495))) (node (node (lf 112711552835717) (lf 102263910219834) (lf 7453340386469849055280) (lf 112711552835717)) (node (lf 4362477615) (lf 9150593961442522431532) (lf 4362477615) (lf 4362477615)) (node (lf 1549291054346977352) (lf 1130512367516958732) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3293449) (lf 7453205258689818394636) (lf 3293449) (lf 3293449))) (node (node (lf 10805747849) (lf 136348770959466) (lf 8191327255104513048646) (lf 10805747849)) (node (lf 12685107373) (lf 837769593363054646) (lf 12685107373) (lf 12685107373)) (node (lf 15504007363) (lf 137999850700838) (lf 15504007363) (lf 15504007363)) (node (lf 3359035) (lf 909811792090447894) (lf 3359035) (lf 3359035))) (node (node (lf 6375596059) (lf 918820091930968092) (lf 6375596059) (lf 6375596059)) (node (lf 97926681079912863791333380) (lf 918839882871832640) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930564976683) (lf 909831586185822270) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391851) (lf 7453277323980437848090) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409359877) (lf 837764098019508268) (lf 7453277330577507614758) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 1117015860944044072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1958095) (lf 15033253984) (lf 1958095) (lf 1958095)) (node (lf 136905775456441) (lf 7453277314084833198088) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1302673) (lf 918844284475113544) (lf 8781695110963702595632) (lf 1302673)) (node (lf 1466419) (lf 102260621656116) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 137999044263958) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277077) (lf 909828289194442764) (lf 3277077) (lf 3277077))) (node (node (lf 1269787) (lf 1008892084880736284) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 100061598629942) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029942616103) (lf 1130500274633703462) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178821) (lf 909820588183601174) (lf 3178821) (lf 3178821))) (node (node (lf 10625756967207516225552) (lf 9150593952646429409308) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127007486173379) (lf 918844280918343752) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315693645) (lf 1130525565817438282) (lf 7315693645) (lf 7315693645)) (node (lf 3252619) (lf 999889287967916064) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122439) (lf 9060401204) (lf 909818389160558630) (lf 1122439)) (node (lf 1351139265060642828) (lf 94565113954348) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 113263389507728) (lf 138004682154094) (lf 113263389507728) (lf 113263389507728)) (node (lf 893021) (lf 909801896486141960) (lf 893021) (lf 893021))) (node (node (lf 10805715085) (lf 123154631229526) (lf 999910180299456586) (lf 10805715085)) (node (lf 34638307581975) (lf 1026930672914726964) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909938767) (lf 1130491477735243802) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178785) (lf 909808493555531796) (lf 3178785) (lf 3178785))) (node (node (lf 1286173) (lf 1008892084880834588) (lf 1286173) (lf 1286173)) (node (lf 141300197744825) (lf 7379562422871689527354) (lf 141300197744825) (lf 141300197744825)) (node (lf 8781695141208057757862) (lf 138000118349866) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457357) (lf 111055641018390) (lf 3457357) (lf 3457357))) (node (node (lf 6644129827) (lf 11543085096) (lf 6644129827) (lf 6644129827)) (node (lf 57730333745161) (lf 125357748158536) (lf 57730333745161) (lf 57730333745161)) (node (lf 1958094) (lf 666607516205088776) (lf 1958094) (lf 1958094)) (node (lf 3539325) (lf 8560199065293870940192) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1155211) (lf 100064886964278) (lf 909820588183814186) (lf 1155211)) (node (lf 8707709976289488486540) (lf 105564659515436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106587159) (lf 1130512367248523272) (lf 48934106587159) (lf 48934106587159)) (node (lf 3219847) (lf 666609712141336588) (lf 3219847) (lf 3219847))) (node (node (lf 12013707411) (lf 1106010) (lf 8781541996272953114686) (lf 12013707411)) (node (lf 16711688377) (lf 136347495645236) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401323098144) (lf 1130531060154433562) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3375405) (lf 7453340371076686266388) (lf 3375405) (lf 3375405))) (node (node (lf 103914386186381) (lf 8264979100320919928860) (lf 103914386186381) (lf 103914386186381)) (node (lf 4765294659) (lf 1008908577555562554) (lf 4765294659) (lf 4765294659)) (node (lf 57731139051561) (lf 1130522265537675312) (lf 57731139051561) (lf 57731139051561)) (node (lf 3277151) (lf 101166076870682) (lf 3277151) (lf 3277151))) (node (node (lf 1026915284114751620) (lf 12214255656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 9150611993433217990732) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 7010456377123196321800) (lf 679987) (lf 679987)) (node (lf 1035913685531148316) (lf 1044928583045021738) (lf 1035913685531148316) (lf 1035913685531148316)))))) (node (node (node (node (node (lf 286725) (lf 10470121500) (lf 909823892758544432) (lf 286725)) (node (lf 56628003282983) (lf 918839882200645672) (lf 56628003282983) (lf 56628003282983)) (node (lf 99740291233317385788735498) (lf 136353133035596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 6493974564656153624584) (lf 2023603) (lf 2023603))) (node (node (lf 24740957921293) (lf 1035927978913873974) (lf 8560199070791429079082) (lf 24740957921293)) (node (lf 4228259887) (lf 8412634126500250615852) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470487) (lf 1130534357481406472) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293443) (lf 720652908340887564) (lf 3293443) (lf 3293443))) (node (node (lf 1243008891726479364) (lf 15033171979) (lf 8781695118660283990078) (lf 1243008891726479364)) (node (lf 32439015923739) (lf 15033172020) (lf 32439015923739) (lf 32439015923739)) (node (lf 17248821465) (lf 1130500274231050272) (lf 17248821465) (lf 17248821465)) (node (lf 3178801) (lf 7969885233938512265236) (lf 3178801) (lf 3178801))) (node (node (lf 846764701413228692) (lf 864776896133988380) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13624729795) (lf 9150611983537613340730) (lf 13624729795) (lf 13624729795)) (node (lf 136904835916005) (lf 12349038660) (lf 136904835916005) (lf 136904835916005)) (node (lf 3514795) (lf 7010510430214329516058) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 126452897726504) (lf 1071975469576732760) (lf 1335431)) (node (lf 57727649128457) (lf 1008918473160097832) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695823) (lf 125351439925338) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 7453232278088559411208) (lf 7986667575) (lf 7986667575))) (node (node (lf 7527046286980976582794) (lf 1116994971498381370) (lf 972874282441408560) (lf 7527046286980976582794)) (node (lf 3288702993) (lf 126455380754476) (lf 3288702993) (lf 3288702993)) (node (lf 1843417) (lf 137998641578004) (lf 1843417) (lf 1843417)) (node (lf 3260685) (lf 909817294078165004) (lf 3260685) (lf 3260685))) (node (node (lf 14564139157) (lf 16643981319) (lf 8560289168072744091736) (lf 14564139157)) (node (lf 864795044787617948) (lf 900819986804178998) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13134604257418382426180) (lf 16845832356) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211583) (lf 91270471270422) (lf 3211583) (lf 3211583))) (node (node (lf 12819112095) (lf 85767947468828) (lf 12819112095) (lf 12819112095)) (node (lf 47834058006599) (lf 12885606464) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133265261609034) (lf 1130531062570352702) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408241) (lf 7969849208440028119066) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9463472261) (lf 1008900883859898412) (lf 972878685722574886) (lf 9463472261)) (node (lf 102266125508746) (lf 15301640232) (lf 102266125508746) (lf 102266125508746)) (node (lf 16040714439) (lf 15301689444) (lf 16040714439) (lf 16040714439)) (node (lf 1153058410315186392) (lf 909828288926007304) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1695879) (lf 1117002667811340360) (lf 108863999754308) (lf 1695879)) (node (lf 12282388643) (lf 918839882200645684) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357895706) (lf 138000520839190) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293463) (lf 909804095509397516) (lf 3293463) (lf 3293463))) (node (node (lf 50031738707987) (lf 7527046286976412385308) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015844192414) (lf 1026920777310224438) (lf 105015844192414) (lf 105015844192414)) (node (lf 108203214782563847118798918) (lf 909818392046288934) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227975) (lf 104465953177622) (lf 3227975) (lf 3227975))) (node (node (lf 15100813471) (lf 126454307012636) (lf 15100813471) (lf 15100813471)) (node (lf 1035941177349128326) (lf 112163608428616) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906480301) (lf 1071984262515638376) (lf 15906480301) (lf 15906480301)) (node (lf 3473785) (lf 909828290536620064) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9740061023700435124228) (lf 136348502523956) (lf 8560181054193896308774) (lf 9740061023700435124228)) (node (lf 130303739125925) (lf 100067101294636) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107619411) (lf 1130491476527284232) (lf 6107619411) (lf 6107619411)) (node (lf 2105581) (lf 7969885227341442498568) (lf 2105581) (lf 2105581))) (node (node (lf 1187977) (lf 9329000534) (lf 1071975470918910040) (lf 1187977)) (node (lf 11437512784544503578646) (lf 1035940071326974004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15034212510) (lf 1130500273828397082) (lf 15034212510) (lf 15034212510)) (node (lf 3211559) (lf 6272613642368306118676) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 7527091322972686172188) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115288670369) (lf 8265042167208377647162) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047274597) (lf 1130522265135022122) (lf 7047274597) (lf 7047274597)) (node (lf 3178841) (lf 999910174259494934) (lf 3178841) (lf 3178841))) (node (node (lf 11476983971) (lf 6040223784) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125705) (lf 1008918473160179788) (lf 119310502125705) (lf 119310502125705)) (node (lf 202317522370664) (lf 693629111150755848) (lf 202317522370664) (lf 202317522370664)) (node (lf 774704907143184412) (lf 855775199671861286) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 286731) (lf 100064618266664) (lf 1071953479344177200) (lf 286731)) (node (lf 88859811120682653817520134) (lf 1026926274868150312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 113263389532298) (lf 123152416637014) (lf 113263389532298) (lf 113263389532298)) (node (lf 1859795) (lf 792723703497883656) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 1116992772206690358) (lf 891813893100847152) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1035922479141011500) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 1130491476795719692) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3482023) (lf 6125012663782550487052) (lf 3482023) (lf 3482023))) (node (node (lf 1220741) (lf 1117018060974129252) (lf 972888576092618820) (lf 1220741)) (node (lf 105015911211163) (lf 15435874356) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 1130512368859136032) (lf 6913040483) (lf 6913040483)) (node (lf 3391797) (lf 8560199058696801173524) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 7527172387765978988572) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 1116994970223198266) (lf 15235375299) (lf 15235375299)) (node (lf 1117020816129425608) (lf 111063023444042) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3424613) (lf 8560036932408750424090) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597579) (lf 136348502523944) (lf 7010528451209908797478) (lf 1597579)) (node (lf 1400875) (lf 125351037157416) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 15435874394) (lf 6375989319) (lf 6375989319)) (node (lf 136356019617974) (lf 7305676339897124077576) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 385041) (lf 105562176667712) (lf 8560181059691454447664) (lf 385041)) (node (lf 91880723694654925561987088) (lf 837769590141796404) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136904298930377) (lf 1130494775867523092) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244303) (lf 1071946880663797772) (lf 3244303) (lf 3244303))) (node (node (lf 14564139145) (lf 85765396955164) (lf 14564139145) (lf 14564139145)) (node (lf 34638576148527) (lf 109963377180726) (lf 34638576148527) (lf 34638576148527)) (node (lf 129757943210210) (lf 138002266619978) (lf 129757943210210) (lf 129757943210210)) (node (lf 3350935) (lf 122056797306902) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 1026906483659063324) (lf 14966841503) (lf 14966841503)) (node (lf 56630151012419) (lf 8412724209487914467392) (lf 56630151012419) (lf 56630151012419)) (node (lf 893035) (lf 138004682096708) (lf 893035) (lf 893035)) (node (lf 3539313) (lf 7969903251635556663322) (lf 3539313) (lf 3539313)))) (node (node (node (lf 11074117765) (lf 11543085067) (lf 7305766428382346068006) (lf 11074117765)) (node (lf 26941055131661) (lf 16643981352) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101190345) (lf 16643981418) (lf 15101190345) (lf 15101190345)) (node (lf 1153058409375531192) (lf 1071957875511640072) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1140957193) (lf 1026932874287022156) (lf 127555697705028) (lf 1140957193)) (node (lf 169332575739954) (lf 1026926274868150324) (lf 169332575739954) (lf 169332575739954)) (node (lf 6241869853) (lf 138001997414422) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 8191264172823892541452) (lf 3244315) (lf 3244315))) (node (node (lf 85232590957989897410068490) (lf 819740897712701468) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 8412724203990356328502) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777063) (lf 1130525563401519142) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162443) (lf 122058139484182) (lf 3162443) (lf 3162443))) (node (node (lf 12953329809) (lf 918828887084204072) (lf 12953329809) (lf 12953329809)) (node (lf 40136939708425) (lf 109958277054536) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960495) (lf 6493884492663606050824) (lf 7449960495) (lf 7449960495)) (node (lf 3219847) (lf 891800691847757856) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205152083120300038) (lf 425995) (lf 8191327237512327004198) (lf 9740205152083120300038)) (node (lf 103915728511117) (lf 102266124582956) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728707) (lf 1130496974085505032) (lf 1728707) (lf 1728707)) (node (lf 17249018081) (lf 7969903241739952013320) (lf 17249018081) (lf 17249018081))) (node (node (lf 1204243) (lf 1138774) (lf 909831583300091966) (lf 1204243)) (node (lf 1107989974287311026) (lf 6040502324) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 1843297) (lf 1130512368456482842) (lf 1843297) (lf 1843297)) (node (lf 3408169) (lf 909817294615035924) (lf 3408169) (lf 3408169))) (node (node (lf 10478164982626875818004) (lf 8486322014807327686684) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7121298999747529801888) (lf 8265060181606887161914) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7047274537) (lf 138001058758704) (lf 7047274537) (lf 7047274537)) (node (lf 3342681) (lf 6125039693076896153626) (lf 3342681) (lf 3342681))) (node (node (lf 8338730055520019054755) (lf 136347495333928) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012041) (lf 112157300310092) (lf 15638012041) (lf 15638012041)) (node (lf 1007735) (lf 891787497707847688) (lf 1007735) (lf 1007735)) (node (lf 819740903416971292) (lf 1044926384021766182) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159246352424) (lf 127555698196584) (lf 77978150488493595035746308)) (node (lf 100066766635142) (lf 109956934729768) (lf 100066766635142) (lf 100066766635142)) (node (lf 42336231399437) (lf 15435874390) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 891802895300214792) (lf 991349) (lf 991349))) (node (node (lf 112710479126669) (lf 864793387331960839) (lf 1044936280431722544) (lf 112710479126669)) (node (lf 1450033) (lf 94565114265644) (lf 1450033) (lf 1450033)) (node (lf 66526426882121) (lf 1130500272888872972) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211529) (lf 7453178237092054122508) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044238822162438) (lf 15436144742) (lf 1071984262045827140) (lf 10256777044238822162438)) (node (lf 9224218816401005428890) (lf 837769592289312822) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15504023779) (lf 1130522264463933472) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 765696601867108374) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 900805694495195164) (lf 6375612447) (lf 6375612447)) (node (lf 42336097181701) (lf 8265042170506912530496) (lf 42336097181701) (lf 42336097181701)) (node (lf 136355080077512) (lf 138004682702958) (lf 136355080077512) (lf 136355080077512)) (node (lf 3408231) (lf 7453250302382673575962) (lf 3408231) (lf 3408231)))) (node (node (node (lf 7158066364012550996100) (lf 94567328546860) (lf 8781415882289246978086) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 136347495645224) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695947) (lf 125359358771296) (lf 1695947) (lf 1695947)) (node (lf 1693419988264583256) (lf 7010555456314998652936) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 81605370723245044590002182) (lf 12886007872) (lf 8781560002974881234992) (lf 81605370723245044590002182)) (node (lf 11879678096) (lf 100061598367796) (lf 11879678096) (lf 11879678096)) (node (lf 52233044189259) (lf 1130514567077117972) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178773) (lf 7453250294686092181516) (lf 3178773) (lf 3178773))) (node (node (lf 118759605043336) (lf 918820090991149084) (lf 118759605043336) (lf 118759605043336)) (node (lf 11732417495893667069982) (lf 918834386655871030) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 129757943210148) (lf 138004682539118) (lf 129757943210148) (lf 129757943210148)) (node (lf 3506497) (lf 909818389160312854) (lf 3506497) (lf 3506497))) (node (node (lf 10625612834976808796176) (lf 8412724189696705167388) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 98531217821735768226848774) (lf 126456722931776) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 893029) (lf 1130531063107223622) (lf 893029) (lf 893029)) (node (lf 3473779) (lf 747687708834709536) (lf 3473779) (lf 3473779)))) (node (node (node (lf 188423) (lf 102263909990452) (lf 8560145025396877279270) (lf 188423)) (node (lf 1351139265060642858) (lf 918828887084269612) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 15101141137) (lf 138001460928574) (lf 15101141137) (lf 15101141137)) (node (lf 1007675) (lf 7969849198544423469064) (lf 1007675) (lf 1007675))) (node (node (lf 3288473609) (lf 9060434006) (lf 1044943977549987910) (lf 3288473609)) (node (lf 34638307680295) (lf 109956934729780) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826911) (lf 138003205521430) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 8781695091172493295628) (lf 3440925) (lf 3440925))) (node (node (lf 837756402579759242) (lf 918820090991247388) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115691421881) (lf 126456051843126) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407143297191) (lf 1130500274902138922) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293515) (lf 999903577189629974) (lf 3293515) (lf 3293515))) (node (node (lf 2886000675) (lf 1035922479140667432) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 123158724870216) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040902862) (lf 666607513118081032) (lf 16040902862) (lf 16040902862)) (node (lf 3441021) (lf 7969885240535582031904) (lf 3441021) (lf 3441021)))) (node (node (node (lf 221195) (lf 900819990092513334) (lf 909828291207708714) (lf 221195)) (node (lf 6936768500368374268044) (lf 8412580083304722071596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14497235092) (lf 1130507969201946632) (lf 14497235092) (lf 14497235092)) (node (lf 3162371) (lf 8191327221019652587528) (lf 3162371) (lf 3162371))) (node (node (lf 3422740499) (lf 9329000538) (lf 7969885257028256448574) (lf 3422740499)) (node (lf 12953526455) (lf 704564) (lf 12953526455) (lf 12953526455)) (node (lf 1585320401457348696) (lf 1130522264061280282) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244331) (lf 7453277320681902964756) (lf 3244331) (lf 3244331))) (node (node (lf 88521223397525) (lf 7379535384781250838556) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933327044768) (lf 102260621885498) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7047258185) (lf 909823889604427824) (lf 7047258185) (lf 7047258185)) (node (lf 3473755) (lf 747687708432056346) (lf 3473755) (lf 3473755))) (node (node (lf 125355869642914) (lf 918834384642424872) (lf 125355869642914) (lf 125355869642914)) (node (lf 50032947060803) (lf 9150593979034708475980) (lf 50032947060803) (lf 50032947060803)) (node (lf 1007667) (lf 738675010411118600) (lf 1007667) (lf 1007667)) (node (lf 85771235835932) (lf 891806195714146346) (lf 85771235835932) (lf 85771235835932))))) (node (node (node (node (lf 1335429) (lf 9060433960) (lf 909835987386449990) (lf 1335429)) (node (lf 1035927981061849222) (lf 1117002666804314152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15906480331) (lf 1035951066443415642) (lf 15906480331) (lf 15906480331)) (node (lf 8121147479) (lf 6272640657369000624136) (lf 8121147479) (lf 8121147479))) (node (node (lf 112711552966797) (lf 102263910252602) (lf 7969849220534656024624) (lf 112711552966797)) (node (lf 35737416605737) (lf 123156845821996) (lf 35737416605737) (lf 35737416605737)) (node (lf 1549304248486510664) (lf 1130514566540247052) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326217) (lf 792723703766319116) (lf 3326217) (lf 3326217))) (node (node (lf 12416458901) (lf 868359) (lf 8560262136579375169606) (lf 12416458901)) (node (lf 12685107357) (lf 102266795671606) (lf 12685107357) (lf 12685107357)) (node (lf 15504007331) (lf 138000119136298) (lf 15504007331) (lf 15504007331)) (node (lf 3391803) (lf 999883785980035094) (lf 3391803) (lf 3391803))) (node (node (lf 4228112407) (lf 8265060165114212745244) (lf 4228112407) (lf 4228112407)) (node (lf 11953940559313576148996) (lf 918839883140268096) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076801099) (lf 909831586588475454) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441003) (lf 909828290133966874) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630585349) (lf 900814492802809900) (lf 855785095410728998) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 15033172008) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 136354475212896) (lf 13893198023) (lf 13893198023)) (node (lf 141303956185305) (lf 7969786148149640167432) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1695889) (lf 109960223178824) (lf 891817192172601406) (lf 1695889)) (node (lf 3691421747) (lf 1035930175722176564) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 137999446966294) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 1044936278015803404) (lf 3162391) (lf 3162391))) (node (node (lf 32437539397651) (lf 1026906483658653724) (lf 32437539397651) (lf 32437539397651)) (node (lf 864796144299327646) (lf 1008906378532274230) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 57731273252903) (lf 138001058676774) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195205) (lf 855780690384781334) (lf 3195205) (lf 3195205))) (node (node (lf 10805829789) (lf 123155772080156) (lf 10805829789) (lf 10805829789)) (node (lf 927851487757353094) (lf 918844281186779208) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315693613) (lf 1130534361910591562) (lf 7315693613) (lf 7315693613)) (node (lf 3375481) (lf 828753601639006240) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1368199) (lf 9060433972) (lf 972868784883269670) (lf 1368199)) (node (lf 97318390292645) (lf 1116987273641361452) (lf 97318390292645) (lf 97318390292645)) (node (lf 123159128408208) (lf 1130480481410842632) (lf 123159128408208) (lf 123159128408208)) (node (lf 1711434936395595868) (lf 972852292208853000) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 11879456909) (lf 125353386082390) (lf 1044946176573243466) (lf 11879456909)) (node (lf 65425170161703) (lf 1035937872303685684) (lf 65425170161703) (lf 65425170161703)) (node (lf 12913153249393756454942) (lf 137999716401178) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211553) (lf 6125012668180596998164) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236565) (lf 1026906483658752028) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 864793389076840506) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076843046387410583718) (lf 1130512369530224682) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408207) (lf 118753161936918) (lf 3408207) (lf 3408207))) (node (node (lf 11208532131) (lf 102258474123304) (lf 11208532131) (lf 11208532131)) (node (lf 14564270279) (lf 126457259802696) (lf 14564270279) (lf 14564270279)) (node (lf 16040902862) (lf 7305577260705321746440) (lf 16040902862) (lf 16040902862)) (node (lf 3383707) (lf 8191327234213792120864) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1269899) (lf 100064886997046) (lf 972870983906525226) (lf 1269899)) (node (lf 8707709974640019669132) (lf 8486403088396713525292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721031) (lf 909801899371872264) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 6272559594774731063308) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 737291) (lf 7969903271426765963326) (lf 14161191059)) (node (lf 136352328261814) (lf 737332) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321433) (lf 1130534358689366042) (lf 15101321433) (lf 15101321433)) (node (lf 3391789) (lf 909808493555908628) (lf 3391789) (lf 3391789))) (node (node (lf 88521223348365) (lf 837755299711893532) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 102261695660090) (lf 5033730115) (lf 5033730115)) (node (lf 8121032777) (lf 1130525564072607792) (lf 8121032777) (lf 8121032777)) (node (lf 3318163) (lf 909817295017689114) (lf 3318163) (lf 3318163))) (node (node (lf 125355869642884) (lf 918836583665713192) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979607107) (lf 125358016593996) (lf 58829979607107) (lf 58829979607107)) (node (lf 111830139851395718072385586) (lf 7305604282303086018568) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 85771235967004) (lf 101166882258992) (lf 85771235967004) (lf 85771235967004)))))) (node (node (node (node (node (lf 548869) (lf 94567328481320) (lf 972874287541846064) (lf 548869)) (node (lf 56628540153895) (lf 105558888153128) (lf 56628540153895) (lf 56628540153895)) (node (lf 113813212455107) (lf 125351037190230) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 7453205256490795139080) (lf 2056419) (lf 2056419))) (node (node (lf 42333143965709) (lf 1035927979182309430) (lf 8781559999676346351658) (lf 42333143965709)) (node (lf 7449485359) (lf 918828889097732140) (lf 7449485359) (lf 7449485359)) (node (lf 65427317907527) (lf 1130484879725854732) (lf 65427317907527) (lf 65427317907527)) (node (lf 3318163) (lf 90169348898828) (lf 3318163) (lf 3318163))) (node (node (lf 1220755) (lf 15033524320) (lf 909835981346619460) (lf 1220755)) (node (lf 11585104751532957909034) (lf 125351439925300) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101272225) (lf 138001058627616) (lf 15101272225) (lf 15101272225)) (node (lf 3244337) (lf 8191246162823429537812) (lf 3244337) (lf 3244337))) (node (node (lf 846764701413228684) (lf 864776896402423836) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161600707) (lf 125356808634426) (lf 14161600707) (lf 14161600707)) (node (lf 128108608659657) (lf 108864000188486) (lf 128108608659657) (lf 128108608659657)) (node (lf 3539297) (lf 7305658335394219212826) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597575) (lf 126450682626059) (lf 1071978768111616094) (lf 1597575)) (node (lf 1333122667527872550) (lf 1026932871938015272) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 5302214727) (lf 1117018059967332442) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 8781397851398063046664) (lf 16712130791) (lf 16712130791))) (node (node (lf 7527046286980775231620) (lf 12483354682) (lf 7453376415266868084784) (lf 7527046286980775231620)) (node (lf 35737416572945) (lf 1116987273641803820) (lf 35737416572945) (lf 35737416572945)) (node (lf 16711885001) (lf 1130488178797658132) (lf 16711885001) (lf 16711885001)) (node (lf 3293453) (lf 972867688861466636) (lf 3293453) (lf 3293453))) (node (node (lf 12416458889) (lf 16644104312) (lf 12416458889) (lf 12416458889)) (node (lf 1564735) (lf 8265042165009354391606) (lf 1564735) (lf 1564735)) (node (lf 13134604257418583777348) (lf 138001461313598) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3244351) (lf 93469494558742) (lf 3244351) (lf 3244351))) (node (node (lf 14966595743) (lf 1026906483659030556) (lf 14966595743) (lf 14966595743)) (node (lf 56630151028807) (lf 1008911876090445888) (lf 56630151028807) (lf 56630151028807)) (node (lf 109412288176133265261609002) (lf 1130534361105285182) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3441009) (lf 8191210137324945391642) (lf 3441009) (lf 3441009)))) (node (node (node (lf 10000343173) (lf 1026915282369413164) (lf 999900283486847014) (lf 10000343173)) (node (lf 837764100167843978) (lf 1117019159478976552) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16040845519) (lf 136354743648356) (lf 16040845519) (lf 16040845519)) (node (lf 1153058410315186360) (lf 972878683709308936) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1695903) (lf 13422878792) (lf 111063023042628) (lf 1695903)) (node (lf 12550824099) (lf 105558888153140) (lf 12550824099) (lf 12550824099)) (node (lf 104576584816600607743361050) (lf 16845832214) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326231) (lf 972854491232108556) (lf 3326231) (lf 3326231))) (node (node (lf 85231410240267290920763402) (lf 774704903854850076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1581121) (lf 1035927976699183158) (lf 1581121) (lf 1581121)) (node (lf 108203214782563847118798886) (lf 909818392448942118) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260743) (lf 108863999754262) (lf 3260743) (lf 3260743))) (node (node (lf 12953329821) (lf 10469851164) (lf 12953329821) (lf 12953329821)) (node (lf 1646665) (lf 109958277021768) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 1130534363923857512) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 7453340377673756033056) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9740205138888510980100) (lf 136348770959412) (lf 7969903258232626429990) (lf 9740205138888510980100)) (node (lf 103915728511141) (lf 7084387488397454164012) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839151171) (lf 137999716253704) (lf 5839151171) (lf 5839151171)) (node (lf 2105533) (lf 8191246156226359771144) (lf 2105533) (lf 2105533))) (node (node (lf 11879587985) (lf 136348770959446) (lf 1071978769453793374) (lf 11879587985)) (node (lf 105015777091751) (lf 112157300195380) (lf 105015777091751) (lf 105015777091751)) (node (lf 123160269275294) (lf 138001058578458) (lf 123160269275294) (lf 123160269275294)) (node (lf 3227943) (lf 7010483405318030360596) (lf 3227943) (lf 3227943))) (node (node (lf 51129505521685) (lf 819740900128636956) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197695665) (lf 8486403096093294919738) (lf 141300197695665) (lf 141300197695665)) (node (lf 57731273498665) (lf 1130525563669954602) (lf 57731273498665) (lf 57731273498665)) (node (lf 3227993) (lf 1044946171204288534) (lf 3227993) (lf 3227993))) (node (node (lf 12013854883) (lf 123151745187880) (lf 12013854883) (lf 12013854883)) (node (lf 128106595147913) (lf 112157300277324) (lf 128106595147913) (lf 128106595147913)) (node (lf 1657385143260479536) (lf 90169080463368) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 85770967089180) (lf 891803996690890790) (lf 85770967089180) (lf 85770967089180))))) (node (node (node (node (lf 286739) (lf 100064886702120) (lf 111063023779914) (lf 286739)) (node (lf 88859811120685952419553286) (lf 105560230330408) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 112163810721930) (lf 15033172054) (lf 112163810721930) (lf 112163810721930)) (node (lf 1859763) (lf 101166076723208) (lf 1859763) (lf 1859763))) (node (node (lf 81000833945388945089052676) (lf 1116992772475125814) (lf 909828291610361904) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 94565114232876) (lf 4228243495) (lf 4228243495)) (node (lf 1777753) (lf 137999716286476) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 6272586616372495335436) (lf 3547567) (lf 3547567))) (node (node (lf 10537312389) (lf 1117018061242564708) (lf 1044946171204288580) (lf 10537312389)) (node (lf 9224227824150620029098) (lf 868404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181475939) (lf 909815093511405600) (lf 7181475939) (lf 7181475939)) (node (lf 3424565) (lf 720660604922314774) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 900805693421453340) (lf 2214846491) (lf 2214846491)) (node (lf 1017928978064261315) (lf 12483117114) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 136355080093924) (lf 138002266783818) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457381) (lf 6494019610548032061466) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335443) (lf 136348770959400) (lf 7453250308979743342630) (lf 1335443)) (node (lf 58827026571307) (lf 704552) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 868442) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 7453250292487068925960) (lf 2039929) (lf 2039929))) (node (node (lf 647185) (lf 105562445135936) (lf 7969903263730184568880) (lf 647185)) (node (lf 106114751766673) (lf 900819985864507444) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272265) (lf 1130496974890811412) (lf 15101272265) (lf 15101272265)) (node (lf 3260687) (lf 828753600296828940) (lf 3260687) (lf 3260687))) (node (node (lf 101165808386184) (lf 819740897712603164) (lf 101165808386184) (lf 101165808386184)) (node (lf 34638576148511) (lf 918834385313693750) (lf 34638576148511) (lf 34638576148511)) (node (lf 1062977070778040484) (lf 138003608797278) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3408193) (lf 101166210138134) (lf 3408193) (lf 3408193))) (node (node (lf 999903581619609754) (lf 85769021243420) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 56630687948871) (lf 123158187999296) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315742821) (lf 1130514570432561222) (lf 7315742821) (lf 7315742821)) (node (lf 3359091) (lf 8781559990880253329434) (lf 3359091) (lf 3359091)))) (node (node (node (lf 11074183301) (lf 11543863340) (lf 7453340380972290916390) (lf 11074183301)) (node (lf 59926672416811) (lf 819749693805723692) (lf 59926672416811) (lf 59926672416811)) (node (lf 15101173961) (lf 137999850315814) (lf 15101173961) (lf 15101173961)) (node (lf 2056315) (lf 855758700554993672) (lf 2056315) (lf 2056315))) (node (node (lf 2214731789) (lf 112159515033676) (lf 909835988728627270) (lf 2214731789)) (node (lf 1387172460461703188) (lf 1116998268757737524) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510321741) (lf 111058526748694) (lf 6510321741) (lf 6510321741)) (node (lf 3277083) (lf 8560199054298754662412) (lf 3277083) (lf 3277083))) (node (node (lf 87421711769747) (lf 837755296490618908) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926223028256) (lf 123157516910646) (lf 175926223028256) (lf 175926223028256)) (node (lf 135805324288199) (lf 1130531060959739942) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195211) (lf 891817184522125334) (lf 3195211) (lf 3195211))) (node (node (lf 15101075617) (lf 94563771711528) (lf 15101075617) (lf 15101075617)) (node (lf 57730333745223) (lf 13422510152) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927759) (lf 7010393326728413020168) (lf 7449927759) (lf 7449927759)) (node (lf 3375485) (lf 909815090625675296) (lf 3375485) (lf 3375485)))) (node (node (node (lf 900799099506311300) (lf 1138740) (lf 828759099868315690) (lf 900799099506311300)) (node (lf 130304007577741) (lf 864785692227010604) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728659) (lf 1130500272620437512) (lf 1728659) (lf 1728659)) (node (lf 17249018049) (lf 8191264170624869285896) (lf 17249018049) (lf 17249018049))) (node (node (lf 1543675923) (lf 123154631229530) (lf 972881979022803006) (lf 1543675923)) (node (lf 1107986675685277862) (lf 123151745466420) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332690051105) (lf 909811794976522266) (lf 53332690051105) (lf 53332690051105)) (node (lf 3457321) (lf 828753600833699860) (lf 3457321) (lf 3457321))) (node (node (lf 10478164982626875817996) (lf 819740901202378780) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 9445602264933595545776) (lf 918836585679126586) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500754985) (lf 1130507971886301232) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359067) (lf 6272613645666841002010) (lf 3359067) (lf 3359067))) (node (node (lf 125905692565667) (lf 426024) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906121) (lf 13690945612) (lf 128107668906121) (lf 128107668906121)) (node (lf 974947) (lf 909801896485765128) (lf 974947) (lf 974947)) (node (lf 837755301926486044) (lf 792727003911815210) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 1106053) (lf 112159514787880) (lf 909831589339938878) (lf 1106053)) (node (lf 126455045701766) (lf 1008916274136809512) (lf 126455045701766) (lf 126455045701766)) (node (lf 51132458639373) (lf 868438) (lf 51132458639373) (lf 51132458639373)) (node (lf 958565) (lf 909817293809729544) (lf 958565) (lf 958565))) (node (node (lf 112711552868493) (lf 900822189384204346) (lf 1071957878195994672) (lf 112711552868493)) (node (lf 26941189365801) (lf 11543461932) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769417) (lf 138001058463756) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 6272613637970259607564) (lf 3227913) (lf 3227913))) (node (node (lf 10256777044239291965446) (lf 15435874315) (lf 8191264204709729747014) (lf 10256777044239291965446)) (node (lf 9224227823600260169882) (lf 8264979114614571089974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789635) (lf 1130525562998865952) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 101165404733462) (lf 3424567) (lf 3424567))) (node (node (lf 2080595991) (lf 109961632350236) (lf 2080595991) (lf 2080595991)) (node (lf 11953940561512800755778) (lf 8486403099391829803072) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 61030211084363) (lf 138001460527166) (lf 61030211084363) (lf 61030211084363)) (node (lf 3457383) (lf 828759098794573850) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1089541) (lf 819749699241558060) (lf 828759099599880230) (lf 1089541)) (node (lf 58827831861283) (lf 737320) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695943) (lf 126458870415456) (lf 1695943) (lf 1695943)) (node (lf 1693419988130267224) (lf 792708305771692040) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1187979) (lf 12885426187) (lf 8191327243009885143088) (lf 1187979)) (node (lf 12886352016) (lf 1008906378532012084) (lf 12886352016) (lf 12886352016)) (node (lf 52233044189211) (lf 1130525562193559572) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195157) (lf 828759097855049740) (lf 3195157) (lf 3195157))) (node (node (lf 118759605141640) (lf 85767678656540) (lf 118759605141640) (lf 118759605141640)) (node (lf 11732412989545260630046) (lf 9150503894947532996662) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1892455) (lf 1130496976098770982) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 999890383049900054) (lf 3522881) (lf 3522881))) (node (node (lf 10625756950164884652048) (lf 8486511165991677591580) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 98531217821735768159698950) (lf 12885770304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893005) (lf 1130534361642156102) (lf 893005) (lf 893005)) (node (lf 3506547) (lf 792723705108496416) (lf 3506547) (lf 3506547)))) (node (node (node (lf 319495) (lf 109960223064116) (lf 8781505954281794551846) (lf 319495)) (node (lf 11068532859376786292748) (lf 94563771777068) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123159128408264) (lf 138002266234954) (lf 123159128408264) (lf 123159128408264)) (node (lf 2056379) (lf 8191210127429340741640) (lf 2056379) (lf 2056379))) (node (node (lf 3288604689) (lf 9328869462) (lf 1071965575314260038) (lf 3288604689)) (node (lf 34638307680279) (lf 109957203165236) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332690034775) (lf 138003608223766) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490077) (lf 693635708220522516) (lf 3490077) (lf 3490077))) (node (node (lf 837755303000948874) (lf 85767678754844) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691389105) (lf 12214681654) (lf 106115691389105) (lf 106115691389105)) (node (lf 9076870068535266394310) (lf 138001058709546) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342667) (lf 1071961172301299734) (lf 3342667) (lf 3342667))) (node (node (lf 3422871587) (lf 94565113888808) (lf 3422871587) (lf 3422871587)) (node (lf 48933166948361) (lf 1026930673317609544) (lf 48933166948361) (lf 48933166948361)) (node (lf 1958118) (lf 5903624711100845686792) (lf 1958118) (lf 1958118)) (node (lf 3473789) (lf 7969903254934091546656) (lf 3473789) (lf 3473789)))) (node (node (node (lf 352267) (lf 918834388602028086) (lf 1044936280029069354) (lf 352267)) (node (lf 8707709976289488486564) (lf 8486367059599694495788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1720468) (lf 137997836648456) (lf 1720468) (lf 1720468)) (node (lf 3187075) (lf 8560262102494514708488) (lf 3187075) (lf 3187075))) (node (node (lf 5570256915) (lf 136348770959450) (lf 8191246185913173721150) (lf 5570256915)) (node (lf 136902151184567) (lf 123151745499188) (lf 136902151184567) (lf 136902151184567)) (node (lf 12986944728738600517664) (lf 999883787524096026) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3260715) (lf 891813891221798932) (lf 3260715) (lf 3260715))) (node (node (lf 88521223397517) (lf 7527109337371195686940) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602263833815416992) (lf 102261695627322) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047258153) (lf 909823890007081008) (lf 7047258153) (lf 7047258153)) (node (lf 3490139) (lf 765702106941571098) (lf 3490139) (lf 3490139))) (node (node (lf 1026915284114751620) (lf 1035927976698888232) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829040083011) (lf 123158993305676) (lf 58829040083011) (lf 58829040083011)) (node (lf 811091) (lf 6272586614173472079880) (lf 811091) (lf 811091)) (node (lf 1026906486007955484) (lf 909820594223661098) (lf 1026906486007955484) (lf 1026906486007955484))))) (node (node (node (node (lf 1597573) (lf 9328869416) (lf 972886382169751622) (lf 1597573)) (node (lf 26940786663433) (lf 13422362664) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980237) (lf 123152416637018) (lf 13758980237) (lf 13758980237)) (node (lf 8121147447) (lf 828753600028393480) (lf 8121147447) (lf 8121147447))) (node (node (lf 6346382602072256233604) (lf 1008908580441292858) (lf 8191210149419573297200) (lf 6346382602072256233604)) (node (lf 3288703017) (lf 1026915280154820652) (lf 3288703017) (lf 3288703017)) (node (lf 1549304248956297288) (lf 1130525561656688652) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3178765) (lf 101166076755980) (lf 3178765) (lf 3178765))) (node (node (lf 14563942549) (lf 1106026) (lf 8191327257303536304202) (lf 14563942549)) (node (lf 12953559213) (lf 7379562420672666271798) (lf 12953559213) (lf 12953559213)) (node (lf 1876069) (lf 96768030056496) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 855771894291628054) (lf 3440955) (lf 3440955))) (node (node (lf 6375596055) (lf 8412634117704157593628) (lf 6375596055) (lf 6375596055)) (node (lf 11953940561512800755716) (lf 112163071557696) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 61030076801067) (lf 1130514569895690302) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457387) (lf 999900282681540634) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409392645) (lf 918828891312324652) (lf 101166210383910) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 1035953265466703912) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 9150621013826612281444) (lf 14966972619) (lf 14966972619)) (node (lf 141303956185273) (lf 8560081958509419560968) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302667) (lf 109960491647048) (lf 909831590682116158) (lf 1302667)) (node (lf 3959857203) (lf 1116994970222805044) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 16845668374) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 7453340366678639755276) (lf 3211543) (lf 3211543))) (node (node (lf 50029725442067) (lf 1116978477548240924) (lf 50029725442067) (lf 50029725442067)) (node (lf 105565935583414) (lf 1026920777310191670) (lf 105565935583414) (lf 105565935583414)) (node (lf 61029808365607) (lf 1130507971215212582) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342661) (lf 891809487940616214) (lf 3342661) (lf 3342661))) (node (node (lf 106113677910173) (lf 9150611967044938924060) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486430125394151096454) (lf 8265060189303468556360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315497005) (lf 1130525566756962392) (lf 7315497005) (lf 7315497005)) (node (lf 3408249) (lf 7453232291282698944544) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1630343) (lf 9328869428) (lf 7453376409769309945894) (lf 1630343)) (node (lf 97318390292621) (lf 11543150636) (lf 97318390292621) (lf 97318390292621)) (node (lf 123159128375440) (lf 1130484879457419272) (lf 123159128375440) (lf 123159128375440)) (node (lf 2105595) (lf 999873890375729160) (lf 2105595) (lf 2105595))) (node (node (lf 1187981) (lf 125353654517846) (lf 1071967774337515594) (lf 1187981)) (node (lf 65425170161687) (lf 13422362676) (lf 65425170161687) (lf 65425170161687)) (node (lf 12913148743045081579550) (lf 1130494776270176282) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244321) (lf 6272586620770541846548) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 1116978477548339228) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115557171377) (lf 864793390150582330) (lf 106115557171377) (lf 106115557171377)) (node (lf 9076870068535266164902) (lf 909820591069544490) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457359) (lf 972886377069330454) (lf 3457359) (lf 3457359))) (node (node (lf 11476967587) (lf 105557411659816) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 13422641224) (lf 15638012103) (lf 15638012103)) (node (lf 16040902862) (lf 7453151213295266594824) (lf 16040902862) (lf 16040902862)) (node (lf 136348770959367) (lf 765703207124287526) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1400971) (lf 1008906381418037302) (lf 7453376411968333201450) (lf 1400971)) (node (lf 8707709976289488437388) (lf 900814490588217388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232775720983) (lf 909801899774525448) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 7010429357724455305228) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 1138778) (lf 8560199081786545356862) (lf 14161240211)) (node (lf 1531963) (lf 1026943867054456884) (lf 1531963) (lf 1531963)) (node (lf 123710025179297) (lf 137999716450336) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440941) (lf 972858889278619668) (lf 3440941) (lf 3440941))) (node (node (lf 103914654638221) (lf 9150422815860589019164) (lf 103914654638221) (lf 103914654638221)) (node (lf 5033746499) (lf 12482986042) (lf 5033746499) (lf 5033746499)) (node (lf 8121032745) (lf 1130531061630828592) (lf 8121032745) (lf 8121032745)) (node (lf 3408225) (lf 999889287565262874) (lf 3408225) (lf 3408225))) (node (node (lf 1368103) (lf 102260353220648) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 126457528238156) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 7453178234893030866952) (lf 2056439) (lf 2056439)) (node (lf 1116978478823964700) (lf 855780697230000176) (lf 1116978478823964700) (lf 1116978478823964700)))))))
set_option maxRecDepth 524288 in
private def p37790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47f48e3821f2382354a8e3d1ed23f2346491b8cfd23fa0b4c91a8c8500a648e433b86bd19b2471c91dc197022148e68f6856f04d2360491a8c8501aa098c6b582810496195c38282ad068e0d0291bc177242d47f68fc8d190cae47f419f5235a3f234640938d94a463161c0fc5195855a465410452258f961b8a8fcc1b123da15bc13486630cbe195c1a2834105ea0dda8f6d1ed017e47e28f6cca30ade48bc9118d19019e01cc33192311ad648948fc80c3035a06a46e18cd919fa061c0af80f300aa47848f69211016a0a246a9821505a6044435f867b0d96051c11a89c6a3f315bc917865723f148962b7922f0cae48948fcd1f906814896651856f245e488c68c802f241633f40af92311ad6198c330827d03ba354c14480570066033c8f68073018e06b42088dc319b236f48f080f3097a4892919c7cd0d9548c62b7922f04ba34d2917c6630cc2195c13d827f245701fc915522d84fe48ae0ef8248a45310fc27552278f961d02912c149016a1b2c3a9c7cd0d55002e0a486cb0d9e19ec34186ab0ea602d400583fea447069432b835d068115be2b78d94a42303cc02a9210a443035c90d51d38cc6197c32b91d2a43f195c1a080c9243b0d1c212921b836a486605a91e70db5485e32b921580fa05528f2d1e502be01ec651520f8c1617fc02e82ef23b915be32b92070ade36041ab8341241b02ec15852078cae06941ac83408adf47dc6b5856f1a6a0934651804d00f60a0432b8d1923da4834642920f02b6027c05d91d702aa0b4c1738cfd19b2354c07981d5240d483e02980d723da0a0403b920f035a06a46e18cd919fa4784909c0f3016a484635486ab0d5a19dc33d867f0db61b2c36081b70292135c089520f8cae0d141a082e7068e48246a9520d809a01ec33180d903e6027c0178121030a482e0d491c2a413087c06b91ed00ae06d436f867f0d2e019401e8daca40f015c10f81110412481636187a10dd1480e088806524031af43e58692a3ff1f3435b456f8ade07d469a51fd86b236528fdc7dd0f5d47e61ab8d94a3ef195c8fac07f048947ce20f840ca38f03b407991c6a3e31a1c375479b8fa61e6a8f7c6eb016a1a1c35841fda2be370a0fac1f5003a07f28f6c19119b147ae0ea82089b8313ac6e1456f8ade47746e051e9855a02d438291e78f961aa28f2c15b02ba057c65c8ca323c7012c04f51e1885a10a48efcdb7233236f28eec65701860d128edc12d238937062b78657067e0d140d681a9034a370464289db1b2a0d5c6c0821f1aa647663458d349b83365468c8cfd1b86198c32f812d024237042858cb9030a13c40ae8948a3af195c8eac0bb0689473602e868b83ba08522b7c68b0cbe17fc2b787a985f2191a2b7c68b0ade190c6ca468ba39a1a2c555468d8d1a1ea2345c68b0c3a2a428e9c0e323a30ddc1a051cf8cc2181c02485328d17158c2b7848f0c621f0434587a7155216b42f251cd8c0e46fe330852c8adf46fc2b751cb803e472601981f28adf15bc55551c7a38633f23e7c7cf0cb947163048470a387195c348c07d02b115be8e08dc10c0e17fc66c86911b8e15642b7847f0902370c6db81ad151b110c275456f951a15bc4e7469199b2370462d85631552470c5408587154a144430d86330f7a1a443c9854509022a428e1cdc1092a2a428e0c2e71b2946fe32f85ff0e330be4324468f8d1e1c628dec3090e361a4438582cc83d3079c0f48612a377129c8dcc5890c8905b60a0816ca36f1efc386c7d30e1946d63e0868b23671cc41a651b18c420ea424651ab8cba13e48d587d0a35f18a433782f70c9146b68c08034a3571f4c3bf51a983660d3a8d3c1b1234b042c0c25183859e1ece32e91830e1d18d630a86348edf1ecc2fe46d38ede1f7436951a38fba1dba3b0c7dd0ec11b5636a91a18f861c3a0f5c1eb04851e06251866d0c89118631884f50f821f0c3c0445788ae02f4230519f83c2077c8c8519da322466e03f81df048510261c28408a333020421e83850821465e336864ca32b1b8c8c9c7cb0e090c5632b831b0629464632b8314a31f02ec05e84e2a31b0c7c335518b80be0ef28c4c747230f1e8436151858cba1e348c1c7c30fa946060f081e30c2545fe02f843d077945f602f86450c4e0f128bdc447019145e60d384e2a2ef19bc32651758c4e192a8b9d15f22c145c605c80c303a145be02d83ed00dd45b6281916b8872117a8b4c657171d459e02d80e300dd45960738365056d1026040843d08111426284866aa2c714043355161990212f464144e58cae2dda270c4e5018e13828abc43722ad457e0d3850322bb10e4273515b80b610dc1f083bea2b310dc1f083bca2af0f8422f51558cba0d343e887d30e5d454e191866aa2a30c84335514f8996194c1fc85b1229b13048a5c65d0ede45263ee87cea28f18543198523228b1efc3c5c7d30f15450e32984cb0b7e450612a913f8cba1c043d587d6a27b1714335513b8ca6132c1fc84c6a273113422a80c8a26f19b417c913589621922899c0ff02a544c630a8583092e18da897c6150c3e18d2896c46d08de00d22e6c5cb0b9a02d2895c5b9054617aa5cac65505820ca41834b938992194c26b846509812c9e5938493092a2e52593cb93092e2e82592cb27164a125c59e4b27892612545935129854616e412a5127840e089a318c6150c61) (ReplayFast.packedGroup 6 0x4bc28dec61923794bde32b92f125eb031c2ed52f3884a176a978c34505ea0d02977cd130322334a8dec2bf23794aa69548cbb031e32f2976cd030322330a975c12108e54ba608880f301de329a973c23b016a1d4c37952e58f961bc2956c65713b629b411092e514ca0cfc16082fb1556297c30a861f25594b9617a82a914f54b469688c8ea5c706b427552e1a56600e403252df9ac646646ae51c183aa47049228a4aa5bb01fc32b82450492092c0e991c0a5b7103495984130072023a96cc7bb0dcd4b5e0888cc2a5ab03540688c5ca5a7087c63352d1849a3472967c6df25831eec34b52bd9902466463d52a580ae087c9524677801649bc33f8cc10cee06440cf92c11a0149be32b807100ea01dc66f8d37035249ba33fc0d7257a340233bc00b19824adc02a856f258a0a1c32b80b50d521ab433b867f0db61b049658d37259e34041ac833f05a60442967d2b700aa195c088811305a60cfc1a381bb09da13846a6848909ae350c6179199259b16846a452cb8cae01fc964c24903be346a963c15b03694b16215842f258735248cc8d42a583457c6a652bf80aa02d492a8118a57b03540938c6aa56f03b407992b6a57712242758d4ca5731f7438d4db58a76150c6da52b7a416337a95ac0c706894ace0409199081a107c64d52b181ae035463252af8c324ab616691b70c654aae0938c6ca55306440cb8cdaa54f11fc60452a580760192951c6570c1617fc0d2920705de0d12950cd490a8636ba94fc7cd0d414a7616991eaa3f7337c6798543233233b28a4c5fd0cba45243d741438d521bc405a8143047d1e2629185fd23f61e2294dc5c9185d4a6606f9297809a027a94ac07700ae075493c929384761b94948c7cd0de547468e886e6a51f015c93c528d831e057c05a808f25171aa43e5869ea51301ec022809ea50f195c5c552858cc601140238188a3e710d48f95257885610bc6d746898e9602d434486b28d0f1b8c37586770d0e1a4c3a49256a50719fc940c6ad0169495e92b8068a4ff1eec3a2527d8dc649e293dc1d3049149e60ea820aa3e701ec8f952778cc6197c32b860b0bfe0bbc1bb833ea4eb35cc939c37f24e312241db526fa38649b60178248a4d748dc6825269885610bc6b6cd79233235ca004c077049a0344004467ba33236ca005c00b245e47dc2b7867b1ada355a933c6c10221496e218915f1acd492e07680f32416338a6b6c56f001619ec331865f0cae01dc6b6925b06ee0cfc1a082d3031a06b40d4924a8d0703cc341525b9ada15bc005867b245e195c0d28341068a0b4c92d8c96a4cb01940018110a4c301248b7525b998e017492d819701e60154068824d051a01dc93080e90192109405a86ad0cfe1b0408c8439086e3644931c4891b11498604088490b42363a92dcce7038e485a6b6c56f001619ec6b65247810245ce21a80c88cf748bc8fb805d0cae0b9c9038345042a02fc063818d035a06a401981d303ba104465f8d2300aa494468e91730cf609346475173850e344c64e8cf31b76035c0af84312425002e02e800b03ba491c2b786630cbe195c8b9818d035a06a40d28377067e0b4c92d525fa4aa02d2341c683016949763dd86c0a4b701ec92092511ada492e1438cc71a0e339c02a80f301ae044492592558d8247463dd86ac8d071a0c3575173a3a2002c0ee804d00f6490402e856f0cc6197c32b8341068a03241bb82d3246e494410b925b19ce35b430385ff22e610dc2ab5173850e10940ee805d0aa24954663805501e645cc06a80b51b121ab433f86c10232122421c8d90a2e731ec6368435087245cc6408c830b421224604525b998e065c6735259832e066c66b5257800e0eca92ad23100dd002614382ad23d21c14004805500b219dc6618ccd0de2466411d92538b42334a928c07500ee338a655c04d03e5002e32b800b1955493e03d817d23c5490e3e586bc99570d141738d248017002c331866100f6490413b856f017606340d681a9034a490c03b828d1a4632fc66e8cff1a5e035c218921300f6056c0ae809f009632aa909c0552425479e03280b523ce1a4a926c4890231492e6638d9100aa10c405a524785ce0852921c05d042a0b9c6ab400b8cc6198403d924104ee15bc00e802f0066482c92380bb018e06340d681a50146027c208841302b6490c017920b00ee0a340058cbea4931e84367467b851a01dc21585a1152a08ec379867b0d5602d406b8cdb097a345a005cd2319ba33fc6978d2d01e6035c00552478cc6198403d924104ee197c32b8341068a0b9c8e88377038e027a921d24319854746331865f0cae02ec06d91d09a5334a463383cd1a55491632b82331405490e6818d5519c6359c6b180d7050e01d4079800b886212f400552418cae0794124523f8a6e0eda91ec347036948e632b835705ce0cfa2b7c56f1a6947e6169834723291a0e34186c3022147b632b860b0bfe0d141a091c786ae0bba8e0c28300ae195c05a91e90d5a0d1c33f833f0dce0b4c104456fa3da15bc125865704c609a46b58d8100ee0a048e3818d035a06a40d28dc319b233f468c91e100aa035c05a86ad0cfe1b9c8e08d5323f247a48f59235868e47f6169833ea3f3035c10f8c851b2a47e490841fda3d247840fe51f9824e048468c815d1971470602e81dd238208528e3d1ed0ade09a46c09235190a)) (q (ReplayFast.packedGroup 6 0x195c12f8244a713109496293878bb6354a9c2c331028e4e0e395877d0da14a2e94580b4a703013413181df03e54dfe35580b4a5ff034c0668d0125fe32429bec0ef19814dee6aa83031add4de603f9240a6574cac1a9537782b6057c9a08c96a6eb195c03f825d048d4dce96781b4a6e3013c97c536f8606051a9b6c053019a0234033936ba5821a8a9b4c0f302214d9e1818238a6cb132423284d709854d8e26b8c34a6c3195c0d48340a65b176c6c052f180ee08e20aac07d0cc6195c15880bb01ba055438dd1c301f2062a387c07d0cc6195c00d804f009a055c0ac81a303151bbe5878ba30dde068c8e1802f246e195c5c7807d029e182c2ff871b15521c3c978932d05d94bc6331860b0bfe193c33091bd064e0bcc920916504f51c6e0d191c3003600bc91b860b0bfe092c98281f325a2348c91180e705da0bd4158470f8cc6198432b824904f91bbe32b8b8f161e186415f82cd0dde193c525814f1746018497b8657171e0bd45db8b0f05f2313415f86190cc6198438a870b0e1e1ce43ee87c30f921c6c398830b06a608b414a8225053a18dc554848f04f6498c09846ef8c9e292c0a78ba300c24bdc32b8b8f05ea2edc58782f9189a46f430585ff25e20bcc0ff82bf0c32181c3308349059a1c443d586ef044e158c2bc852d18894d7e13b935d84fa4d6e06e82b6a5e306a497852f78c1617fc09792f705d94d662ed8d188e3b1f4c38e53578d7a1f2c9aac6b502094d4e02980d3032206d40889345a4ba1b7a98dc7a10ded4ba605d82b697474ba46538ba3023a339a5d1d2e9194e2e8c9a98c629747292c0a792e9194e4c6c66d8ce5044a087c6738cfb19be0bd409282e7197633a49a2834917454d4e0908ce6a6a3138422684eaa653197c994531ba69e4c349a7814f0c1617fc98d534f81d60ada9a6c6f90efa1a9a9a5ccdd269303749a3c26905614d1602e8cf508fe120467c8ced08864d0e2a8932187be0f0a974c14f05a6292c0808ce705ea4d0c093812b1976318c67a805500764c84674819d25d21af43e58693268a339407382b6a68b035403383d719d54c86173922326414d0e9a18ce50cc604040c289c7190e4d0466e5343820218242398cdb029e339c17a8a4b025a318c10f8cdf05ce33a41a48bb6a68301ec06e8269252d4cfe9118ce4a6571f04398532199be087c6725219879a33aa0a7d219029e30bc3048473094a30ec2708c1709ae33e298bc4ed09c1053e525932122d2486498b814f16ad06e63458cbe829f06e499580bb00fa197c331930b26220c9c0d883730cae053c0ab818b197e197c331930b26220c9c0d88373267b09a415a414f8176329403e801b029e32fc4e38165191209a404f532b8372197c331930b26220c9c0d88373265632fa0dcc65f0cc64c2c988832703620dcc48f82db0372470c017821503624cac68d53398c66247632e87bf0fa61f420dcc2db00fa06c448f86630cae06e40c589c702ae00bc10a8cad02ca32420dcc1ab01760b6c03e865f0cc64c2c988832703620dcc48f86570372055c017801b042a027c1348d1a83730b6c48e89210cc64c2c988865f064e06c41b8819302b64cf465693391a9a03bc0968c6b01a606d40dc86df24ba044a99ec2db0582197c331930b26220c9c0d88373052a0dc448f86070cc21a2c5878619059a1c4417d8c4d0f561bbc11385630af214bc622533b8e224c763d586eea62f4c8448f8b57262e32f416d8d010d1633fa98bd32112464c2c9888657263a486498b8ce6a66f006c022818b02ad486632b933700fa03e4085815683730cb461784d709b648640dc53398cbe142c6608d011a9a352c23f84f118194cde65d891f16ae4c8416d8cdf0d16337299ac6630cbe046c0908370a667129423953318bb63362990d32122d14c9e33180bb03464c9c158532f8cae0d5c19f5321a6422d5a996c1a52446482c91b802f003648bc0f9532b80fa195c0ac81550cc600bc00d80f9264e07ca994c4f108fe13542858c0ca64f09a40c553258cee34ea3b8c7d30ee14c8e2c2852ea6430b0458786190c9e0c2438d87dd0e160b34587531f85520d3298ec1a3038e055298dc2f505d91f063e187c0a6331ac405a53178c1204ac23953158c320afc167531384923562985c347261645a28c9c6f123260ab2988c65726214a4e0ea929323d54c469858b5ea61f015c32b91eb041249ec671530d86ae339a985cb5706522eda2ead2790a6e1752984c2bf05994c1e6cf842b1b4d4c1603e865704894c0e0d48344a5ff068c91b526380fa195c93152ad80fa195c01c803b193232cc931c0f902f2055a927c0db249d474e21d85da81c303844ed4d9399c6168467940e1852a498c00592ad1a7a087c1108d2518e6364c93080bb01c2474a931d2ad0c1617fc32b92ff068a498c1775161a2c2318a931d2ad0bae15549808cc71b22498c5485301888e176a97fd2ad23ee0a54331865f0cae031c0c681a9035a06942ef925106ee49dc2aa833f05a629ec6c48d9113b610b414c82a7198e339c24480f3257d4bf621d80c8a49b0a041418d36a49701546b38d5d2496067c92652c3885a10a496152fb81b24a2297bc0f924154ab614a92ad25ee19da97cc1dd03e5478e05d80bf23c5321e97c92fb190e057464552fb82ca057c65352f99952336c0b08c8ca5d704b497552f18cae) (q (ReplayFast.packedGroup 6 0x44407780f5277a323c0db8b4b05da0be457e8c310c320b3c8db9130a77b32349318ca8a74704ec37781a3018e034c64691f3277a344a117c15b26f204ec37781a3031a014c04180cd26da092c11780b50d521f2c36d93a303ba1c3c0f9536d819a4f3c2a681b90352063406380c300a602349b686a30d420f1c3dd87cd0d821aac08b80b509120a2c1468d991b4e15541e153cfa6f215340dc81a3035606a40c680bb017e014c32b8da31a2e359c069807705164f3c05a86a90d5a1f2c3dd869f0db61b049388111068e0d24076800301de35f40ab8cb70562056c931824b011a327a9e7c1ab018e4f346dd91991b6610bc2ed8dc28a9b02c40d582d30a9a35349d58d2ea79b031c213842b1b66370c9e5c5550bbd153605880bf0cae15349e193c9a59234da9e1c0b1258606a469f92ff02761bbc0c680c700a601dc14580b50d5a1eec3a293c31a9216849c353c7807200ec648926319594f16029803d07b2019a9e1c0b1258606e406380bf00a646642088d4306f212241d883cd1a811536063854d278310c42ed91e0a77f0a4c6b553bd8b424d622a6c54d0e8a1eec35682d3034606a40c68053275648fc6938cff00ee0a2c06980b48a9b0b4c0dc80c30a9a1a2c9d8c0c7017e014c0308d2d233210446958379091234a41d8523fa6f24ec210ec0c7018602fc6cf9199082236640198379091248fc10e53b389122de22a6d37905a604ec377854d0b424ec668e93ab81861a2a2a6c2d30372030c029854d0a6e49cc8ec85550d1634aa8ecc2d3018647622a6c0c7018608742ef81dd1a6906e62a682d303714e7e06380c3017e014c8cc8411199a00cc1bc821d199614dc993c3cd07651cae29b82168a9b06ac66b93a7035233240588cc126f2330c14581a3197a034c0c6805300ee02d435787a10e5215346628349066915360d58cd7274e06a466480b119824de4661828b034632f4069818d00a601dc05a86af0f421ca40c680bb066a0fde1a382b683ff031c2a685de837302c466080c3037102c609d86ef034606ac0d4818d017e014c30585ff0cae07fc17980b10e5632f46648cd701a60a3c9d3939f27564c9c05a8c890d521aac01c87cb0f9a1a7c33c8cbf26ea330c0ea83f702ae056c046823316394e7e0d4872b19920a3c0d18cbd01a602c430585ff03fe0bcc09d86ef00a6198c32f8373198a087c1a4887327611cae0d180610e564e7c9d7c0d3256234129cfc72b016206a430585ff03fe0bcc09d86ef034606ac0c680c700a64ecc10f8d7d1a0a348c9d7939ea76702c40c693b3051e480a93dc0bf0cae47ac104927b1a05480e02992650efa1bac104800f000a480a932c0530d361b1493253bb886247828e8d1d1041d4ece05881a90c1617fc0ff82f3034606ac02992ad1a12368c06980650d324ebe3d08c8f16954ea668991991a19323e37086c3031a02fc02986570222045c07684d702ae056c0db472b81760adc0d193b3016206ac0c680c7017e014c32b834727520a3c9d793bb1a3a34bc9c58249191e074c039872aa77706ac9ba8d6726ea063406380bb056a176c1348d6b192610c403993b9816a0cd435793b78f421ca29dacd0326ea33fa9d9c0bb01a6033467f933d19194ebe14780b102761bbc0d5818d018e014c9cf87a10e520cd2938c18d017e014c32b9270a75302c409d86ef034606ac0d4818d018e02fc02986571a12349c06993751ab24e7c3d086c30dc249c608881b501da4ea2058c13b0dde068c0d581a9031a031c05f8053275e0b6c0588d091b46087c101820701a635bc69393751ab201dc2ed8da70862168405a8d9f0d5a466420887bb1b320de43a29270a75f04ec37781a30352014c331865f197a3324069828f275e0dcc9d2821f069222dc9d8c1a3197a06a466483490356335c9d3818d0cae47a41259305198608cc5b053afa64e322401c81ab19ae4e9c0d48cc9051e068c65e80d3031a014c9d580b50d561f3433c86a90f961b6c349869f02761bbc05d80bf0cae019410083f702ae056c0da808d068e4eb612582b087ef068c65e80c7017e00c407680f9082200546528cd307ee059404753278356335c9d381a919920a3c0d18cbd01a6063402993ab016a1aa43e586db24c632fc9939340a75701dc0398cc3271632229d3c429085a334c8cc8ccc8163068c0d480bf00a6195c16d92ad1a12034c03286930d2a1f2c3e686a90d7a1a849d380b105060a246b78d59260a4e2c124824b193200bc04693a982b6055a9d3c1a90346342406981ab1b46063402993a7196603bc08984891b3246646cf8079085202d29d3c1a90346342406981ab1b46063406380bf00a6195c93180f91932055c039815b016a10a421692db1b3d4e966b782db19894c9e0ad81a3031a32fc65e923d264d4e8e0c680bb0cc6198413e8cff274348f4158539f8512075403b86af0dd202d410885370ba6177c9cf53478196034c0668cdb19160d949a3539fa3c2370a9cec65726054e6e079819700ee0c0c16d814726d249743665399a6162d7a3a9c015016a1d4c33c522b8efa1be2691c6571a4648ac6aa539783aa1cae19a87270e561eec3be86e70d62084405a8537086217748f05393a72633f29bac1df26e94e562088d2ca7270c0c6b55391882235e29c2c19900ea4e129c7c1df04f51d2e396874aa71b0d5c15b538b80f6) (ReplayFast.packedGroup 6 0x35f41449279091214dc1e18d729a5300e40028001006e034c0c680c700a60a0c90880b50416056c2e785db2411329e64b811701a6063402981b502b6329c35e86c30f961e8434987050d5e1ba46948065006e00040028039007a35c4908c18d018e02ec05f8283055a02d4105824b0b9e027c2ed8ca29a53034c058818d00a6087c1018ce500ea02d493491d31b01329e0c680d3036a06ec32f8657022e0b4c19f86630362325c1bb81ad0162329c10f8ce51afa05742788cb1024a35ea653c18d01a606d40dd865f0cae045c169833f0cc606c464b8377035a02c40298ca701e6484408987071a521eec34b8065007a36aa653ccf909e234a467a811301de0494653521182b606b40c680f302ba057c0898d291afa327c65b8283055a092c8f14d2989ae28da64bc11705a606b49978d911a4a02c4673807501a6063406380bf00a64dd49bb8d57036a484414486e1016a1e84214842d0d4a4b6c6c7411781620634647811719ca339c1ab8d28822f063464780d300a601d4079936926a61b0c0ad815f0f4234a435786e9022e0d5c64b93411a4932b607a80b1031a4bfc6568c8f26da33a46b780f326a6056c9bec15f19324d04693536d995a063497f8c8f0c1617fc17980f50162031c303936d0dde339466e937519c6176c67e8d930b4246648fd856116a94db60c680d3051e06c406380530cc6197c03a80f326d24d4c36186c10f421eec69486af0e4e0dcc05a83310bb60c0c0a081b90b962d22656d2ff036202c40d780f5031a014c66f8d3f01e64da49b693530d8232440ad815d0f7632b439391e3271234dc145934b86060cc297fc1b1016206bc07a92ff19be34fc9b68c9126fa056c0ae8cad23c64e249a580b119be34fc69b83030cc6197c32b837316c14e261318d1aa6fb02c466f80d3031a02fc32b91a506064f229b6c0b119be01d407a80d3031a02fc32b815f036a469437083030f4234dc3528245049600e4046534ba682346a8d2c0f300ea497c0a340f58cae0d1c07a82d3067e469497fc2db24e2499c0588ce901e601d406980c7017e014c98980670d261f2c33a801506f2104497f8d9ea62700f46cb52ff816233a403a80d300a6019c34987cb0cea0054956c37d1b2d49c605f865703a607549895267836202c40d784e109fa36841eb8d96a4bf1b2c3e686dd23934c5c0db51a5868e195c07a82d3067e06c405886631a7e0ca469e91a50162337c05d80bf0cae26040ae815f036632b46488b83009604940508d4b089e35041eb8b6881eb0d1c06980b1031a014c07a8d2919be01d49b486bd0d861f2c3d0869f0d261abc9c480b51a36034c05d80bf00a647240328037007232449a0809f1a76098c92651c98162337c03a834701a602ec14c8d3b26820ac4648824b041b00e41064d298162063405d8c8f1a520adc6724d29831a323c069805300ea4da436187a10d5e1ba49748116991f034c10f854d8506480a106c15f011906e66b593751a69045e0c680c71a46075414480b5042249a429b85df1b0103d61a381b10162198c0c380f5037201d433181b10162061c029818d03724da435e87cb0d261b0c3d086e9041a087c36087bb0d9a03cc0ad81170292051c25e854d1a4635f411681ad26f515369c593491a5e34740d6939b1a4d0836069818d018e014c901806505060a2414880051a4608349c585370bbe35aa0dcc0d3016206340dc920305060a24672938b19c506e6058821f191d045e0ad80d30162063402981b90f421b0c3709369022e06dc67984ed23321384676848919f106e60d880d30d3215340dc4c8fa69633922a6c6e90cc606c4058818723e600146968c8f043e1532647c0d3031a031c0299203041a0a3c14885371b3e177c2b741b98cc602c40c3818500a601840328067043e06e4696854da69235e20dcc04b018e02fc8cc840d082234a404e91c881eb198c0d880b1030e056c069818d00a6337c03a80f326d21b0c36087a10f761abc3668147029203d48f98d4881eb01d40c6860b0bfe12f46a681ad05e634fc985832b07f602d2058c18d018e02fc30585ff0cae06a40d581a3016206e42a680f505e64bfc69f8d4d1a024f1c9e18d37260a0924125802f0066055c208815b1a9201e492f8349169634ec647938b0f423244352808ca4bf4f1c97f81b526a61b849be87a1195a1a94931808d192103d60639379279e497c9e080f4a4bf01dc0398079192608be8f98d6281eb4de42a681b9034606a40c68053045e356468180d324be02d435680f50f76000c933525fa6f2031c14985db1ad503d60dc81a326f2340c06981a91ab24f3c2a6818d017602fc02986570d521ab43e587bb0d3e1b6c360811124e203b41a3834902ae35540ad82b101ea092c046422fa6da15340dc81a9031a014c1178003255a0444145925e845f4db49e7854d037206a40c680c7018602fc0298657045e055c017803101da104408886c30f421abc3a380b505160a3410b8d9f1b4e14dc2aa92731b314db606693a2845f068c030822f275e06a411793bd02b64f3c2a6813b0dde063402980b50d5e03d43d0936d0e52093411983371add4ef614582811add08be0ad93cf035206340638053045e4e8c07a80b505160a34898c5db1b4d03d62a681b9034606a40c680530c1617fc35486ad0d5e1f2c3dd87a10d261b6c360806500ce)))) (q (q (ReplayFast.packedGroup 6 0x19ec6dd45d3a64e36aa2e6c34917550e061a4834b897a2eaa106c0751a82324401e815f011d00262d08b7c8003000405f86570012330c12481df197d07068f7820a801300040639331000233040048cd7274e02c465d81c119a6080625e81fd8b4230ba0e0c0c7017e014c8cc840d0822333420983790a86332c01e83cd07661d043e5873b0731002600080b10c1617fc32b81ad05e6332465d8cc10012087c6628cbf26ea330c18181c1040e2c720e0c0011982002410f8cc525ea02c465d81ad199232fc9ba8cc3060607f403a828f034e32f4069818d00a6195c10081c11715080666c86070bfe195c11f8b890de615843e691990d56334c21580b48383181c2ff8cd90ac216848cc8cd28013000466081ad1992069c65e860b0bfe0bcc06380092616045c99881fd016232ec03a828f01a60634063805303821bac3be86b10d3602d41fd842f25c2334a0e0c28f0cae08241948a028013000466081fd016232ec03a81ad19920a3c0d38cbd01a6182c2ff82f3031a031c02981c1041614dc10085df198a33642a18ccd2332334c21580b50d521aac3e587cd0d3e1bcc0048cc30606168411f420183fa02c465d807519920634331865f052a0dcc98892f519b2174c3d841fd817e195c0e981d50492330a0e0c053000206b466480b11976069c65e80d300ea182c2ff82f3031a031c331865f0dd61df435881c106e64c442e69330838300040588cbb198206b4664828f031a1bac3be86e70f761c9c3538009198603d61818332801302c465d8075034e32f406980bf0cae09149c5824b041a3222000c18d00a6182c2ff800101ea07040048327051e0b6c179838110e607f41a580cd0402069c5d4927b191a1b9c9c587bb1a061c9c9a54201864e02c40d782db051e02fc029865704020c0c3a4820903a609246918d1d19264d040df8b228e9306343a4434b85b60e044398327016231541a581ae98ab063416d828f070221cc03a80c700a6069c93d86eb0efa1ac405a935913e310ac21793a883fb000407a81c100120b6c30585ff064e0bcc1c0887300a60a5406a92f503fa2ea44f88dc297530b6c1c08873064e198c32f81a706e633d24f8c075051e195c5d48d67060627c25d4c18d018e02fc32b8249048a00cc125841123d210ac6dd41fd80a60a3c16d838101aa4bd443980750162063405f9211040207f421893b883fb195c0fe939304960912439c28f0162063405f930f0e931b9c3dd872706690e0616d828f016206340638053043e0e0466d8c9719ce339466e836526ea4d1c439939719c50e0610f82db0cae0e0468293b507070c0c58e4381843e0b6c1a5c2010606348c1a5836516450d2e6ab93751a49002607a800106963424004821f1b0635bc1b28380801302c41a58ce90002342407a83b71a5207049048d8300120e0c97a8da6870702c4674807524e20634029829108621ec49d28c5504161bac3be86b10e9202d41c180cd1b3e326425e938b175232b62d08d5898ab150c6cc91991b3e12f450447b18522014c06a80b50d5a1eec373820b0b922eda004c0b119d201d40c680bb017e014c32b81bf06ca4e9406a828325ea369c21891e9049609146ac800919324a5c693434b80020edc69480f501624a8c66d834b24de02c466d8075031a031c68383571a0a03549ac8d0508624b748e08d02869702ec10f8d07271a34120e0c001016207041db834b19d24a8c66d43b7834e06b4684434b83820d1c07a800101760d2c10f8381254632b21c0c0bb056e35ba1a5c001038234a41a380f5018e49bc898920905c20b6493880f300a60e0410586eb0efa1d241c18d9f08520d2a1c1c0c7017e46642088d9906f2122421683b68703031c06185370bbe369c29d85431b4a4c846cc434b98aa01d40c680530c9e1ac434280b501aa4c4c1a580150e5e0e041c187d30f6217f2904d271031a014c95b920904114ade0639131852244c2937c0f50002031c32b92a3067e0b4c908829126b14846029818d24f64826375877d0d8a4da2694cda32546345a0e0c34701ea0004058860b0bfe0c9c16d82f30382325c67a89fb0176087c15b8d7c99eb01d416d828f031a02ec02981a726d21b0c3d086e90dee49ec10f8d05276a0ac40ea8303049608e2656c2b71a09329e3dd86c126d1325e67c81a719b5070616d8327016213540d781c101622d0423f848919ea33b4384c0c70cef02ec283820387ba117a0e0c327016213540d78b4b040205044b881c1169e135c5a042018cae2c7207ac0010162031c05f860b0bfe195c66f8d012546069c1798d3f1a9a03d408b84bd1a9246642088d43006612241248d3706062de208bc65716960ca45bf40f5800234049518d3f0162337c32b80f51a6e0c0c0e18b6081eb02fc32b92c8800303d46568001022e0804169932f1a79080608b80f5195a00040d68d4d25864adc93780b119be034c0c680c700a64da49a986c302be1e8464886af271602d469b828d270d045e65680f5000206c40638d3b24ee176c33b4001835a034c058818d018e02fc0298117192e329c36f86e10f761e8433e86970d821b9c35787090002019410f8203040233946be807501e602d400a842906f24e42000c0d3031a031c0298001000600e40898d29043e080c6be80b5091210a49598d789a53034c06380c300a601b41e38d291a46) (ReplayFast.packedGroup 6 0xa34990ccc31ace4c4e2448c0aa61f4bfc0ff8001247244c4058937924a2063402980b50d5a1eec3608cc7080a12246c852ff82b60fdc0ff937d1a114b86058800126f2494411e8d351a5e16849d852dba2ca0bb2964d13125ea000405880c7018602fc93884110e5633aa8f7c24b0569174e209840c89df16642cf9208880b014c08943f7816200049bc92512262063402992f523c202d435787a10ef61ab43dd86c10d561f343a786cb0d521f2c36d864f0cae174c93883f71ad631446b1837f23de340c91f92c92432359c25e840509ba2dfc0a484df0b3a165c277830101ee121c8a452c983fe00049bc815b1a3b4d0468e43f7a5ea174c93880b100024de49289131031a014c8f080b50d561f34379830307ee08e412592c887ef4bd42e99271060602c4000937924a244c40c6805323c202d435787a10e5207fc05d80c303a64de48f0821505a60fdc19852c983fe4b0e05d82b4a56f0d1c158527b8cae2dfc5bc84bd0912334a938c00126f202c4937c6ef24b7364c67e52578b42101290cc0b100024de4671818d00a6486291fc00126f2340c0588ce3031a014c3318c93030e057c9088d672433330c9b491a5065206d2908c4bd136547be0c681a71986359c24484bd09bd478614593be8ba744c497a80b100024de4928818d018e030c05f805307e6103420891f30826174c6b58d5b05261cac05a45d386f200cc89880b100024de4928818d0186014c14580b50ba61cac67583030cae4ecc665472b8d5a1eec3a283790066014c1e6872b0765174e058800126f24944898818d00a60a2c05a86ad0f761d1406191e1034e1cac2e951e1816200049bc925122620634029828b016a1aa43e5873b23c2342c01e83cd073147861459131016200049bc925100a647846658c89197600f494651e1816200049bc925122620634029828b016a1ab43dd86c10d521f2c34980c323c233ac01e83cd00cd47869b491d985a60852898d2f5074200049bc80b1031a10bc2168c5519fa35ac2b78dc323e6369c0d38ca30606346466c815f234933d61db8da3034a345a245d2391b21080691c8cc683ff0004058818d018e014c1008ce5091635bc0d6800b198a35f42ef81ff279603cc29b8d7f1ae60f4c2168489022646241da448b8402031c24592692659122e0009379040235540588ce50606031c32b848b1ae646646bc93cb1b02325e2d08b8e87fb0a2c1818011002605341fe823e891702c4000937924a208046aa828b031a014c05a86af0f421ca435687bb0d8202c41008ce500024de46aa8303031a031c06180bf00a6198c330848b1a0a325c6be8cc501e604448d282d302b605740af8cb1192a4eac13b91e2992f4de46aa828b0606195c5bf8337097a0b4c6bc84110d0700cc10a448b8cae069c66293b31af9080606385db0d0602c4000937924a2014c00587b10402122c000937900161ec43418c9713e233d26d5c30316c127c621589f099eb02c4000937924a2002c3d8818d00a602d435787a10e52122c19a82d3066648fc058800106064eac66e4c97816200049bc9251031a014c68c9393034e370c8f080b50d5e1e8439491d90661122e000937900161ec434180b124a2063406380bf00a633d42458cfd1a324e4c0d38cd91b8603cc8f080b50d561ab43e687bb0d961d140a684bd1b7a46642088db706f212241d883cd1b59122e02980b100021a0c00593790f6233d4928818d018e02fc898848b0b3216842cf89f1016a1ab43dd874523de325c6799199082232ec6768379091248641d845d3818e02fc0298dbb233210446d983790ba527c64f884311b5547be181865716fe02c4000937924a20634029864f016a1aac35686af0f9a1eec3d086cb0e8a1ca419b82d323de48440798147099a48242328b78a42300049cf8cd2a4130b7c16b9148a3df181c33086570c2e2e1c9d58532891749440c6864f0cae340c6718c5124b6069c05a8cc31ace1aac35686af01e61f343dd87a10d961b043bd848525be122408c832916f1121607984bd0b3a165c0a6814909ba137c18084d1091612148a45131a4a206345d1930b05a644c4681925b034e330c6b380f3257e122461784bd25bd44c618191689b5710bc0d3867a9a5346646dd4cf5a6f24944100c3b719d2369c6ac8da3199203cc100821c8e83093c8a4421d831a1d0405a86ad0f761d146cf821d23320b4c6cc8489257d1a0e0009379018e02fc331865f0cc206c42ed800b06e61ec46918cf506920aa46d38d590bc63694341803303ba104413b8d9f0b42275a341c001016233a49bc9251031a030c0298217042a15441698d99199210bc3414cf58002031c2ed800b0cbe198c0d883731a464de43d880b10cc2195c67a8d2919fa35ac439827703ba00049bc80b1272633f40c680c300a60854169833119b2329c3934d298002031c06180bf1a52085491f9311006607742d093949a5302c4000937924a206340298d29016a1abc3d0872905a60cd267ac0b100024de4928818d00a633a46d38d2919ea02d2694c5cb176d348e14f82a3142533d63568d270f764eac66486c105a64da262ad2571b6e109c6de4ba98d5202d2533d1f31b3d21ce1a4830314cd1ec69de82851ab11d269288ce303aa07023a0c429085a367c8cc8d988dd71bac14882931a7d1bae6a9828f1b4d1ac68f98ca28cf7)) (q (ReplayFast.packedGroup 6 0x49bc9251031a031c02983b7000e06940d38cf5199602d435586af0f9a1e8436586f30e9e1dec2cd93cb0b36466424283bd07fa03cc0a6830303fa367a1deccd9077a369a242c64f18a2356496f8cc31ace35ac2428c2e8b3733346ae8d99077b03cc181814c800f0edc09e80b100024de4928818d018e014c32b83bd035a33d497a80070b3e46642cd89f10d961f3435585a3016927c60a4814b01e60c0c664459b818e000409e81ad19ea02c49bc9251031a014c2cd89f10169001e97a83bd035a0edc09e80c70cae056c68e800703fe46642d1cc57260d07fe686913118a9001e0ad8d1d25ea031c000813d077a06b467a83b703fe02c49bc9251031a02ec02980b50d521aac3e587cd0d261b2c379874f0b46326c8cc83fd01e605341818d091b3e499c92b800700cd0ff66648cd307fa495a68ed2f5018e000409e83bd035a33d49bc859b1a390ef60009379077a4bd4063813d19ea15bc14681ff2472355a1ded2f5000207fc09e8ccb016206bc91c856f23ca477c8cc80b100024de4928818d00a602d435587cd0e9e1aa43e58693076e0ef492b8d8e877b031c061805306f2001c1de83c700cd479609e8d88a3bf00049bc8d56a393195c62bc30316fd168e68c8da723ca0c0c125814d001e08e2277c6b301690ede09e80b100024de4928818d018e030c05f8053076e06940d383f719ea08746658303016a1aac35787cd0f421b2c39492f50b4646643418c5b09de03cc0a344ef8606193c26691a51b76315c25d916909de0cda8d2c303196f195c64b4c5b99ae12f466946839b8612f48ef45a3a6f208741818db3097a36bc19b841105a61a0a1dbc13d000206340638cb7035a0edc67a8c5b2392167c8cc93cb260e0c0c8f191a50b45478e66c842b19a5167e0d6813d016200049bc9251031a343492f859ea3934de46ae93cb0b3533d667a828b051a36649e58da699eb4de46ac8d5d2796478262dc3b7196e06b409e80b100024de4928818d018e014c05a86ab0f9a1b2c379859f23324f2c4f88c5b028e003c079823f24a6336262dccb7076e27c435487cb0db606b40c68303239234224f8c6ad0f761b0435487cb0db606b400093791ab24864681459f999a35746cc80f326dd0ede1db92f50b3e168e4f88d188b3f04f40ad81ff018e02ec0af859f08564acc64e93411a59167e0af91e5194609a469a459ba5be10ac6b543b7996e06b4000937919ea0edc2ccd1e1268d0ede65b81ad19ea05040ad813d03fe02c4000937924a2063405d80bf00a602d435486ab0d5a1f2c3e687bb0d261b6c36586f30e9e1b0468e8c9b2332166468c83b71a260ff42d08401047a104c045824b014a32322ccc13f099a05040ad81ad027a07fc0c680530c9e057c8f1840526d2119416984e109da06ec2cd85a30b32167c2d08d9f18ae48222d1c0b100024de49288053047e4c2c002926700cd166e169864f18b6369c8ef930b0b46166c90451e399124d0465f4c9b82b6326a68ec0b100024de4928818d00a602d435687bb0d821aa43e586db027a07fc6ac92df1a3a48fa67ac15b027a07fc00080c72796326e686815f19364d046954cb7827a02c4000937924a206340298657043a332c0d78cf50ade0a3405a86a90d5a1f2c3dd86db0d8232dc8f18cd7246a345a8f1ccb700024de409e821d016206bc67a856f051a332c928818d097a478c8cc8d132426334a8f1c13d016200049bc9251031a34349098ccc996f02c4000937924a204f4665818d00a608740d78cf50ade0a3405a86ab0f9a1bcc0ad814123c632dc6d951e38282056c058800126f249440ff813d19960634029821d035e33d42b7828d016a1ab43dd87450d561f3437984bd259246646898cd302ba057c65a8c9d2682478c12592e0a59312f40638d0d1b5e44c60af92b299eb07fc00080b1035e48e409e80c727963622665c0c70bb64eec6d993cd1a5132de68b919902ba057c6dd8cb7193e16848f1824b04790fde6cc8da3233212f46cf421da5be12f46b3413d816200049bc9251031a014c97a9131027a33f467192c9051a02d2100c5a11b3d04f6100813d0cae2dfc100813d07ee063410e8ccb035a0edc8d28cc89997080489892f5016200049bc9251031a014c0d7856f199602d4146933101e6330a665c21d0402332a10ec20122624bd409f92ff035a4cc4987420187ee4bd400093790362069467a8d591b4e087466484891b3e168425e8c08827b04f41fb913125ea02c4000937924a20634029932d040202d49ac81af264e15ba100c3f703fe02c4000937924a2063435587cd0d960524079820119914cb609e83f722624bd4058800126f249440c68053028a4cb405a933126b306b49a3cd59051a369a998c00126f202c40c680c7017e014c0d7856f051a330c6b38489097a10146b186c308221e841bc874707620f346ad532d87ee063435487cb0db6332c8e483b699971ab43dd86c10d521f2c36d81ff000202c40c680530cae06bc91c8d07199648d60da923526d1332e8988001018e030c05f8cd7097a334c208872b19950876058800126f24944898818d00a60fdc97a8da71ab20a3405a80c7018602fc208872b1b2d04f61fb92f5016200049bc925100a6050409e932d0362069467a8cc91ab2369c244828d1812168410e532da5fe06b497a92ff0ade00049bc930f264f) (q (ReplayFast.packedGroup 6 0xb7616d920285ab0a141478d3a838b111c275413fa3a6071409f91991b660b542a0853f1b464964149cdc307ea0a34217807500a6075416e85430526070229fc54100ea066429f4541819a167a29fcdc3051a46646d9842f0102014c05a86a90f961a7c68e8d7d23e610d42e98c9e85ab071416a8d668527087c6be413fa3a607146e18dbb027e034c06a80cd1a2e35f464f92231b464e2c149448b8a722e221fecd4d1b86181c2ff86571b6615841dec543171104fe8e981c51b8636ec09f8da305aa359c2d083bd07eb3534245800a877b071416e8d7d043e292a16ec0010cae299c1a042d58cae01fc12481df1a5d04fe8e981c51b8604fc9bc8293a34a359a106c23f001e051a09fd1d3038a370c21580750332014c14980b50d561f343798d4d027e359c2d0830303aa08fa09fc1c51a9a474c6e1842b00ea06640298293016a1abc3d08729097212fc62c864f027e35f410f85e1041a0cdc8b482dd05aa16748a4420d8bc201d40cc829306020ff42a0853f229104fe03f86ab0f9a19e435487cb0d3e071403a80530cae4e2c1228249193e092c0e98039171a02341fa813f002907168e98001038a1cac10686b1199603341de89f10015332e39591d3038a08343588da7051a02049dd819b00ea014c05a86a90f961a7c6b2800b1ade332c1de45d3849a174a358c19b00ea0c0c35880010102017406591728d630a2c02e822d233202049dd800100a6198c3308657016a1abc3d087290d620ccc8f9843504f610340648a6d08a20a8c6b88b69079a35ca665c24d086a174e2e98b8c8d634eec02980b50d5e1e84394833706660b4c1a3805d0cc6198415b80dd0d1609f4159420d838a0004106867793e2356a106c72b23a61ac46d3828d038a466404093bb033601d40008053016a1aa435687cb0f761a7c6b28ccb23e610d420684110826009c1bc80c90cee03a42a1820d1a0136b69928d3c999736646a18ccb1ae535960e28d1d800227c6040813c8d63474c2ff81c52332181c2b0872b033601d432b83031a3a27c406686b093e3354c14585ff2332181c2b093bb00a602d435787a10e5227c209ec43501d604f420849f18cae2e2c19b820714051cae8e980010cae1cac4f89379043a35641a2834100160b4c1a392231986340c079848926a605045bc49f193e2071404086571ac9369e2b78da693e31cac0e2919923a64eec0cd807500a635ac69b8d59052227c494186c10002195c1a282d32496330a6add1f30e11229e0298d531b6e36046d6821f007a0f34034472b838a02048e993bb033601d402989f1114e01749bc821d23c202d421a8d5b0e5610424f8c0810002195c06580cd045e09240129172914f474c0e280810cae229c4f88d65849200cc6a0c435082134765c785c917152e3601c809093e3474c9dd807503360c9c3758053016a1aa43e5869f0bfe07148cc86070ac2020432b821d1a6e150c5c58141045e10d401c85d3011d229e04086571ad609240ef8d3487fb02d435687bb0dce070410781d905ba17848a441c5a3a612f46de93bb033601d400080530cae2e346b1828d07fa07146cf834505a60edc05a86ad0f761b044f843b781a603541db8d12838b358c32b83031156229c06480eb03890ff68e984bd1b7a2e346b1828d2776066c03a8053017a0ff405a80d301aa344c6bc82b706ca363a1fec4bd171a358c0cd800100a6195c35687bb0d820ff46cf834505a627c21fec4371b5e0c0c1fe4cf5817a0ada64dcdbd0c0e17fc32b8c9a971b12f45c64ccb843e470264dc56125422e2a5c6c65700fe09240ef8d2c97034b0437a4a6786ae36424f8d36918b51c2606a80cd192919de02987450dce0ecc1e68d411ae2075410f820a89cb087c0e043b7a44635e2004c65700fe09240128008838b35e46b183270cc6197c330865701d2037c6898373193a09ec0dfc24d10e5002633186610cae01fc12282490192077c004413d804e0322058c4410bb5002606f827e800f195c03f8249006611042084001818e02c400380cd0002322c8f985db24e1000600380cd018e195c09e81a5034e06fc95981c50bb600041db8da31b76370c1818008876f071432b8b7f0002031c00381bf0bb6071406692b3027a06941818cc91b4e367c2d083b7254e36821dbc13d034a031c0df8001060619dc6cc4001818e00040df81c5027a069c9bc80c31aba330c6b38c0b08fe35941ee8bcf078615446ad83d91ad1071600380cd018e06fc959813d034e069400093790cae0fdc10e83b7060607146dd84e51b7211fc5bc44e5837e04f40638007019a4acc0e286771b5d07160df813d034e031c00085db0d064de410e81a507ee0c0c30585ff0cae12f42d08db30e1236fc27281c3038a2d7c5c0930b09260bb417c8b8c8b47141c22f41bf827a069c0d28007019a00049bc865725ea06fc9908c57040112166e1848919b108066d18cc91b4e326424491f3040230220dfc13d034e069400380cd01aa00049bc822f076e0ef4181848507fa12f40df8d7c890b12142cfd1f3193d121632b93b287fb49ec6dd41bf800e033409e81a7097a327c6979341037e4d221decda3193212f453343b798b647cc644422f9ace324c25e822e827b001c06980cd191a000406a8d0519fe07741348caa800f000405880c7027a001c6769199279649c2003c13d0162) (ReplayFast.packedGroup 6 0x49048af8d5306e6346410f834914110c069348d8083fb4bcc009c1b9027e07f400991d3001636b451b423980a6087c8ca401383fa06e409f807500a64e1c11c93790f6202d435587cd0d961bcc3a791d30602121c8e48da71b3246646cf8cad0b42495c20180110026104c0a4823b02b6092c1268c9901be0292243c30123a64e1c03a805303fa06e411c93790f6202d435587cd0e9e1aa43e5869f027e121c6d38da91b3e02048f984350ba63262243c3010907195c09f8c568603474c0fe823926f204fc6b583012662357424185e31ad1120e02e934286030c0411c813f00024de42759320860308e49bc8c511ab2474c6b5938700ea014c0fe81b90f6202d435787a10ef61aac3e6874f027e193c32b8439086a14fc6b184df06fe0ffc243848316fe30bc26e85b1060216749934239a70e07f409f807500a6474c37580b50d521aac3e587cd0d261b2c379874f114e4b2c11c8d991b4e46646cf92ad24ad08e609f822d26621bac9c380750cae0c0c5be814d001e08e412692b327224b346a95391a70e01d409f8303029a000c029821f00c94b2e45381b900024b2c6a18d37086e0022965c1fd027e49e610f8a36914f4e1c03a805323a61bac05a86ad0f761b9c0fe88a725960c0c69f8da7043e150c93c52cb827e3622453c8a7259634da453d1d3270e1bac2ff86070742158409f925903720e8403a8053016a1aa43e58693114d4e1e0cc818f247223c29b6c41308b507f60dc813f00024db48e98d8126fa35cc6b68437001207f46aa537d80164dba9b6c1b926da35cc21b813f0002499c0048d54a6db06e48e9813f26de4de49b6537786060b6c58a4dad843e36b29b7c3a10bfe181c2b08d3b24b236029b6c65726f62dfa9accd7d091233129a3c74b0761499e8e48d6ea2631bac898856ea32b030432b8249048a074c1259194881b49341448d3a837304fc000840d00ba06e4212930ea46b2a340ff41b9837248d4911915f11e106e6206937900ba04fc09d80010cc6195c0dc934724460d041a2834705a6499c2ed856f26b203ac4f880c900f623d40c385a10fea344c0af8c9ca6b300046818cc301d603cc064935300f6057c649526780ea014c1499313051a02d435687bb0d8210dc9335347837210349bc805d027e0004998930e9b63369c07589f11b614cc614991c9265b10dc6cc5313887610dc6db4293886e35720dcc40d26f204fc00081b92662176c2b7932d262613ac1495331837210349bc813f087615bc996931308720a4a97fd2ff01694cb6206800126f204fc03a8053198627c41468cd3016a36a497fd2df0d5506e62069379027e01d40008053265a176c2cc80b50d561f343a7933125fe01d4029840d26f24cb42ed859903714cb6206937900ea014c996843b0b3202d49a384391b454d1e35587cd0e9e10ec2069379087214fa996c40d26f204fc03a800100a610ec2cc80b50d561f343a7932d266335646d389f11b52367a996c07500a606e605a813f0cae315c35787a10ef61aac3e6874f081a4de409f80750002193c32b81b918a2137c4f88b7f185e137424384831ac60c042ce859706fe0ffc993c4cf22914bfe35587cd0e9e10349bc800109d614fe09f80751b86359c29f8da91b75499e9b48ccca41f4d140dd4da986fe495a149c2931acd362632b8b7e9a4b122408948f18332066c6d1440d8002103447884250bb615bc9dd842b13e231545468dba91e3103432b800106820d5c907813f1a4a23c407589f10bb603246a4856f00fe23d42d08d3691e3103409f8d250bb615bc32b800106820d5c90788f11b1246640758d8f019201fc47a85a11aad23c6692840d0cae00041a08357241e04fc30385ff0742176c2b785610a8623c497f4d25881a488c69284391b51497e000865706820d5c9118d069a4b10ec206856f0cae00041a083571a7a0004206865706820d5c1a3922300ea014c14880b50d521f2c6838d250db64ddc0da51d1a3a202d26d4c19b031e345a694c28923d5103620680eb027e000469485db1b4e36a46cc805f233236c66cf80c9195b01fc65688f49b53369c69f8d4b8c0e17fc1d0925e9a53103469f813f0c0e17fc21b843b24ce3662206c13f0002352c21284eb1a5107fe212800109ce04fc09d866318aa020420691f322be13f422781871b5207fc6d883d7131d34a697993bb1b8610bc2158d292535352e358813f0002352c07588fb264b23fc064530f91fe4bfe07580c8a5c3057c9084d4b88761bac6a584371a55352e0cc807500a602d435787a10ef604fc30385ff074215849708d4d1aa6137c616847d075214e46a58bcf07d2353a970c13f24b204fc32b8c5703714b7e3e6874ea59301fc06452a78102103294dc6070bfe36dc2b0929b18594a0e02980b50d521f2c3498069000a070293dc5c9185934ae09f865716fe0c0c6ae93751a5549c669b938b1921499e6d3925f8ac249662a18c2ca4a732649c58d58a497176c6d3523f816a49540895239a2be342291ac13b255148660408410a3cb483c06451df843e29228e0cd1326a6334a898c287052234ea6dfc2db1ae3168458d4d6580ba03226add15f1a064e2c6464d2f9ad64e2c6514d1d86922d7a665c4eb0886111c6db4c59817a0ad2533c00109d504fe358813e8e57001403246b18002167e21c84ea8a8310e41fac4fd09cd))))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc9bc805d00a61ab43dd86c1037216848ec92d683731aa43e5869300ba014c65c8db7007601940338225078e371c2a883c0822f13940008117033a004c5468ccc822f04fc8e984e50dd61ac43848117195a35b208bd1d30dd604fc27286b100fa1c2432b800102b200bc07681b90c1617fc17980090dde1eb41168117060210a421583fb0805045e982824b00f2195c03e800102b203b490b815b0e12014c05a86a90d5a1f2c3dd869f0d8231443d88117278e02349c48c90822f01e402980b50d5a1eec37386a90f961a7c12580090dde087c8f485c9022e070410783f9000a0b6c0488cbf04c632223d8c053198a229c69d47ad9a56299c3d646b18012000467e8ce519e633b466f807908561ac454680128d63035402980b50d521f2c349821f01aa00240298065007a33aa272d1d3027e002437784e526f227c43848c2b23c21ac43d84a33869206d23d8c9f10cae01f4000815901da0e8462a80090dde014c3d88079016a1ab43dd86c111c628cc2d08485022528ce0298d251acd238e5198cd88f63014c6b18cd31b7601dc244923e8cf735e46aa85a11b011396272801308723272272c13f23a61bac658865700fa00040ac80ed005e1c240dc84eb23a61bac09f8cb100fa1c2432b800102b200bc07681b90742315402988e3016a1ab43dd86c1194a474c09f86eb1962238c32b807d00020564076860b0bfe0bcc38483a118aa139433d930504961ec2471c5ff0742181c2b080791b7a334c6dd92a10912238a3d8c21f074217fc303856100a634bc8f48543250e0ca48e8467b9af24e94662935900f24afa272ccb100fa1c2432b800102b200bc07681b90742315402987b10cf61eb46bc807703aa4a8427241b98cae09240dc4cb1874217fc3038561001233f466f85430012477c6724caf85ba3332656cd4919a6087c16e4c9d800213ac00947098002034c06a926b0e111ec61bf842700f20b5432b807d000205640768053016a1aa435586ad0f961f343dd86930cf21b0437387b1193a329666092bb0225327632b807d0002056407c80ed00a6075400a803b1962329410f82db23d51ec632b807d0002056407c8d55195e4a9469b4293a77a1ec46aa413f80121bbc000865723a60a4c6748da700fa0564018813f0b42322e6a08d9e827f04fc149d1d300020a4c645937903fe3272645c2930012000432b8c8b195a02048cc841119da00c40ac4cada3a60a4c00081ff195934ae32b807d0002056407680090dde014c03c842b0b4234dc66182db02221b0c3d086af016a034c0668d03246e324a3d6c0130cae01f4000815901da014c6b58dc318a201dc9dd86c30f421abc3d680b499170a4c00084eb0bfe474c30383a10ac21bac14980090002014c0098d2b07e60204208803106f2470c6758cfd23f60f3421783b3122e1d143dd86ad016a03348f98c8a9a57474c149800103fe34aa697c65700fa00040ac80ed002633642428d5305b64afc3d6c0d3019a1eb2695c5ff0c0e0e842b08009000233f466f89f101d6150c03f8915019107fe331865703fd27c6004926e85270a4c06291d326f2327432b80c10002056401780ed242e056c30585ff042a0b4c17689f1017a00243779165056e0d1c66e8d2b0b424702695ccd926a6346266eccc326a6340a64ec0090dde000467e89f11b250a4e004843901821bbc0008657193a4c4c66e8159005e092414985a113e210dc6d74cdd886e33b264ec00113e2002400991d30dd6030437780010c1617fc32b8cad02b20bcc01780ed049206e406980cd0cf61eb42d08d13246e327233dc5ff0c0e0e842b0877b0cf532b600486ef19fa364c62bd37519b906e621280090dde014c0dc8077016a1ab43dd86c118a216846a488a719a531460298cd9114e354a0dcc4250182014c0dc8d37198601e416d80b524aa4b5a615c19d19b2334c519c5a11985229e16d81108ba7174c66947ad9a3248dc651477b9ad6150c69b467b9a6e330c2e9c2db16a907fe03e921702b2008c07c81ff01910ede8ec811083ff0374073818a83fb489c349413f8012000432b8ce91ab201f409f41b98012000432b8cf31ac604fe9368158802706740d08cd68013000409f80130196034c06a81fd03fe1c24682807b23e60edc2e9856f00164df469d8d73086e00246aa85a11466018c11181b91799174e21d920723c907fe0fe801301a6497a0fec01301aa04fc0fe9267027e004c0fe91d303fe00042e9805d1b624cb406680d3247208022e9c1fd027e004c06691d303fe32646d38d3f23e6367c2d08487146607f48e98da7027e004c0668c9923e6367c2d0806304462f341ef8da4890f34fc6d386070bfe15846cc85431855120e3d687390e6e0d4a0ffc48303fb04fc00980d523a607f43848d5500f6490469d936f1ae628dc00980d5027e018c11181b9179d07f6000813f002603340698d5b24a607f402e9379261e4c8499841fd8026033493891d31a5e000409f80cb03fa352c94d805f264907f609f91d30c0e17fc21b856124b234aa0dcc3df1afd004e09f81b9002607fc0fe856f00160c0493c92c483ff04fc32b848718ae07fa29fc34916b907fe00981fd27764c1c6d38da3233210bc0ff44df89d6368a26ec1171755121e00981b9027e00040fe93bb0602100c217842b246a19ea201c6630cbe369c6b58dc300fe) (ReplayFast.packedGroup 6 0xc0616d83010606330a0e2c657038a10461818d708473000463683030471004e32b801300fe092401284e5082119de0718025003a17561f3806e89cb03ac21b80c88823195c009807f049200948e9841101c6182400e806f07d611c2242c5ff0c0e15842428d531a8635346a784bd0a722d1a242c4e5168e2cec6da84851b6d139625e8dc31b6a2d52208c21d077b03ac21c80c8843b17fc3038561000231ac6428c7b22c2496208bd28b0121004e00091d3027e087400983bd18ea367c6d380e30b42360c093811709d60fde0008c750742017c1fb83e100de011c0229285190e26ba08bc443022d0ef630585ff05e6195c18183bd1a92334c16d8b1c877b0c0c1d0860b0bfe0bcc32b83bd082213945be88e30b420b6c6a944e587420ef427583fc8823110c206d1c907fb12f462d82db1a990ef61818657162a2c6c25e85a11996370a009c21d23a604fc2ff80010c0e195c2b0801318ea367c69f8d991b4e016c07185430b42121c5c484bd0282368c4e1928526a201ba009c5ff23a6181c2b0821d027e182c17986570606004c6a48cd31b7a4a8416d8b18802708748e9813f0b3e004a180c65705b6333466c88e3077908e6000865718d631846df8c84843b474c09f860b0bfe0bcc6ac8d3719860b6c0e283a1151a07fa107c04500dd07fe10e8b4a838b181c2ff8d5d0ac21dec5aa41b98c1617fc17980010cae31ac6308c7522c24dda009c3030cae325c0098dc2827f496c5d14117886e045c6cf83031935045e08b8da31b860c0c2d083fc822f12f48e484870b42369a059c3ed0b22473c0374013860612f46c4400d9b1e002625e8d908003195c000800d022e0d041a2834705a6004c0049223255206e421f81fe8013004c00483010019004e006840d001300340008657027e020400481590062104421f8341068a4a8c1a382d30371002609f80810026045c05580b3001a0024000865719be33940e28ce306820d14124834705a600cc11c8410838b004c0048ce519be087c09f919907e6003437786070bfe02c42b7856123f649144ea91f3245d04fe0008657027e01f40ac802f0492195c09f807d0002056400d802f0026003400486ef038a15bc33d820f246e48bc07081f325a1100e3d086ba841f045c00486ef25da168497741c5801a000432b8341068a4a8c1a382d3038a06e632b807d00020564076921702b6045c0dc9353033e345a0dcccbd032a335a09fc013022e02ac059800d00120004029865719be339410f840300fe47dc124824b06820d140e991f8822f003408b81b9027e083c180c0b10015083e0068117037204fc0008657068a0b4c1a0834726f202049118301242e056410781ff02b603b42208cdd051a15ba180c001022e00340dc8301027d06e60008676827f045c04080010cae004c0dc8159006210442128441226204fa0dcc11700264664006800900a6181c2ff8cdf19da339410f8283037215bc2b0842f0a861d2441392dc822f003408b840d8002195c1a282e706824de4331865f0806485c20684df838e0dda206c65708060004006834500c2488c97b4403a3a627c2107c65700fa00040ac80ed005e485c0ad800d068a0b4c1a0834726f20174029922303fe337405e842500ee487c05a820f19790c0632b834505ce00246734117801a182c2ff811706021c241dbd361238e4e72180c0d501a60034004933f19b5045e00680010c1617fc32b811706820d141a382d3060201f490b815925460bbc0ad802f01da0d5c124840d19b90c0632b800d00020d040048cdf05064c346724117822e003400486ef0602172c2b74301a5e6045e08b813f8cae01f4000815901da00bc90b815b001a014c1a08345254609241a382d319ba01dc05a86a90d5a1f2c3dd86db0d8206d40888cbc822f004c0068327001233946798cdf022e1094215924a822f087c0048cf300f2003400080530cae02d496e86ad19c61eec373929d0689004e006800123d9003600480010cae0034674807d02b200c46458009001a3324674865700fa00040ac80ed004600bc09f87090dde01e40098d3f26f2356414985a11b4e045c180819f2602368a180c053041e02d208bc425084e4f2c6cc4013801a3324009819f032248e46d14013827e00346b7800919d2195c03e800102b203e46598709254a1a4c3e586a9050601e402980b5084a10a426f400d827e000408b800d26f20a4c05880132332020400480010cae0edc1808cec876f0204000865706020024000805319ca32ec9288cfd01aa10bc05a86ad0f761d1421a921906f233ac1e683b1091213ac67c400d822e00040068013a452004a006c13f05aa045c8cc83f3001a35b46a180d5043e32ba006c13f022e02040008657001a0c060ac80311a81003616a81b907e600240298cfd19ca337c8fd842f01aa087c67583cd25061a1c006820a83734664004800100a6110400392190062470c6758ce519da337c671803d079a035410f80690d261f2c37185d4822f002437791d3022e4de461591d3022e4de44f8865700fa00040ac80ed005e04fc38491e100a606e46698d6300ee0c0405a8425277613ac6dd430180ba083e02986ad0f761b041db41b9a3a6045c9bc89f10cae01f4000815901f203b4018802f027e1c2400486ef0cf64784272805300f206e405a8425085210ac6e041b98012)) (q (ReplayFast.packedGroup 6 0x370a180c0e326f2198c32f866106e202cc180827d05690c06071805d0c0e17fc022806f05ea0fb41f085570435071622293ca8167017417a868a8027004c0598ce50002318c8e9813f19fa01fc18085e319f502ce05981c51b061036000812718e9071605980131b3e01d4684818f23a64c1c2068d831ade342406b8d3f00ae0a0c05a86ab0f9a1bcc6d3800118ea016c07283ed038a01bc6ac801906010716141800118ea198c0ea85a10476092c1268c99038a4a22206cda71ade0e062f18da48603039402d86630cc2195c1f6926100de0074022827f048d06e602d804900dd02ce059915f037107fe32b83030d0506e605981b9000207fa0dcc1b90166000435d8687190509160008c6d22c247220dcc65f0026198c1b780b30c1617fc1798127081902ce00986630c1617fc32f8373016635246bc8d1306920bcc2e98cd281670e0405f865f0cc6004c1b981b90cae02cc26a8411048a1bac1318cff0c1617fc17984dd097212fc327859f06924c4469a859d0b2e0c046278cc124122c8a180c3011645167e30585ff05e6137425f86571a76314c9d28b232616453c58e84dd028225c404e8b388823182c2ff82f30cbe198c1b982d50cae167c2e68d011a06346465e82db0821173626e819900ea0d2406b931107f6238c02a80b50d5e1e8439485cd0b4234dc2e9c2db164517360cc8d531ad60b6c9a5459f8cae19ec9bd93988167197c331801306e602cc2e9453f8cae2d745af84bd0b42370a1c0c65f0cc6004c1b981b905aa0e046a48d791a26015c1a480d70a7e167c6dd453f9a26066403a8657277602d45d58b610d5205043e584878db606d21c0c0130dde167c05941bf89da06ea059c65f0cc6004c1b981b90166121c1c081bf0d7635321c0c65f0cc60dcc30585ff0a7e345a0dfc0d9008a197c33183730702197c33183730d760d2402d81bf0c0e17fc2b08db30a862ed21c0c3811b85121e0008c6522c21732059c65f0cc60dcc0c387090cc6061c2438d17097a48440598121190d1c261a486bb0d62327a243c00118ca121c64146ef8cbe198c1b986bb0b3e35f2375c07f0cc6198432b922d04891aee30585ff0a7d1ac60af898a87fb000432b8c8518da31942d083031a3906e697a81b883ff07fc64041b98cc2198c00981b900fe195c122824903be09fc1fe80db004a4bf21fec01303724bd4330866300fe195c122824903be09fc012824b25e60b540cc80750d620ff40008c6b18ca4ac49698057069247a2358c00118de0ff606c92fc83734bd40dc41bf87c201ba0dcc013000206e464081bf03ff049c6c741bf9ac60c0c6bc86630cbe0dcc68983490cae2d820dcc013037e0ff40dc81ff22be12f4343c1271b211396331865f024e0dba0dcd15f03710ff68af8d67097a02cc00092aa837f10ec00982d5033201d4331865f0cae0dcc0df8d371a763404181834901ae22545af8b5d07f612f405a8d4d0d52139c3e584ed0db606ea0dfc43b09d606fa117c6af016906fe02b865f0cc6004c1b982d5033201d432b81bf045e0c0c2e984e5097a345c1a480d716be0fec05a86af0f421ca41fe934a89cb197c33183730c1617fc27245d38c1617fc6be853f897a139617984dc845f020c32f866306e63554681822f0b9906fe33186610cae09ec0c384e5060614fc2e984bd1a2e06fc64f45d38cae2d745358349049a323229fc6571a0a32546be815f097a25e2272cd551926340c6b3815f069212f44c343838002195c6368c6f18ca4584181853e83ff049c059c6630c1617fc32f82eb06de1372009c01301664bd462b813e816707fc009800118ea02cc05d80c307c2000463a806f0092349a10ec1271b0507fe0598013017e000430586070bfe195c10e81ff190235241798cd305b60e0c6b18249006613921c1c657070507fe10e80b3002602fc30385ff0cae07fc9ba82490066139411cc00118cd07fe00981ff034e182c2ff82f3043a02cc05d80c304720f8410785d28d0716849cc467780ae4e6a2e9c60b0bfe0bcc11c86630cae061c2e983030cee1684985897d16be4cd464346778cae354c68c8ca319b20b6c0af89628ba734dc6498cc31a060b6c0af897083ff182c2ff82f3043a02cc1d08013017e181c32b81ff049200cc20684e58cee15648ad440d800231ac630916105b62d2a0ffc1ff0606103427241ff9a6e330c16d81fe89cb195c58d8b150b421a0a245c0010cc645846418c65239231b49c58187090f4b8462e448586e20ada10ed2f5002502ce00980c70bb602cc6cf8da7043a16846ac93751a4d08762ff8d3f018e176c6d38d990a86000463a86070ac2198c32b8487171212f40a08da31386360c0d381c582420612059c5ff0026031c2ed86070ac2182c0598d491b7a4a8427240b38026031c2ed85ff0c0e158405d80c30cc6182c179821d034e12140e293752716061c0598d1b06030b6c65f40b38002122c1808d4318d614e40598d4e8603122c18080b31b69122e32b8b19168e05044b64301800231ec62e8c650a86057c4b641c58bfe181c2b086570472071405983011a8634dc6a783030b42122a242c5ff0c0e158400086630cae32146a98cd91b6e02cc16d8dc70a7a2c645a3939302824e2c0c3896c843b182c2ff82f30026031c2ed86070ac202ec061821d035e02cc24283fd03861372272c2f30ba5) (q (ReplayFast.packedGroup 6 0x64402a93790526017403e8663242e062c06c806f07c20f1c2068d971b3202d41be8481268e1aca1a5c1ff00ba197c331801306e60034000834b190235e46898cd30242035c1a4812d1b720e040d58dbb0a1611fc2788ba0870336e46698cb501de000464080550602344c9778663242e056c0c581b501b21b7c03787bb0d82044c23f93511b750d2e00981ff26f20a4c02e865f0cc60dcc00683f70602048409681c500aa06741a580bb035601bc1e3848501da32a468a8d1701de11fc24540ed8cbe142c0ce937907ee0e0406b834901d9121621493cc81db015403c807d0cae03b40ab815b24350e066bd83811af903b602a807900ba00bc0768215042e0b4c29b81110d861e843578747016a035c1f092751af90d2e00680130cbe198c1b9937905260fdc0e2819d00aa0c0402e807d0cae485c0ac818b01da036403783c7081a0d2c242848b82261b0c3d0874707c2342c686837d0761121668a847f26a2345a206c05d07fb1094064434b801a485c0ad80130cbe198c1b9937905260fdc0e2819d00aa01e41a580d70692486a1a5c05d001a0c04331921703160364037807d00264de46bd834b0cf64ca49a88d7c8697017497e41c580f2004c9bc82930cbe198c1b9800d197a33141a483fd0696109c8f181c519990ff69bc8059116233340e288e287ef01e40008c6f256231846328055033a0d241fb8c5f01de0ff40d58c83085202d435486ad0f961eec36d86c10376044408982d309ae13721fec00118c2015403c921702b606d437087a10d5e02d4212842909d6320a1fbc00118da31bc331866124c6317413d824d14f507fe00081ff23b631d216ac47f247d07fe000860903fe4bac64041ff801a182c2ff82f30cbe198c009837309ba0b5409d814f016601e41fd81ff025a0d2c0ce83fd0176032c1fb80b487fb0034009860b0bfe0bcc32f866306e607fc096830100b601bc1f6864505f90fde059807d0cae485c0ac815b01da067435486ad0f961eec36d86c102220b6c69d8d010cfe28ca1a5ccbd198a064c06b8349016a1aa43e586db037606d466a84f102b6335c0d5921683ff137409d814f07f601e416a80b300fa000432b8c6b18de4ac46308c6505b606741a480b50d521ab43e587bb0db61b040aa8c5f01f24b1c0ab415581de0442009c01300ba003403e860b0bfe195c0aa81a302b200bc96d821482ab004c9bc805d001a198c30585ff0cbe19840ff837105da0554345935c83ff004c02e800d0276181c2ff81ff029e085410d801d005e00cc8e180bb069601bc8ac91d307da155a1c0c4f108fe303a1a5c01326f20d2a0ffc0eb05ea0ada009c00d00fa195c00981a302b200bc0ff82458cae09220ffc00d0026182c2ff82f3000207fc32b807d0346056400d8023005e485c07392370276053c303866107020e0c03781c723a60fb4296842303f20914696421d843a1372100c201198d0e0e0008c728703049c1a5c001190231b42d091d3190904fe09f84dc8603011c03e86630cae4cda122c4dd11c60fe459c82db1a6e16846a9413f87f2331c1008b388027003430585ff05e6004c07186630cbe04fc242421d87f22ce2100c2db1a7904fe8ed80128167015402b8cc0802704ec0a780011902474c64285a118da4dd4633400d801a004c9bc91d3027d00360068d83001a103405941ff843a31d2006c2010166182c2ff82450602049c176800d03fe3652006c60b0bfe0bb426e930100190c06059824506021392122c0b300264de48af8244860302cc30585ff23a60804107812705da365418081ff83fe363a180c0b3041e049c6c7801300ba02cc9bc8201041e182c2ff8663060219841c0827d008a039c09382ed042a074c10d806f00f6071c0e180a11aca104c21283b906950e0607382b4841f039c10782b68603049c180434b8166049c145819900264de492881cf038e1384944824b26ce1be43be86d10eaa00242cd837f07fd0c0602e860b0bfe0bb4345420f80020d946394201802602cc000937918da049c6ab40b380264de402e80010cc61984059820118ea367c6b78d5923a6369c2d080e5041e01bc0238049008a4a1413b92d1190e252a107cda71ade000463a83ed0701080632f866301660dcc00993790cae08046bc8d131ac60d246d54201802602cc32f866306e608048e9820f06060c041a5807b04020c0c18080e526f2017433186070cc201bc1f6852d07060fdc13b80a3089e13821fbc1dd03f10e0e181853f22d219ec2d083491a310d2e33193790cc209ec18180e500ba181c03783ed0a5a0d2c65b86630cc209ec32b8d811a324b44439434b83ba07da107c0e50cbe198c1b99379052601746aa8d6b1a060d241a583e1041e340c33181870d62324a1a5d3791aaa340c1a4834b1ace035c215819924a2357402c80b50d521f2c36d81bf837e1382180c6610cae011c0229285190e108c4bc897d07f225da100d379000231bc1c1930107f902ce0098001016608041808c74840302cc009800104020c0464042018166004c1809379000232148d28c6c81674c04009937924a2000447880b318ea367c6ac8d091b46038c21484bd23a6369c2cc85a111e60fdc6cc8da90e9e1f3435580b5019e0802059c0010916320407182b70026198c32f8371016634b2245c01323a6122c180c0e306020ada208c4290856) (ReplayFast.packedGroup 6 0x3e2479a8eb100ee066418180f3049a08f437c877d0da2051c0af81611f7e046c77843c5885a0cce1f0905e841705341058f951e76066402280d9050a016c10086bd0f961b6c38282df1f82035c1a481b502b64a2412582ad044201bc1f6908485bf049c83a420b84163c6c15082df01ae3dca16fc2db033a075414282a11ee60d2416f82d78f760b5c7ce42df80ee036436f86f5036a08ec0ad824b25110b5e02b86c102aa0a9e0908ee28543049c7ce420b83aa01dc02b828503320c0c11f86f50de61eec3e686c10dce1b74392820b01ae0a8416d91eb054e4d2a150cf49024e3c8a105c19904023d240938f23069206d40ae81211db508060cc805705b64da20a6d02f1f123cd40cc814d01ae3efc09490670402035c7df8f3501e60c0c03b80d9050a08f41fd82a102b64e1409380ec840303cc02a86f50f761b04089847f22be41a20a6cf3500aa0664817830301b20a140a6815b07f61bd437987bb0f9a1b04392936901da049c1998fbe829b3cd4079805503320c0c03b81470d9a1b2c3dd87cd0d821b749b480ed024e28cc7df414384020534827909b1f4641e47298f5105be03540ea8075043e0a0c02b82d702863bec0ea821f0506015c6ce8d9b02b605f47e3820b075b03cc0cb80d500ea1a4c34b87cb0f761af437886df080a08ec0db824f172613248a5420b81aa08e20a1c0f301aa075403a821f0506015c01d92a50d261f2c33a86e302860054105842506f20eb4879805f07890b7e06a81d500ea087c141805705be056c16bc3f704760b5c37a43f780f6092c94c9016878b015c11c83c50d2614dc3e5927c85bf03cc0cb807500ae052436682d78f761a5c11cc065007a43b20dfc11d1df505361008239207640bc7128f891e6a0a1403b830300a603540cc80f305260b7c16b83f7029a051c266840d1f7e0d240ae8ef1090a41a424586f30f9a1b740df448b809601dc142823f047a074c12581f31fd1121607980771a8a351c25d8301047e08f40ed8740881b056c06a805300ee0a1406d83fb0de61f34355840d016a41a4212850322f1103606a8053050a0c021fdc07700f608f412592971fd10c0637a86f30f761f3436086ab0602044a1fbc30300ee0a1436787a10dee08fc11e81d3049632ac7f4429383320354029830300ee0a149b486bd0d861b043e587a10f761a4c14986f70e4e08f414e934a8527014c03b92650efa1be4395823e84730a3c11c80ed05b63c6c7a08def1e7601d40cc830303aa08fc37a86f30f761f3434b872505263c8c199c34906650a4e06a811d05250db603a815b02fa051c1a5c0f11db50a4e9528eda84730a3c11c8dff1f363c6c06a821f033a480a11cc28f00ea06641b68199051e08e4839420185aa0a4c0768201207640bc7128f891d620a1403b830301aa00e4126823d0df21df4353808d02be05847df811d1de1080616d82011e350a4e16a829305aa01d40cc834b207640bc7128f351d620a141818053049a08f465386f48697066403a8057051e0d2c71d90731e823ae418181d501e6033401c823f0dea1bcc3dd87cd0cfa1b9c3558015042202d41dbc379075a14dc21290a706eb017c1e2434b851e066403a834b06db0c0c0ea823f0de61f34392833686970a3c0cc82399e7638bc10f82388603136c05a42d5a09e426c7d190791ca63d4475f8057050601d40ea821f01aa03cc01c824d04761bd437c87bb0efa19f434b86a7002a01a4048839121d90a4e7c48dff1f363a547ca8057051e087c039824d2525091610e823e84730354901421da6361b3a100c07500ae0a3c16d8f411bde3cec744821f01aa0c0c0ea8039047e1bd43dd869700c907fe37387bb0e4d0716847821f1c8905661ba866706d903b682182db1e910026006860b0bfe0edc00692230cc600249c5818701da05645d140ed801a03b48eb91dd0cae0d1406380090bb602fc122801d26ea08e40ff856f24f6003432b80ed068a06b499781c483ff181c2ff85590baa1582004c1ff17460034076932f185e003432b8345035a00220ffc0ed001a4cbc32b8345018e355c2d085db0add03b630585ff01da0bba0e2c00919cd056661791690282271a09fc72d0ead03b6006865706ae4ba41a040138f961b22006c1ff1b1e00340ff8d82801b00340ff80ed0346182c2ff82ed0026195c03e815900460d2a009c00d0276182c2ff81ff05da053c32f80130cc60dbc07681a3246e19841008423043903b6006801303fe0e0c09d860b0bfe0bb40a7865f0cc60dbc16a8d83027e03b49bc829281db003400981ff07060b54180805b0276182c2ff82ed029e197c331836f00fa198432b84dd07f604fc9bc83f72386055c05d81ab042a01bc0ee82770146062c09181c501da341a1fbc05b069700bc10a42d5801a0c0402d81ff05aa02ec037834b24c60e061f581328697198421142d5801a0c0402d81ff00fa198c32b921702b203e40c5813301b20fac03741ff8026003400081ff024e320463a80790346485c0ba815b246e00046378c6125aa317462f828500aa067401f82d5011a1a843e686ab016a10a48af8c8285ab0004125824d260a31b20ffc013001a00040ff937905260d2c6648c751b3e34246b780550322048403c80d7196603bc0968da1070206ac6d1848505a90e060068cc91a12004c6b780d71b3e01e40008c750602)))) (q (q (ReplayFast.packedGroup 6 0x8e684d8f9b20e60c0c14581d5047e1bd492e872b1e81082e105814d016a08e47ca8e2f01aa087c14182f08f6f00ec07887258d42166a372c45f0a12116a178d07903320b4c9018f3a847305341058057016a0b4c17886e51ca6087c06a874123e21a6c11c46e583aa0a0c16986e5043e381c6ff834906060cc411f92910e491b960ea828305a61d043729291047e0c0c6ff8f730f5a3c6a178c1d505060b4c1788e53043e1d0437291f125221a6c11d824b249e166c77d42f185a6075414182f1043e37fc6f78303047e1bd492e872a85e3075414187410dca47c4948823f060637fc78d80d5033a4992105c14d05e2082c84d8fc31f3641cc145830303aa08fc37b92490ba63bd4090908e8dd303c4122420b829a02d4169820b1ea241e47d185d50442405c37390fe8bab1d0437491870e550bc605a812705d30ba430282f0829b02d41698f89209e40bc81d8303051606640a68eb10baa093411e86f7276e0cc41a48fbf05270474821414d9f12413c817903b016a0b4c0a68e2505263cd20a6d04f029a40ea180c19f06011ed60cd92128d570a0435544dd8516137208bc073022d070602b81c08f63033c9464245851609123d7c42924e505560c88154880b064420247ad8322323a3d5c07317191e8614492948f3f19548de4799800245823c6c04f03e501a6029806880cb014c032406b80a601aa033c05300cd01b6029806c8b5319442d445a78ca2169a2d2c6510b49131632984c48983194c26045258c2e14920a3c075028d082602b8208812301cc048423b80ee08ea0a4c07502910ece02c83b2811b01cc046440180f210021d8c05907610ed602c83b4829701d40a5421180ae084208cc0550231044e02a8112822b015408a411180aa04421ffc07907fd023e039808e812701cc04942cf8c320b3a168c61905a10b3630c82cc847f01dc11f46338c2a18ca183c655060d131e32984c68987194c261430b8caa0c2a184c655061118de30a8636847b01dc11e45278c2e149a290c6170a41148e30b85228edf1f0c3b747178f861c5a3c2c7c30f191d7e3e9875e8eb31f4c3ac46fd8fa61bf233ec7bb0cf91d9e3dd87668d731eec35c474d8f962ea233ac7cb0ce91ce63e5874c8e6f1ce439b47238e721c8a38ac7390e291c0e39c87028db31ce436c47838f0a1e0a3bbc7850eed1d8e3c287628daf1e1436b44338f5610ca3cbc7ab0f3d1e4e3d587968eb71eac3ad478f8f561e3a3a2c7dd0e891df63ee87988edb1f743c9472d8e5a1db239fc72d0e7d1da63d087688dc31e8437046798f9a19e239ec7cd0e7919763ed865c8ef71f6432e475f8fa219723aec7d70cb91d5e3ea865c8bfb1ee42fe474f8f6e17f23a4c7b50bf91d163d785fc88671d7c21946858eba10ca00ac68500291a0634080148cfb19f400a46798cf2005233ac67500291a1e06980530d0d0cc6181819905160cc23a0c0571a511cae07980552475174e0c785d28e53186498447278ca64d92384c627237507ae03f81ea8e0b017c8ac470181ca455a37cc0e922d9029e03d80a6814701ec051421580ba0852205c0810815103e040840e8433017410c421780ba085a10dc05d0435092603f8248848701fc121424780fe091a188c65706210efe02f83be814301ec050409f80f6027a052c07b014901be02d806e862f195c18b43138cae0c4a187c657061d1bce03e913282a701f40a9415180fa05420abc07d02ad0f0602f83c08787017c1e1400987e60022378c00125791bbe1c2917e8dd701248b346e781ca4982371c00119091b3e0008c828d97000464046c9800231ea361c00118ed1b060008c6e8d7b000463646bb800231aa35bc00118c91ace0008c608d63000462e46af8002318a356c05b07f91aae8c9823a8d53035c078815d00764a94350c6950f9a1adc082469787c243ca345c517071d1a1e9b980648a7f0a14703853f1ba51a0e12581f28cff1bd43dd86970b3519ee6ef81611ba5175603b8eb11de209340788161047a08740a345d380ea03c40ae81468b9b1c442cfc7ab0e01167610681b48b3703549524509884214222ccc3690cd617040fb45978b8a09da29fc0d1049a057c26e44e589ca057c0ae8e8089cb3a6c0b08ee889bb01dc181823f0df21df4353824500060232122c07703320c0c1228146841b01dc37086dd0f421f3437b86cb04190b5e3388143863e44f205ac14305ae413c84d8fa320f23d44141807503aa0fdc7e380d7016a3afc126815f04761be43be86a7011a00fc25fcefb090b048485f40b5a17e011406c8fa307ee3f1c0ea80f3032e01d4141805700b6121411d86f50f761b0405a822100de43fc09683e7022643f424090f2816b035c05a4485808a03641259289202e06e409081850cd20c8417e81f303ea14642c5852c816b0754141805700b608ec94a86f50de614dc3dd87cd0d821aac08980b5075e109487983e107850fde09390be85af0b5c7cd903b20e63d0403a8303051e075424242d784160fdc16b8f951e763ad406882df1f820d240af848b833208049a281b485af0a1403b81d505ae3c6c744819906060344126823f0df21df435386d11e92049c791815f011a000c0a342d783aa01dc142819d05b6122c74a824d04760b5c37a44bb8542122e0ea8077050a0c0c242c23f081b1bd41fdc7bb0d8208021fbc285205e) (ReplayFast.packedGroup 6 0x3ee402681db03aa0a0405a8ee901e2166c01d86930d2a489497291ff041208ec11f82d30496041417f815b23aa027a002c01503b602d40d280d504f20134219869b249e05f41258005068e036c00087d08d371a6c13c804d01b607541408ef901e2166c01d86930d2a4b948ff823b0496027c0ad81048d370d6408e87b723e21a6c33f47b7834a0754140820905a619fc34992e5047e1d8e17f833c84f3403c06d80d503aa015c1408077023a0a9413c8eed1e56056c12580f10b3600ec0cb809f0d2619d43a6801f244a109480c928f06f614dc1ba901c8cff03542cd8065007a3bf223dc2ff067d0a963db8eec84f30754140823b0cfe3bb200ac01501a209e474d8dd301a2049c75d4279802a032c0ed82791c0e3ee423d82a50f4111ee3738fdb0a7a1d8a13cc2790f96092c927847a8f97076c13c80ab03aa0a0411d86f524ba1f2c72247d1814214240e847cb823a377c078812b1bde39b4089847f22be39ba199c43706e909e602d80b5034a01ec0658333024e1b9c13c47c38842028a199c127201d0b8e21c8374802b076c0ea8281016a0ccc00a8e9b1c0e093411d922b0d4e1f0c0b1ce9b09ca0b8c774401583aa015c140807702c6374c12687a1047614dc37a922b24ba37bc0cb80f302264c641d784251cc60dd41bc80150082396a1fecdd30cf60b8c6ef416382360c9c09381291d7609340ea8057050201dc11d86ab0dea4a44915925d0d4e3be475d816305c700fc046427985c6437213ac2790cd209d2199c33307fa381c3e1c1211f890ff608d811d1c890cce0ed80b506660ff470345e1830a19a40f1c1f303ea078c373852c87fb075425d80d900f60a047dc83fd0f864a441a7823a87fb0d3c02d81d500ae0a0403b823b07fa48ac2f047c380ae01dc0c681ad26fe3f6421687639fa60f840dc45e1a63215360cb8f228a4b16d43af44bb80ee0d1c355824b25f61236190818486670ccc23dc4bb1c8910ce02680db04e205fc04f43ad85fe47f2199c3ad06650f9e8c28524875b092c97d81c7069f0a8c5074333816a076c0ea828104761bd492e8127008a016c06d81a500f63be407882e321ba01bc7a4812907ce065c08990d90902433a171c5e325fa437a105cf0d0a7a0f847814163850201dc1a78d8b1b1a3be47a490d90e5e1ccc0788163032e044c3af937f08fe12042f0843283b702d42a68fbf04160ccc712904301ae351c6a28281064e076c758847b049a057c01c808d1e6a1a7c17183ac83b70ccc712822520d6410c7f480d71a920a0402681db04960a742468ef11e6a07d4079852b0d1e056c0c093530e9f19ac169848b86b6122a246c18f02ba03c401d81b5074b1f4c36f41dba0860c9c0ed8ef11e6a0e941d6c12520cd0e966a38d4505c61a4c3e583ad00cd076e7f487c32086014c0c78d471a8a01dc07887d720ce190c79a87d10fb6490c00992e50e9a1cac20285d3029208ec31283a509b6119418281db091a1d8c3a747db807603c49aa47d18076063c03386930d32490c37087d1036a0d1c17e47d78f9600ec07886a18d42019a3e1d04302b605747788f35024a419c1d687c285c7490c171872a8f8701346a480df013e09cc138905b0cd60f5c1ad863f00ce0bf434982d324861caa199d0430666048423d470781e6063c351869f0d4a497400986e10222051c0da82d305fe17f61a3833c88f7035c758824d02be3bc4078803f0fad0f168d184d909810cce03d80d90665082e2a68fbf01ae02d41e28e2508f63ac4126815f0072023410586a288f711ec82142ada58201b2002c28100ee0ab43558707000a082a23dc0d705020c9c3ed8ef100963cd409290670bfa11ec1258d471a8a08c40ad868f81be027a2fec18f1a8e35143e182e30d2611ee03283ad807a416a171c0f324864b94202823d0476189423d830503b60b8c34785fc846303cc0c782810d26004c0a4814704620eb23eec35b067d1f6e06b815d01e200ec3ecc6a100c90f162a68fbf016a0f14758815f208604840c187e301ca0cca356c08d269a08ea1e2cfbf00f60364821833381ae063c1408077025a3cd4833805501e63fa40dc83c525024974089848106650f1635681ad078a41a23ebc08d0fab1a8c3e9c6b902091f46169872b1e691f3632e8737069d1f2e1eb905a8f874994395922b230e08ec34c800500c91eee03292010e551536821853f823a12ee0958478891718fc17e423984761bd4105d2c100c905360939042816b02d4169814d041608e2178c11b023a071216ac1610dd1082e105814d09760b541789078866b1dec3c184f485e33ad47e08f951e76057c068834909150b5625d814d0506082c05a82d303aa0bc437b93b705aa3e8c7b9834903260cd216ac14d016a0b4c0ea828304160bc437a92d90412087c37b93b724ba12ec174854d0a7e0b522a6c54d0f761cac7a847bb81a2093426e812109c9153674d8ebf06920cc2178c23b05e2093474a44bb816a053425d8f950416153475a47b9823a3bca2a6d07905d23cec0938e2f043e0b4c0cc81271c5e03442a646858ebe1a123a0c11d0cf512ee0a681d50506082c05a82d30f723e8c74a8f1b049a12ec11d8dff0dea087c96c87408f73075414182f10dea1bdc96c93b70412087c3dc83f71ca51ee6141830303320cda178c23f04760c0c1268ebe8417053405a82d30416)) (q (ReplayFast.packedGroup 6 0x42d424482d30a86044c9028210869f0f7c1f490a7215e428c240837b0226461c34042d986b2069414482d900d61d8c34942d9825642bc156c3d7214509ce21b845883c7036c372400584721b2c05a8005205e3e54717807504e63bcc0258f3b032e04747e087ad05a6037c7fb82ad210a122c0f181f5013e14ac0c0866a855b03541418057055a1a4c3a684250bc6176c84342ada78a41ea139cf9501e200ec1398fc102ba1c92139c03b1f2a035410f81a506b23cec3dd82d30685082605d8340800b08e405a8077050212ec02b81d501be001410f82211c2e37fc738816301ae0a7c11d8dff1bde03cc02686cb0dea497439582d30916078c04f815b09b1078e13982710cd5001606f84bb03aa0a0411c80b5064e001406b81e319de33c46ff82091dc6012c78d87ad03220b64036824b049e027c0ad8fa9007a0194349869925ca1b84092823f036e3eb418484f3054b4ae43e741e381be001425d82390d9602d40f182a50096063c06f82ad00da092c04f80a302b60604210834f1eb600f41518686869f1d3c3d6406d81ae075402b828100ee08ec3d086f5252214dc960937f00ca01b4212803d078e0e9c1e19106855b012c0c780d701be015c1408077055a092c127809f0146056c210834f19a2333c7ad8f67278a1a4c34c92250e9a1b84092928f036e3d8c29e853b09e613c4342434f869e0ab22cdc03d00c90d3e140804b0496027c0ad818f03aa03cc10e82ff0f5a0b4c0c0869a855b063c06b81d500ae0a0403b823b055a1e8437a92911ece14dc960925d26fe03cc202806d084a0ebc1e383c322310a960d880df054a013433f824b013e0614190834e85cb152c2ee4005897607541408239016a0c9c0028dff1ee604747be8ee31e3619fc026803b0b3603bc12586930d2a027c97291ff02b61f72104c1d5050200ec2cd86930d2a3df491292e523fe0134104928f047608fc311824b0f3e0b0404f830902b61c7c081871701de0b92152c2a502ba3bb23eec23f0f3e040a11cc0d9008a08e481d8f9b20e6015c0ea8075024e3f0c0908ef502ba03c403790a307c2010c0e290a68473011406c82391f2a049c7e0818f024204b477990811e760574078847b00dd1f2e278847f036e4d14089447b87c241ec83f80430902041408992430d6908e606c82810976075411c81271ee604840968ee308f63eb478d80ef0476064437a925d022612047d583e103723df211cc4bb03aa015c03b804501b201840b181e3044201bc09083ed07c23c34887911902ba08e23dbc043038912ee0ed8f8888f7011406c824b013e17847be43ad82c6035c0d881db03aa02d425d834f03aa0a0411d86f50dee4b649248ef904120eb42e941e381be078a1fed19f03e5078e05a81db02c6078c02580d7031e075402b828100ee04843658def01e6049473683fd26324a04915925d0476044c125847f013e028c7378181084206b421c8403a2c613a21fec3fd1bde03cc365804b03aa0a04201824b013e028c0ad818108421f2a201c4250f4214dc2e785dd1ce5078e0c781d50502078c06c8ddf02ba03c43db840283c7035c0d881d500ae0a0403b81e31bbe05740788e17009a136411d824b013e061419083fd050207546ef80f1031e057423d821c874b0e940db44d9831e1bdc94892490dc24dfc0a481b7084a13642768e6f0bfb06b427141e380f6035c0d881d50502011425d812d0bfa08ec11f824b05fe027c0c2866903c63cac8fe85d48bfb035c0c78057050201dc37a86f72522497496c92490dc24dfc94784250a6e17f40ae80f1036e052426c87dd035a408c7b2911f0372044c1f08481222d1f7602d80c88bfb3c2c76d80f30226120478183e10785100e05d834507fb0b4c2ea8dee85e30b4c2fe4239808603c40e2c37b020a100c340416383b6075414080b5000a087c0e282391d36381c7e2824d01a208ec91586a70242058a11cc221043e0754178828104723aec77c824d01a2058401f86ac84730a0411c823b24561a9c1fe80d10f9b374c355cea50dce3b3a1fec12707f908e612681271ba50716110821f038a381c7dc86e71fb5071611c8221038a403c37390dc84730aac08e835901b6069403d821f03aa015c1408077024e1b2c70b8ddf1bde013421980f1032e1f440ad821d05fe0cf4169872b0d7e461c948822f0476109412580c9002b00940f9400583b607541408077016a0c9c00a80d5000a08e46878d111d36093401c823b0d5648ac35387ab011a16dc26987cc8faf047475d476383aa48949728209047e0b4c3b14239800a005406a81db03aa0a043eb811d1d76093401c8238855b03540ea82810f4208ec37a856b05591f5e002801503b61f5c06a81d500ae0a0403b812b0cfe09347408e891d9603c401d859b032e1a4c3a69243244a19d42128113251e0de424087db8a6e0dd4764467f83aa0a0411d86f5258219fa3ebc1d505023aec77c824d0b362e0411d42798cd617040fa4005800a00540ed80b504f23f147dc804d01aa0a047918197024a3f5c3eb824b01be3c8c0798197013e028c0c087db035a3f6423f8113230e1a64032803d1f9d1f6e2ea82d300021084335835b06851f5e0ea805700ee1e8411d85370dea4a44960937f00da10941e383d107863f4a3e5c66b0fba1ede17f821d828e087411f469b8fba19aa13cc005002a) (q (ReplayFast.packedGroup 6 0xc0c11f86f524ba08046f74331806e0a240ea823d0512075497d824b04761bd492e8127217e08047a442a78332065c7a8423d847a3afa149c199031e3f1a11ec303047e103474441e382b64bec04f8e07009605746ef4037800a03ac002823d006d03b6075845a806f00dc71281e31d62033401c902f1f120014827828b06060a4c007869f011a092c07680eb1f7e4adc15340ed806e3894817904f0516078c75880cd052600e47c4800f0d26019c34f808f011a092c1e384130332014c03a800501ce0cc421282b1045e4edc076433181ce116a149cf8903c63ac40af81611f7e0a4c77842f18a060742076c34706ca03b419841e3800a03740f1823da71a410a0f1cf89205e08f47df904f05160bc401b8e2501a60c0c153834703c600121a7c35d056d0bc6002815b26823fa211ec00522ca410a118c1ad0679003e181828b00264b940a6800f047d05361818199028d00de7c48005006e053482141d3858646420a6ceb101c640bc0a6938d209d05360a681211de105360b080f105160c0c0cc82d5028e074c3688fe924560124341823c806f00147c4902f029a3efc82180370462413a170c0e326790b660d6917a855b06d4178872a854f063c2ce424f86f60ec2118c35703c74d247f441db835a0ef201bc3030516063c02281211de203c40ae821d03a63fa413481f2800b001401b908e838314dc1df4163836e023c05ad29f0db900de002803720e901b622385dc806f00147ce81db03aa0a0c01b800502c60e9c02090c6806f00147ce80051d76058c0ed8005006e39147a480df043e36346c580b50096063c06b806d0496027c0ad82310b36431a0c0c443231502d63548ef8806f011406c81db000a0ab40e080370006058c0d881db000a02d409192771e92011406c818f01ae01dc14180571b16363486c81e30496093c97d80a302b606043e590db069e1d34940822f0db6497492481b702260524279914b1725078e0ea80770506015c11d87a1252214dc9bf84250b9e177486f4037800a00dc02190c6838300147a4804501b2076c00282ad05b200140ed816303c6092c97d8181008a03640518283054e063c0ea80f3043a0c1432a824f036202d493b80d700ee015c2ea82e10246362c86c87cb21b60d3c3a6928103821b6c92e867d036e044c28984f308ce45221a7c1ad084a108420142d9808a03640ed8005075a0ab6110806f07da4372153c16303b600140ad92fb04963d240f1c05701ae01dc0c7828303aa08ec948937f0dea497407981130cfa0eac1bc8705219d00de77c8005816a0c9c002803720763e6c8398d751aee3ae414481d503c63f0c0c7815f019e0a9c71d803904a6094416c8ef51e8203cc09290a3215e0f5c0338693055a004c0a442d9851207540af825304a200e4067818f00ea015c6bb8d75064e03c410e83050866004c33a874d02920de421282ad00ce0f1c1d184ba855b033c34a8699253e1b8404781b509964552153c1211d723e6c7e1815f019e3bd401f903b0512063c0ea80f1043a0c1403a8057064e10cc92180130e9a052415381131e810a9e21284db25c642c20f1d0731f363ae40938e3b03c6047477a41e3851207540b080f10072033403a805703c6088c8598f41032e1f4c3519281011e109420980e9069e116a129c039019a1ab20f1c16101e200e406687d8806f001405a81db0506078c06b80371f2a3a540ea824d04761bd496082ad05063e5474a81d5054e035c0b2803f05b100de01b83af1d6a00e40af8d5f1ac2087c0c780d70d0e019434986950d32004c94f86e1011a023c0db8253099e19743918f3b01e61eb45ca8146875f0a0c0ea83af00720e9a1d7c21f031e01d406b82831d1203cc1d7803d1d890ebe0ea805700ca1a4c92192250e9a19d4202928f084a0de41d787da806f00dc79d80371d6a057c7178121025a3bcc8408ff7038a082e07281b8838b03cc0c7847a806f075414181c50442082c01b84d91bde3a2401f81211e1a19fe072916e89b3015c14181d50442063c06b84d90d5609340af823b0dee1b8415481b484170e9c3e641c5838a19fc1058dee8cff07140ea8283074e3a220e2c1d50506015c0e284d904170484072803722de19fc126803f0f42082c0dc8eec8cff3a040218ec489b303cc03a80d71ba609340af84d90475071607981d500ea06c41418057074e374c09084e51d02039475281b907c23b140e28ec8874f035c0af82d9849a1ab20f1c1db050600140f18f951d2a3dcc0ea824d01a208ec37a92c1024e0ab66ff821f047300e403241e383b600140b18eb51f82049c717821f01a23cec01c80650d2a47fc07987b902c204120edcf8903b640ba002c0b504721b2c002903b1f3641cc71d805703aa0a240f18fc305b2088c85983a71e8203cc069818f00ea0d3c15680670d26490c3a68675022610941bc83ab0977462c85342ad80ea063c079834f01a60c9c15690af024a3bd40ae821d060a10cc3a6867506f2122c1d190a6891710dc8c544338d6a1b6c08181b5076f0b34386872f06990b66069818f074e3d0403a80f305b10e9e01e90a285b30a240ea805700ca1a4c912874d0cea0edc94741e39f3601d4839828903aa015c0d280db06b204747a08ef5032e03cc01d82d904464014859804d08661f440ad821d05fe0d3c0f186f9086e10ec858833d214e) (ReplayFast.packedGroup 6 0x38c181823f0dea497410080ec841b056c1d781c502070754081814a838b049c0a5c1d5074d040e75d92fb049608ec37a90bf07f63d22076cf2302ba3b6a071cefb02ba3f1a007c005001e038c0e0907481c7003c83a800f1f2a41e40cc8037051e038c03a8d6300ae00147fb80f71d6a040c0e2814b00721afc8c3929f0d3208bc0478067084a104c1e380ec838b057c08e8fc08207358c7fb80f71d6a3e5477980f102c2052c01c935681ef037410640e3801e3e540028e2f01ee41d407183570242040c1588f3b1de63ad41a7824b032e03cc01f81611f820234351869f0d4a1c1c92e80130dc206b40898149036e135c841410382423bcc07182311f82057479d804500de04b40e2908081ef00140078e2f006e41e483a8f9503320a5409080f71de63ad4078803f02c20ab494f91ff246602340478103028e16fc39485cd04a90ab635f814b84023cea07bc1211de603c40cc80e3008a049c0378f3b025a3f04840815d08f5003e01b8005001e03dc0a581c11f39094e073834e82970a240ea814b03823aec0758252854f057c0da4253856e0d747e2815f23de094a0e0c0eb2719052e06e935b06ae4cf480740f781ee3e8c0a5819d1e35052e00780f7000a00dc149814b01d63dcc7be8e9500720a240ea81c100ce1a4c34a869925ca1cf4370823b04964e8404581f50a3e0e7c7d441c19f3a07047d4812507ae3eb20e0cf731d2a00e414481d500ee015c771816504a6092c9d083c70dba1b6c94f874d011e10949b6414b9f463e7474a8039051207540738365023a0704033869325ca052a0e0ce9500723b8c78d83c70512075403b805705b603bc08886bf0d8a461c33c91f1045e0de41d18211084a07047d5429381ba00047be820d1f3903de00280eb01ed06fe9b5808e81ef0a9c00780370512075403b8057000a03dc14990bf1d7e00e40df8fc702be094c12593a10dbe1b7436d92c1253e1d34033808f084a0f1c9b641bf86ca06fc0b093ad04a50a4e0028037001e03dc14481d500ee015c181823f0dea1bdc948922b25824974370937f0d4e080414984251d123c8c01c815f036e019c04784ed078e104c22c4293806e0a240ea8303047e1bd492e8201000a003c07b8279023a3d2213cce8905aa3b6a07bc00101ee405c85f820d84d20134051820d077a09e2106c367057103de14481d5060608fc37a86f724ba4924370820106063cac9a0826902b60db4180400f806e001400780f7041a37fa118c0e3069d083607182b706ae3e7207bc0f70176038c06e80e71ba6381c0af8def031e0a240ea80f3043a0bfc1a083571c8903de07b938d1c89078e3a081548297052c15840f781ee0d3c14481d5041a08c414981e3035a3d24079900f0dd63f1415690d90f96436a156c28900ee0f9486d90cf085a1ed20f1c34f03aa0a2410682310526016c0f18f49003200ac14481d501e6087417f900f1f8a07cc125823b0dea1bdc92e86e10559078e106828903aa01dc02b80c9084a1d349bf86db252208fc11d82ff0496078c180c2b1247a3c8a149c15f1f8908c6041835702420ac4272824b047648ac353808d007e010477e417d82c2046c77c40f782fa0a240ea8057041a03dc7448ebb01e601dc1ab82b1049608ec37a925d0e560b4c09084e5043a0a4c17f82311d9903de106938d01ee3d2403d805b0512075403b805701e6087417f81e3035a436c14991ef0475078e144807700ae0324212928124ba1cac16983051f8903de9c6820d0512075402b815b03c603dc12581ad04761bd492e83011e910c16064921d06790c0607981131f8a436c23f815d21b2048c77c42938dee49240798301029108360c7854c83a70d041a1831d03a505f60be815b02aa049c7a44155834a0d7414481d5032e03cc10e82ff067a0b4c0aa872a82fb06940938f490512075402b819701ee3aea0aac6bf05624a440a5c24b047503de02d807700f64bec064824b084a4b9a007c00501d600dc002800f1f4637fc78d80f71d2a0a847b9805705b603d4771803f02ca0554077935681ef0a847b980f71efa3e7402282690242178207bc28903aa4bec125823b0dea497478d805705b6055477180f582423e72007c0370512075403b8057000a03d40be829307560c1463e8c7f1ca6381c181824509ba003c106823f000603dc128869f036e1bdc948808f099e49249bf87cf078a052a182c295075a405c18286ea87ef13243ab430585120a4c0ea8f5101e6087418284851ea203cc7e382931df642fc01f812d086643f49218402875b075416a867707590eae14481d502be3f1c181823f0dea49741008f2282fb0ebc1d583f703aa0b5433b817c875f0a240ea8161074e0cc61fb828903aa0c0c11f86f524ba08040bec11b1db503d601b80f502fa0eac01b8331006e00141d78485075e3d4414481d5217e03cc022829300de04b487e84050476092c97d840d891a0ac2202c6f524ba100e08984810d2d0ef61af82b8875f0754122867701e20eb676d81211e9105f607a803702fa0eae72986771bdd05f607a803702fa0cc675f86771d1105f607a8037024e0cc40be823da17e075412280f11df103d60028037051207541d583a70512075411e82b703aa0a240ad92fb049608ec37b93b705260d1c07a8fc702ba12fa07ac28901e90eae0ad80370512075419883a79ca6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f5c3da86c50f551ed632a861510fe1a9c42984d10f671ecc39447ab8496006401581f300fe1eaa355c2fb12561d243da87bb0caa092c35587dd028223bc40f887d09a21f6a3eec7ed0fc6187c2bf829f06db1ee41b687c48d8b08cc36247bb8496006401587bb03e61d3a3ebc24b003200ac0f9821500f601fc3f6874f0f560c0c750824d1ffd1ed617d892b0e921ed43f687e30fd2187c39487d18e2a1f243dc47b58fa20d7c3ee87d70496006401581f306be0d5410a812110fa1ed440f47dd8496006401581f302821d3a3edc61f0f8718543e1471f8e3e1f043dc47d98a1e148a3ebc6f50fa708cc49147d18ce2092c3e6c0bf016e0ad41a283728deb01fc37a87cd02be058477247cd8dea01ec03f8e7d02ba3a5a3e5c0bf01020d1400647c3923a1ee23ddc24b0d091ee62bf86328d8b1b143fe47b78396061a0c1c1c70216060a3dac07f0e9e1eac1818fe51c22087c7ff47ab9fe63c9c16d8fde8f4315dc291478987f213023bfc07b00fa04040c447759dae39ec0af8ed88ec701ec03e81868e9f01ec03f807d1d163ddc1268f788e930c8403d807d038e061a3a0c32100f601fc03e827506ca061a395cf7505b63c42383c70705b63b5c78781651d051c962bb882e8e2f1864433470780f601f47b68edd02ca3a3237bc66f12550c2e3ae868d0bc90a9632a807f00fa0c2c67082a48deb01ec03f807d1d1e3dbc0b28ede8dd71ba413d46818a1e1a02374c0b7056d1b9600c802b03f10ae615c85a68da316b42db88ce8d8b050447a46ad8caa1d7a355c5ad0b722122340c5730a450c1e32a83068cfb01ec03e86810cfa3b9c0b08e988d031a047b846a98b6e1dea341c7150d051a9e2d9888a8d430afc8c1469b9f4a3f240af8ec08d2f00e4033936b0f551a1e0e383708d0b02dc15a46838f9218ca340cee102ca3a4a33ec15d02be39fa33dc1e5042d0c1e2d982330f9e4ae4183467983ba085a33bc4e90ceb02ec22e45e181e6119a2eac07908521d322e7c22520910c3618681508b3b11141e1459b83be091a1f2c5b507c915368a286328a270a8c8aa44f38bce139634687c489bb1cb434e44db897a0ffa26cc5a1080112fe92486a5011d051e0cb80f3028d12ee3c1877a891b010c082448587ae1a8223dc42108b9119e02a923e888f146c21ec62b0c250abe157831f0b8a025c13d40a78a6617042e180a6874710f41d14433861a091a212c0dd014510368d08730880b0ce4161830e880702740c543fb87de27b42bb8b0887df15fc2b989e883b7073c0ed43e58a1a148a1e2c50d0f110ef6337866a875f03e40a843ad88e20eae306852c874f037c22e43a3870a0efa0edc50b06ee076c1b843898c321d721c0c75d06db1a342f5436b81be028a1b1c6450c0214ba1aec2bd0e2a0b321a7c4c909ed0d2e2db875686831c7c8d09314866315cc31943058efe13d2180c5b708350bc628c851700690b86085847284af0a8c12b42df863619aa16ac4a108e10ae63cb875c855b19742f6863485430c643354293923a18c213cc75b0ee909be15f830a84a7247431a4245836605ba11fc30d260508f600d81f28463151c3c98748843b0c0c19b4201809e07e20d0c1a1032e08020d0c1a11e32067c7d341a1833a06640d08f1c841b03a41784201833606647aa411980aa12243d79189023107f60b2808c83c700f406a822507b201a20e2c0d1082a010404841c181a21054020811682fb00f41e683b303fa019a0aac14b21520f5c850414b879a0f448524103808a028207bc5c5084503d605e85da816b023405a81b6815301241f7806e806f03ac15a400f87120e1c3094005800a003c0658037015238bc06980cd1f823ad46b18ff7009a03b407140a9806e003c05580cb01523f040678eb501ea048483a40f59f823e5477980f102ba41d4022806f1e7604b423d908081530b7c01bc00f000a02a4066803705263a5201bc00f0152033406980ad006e001407a8e9b0fae03dc1298ebe81ef0754181823f0dea4974100827881eb003c05480d3000a03d400080f7249e09a48b2900e81eb003c0548005020603d207bcfb901ee3f12081c0d3020607047e2410381960d3a07ac0a9000200dc0ea800f015602b400280f5217e3be4807830301e24d040ad821c81eb03d4078810301ee405a081c1d5060608fc37a925d040209140ad93411e5503d607b8eec81c70adc1b583630cd502a60078005015237fc07a80e31d2a033c1508f7281c7032c150823d1ef902a600780cb006e001405480e30206052c6e980cf1c0e39140f18dee8297048408d814a8207038c08181c11c89040e09082e1201d03b613787c281c7032c07680e30cf6374c0678e0702aa37ba071c0e30206052e75d80cf1f89040e07180cb1d7605f40aa8f4881db03b472283572692385a076c0cb008a0d3c071838100dd038e065938c8153038c0548037001e02b40a58121217e19dc7a440e3806e003c05480ed015a040407183ab02b6040a076c0ad0242052a071c331038a3912054c03703aa003c05680e301da08340548230847b4d04134840c846308c407882451d7e033c7e342319dd2033c74040a983aa02a40658057008a01bc1188efb01e20f8487687b721e508c60ea867706960912106c037001e02b4071823d006e075400780ad01c6049c076ce530dd2377a071c1d5041a) (ReplayFast.packedGroup 6 0x1aae38887c50c730b3c2f886328bb3069496445298f4a17aa27bc51509ed0b2e2e485110b4900a641986f70d5600a444382cb11060f9437b86ab00520b2c44185b5110e1cac337878b0f4a021418f8331017e0d141b782950bcd0b2e042866f063e1f2c38342318c321eca014c91911560b0419880850dee1aac337802b042a195418f87cb018202dc03d802d005201fc31182070e46170c2ec863904fa0b2c33e86490152162c29483bf0c26118c3d385c90a22354411847a791861dfe70f903f079a4102391c20706621aac39186398182176419888ab0dee1aac0158215017e00b403f8375068a1dfc31c87b512461e9c2e490348f6b3cc482b904d20a2172424088e48f4f01f4181904511da3c4c2408f868eff01fc03e90331f1a0c0c82a47238cde19f432484a70b211aae37b88ab010a0c7c19880c100f601fc391858f0b86176413d82950d551d2681590430b42412a355c02b042a1aac489888f105e246c10385c920951aae35586330f7e1f14386931d0e52214c431912710151c8e37b83310e4620a4060882b0bb2172487447238dee0cc4060808100fe1c8c83b90dd0bb224442d090e88e471bdc19880c10bb200ac10a87230e5643a23a0c7850f4d1cae2e4888a8e47081c824471f922615b441746f78dee1c7c2bf856910511c7e37b88330ac60cc42c0856d1226230425991768def1bdc313892b0e2f15fc41946f78ac6021437b85730afe1b1441146f78662158c33e8085105e15dc48786c58b861a9e28a852c8d0f189c33ec66f0c8d0d963ab8307a3420b32152c66f095619220c1d0771d7a093484a40859156021442787b5100a0cc447f81410fa601fc03e8f90810b060c160808506620d94480891b11ee132442587170b6608cc47b86550eba0c1c152859f064e1bdc0a087ff06420dbc14a825489ef161c296436591da0d9419083310cde02fc1a2868686cb0cc406080bf00fa138c1b28f9f11fe0504402436591fe135c483432d818202dc22f4251805608520c1c25110fa01ec03e832d03061fb2197c4bb09ed0cb60a0887f099220e43538655018202fc03e84e310f61c9c26b877719ee1dea128c33110fa1ed43f6814104a220e2042c33106ca1d2404287ed10fa0504128c07f00fa3e44119888a810b0cc41b280850e92187c196832f04a223bc2dc885f010201ec33e84230fb919f630a86550cba1d7c38a87bf262a18d4080848f039e04ca128c61500f601fc015807d099a050416086551f223a4478b82510cba1c8c18482db042a3e0a197c36506621d2419682c10c2a195400c807d0b560cbc26681410cba3c5c39183091ef60b6c97c8f82865f021447781cf0cd219943e6432d8fea19f430f8331010201fc19787f3065a1ff2197c32f0c2a1954040807f00fa17043fc87fd0ae608cc3198f9120ea1efc25c875e8cfb1fd4040807b0fd219f426584230fe519f619786150caa1eca27cc1cf06ed0cb611983f920e9021603d807d03060d94042832d0fea132430a8655065e1d7c3df865d0e2a13e22f0c3f9172513e63f4861f0fae4c521b6c1010f750cbe2d987fc865b13b43f683210e3d02161b286150caa134404286a70f9e468c43e81410e4e21ea042c33106ca187c26886150caa020403d807100fe01f42dc877b0ebe1e0c3df86350926239416084d104660c1c7c88f391d6641d4197832d010a057c2f0842909f10d96198807b005601f44218215100e0d9441c82c10c3e01f40a08f171f060b6c36243698f7e1c3498a436583061f92198c7cb05f624ac1b48365066220e41608019005601f410a87490fca0db41aa836103e620d433e8101059e1c2c42192b902821cac184436d900e0b0430f865506da21143388741108613343e1436d810201ec268836d0b561dfc211883e86db187c30a875f06da1efc3ebc1010c6a1eee24784788f570b3c38a87c90c691dfe2d888488e8316ac335436d8c2a1d5c8d082cf10690cc644987ab00560a543dd83310e8208043bf43318c3e195430a87d70b5617141b687dd0f861d7c41187bf06611f7626984cd11910db630f87f90fc615cc1b647d7863e01ec00c807f005607e413e47bb8f560d9c18f87078b8619aa37ac5ad0f8519f637a867d06061c1a3d5c31f0eeb01ec03f827b04ea170c372474f8a461a063c7871086cb0bec49588710c3e0d943df87b910210d961b4883b0e9e0bec49588710f761fbc18f861f00f601fc015807d0f160854408857f0f721f1498e868104f60a541ab8365044e19f438382db0eea05740b08e848d0316ac2e188a30d0222823a7c2fb125621c41b4883b0f761fbc18f861f0f96227432984cd10221eac44f86710e9e19aa3e8c2bd059d1eee3da889f0efe1eae0808855057a0b3c38a87c90f551dfe18f807b00fa06221b4c2fb12560da43bf88708f6f042c0c447b5864201ec03e87b68f5744bc249889a8eff204430f8855057a1f44166474f8b561f0a38fc6550c2a1a9c429887f0efe4c5438a865d099221f2383c07b00fa1c1c33e46c58e3e0c22355c61f0c36221a1b4c2fb12561d2432a824b0f961aac1b28359024e1b143d5823306d21d3a3d5c02b042a01fc03e8f151f023e3c7c98df705b61eaa362c749039e1b123d5c21f101d0da644587fd0c3e0d841b4866b0b5600640158599119e20ac26987c28d8b0d641b2802b042a)) (q (ReplayFast.packedGroup 6 0x139431b48e18c220bba052c0df01491ece0ea87b291ab437487485a120ed233e2d685b70b6a2fe2441c575110523065ee85c917bd22b631585150aad227e2b4857f1435221e4418bd90afe2862441c5810afa290a081c0d9020521160ef81f682db13340b648418a3a00d21a2c34506860c648c8483b83ca090a07fc0ff0d2120d67f3821f2005139e21f84e6903f1804303860d103307a410b47fd82ee02820b1c03f02c512ee25d84fa8fdb141433547d5890223a239ac35309f61e0c39a42dd833e122408940518faa0b7402847e385460d4a16ec101078e0b7423c47d5878e031405c845f00a2040402d87ad894a04c200ac01700291b360b280cf011d1ae635c86cc82c705940b145998c0611ca280c03f019e1f5220ec52d07b7183423b4051878e031405c845f094a01421e7c4d5018a030c02d802700461acc90c91c309121e6446a435f8c6e13942f242dd8a0e1f8a100c2331729055638a82d0822f187431a405182aa045c1e683d11eba01441af811780a2017c02e811720c20b74799411782aa017c08b8f5f07ae3d6208bc051022e017c10090a905bb11fc47442018506055410f80d500a2067c1e7888709aa480c16e82d30402017c78290f5119e030c3388342879f055402f811700a201741e790d11e9641148488489043e20621e7c05f00a201741e88f4720821fb4100c47f1031055602f805b0402221c028805f00b605547328df106bf1224474415580a20d7c08b815486cf0f3c1ea8e5882ab13541b383c7018a02e402f805b002e009422d841d0d9238e46f6847f02aa19ac28585c508422104456824307b6374220ec47d11d10556338815487b7166447043678cce233a1afc05f00b60d7a0aac8351031045e02f805b022e05541afcddd1bc20f246ed4155822e05541e683d11dfd055602f805b1dee4594098411780be016c08b81550403390c72383c91c81055602f815521a20f5c8624155879a0f44864411780a2045c1b387fc8297052c88483db2215052e1eb83d9223904ae1e683d307a2444a08bc4d5023a142c4434051910e230440f815500a20f1c1e683d10a02000406280b921924d3c1af845a80a304ac44388c1103e055402883d1079a017408b8fd121923d7482e814b01a606443d6821f05060b74169888321dd045e281811d21c1014628083d1079a00041e380c50172017402880250cd644447ae905d0296140c20e80d505063f4422d910d0322104c2e28421084e090c763811720f9055640f88c100be2114443812b1076140c7ea80d300ba418486885010002227c0129109007a2394032901f043e1e3410081550b86238c33548e580be3d7c2818fd50322034c02e906101861a6437081bb068e4d3c85487ad06920b4c1a190f4908b221c09588c1103e20ec281805b026e207c1eb88870256230441d85030a02000444f83c7018a02e402f845b1f9a21140aa934f06bf0d7c89e82b4908b017c7ac819101a6017482c80b9018a116c00087ad043e0b4c16d90eb108a0d1c1aa81bb0cd61b7c21092c104723b0a422c0c30685045e01c81169077140402f88cf21a5140602f867111ca2114280883a908b19c41e885011089239647283cd07a2140488848e580be0174472850120c5239610f883091b339a41e48e60903f230440f88d891c70d7c9a748e1849a382a456c8ad0546210246cc05f00b639d473383c91cbd233e08e850a822f093408b400980121b2a20ec0c50172107422d48c1894a221a458c5f1059d229e3df870d0fa104ae02d805f02563c1c44384fd0a0604c2095c12b079a3c0440fc0c5018613aa0ecc1d903ae1d12095c05b1bc637546ec889f103e375c0958de10902140c46c481f80b606c409884a500b6207c6f1489f89da221a44dc50f0b5e148a44ac5150a5d222e2ca85930a2a14ca3d8c0750f61157e38682d08ab7157c300855a910f0f1c3f147d582ca1f52441c0c306aa0d0a43fc7bf10f71c34166436986d218da3eac7d5011d0e6e1cd873d0d2921ce31482f70cf90ede15e83b690e30aa41a9486389023c920bec37b02f9217e4408207121121561f288438d020b3241fc37b073120e61bd8842904f207c41382fb095620fc02e906d1ed223a441c882701860be442a880d05b60d0c8814855843e21169a790b6907f12ac474883f0fc6017c7b0805d1e6e20e44228f6b0a7a088c41286270aba214e3068470908b005c012858b03f23cb2421c6950e7a0e6241fc82705f6017402f88e90902418c2558839104e030c17c883f101a0b6c1a190f6907f017402f9063043e20ee9a790aa9073017c02d8e751be612047334835855222b2413c4ab103e017c02e90e121a63d348238481104e189c31488e110f2081c40c4827a1c2017c8698f4d0902192433788ad269e20641549092903f031406184e8901f031402f805d0c4e202e2ed855e85bf195c16f44038646100a3fec0b9056d1fe610f8ffc8feb017c02e87f38a2a15723f6c05f00b6390c3f4c21f21191f9600b802503f11f8e06280b908bd1f761bd83c907611f5e4d3849313691f4e14380d125011f3618e866a8f6b0e3430947b3851208423d3c0d900dd101618c84048da7016c0e7813082df1b4c0b742a18cae0a82395c67123190cce19983f08e47129c23845218a1e1482355c5730d561e3c29185ef0bf21bde31991b7059d) (q (ReplayFast.packedGroup 6 0xe2c6438cf90eba1e5c45882cb18950b3e54e8cdd060e1cc48cc831d0ca2186432b83f30b662cec3ae8797059e0ef42e092a7081e11040198ba119f50b3e30c86510cba1c5461e8b4f0c3e0af4129836d059d33c6080847896773374183831d0cae2cec67b83bc99372d0c2658b32967733741838731187a331c5a7879d8c3e17041c682bd0a5a158c957477da30207ca398c4050e62326c20747318b820d4659d8404860f2a745d783510ca218642d9865d0e2a0c746468731169e194430c85b30eba167c894822d0f9e468c32e8715063a0fcc161830723220b3c09d85fb098e308a398c6510cae19cc33585c1081e0e2c4588c3c86a30c7432b8cf9175e0d443988101171a0fcc3ce82cb198e30dc2e086a68e6316cc39891a1191a2d3a398c7310c2211da1a8c31d05860c1c1a8830f045a44a45c686fe86a30c9c5c683508df712ac6684351854646ca183c2c30b660c741f981010e620d44187822d22521bec3be85a90bf20c1a1a8c2a323320c741f9832701622e5467883510e5e1e6c67dc2cb186d33c608082a30b6606c40c5808319e2096a398c2a3063a1bfc398912904b608b4041830f03160c9c0d8835099f319cc3358cf78b82331a679c653185d33c62cf8733069933be259917499db187c6444ceb8ac614c2674c5b9154d339e2e085329343134426789a0955316e45544ce389ae305a543c5b70b722a1a66ecc3b185e337455485b90ca618641f98ce299cb187c5ab4ce38ef61ddc5c98c1699c311dc2388101091e28ca66fc493182d33762648c2e99b71874644438d871a31b2619c38b071a11dc2388101091e30cc2d58a33946617b42fa87aa986714b42b18cd48d570404355487ba28e1efc2fc887a981b2a6461985730b721aac0808c0c99b317c44214c0d88f2123c6068c4f0c3a17e48a34cd78096027a66acb810c6d334e1938c9e935f134426489ae99a3042c23c4ccf955216f46224bc78926125c5e34c2188ca13024ddc10b08ed26c64d88c21099a26ea4d8c4c909a226c257bcae309962bda666c83b061d32fe3068603197d332e665895b099a2bda665c4c909a22562519c6151465331e66384c9099e2fba5a2cb4d09922d12664c61504a5331e5fb84cb1845331630e8c0a9987132449c4cc18c36187460a4989930e13244c44cbf84261582149c615052522c630a8757234211c423b848f020222c46444cbd82021f4265dc4cf136d28ce64487570be228ca65cc49515dd32de15e8c4e97e312a4239499f97e2133c268899e996b133c26889829967134c49d4bf197e2134c4da4caf995e2fdc658c4d3137932be26784d1134532b661a84cf17f932a66548ae309a6256a654c4cf09a22552653c61906b92cee59d8242994b18142ae4ca385ea242264fd1b50c65153616183168a4316bc2a68520993b071c0c54b3b8a322cea64dc03304850d9630c836499330af43118744992f1a041684c958c1e4672640cc81225d1f3632b87cc9927073c28547b587161ed20aac1550cb92a162d78a84992316cc2d88a5486bb0d7432e4bf986320b0c19c8310953f2a7c2de85bb150d2a7e54f85bf17f12a162d985b11509323e02680a0991b0af416642458db21cdc0d9831b062a0c3c09d8327048a0d44041829504f52fee2d885af17f5322e06f80a0991318641294c878cae0b0c2234c858ca2143c2d78c83a30a148a640c2bd10fd31fe21a847108da486263ec43508bd31ee313856098ef02f490c4c75810244b42384c73821200d2637c61f168131b621a92189613185430b8b0898d706cc27d4c6780a2231a462c0511189222e445853498cb12a42384c638c3a27b2182c77106093186072806e975316d45d44c5188a20322013c02718a1317e336866a98bb16d46084c5ba65618d262bc61d182531562bc8a4a98a717ec1664c51818a4862350c6550c321a82627c87f0c6d2df61548b7c98571efc3194bd9864e46a25d4c573123918e63af87570f7e468431c4b958b0a14545ca4173836605ca353c5850d4d2e862c2887317412e8e28781ea974308542ad4b958c4e155a5c6d1a105a12e2638582cc9703157c3df4b7d8fa210341a94b618af2451a3b9c2d123421dca5afc01f03f12d762b99146968f0ea42a24b3b83be14ca58cc631151b187457a4a6b8ac215642c4918a914f229c8974a6783e214ca519d1a1059d215e028885694370aa41c04a198b6a310a48ec91d0c6d283e30f8ab893e3194458749ed8926094a4eac5b50b5a2c1a4e1c1b3097521562b28854816b033c05a47d380961a3a0b1c0cf02c51e8603987d28d5716d43554677887219da08cc19f02310876145821c83d716d43d0414b8c1e07aa095c12b029511ee06f847a83fb00fc0fe47af80b21eba273c1ab09cd245e0d581528d9b00fc36642a585f60a92165c5ad05950f962b283e4841b069c10640ed81be03b2003c07500f233cc8cc8ced00ee338c9bc8cdf000e33f430385ff122d1b2632b8157006248540639219035200321e7c0c300b6017c36480c5079e13ac367481f835603fa2a4c549103d1e9e02287a692fb06ac37947cb8cae1f2a4b6c07500ee09ba48bc5430ac2245a4b1c10108ed252e08082d092130b0c175490783620a541bb48f58cca23ce23886030c9123c63d285e683d70c4418b831b03d523b60ee821891cb183c2ae48e38bd6) (ReplayFast.packedGroup 6 0x9c606441b8ca2132c20d49e799b2148a1dec3bd0a1e16bc12c8cf9181d210628d8840877b096437d8c3c865f0ef4197825915de125443f8ad88f6f187c3db43bd84b22c04197825915de18744f3432f84b21bec5814259865e096466f8b60865f2d8419783bd0992194c2d7848f0c2e1d5c8d08cf105a12d865b0832f077a096401384c90ca633f45478ccf19b533f630b85bd04a52d8619783bd04b213242d7861704a51ede28785af16c10cbe4588b0f077a0c742d784c90c2e0cbc57a43bd84b2009c6678c2f1816143c30e8b61146d096637d83bd0992194c67d825902761bec264865319f6185c3e791a30e4e306212cc617063a4644555822d0cba1c0c12c80830f6d1f662d787d899f716f42d78aa68d3f1ce434f49e78b5e279c2bc87d899f315cc30e91469753185c5d44ccd8b3e08b412a47d98c6245143ec4909858633344844cf78f0a0f923b7c2bd0c4a1dba679c75f19d71cbc3f14ce98b922c32667c5ad199d1a0664686810fb12a5632986511529210e42187d88907120c2f547418e8217aa671c6530ca23092628c5110c4617241038546953f11246284a85950a2a7a642c617190933862bf82a911c527ce2bf89f294130a8c14f8a0899bb10fc9534cb7886a4a9a651c57f053e238a261d1a309852fb6329865117d9327625982fb22ed29ce17c864a941720ec173830e85970fe4165431186860c423d1c76d0f4527465058a7305522742505c2a3053e282a64ac6511899324615e8a8695cf14542984a5b99222b9c52d4c87830a062406d80a2887b145421e42ad8ca233ca129c2ad0e2a0b342fa85f104a531d62fa82cc8133170400f80990eb531ce14f825498670a741a64bc780fa008459d4ba185920c3a182c4c906092e4e30f861b16a92b562498ad4860b1c9c26b8304969314442e485a69633187c14940278df6009a4f0c4710cca0eaa054cafd09ae2bd2013c10b015221fc23c848f004e2c1459e8b1113e227b430a875f0f7e2c641adc57d0afe2782058c615123902a605886730162170418e810b038e11e423b818b0c1a184404a85330a5a02a4097938106b60c3a573c5bf15cd2cf626784c915c12cee188831300fe0b2616382c900692cc628c81ec9553133c27a4a878c32460a531c6530ca22d22156c7c9055928ce26784c916611d6e63684228c6b108c2f4c0df08bd12d630e861f1679106e3e791a32275009e270802686a312ac17d864c804f009c0bcc5ad1551009e25a8351004e331c0bc83bd8df630c20bcc8b10ca6186418e875d0ef61e5c3c18a87077a05e45f483f9183219bc1658c150e12115a0bcc6530f9e468c18e8178877b194c30c875d0d1a1e5c3ad832f17d20fe460c8ba515220a8c16583810bd212ec20d8c150ac6171c0d880830a2a189c298855926e2062a197c6530f9e468c0bcc4d70e4e0cbc09d91a6804f0d4401385c1084605e426486530b8202c430c831d0cae1dec3c18a6309ae18d41de8c188c6b19cc085863482f3026403d80b10b820c7461888fb02f10eb6249849717910d4659d8351198e0eb225bc4d7060a2e4a1d6c8b10ca20eb46628c88875b22c4328831d075a2fa41fc86190eba1d6c25d841b0362020c519818a875b194466d43518b82009c211862f016219cc5d08b3b0ca218643ab87c106a218741d643518c5e02c433988e9013201ec2e088b1096e0d44296856318de0a4a5d0c09900f6170445884c911f612dc1a8852d1696158c65b4a33820228ca59dcc2f099233cc30c877b0f0621fc2648bc7150f338c27a43fd8b5a33a20bcc4b70c6a14cc0bc83fc94c70c742e0842309ea123c23884790c1a18440bc919d0a6527b62d68a8691e316e453148b1891e334243fc10b0f3b12a423c47318216327225acc3b153a16cc3288c23004e186418e8731187a303c23284b5198e2fdc3ae865d0f9e0fe43cb87152346131c165813b186e14542c28531233a1a9e15d82cc896b0c7461d8a9d0b6619442e080b108461a9c31a85d7186e05e42e484b48e6330ec54e85b30ca2308c30c831d0e62331c5fb875d07f21e5c1658c370a2a2a7461d86510c3216cc3e791a30eae1f0467084630c2244ec607813b0c3a467467586328e6318bc2e080b10ce60d445a782bd0c3e21fc1d6463d8672328a25bc60d0a32145c6398476896b12d43ae868d0bca158c2968c950a6912d625a9121096e3eba25ac4b509723eca31ac47908ee18f41d5444188c611c21d6c6350c66123c1c6c56307590c1e2ae8559088a462a167c5c109ed02c62e087cc804f009c0588307081e00cc00f84ab18e902c605882cf004e0c7432b83f315562a5c26484410e62299430f838d081e00cc00f8c75091e1e7431a438d952e0fcc2e0838d0a5a158c319879d8f7e1dc45c98a9088832aac339866b0b8230cc20740b1859e466466e86510c320fcc2d980b1060e4a9c2208b95198e23c2183c31d0cae17041c6866b0a5a18f463f40b199ba0b3c05885b30ca218641f983070cba1f3c38a91a30f3a2e4c6188b4b0c3e27b23cecc8d16810c1e2648cc718621e745a540b18b664664328861907e61cc418380b1172a22c4478c75d0f9e1e5c8d182cb185a2e4c60a48b1a3322e542d983f30992331c5d58c2d0b820e3415185c9059614b43cd856311e10c1e39885b3063a194430c865707e619cc33585c1081e)))) (q (q (ReplayFast.packedGroup 6 0x3cc24482a50f5d07de31380b700f6006403f802b00fa158c439854d05f2191c3328667056e09ec0fb88071c56006401581f900fe01f44558df50606382a408c07f00fa2042450c07f00fa0c6c189481186320c4a08cc0f3023238c2403c07b00fe09d440385771216211c11988a0900f20ac403823310211c96392890e9b5f030405f84ea9b5b0c0c7284dab856e09d2411c5650ada208a6d4ce6b0a76388a6d3c019005607e470a4da58182176a6d1c07f1c5a02047318e6b0b42246c5ca89109b43129c23c43db87b6339a6cfc6510b62134c3af46818b5e1a026cec65b1b3715e443d4ba7936613446114989931213442668ba69b331c8c236875a8807071c085840292f7133c269897a94cf170c53340dd84fa03740504c1f8a3207bc67349af935e26e42668c1e9b2f19442d68cc89b2b13443af411581de04520ebc1d70599364e30f8683191936462fc82cc9b1f16d443d476d8b7a21ea311c19d1a190bce31582f28a8f0af43118207059a151c3b6870a9b1b17242f24d8b84820c526c4c5151b07170429645278e82149a256c56b0959360670d8fed043e402a5d0c0330056009400e831d1741118630e84d708c10e9607781910749036602280d89aff01341b5478988ca1e226bec61f0f7135e62e08534873742f429e903c80d300f41be8415073603340344d77886e0f0a6bad0151ffa08847f14d7381d2142a61fc48b148f007c0374a3f947e30fc5218565148d139627285ea947f15fc2b98569147d1df6024877c987f15dc2b68c3e9ae30944064408d807202326b7c0f3022535b619081869aa706446a94d6b83263c62357c6c90d5d35a6240849a9acf0dfc21383b29ac700e40334d618176031c22d4d5f8322483c0884d5da0820b6c85e4d5b809207e40f98d558b8614b267ec0e507da117c3d38457086a108a5fdd34104be07b25ecc51526452df60f2821493cf0f8403745498a9219e4299491d886213d243dc87b0bde279a43dc87b0c650d3e26b834e8387070c19d8158920713343af48fb8c2a134c48e43a7883e0e9a277cbfb188616ec600413f834601f4074917281270dfc213805900f2065c277937f027e4a4494f83ff25e2050404948c78b8a0aca403c07f00f609d4403419f833e11fc68647dd885a1f72413c42706fe0ec2400c0f1031e05223d5c0a1003e102a242c03b090915163d1854489e3170c27b4117822e014425488c6854b1d1c8c38112822f0a9402d81310362045c4938cfd104d045e47489030926045c3e3878319fa0d3c47d42a59aaa21ac6ad88e909e20404481805d0216200415289270c3a1eac08b82bb057a1f24448873705ea0bcc5ec88b4854b240c15282f9116a224441881b316f913c6481805f0926249c413811d08fe11f42788f209ab723a46aa890300b6356c2498927054a042c8b881369ab723a406280c309d2356c02f8f4d21c212048694d5b80be43442448f4a9ab3132427a48bd80a222f26abc1410e4d2fc60858bf0997b32f423a4309857e0c226aac051118e180c6324d5381a606d46a8d2cf00cd008e1e780c300460a84335832102a1139627286329a9f0174307860105dd314e3868655057e314c3a24d4d9c3e150c7214d4b80be01743158d250c1e0bca6a4c5c307b614ca6a3c62b0ac1351604e80f686a319bc1a84d438b8a299a0fec0cf03f934762e18d1c961318645844d0b8cae342a6a0c629226d34fe6db856f233200320edc67103b5038e06f80e29a7706446864d3789961d5a69ac4a10a151b56252850a82db05b436a9314992712946494d2f8b5a16dc6004d2d849209f2681c07b0102108a5e3c12b1cba340c73b4b3d982e30ec26b8c2e83a70c7403e807f017e074c5e340d981b2028a57bcb3d15ed34ae28b852c9a53488c0064d278642072c0c54d258c56157268ec51903de14ba68dc0c7254e003212ac23304a9038636080e10d6112de26484b69a33194c32a8b7e9a2f11b423b4b7b9a2e2dec2658b6c9a2f13242678b6a9a2b01f403f91909a27401c753824d1ff134461948ab88e3719ac38d818681c347dc070824d0d79343e0d48690847b00bc11e4d0d81de044a685c033005e1a4490580c71a134864006438b8716102a683c4a508f134163068532843b391c848821f20890536078814d27060872681c3cb1cc9340601d8066953b16fc12d4a0393f6280c1948a128ff3383c3fc8fe295232a7454b84d71521116621c8458902701444094cff899e13ea67ec90311f6135c4744cf99c96425410f9048837b062c0c481bd0d2103ee07d80fd0c2530e661c9037044638ca66fc2f905d5336e15f82bd162d33662db8380991333043194c6386520eda61cc221044a387a556c20715593096252847096bb2d742f88842981b2f7c24a8c1696c32bac2658afc960f180c2384b0196023342581c46d08e12c062528026954702ec1a149bb8c3a327a261c62b0ab112b62e48b4688971c5462943bd89861f3a197c6270cda12b48dc425988a6112c064402784b2009c61a82590df6009c1978c4313760ef42648c249377124c60843bd804e09641978c11004e1bec12c832f188618745838ce3199e3222197c259004e0cbc2648c28865f0964013832f0b662a8a197c32f0ca209640138c130c2a318a197c02704b21bec623425984b218444dd4259865e09641de86fb1872) (ReplayFast.packedGroup 6 0x206e2dd85b11889204607c81529017012c645480781f2068c0a948058096028225fcfb71c06087c7da41498082033c0af84bf029117ce2f991468fff0c8c0c247fb809e012409a434b89a60d2a179c83b05e51c5e38b8eaa86df1994334836e8fbf16d461a47cb8c06184417647af8b8a116a3d4c5ad16911e7e2e4856b0bc91d8e2e185328ea3199439ac68f08450bae307860105d51ba606b86e88e3f0c841b94717a01609347fd44d986fa136216bc45b05ae117a382c5c91495106e072841a8dd30a1c940469788761772344c1950ba919f607592fc8c0b0f7c24545df81a6019a2a6c6c70e5a126a289c551042d0ed6363874b0769138e02481f90a2a356a25dc38708ed12ce1ee86ee88370f84523915a881b064c142874c87eb10ec1fa4385801e1c121a0c3850e090c261a08308875f30cc20682cc85c311cc17083ae87ff2ed45c5832916a90f4e5a98bb306522e1a1d9ca7b14ca0ca4536433186360cc21d5ce87049a3ca21cdc0cd0d2d0d8e268873486b300441d84345a02a3f8c1118e0e86630c540d4830e860730e467c41199b0204641818d8102323832189cb7916820ca45d2430384423822173c5b10835008638b80208563176c45642a5899e12ea119c6550ca2228a040c233010201ec03f807d01163ad474783f90282228a128c07b00fa35b20fdc3ab05a9052e250847880e301c446584c9119101c626584cf11dd0086128814b04a2030405f84e304a2008448088f70992194c040807b003200ac03e832d10fe340c07b81f711ce1ffc2d584d703f62c248d58ea902be3dfa010c071018200b40108374851701ec03f86650cce09f2010c0c1005a01c48c580bf0ac6129c6d286270c96030401080b705f235c4429855884a301c4060802d1256462c1978374842b0c6468a41a18b8a454a042c5b90a2501c604280b7125608541528071056e1dd2038c8330342085405b82b1044a014c040807b00e2006403f802b00fa07cc1288ffd200a3de48018e9d1fde085c173842706fe0f4c06685371e523ffc1d9819705161a22152c1a10c52158c33387a8834306844194251816e006401582508343008405f80c1016e35c410a801900560d0c0d088a104a30ac40f98118834336bc10a8021017e030405b8d7104460a941a1808100fe01f40d08f81205e40b425e889d115e0ca443e41a1842a008405f80c1016e35c411182a500fa0d0c0d08053010201ec03882511f123e1c7468f131f0a10a41e980cd09120a2c344882684a3085405f83430446008406080b71ae20204128904f1e62413425e848911ad0a9605f834300fe01f4818905304a23e2a10ac56310e6085419886870051085605f856310e601fc03e8811068a18141524119844608947f040d18b861caa042c0d1010a04642b1871f0c521e040a581f78b82340a0a5c0c1016e1172079c07f00fa0b0c18a40d1810a04642b18da5115902162b18303010a1a1404280d100fe01f42b180f30052228418a83570966181433e891281e71ba404240d1816e006403782b70ac6327438f40858ac6021406880bf016e00640378343193a24aa068c08501a203cc05f8029067903ce06880850232030405f807b00fe01f42b18343068a177425983190c0a368c48981f70cfa0d64414876304421fec6e68df902be3812068c0850056158c10a80bf00fe01f41ff83448127382c6e5824d1c19021608c808100f601c403f807d0ac602141b185df0fbe223c48d88b30ea2052c452854d065237ec7158dcf1ca638d46f48235046608dc068842706fe065c0798093045e1d4c1fc9249011205220a5c07f00fa0c4c0a5866907351d4648d86511166223c03f802b00fa244c10c87510f3e229418988a110ce0c7442587ff0b6623dc266835c8f3f1534194853d1c411d4663c853d18d11c9626889c28bbf04641b18725123212ce06085df005608642598da88e4b03042ed8b948a9b01fc03e8e2d1b5a37f2259c53d03ed0e6e8e6889486c70e6c259836300f601fc44983290a9a213c2e1827b10de0c8c402879f028223fa2a6c329124601fc1199071053a20ca1b1c563115601fc03e8313114219a433383628967021445c4363816e0064015806f096607cc1b1439b810a0e6c459408580f601fc40880850b860c7c13d439b905e223c2b183470a9a2294194839a8a9b008405f80c1016e35c43e5807f00fa0c5c45082fd0c2218143be8d7487370d1c01080bf018202dc6b885630606244c17e839a860702dc01080bf018235c42ed855a82330464181872487ff1814472414b80fe01f418b814b19490c0e06080bf004202dc6b8854d0ac60ffc181454d8c4e0c0a08cc1190ac61c9431480b7003201bc2598a7282330464181c82312310a9617d867c83ef03042ee81f684a30c0c45541f7805608640408e2500fe07dc7138539122107de70e85a11c4d046605f807f00fa07dc08c86050c560d1208ccdaf04a207dc29b8da7017e020403f807d0ac636942ab860f068a0b4c2a681191cde122440d857711bd046603e81190b4239e41528e00823301fc03e81191bed1536415857712150ffe060880a84a336bc12843cb82be06da128c5371b4e020403e8de51be637bc25e842d06fe09441ff875124fe0ecc1e58dea84a302046f7807b1b9210546f541f78e4a158c0fb86270182094440542a5832e)) (q (ReplayFast.packedGroup 6 0x5641680038006005446240178b5a02c200ac003117a000c30e81170186016c2cc87ad05ea0404028885710ea0af42bf86f68007045c061800305ea000c0618671079e017402d8017004a008c18f866b0b86005468840238172017402d8017004a0ad40f987f8802b353c062805f00ba016c13585db068a351c2c740038fc2223400187eb002a220444688510d561b4a00ac0c3064215fc33883cf0172005c012866b0b86170415a883701462224121829f1a4e13cc3c688850b0e1c5a001c7e10006005444680c3063e19c41e78851089e21dc2db8d9b0cd6170c44040158fca15a2001c0b900ba016c15a80150ff2017402d80b9056a00543f3801702b6027c3f080c30ce213b41e383cf004a19ac150802306c20d5412384bf03321fd4061834700b6024c1d580d31abe06ec0018d508feb030c17a88368da71b4c06147e78fea1f9a369c4af0da51fd60e780c28fcf19a405c82b50fc2030c338837711221f9617a80c28fc312bc06186d30202249c6be87bf0e1a1f444354569895e15a2258c4b10ad1166625285698186016c0e781368acb1e042518598826b15a42794119a20a415c29e90fa818720c406188b5055215fc08c891509e6247a061c13501860be449344f38c3613ca08ccc67018618ac08c85870fe9046609a80c30aca0be445a8119121a20842bf82a9193e187446e4119916a20c41548831026a030c2b282f9116a0464432834d0e5e1f563c5870d056f36440f5411980ba016c05c82b7004a005c0fc88310232158c45a88310aca16d46cd89bb10b5159641888b50552030c02f8327004a005c6338d4b0b0e07e405c82b7022e12bc8018f290faa401a061c0c318cd13ce2d685c909e504c63298d368187030c09a813105b5030e3f280c287e3324c7aa40c381860b6e02f805b09520fc2061c0c3026a04c62c582fc8187030c2278116818704d405c805d00b60adc0618563023220842b282fd101e2092061c13511d2030c02d84a902620bf4407810111221f8430b88b51ab61f9c15482db102a202440e84d3057a194c54347e78bd61e9438687d10fce216442e84d30ca60e023f0c0b9056e01743fb87e110c22334410885f057a356c2698d39150d030e4748135023a030c05c814b03a1356e2da85b7119923a602d84a9021604c40e48116901f162440747e1916a0aa44104343864602742e2827e85b70aa43f0420d8156019a09ac20d18ce030c05c805b095204d409b810b03a10836474805b18ce12bc09b81c90686083416d805f1e8e3d2c23e8f4c85b7017417482db11210d0e061805d0686238423842db9ab6017c02e8d5d05b612048224d5b9ab63d1424090c09ab7017c02e8d5d1e9d34460fc87f899f716b46c64cf999263d4a43cc61d0c3e21e25e9c57517a527de30d861f13ed04d602d8134883b170420e49e18b16129c4f086448e3318a438c45e5912a1e8c2f345cb8b961792677c6030e45336628c81dd0a5d01be023806e99671684847488781522c12441c00b1a11138e2718573110d138e44188870aee287221fc04909c631821c5c43f07150ed61da8112994b0c6c1874c6f8c3a31ba651d12d08ed327684e848121312e965d282a9145d325e240847f2155324e649848908fe43d2649d0f70902440a271c6791926138a23ac90b08e9324e0ee82170092324a271c1dd09c5324e0ee9230822306440884c8b93b20a8c5084c79809a07e2639c4cf196508ee32a8b90833b0754144823a833306640cb8191033a3dc20cccc73031e066478f4c739ad63c3a634c47f11ed314605d80c708bd246e48d89809887135c5e44c398902209a032c03b01a60192619c0eb08bd2ece99d822a972b11f423f8f4e970f02742e2875a96f333ec55085b318851586415856096db11c43068ce696ab15dc4194b498ca6195455d46ad8c2e16d435643b785520eda31cc6150c712abe28a876294db16b45874a6b8b5e366a4c5c5b51065246e48d898a8473033411c4a479a222b024e1cb6d09a225da048c0cf0121248e2b9887a92370ca44b848198c1e206248cc2bf1085244e57f895d03662b32488c5ad138d243e24b8aae8c4b18945ac490b820e043401a43cb831e0f2a1fac1ad07e909562d982548f13132c3c447ad839e1eb22e7c21f0b9d237e25488de900f19c464940e1a45e0382400c0cd1ac50e9e21a83a68fbb11f43ee41d382ba20020e1c2f5038500b601681d282eb05d4403455d8aba11142ed48438b5e210a129c61904a524063138a6a83b712940ed414d833205323b7c6190edd1ff62dc8ca283a700640e94301899e0c0206dc0db0ff923fe02791ac8797033c1e548f7832e35ba046c24d0119238630188e086c706cc1b1471989561c62477c4d10ead239e8c7916a91cb0be445748df821a11d246bc5b70bc9232e10981ec89e713cc31948c98a2a339a45cc5c505bd22ce2dc8756915f162467748ab8b7231ca452cc4b0b923132450c08b09a644fc12d489d80ee4b9a44ac56d18a10f9664b83e49127325c0f5481990320bba447c0d9025d21f630f886f8c2a4ce2433c4cf19b1120e0d98482906718643ae865d0f1e1c54419484f8b7a1e2c38688339b22148a26cc42b09b10eae1d58f26905f09347f8482b801e462a414c6710541208e1948b98890b03c424244db8852136a33ac0c70ce90626027804d0311) (q (ReplayFast.packedGroup 6 0x18c43e3878319022b2456384d71ab125d6328885a92df33c431c496b8fa22b32422c5ad10f9013e0278844926716d4520421980660862178c29f14dd08064998d9f1409043e4e5820113b90426087810905e1259626880b0927b133426589a29273172446b493599521d7a493c3cd1c9523be4a688ef156d247e2d98d94922b2cfc3b68a60911b22344cd438787820e1c238490d8c32367a312c61d0c490236066808c8be717b42f9446189261182485c5171b0523fe30c8c528573194415c48e980a6479a122c4d1048917ce32c85f28f3f16b43cf440d81ae1032170c0ff05c108c632a8230802b188400a48dd8b6a16b45a848cd899a2b82462cb3909a625c245ec9c1099a30a245ac981099a2dfa450cba7099213344de489f899a21f2448c7c511131a34895485b98de21ba3f2c9a10fca134c5f947d782161ffa307c6550ca22c6a1adcbfd09a6270200dc01b10fe0d6a2bfc6650cce09da212c269084914d62e0885a803714d42bf85631b0614646bc85c10c1e006a2bfc7d70afe2186430888912692236264899c9113132c49c486189a6133451147d78c1e27b415687d710c215fc4f748158f122bf23ebc57f00a227ea29ac60f06b6014466785350ae62054227888d0fae25742688afe8faf224425484790202229c44487d691232d34268896a911b2d4c585886199da123c6788c90902b15cc2bf8815127a134c51348158ae62c2c40a835b0c1e15cc667853500a22d4c64881010295205630785730a6a333c0288b5319da227c61a460f86b6205430785631119183e1ad860f0b862182307c5730afe183c448489f8926304a448c5730afe224443a8a389123014463785731b2e3112446c5c303f522262688885899a306a43ac4c909a226b2148c29103aa168444e401b803607ca42fc9650b6225ba42ccc811595204e5cf832916e5203640684d109a62cca407cc73144a134449a480d92ca133c4b447e5934226e2307c813147114d63288c5519c50d762698cba86b72034010857d06ba203c2e185631a3a14546958a67048e14d41ad885f190215fc42c435d86ba15f42b187f71b12183c43a435d89e60d72307c60f0fca2f2a43ac8750c3e15f4415805f0afe2164664435d8ac615f43fb8d890f1a0d7243bc10126650d7643a857d15be15f402f861510560d7243ac57d10bd21ae06f8c8e90bf01444f9482b8b5a16e453f480f8c5e138a3bec04d009e062a307c4cf099215f45de44bf8ac6170420e8d79021212fa222c0210ac614c430685170a3212c423b438d8ce24542028c8150ac60e34028880d0296128416a8853160e18442368333087e04841774051902a0e3425285150042158c02884450f3a0b54086860f048d11162e185150ac621ac43b882a80a300842b184f71a56006c2228051048e14d2070c00d1a520382362c8752121183e109880e871b0e34362880d0c1e04843ce460f871a2214362880d102a10fc254860f160e4714470877c90a7214c298438d8d8a203440a88851112158c254838d0b861e748e5885e9113221440a86c5101a158c254860f23960cca442c8150ac61b1440685310c1a3192307c5630b86183c29648818ca2292a43cc61b154920362be889e8fe71fcc406855890eb0894723486b8ac62b9a222d18b0561014628a862b19b2014422287f28d8b205443585630d8921ae2b1881510ea145443582cf08ba03d440788ad07ba14c443bd37108f121d621b843b115921ae2b18d8908ad14d625893328037006c29a84bf8ac634ac010852d0c1a181c30084be8013002400648659da63ec40af8fdc90c312a41c6485f824a0484199485d85ea0cec174460f8ac6183a42cca150926285a307c60f10b114d62b1853490b3180442c82ee90b700842b18d2b083a14b428c84b090b3336410b41d1817a031c0e8473186421cc242bc04718c1214641d863c85e70b0c19c82f30809002600480e0908305041734837899e2c12418c471105b11b42588478905718ac5818306897f12fc23b4825886e20aa40ac5731029208e07c815685db0b0c19c82ec904316fc450481d8b6e04c2152c5b7054920562bf8a449027124c516480f8c561564692880d8772176a404c33b01911eb62688ad88f1b1eb43c6898e8fef2f6c3facadf0b6a366c50f471f8ce2072c38f44f98ce213e23f5c7e7163e1f9c4118b5a8fcf2da41948b2c8fcb132c5df47e189a221ba0b7c16f098d1eb626684d317791e36265898c8da725d42688b648d571aac26984d1177d1aae4c884cf131919f62da85ad17ad118626484608bb32b5456c459989922b5a2b4cad9099e2b4a2b0c60d0c221582279c10b1a0d130e30e886e8007000c6514475800611d225fc00311fd12c6001890a895b000c42043cf8006491a1d5c0030cf90bc600182f0827f000c09f4259800609621b0c003153d0b2600182c886ab000c59d42db800617620edc00303b50b6600182d88193000c06442a1800644e201ac0030069091e001912c833306cc43841178aee262a062c50d057a32645c440c381760ad40e140b98652455202fc65117bd01762c9852e80b7194c8a640518426130a001c00301860bec00184b1022d005628884ac8007045c00180510ac600542cc80c305ea204c4048879101a1b4c15e81010ded014600182db1025009686890450a864392011c5bb0261) (ReplayFast.packedGroup 6 0x4d7a478c5ad11e125ee4bd89c2945b16e42db8a68942b285464549338b5a24ca513c07f00f602dc6d540dd80fe0372130c2610e3d28561548a1494470cc40a94a198aee2a820c4c189190d10960268424942b0a7c53c4a01940215dc5c24a0582020f6a241c2a9090527ce2dc85b7151127362dc85b7139927762d68a1893ab33dc3ab43e78c2e0f9a46dc495092e236a4e0c5ef133126e68c88811136f0c3c0d49190932326e44db8990937343ac72783d121dd26de1eb83c91ca11a4663e8422837b06f405180bb0d2126d629d853920990ca65c18baf06522d3a4bbc977186d037606e8276934719b432449a1899a13445f549998c2e320a4c8ce55079a43d24c1c8a521cd25e69b18c2892ef30b426b8c14880f101c1c748d9987a30c426b8c188a9f153c3a448c383221aca45fc0eb0872116a1b3c08b153904ae5e3812b06ce236245dc43708bd225e6b08810907b14548df843c8fe311c40fb82468a7b1fc429d853d21ad1fc6820853920951eb67f58e19043e401a007cd77001e1812040c8c31176225c41e87f1010222fa2a7c54f043e1eb22a7d06f1966425a12ec25d2335003e2a7800e92d32f3c6218bd492cb034c0dd48d9825623624a2c4390a150b5e16b82b4927703a422e48cd97c613344cc43db919a0f6a44fc89f122b133c658489f8cb6227c4468965099a2faa466c1f70b82345c3ad804d0006307c34742c18582134c46648ef91de134c265894691df25142668a8291bb237426984cb12f123765b584cd12ed231630e8cc5099a132c4cc420184022e74266898290bf25842668afc90b726dc2668c1c8e3b24ec2668a308bb318742498292888316dc59a410f821e2d5c220810f10b613cc31784a50e3a231400d8c6f13211106220810f16a51106087801b0882176448a445388a6027a220cc6f0036043c42f885b094a13cc30a86330f7a11e423884410c2211b444288b5057e2ae242fc10f0036216c252865111ba21bc30e896f1565216e42f810f1346268442f885b0ca2006c08786370f7e1c3432d861511de26d44b3c96909a213244b349b5804e26d42648ab70e522c5a4dacab5135b1ca458a48ef83ee1efc38687c1183e266c4ac810105a223ba4d0c85f021e006c4d049a3934626b44b4c969099a2d0a4d6c4c909a2259c4d1c87f1649268632d89a1108a2d124d0c61d141e21ec59f4975853e095242fc10f10b625d4328801b10be2c941678b93131925664ac8d489337042c4c5cd451a2e31b24bac10f0ca2006c4c58975169a16bc25a886e92eb124c4ba85af167d262e087865100362374058485b821e262442d485f8036005e328801690b7006c087885f10b62ccc2498b2e90b719442d8885a90bf006c087898b0ca202c431b85b110be1f1c5908b330f0631aa4c5c65110fe2c9400b49899466326a48ac6330c3a245450746eb80fe01ec37549878202341a087c10f130b006c6c98b0e923b16dc46b8cff155217ac48e8287032a48824c0c3db183e25660f88002916301fc03d827c90eb1e9c70f48458c6617663df878b11350aee2d980b08403134c2658986821f187c31782bb021e123c43a82010bb21c762e08b6d137613cc17e91cb0e3a11e22ecc651003622c42ec887f19962632100c875021e187c00d884509e60802422c01b0ca222c42ec887f19522112458c4971971227e44f8497092a2f9244fcbbb09262efa43ac10f00361fde247861f0c661efc3868cf10fa11ede31785928f5b391472685a11c510d362d888fa821f0aec00d862f10b2043c25284f3069a1704238847913760bf4236871d93361d6a1a6c61f040318cc10087be858325542658958840318544b08d9f15d5043e42c82bb0402006c0878b050b5a19444b28ce11259043e16085c10c3e006c31987c90e6e1efc38e86fd0216345c3ad8b870106009c08782a90b5a0d3412d832914a10b062d6861f0036194457b886e8577187c00d86330f82194430a87ad11620aec16089d512ba1d5c2668af88583187c00d86330f7e1c3432887d1020226343ce87f7092a269c2668c068577006c10087ad1162123c30f86330f7a194430a85af1b26110415d82c108e211e42368875110a21f444f84cd0f6e279244fc61f0c661f14346912b128521d64a7889f15751eb63d6887509e6187c4a9c8bd1b2d2216085831b1a2a262c25847ad80361eb243ac01b0f5a216457f8af108c22be242cc01b1b251f6643a888513691eb630f87d88e8b1eb44a942018e8a262442c862f05fa006c4d084a50ca2187c30a86330f7e1f0438689a3130a16b44378c2508da080424a898084030acc84882010b8211e43e9c7d30eb508062d6820113720a7c2668a70930b2684252861f0c661efc4d189bb135a12545638985121a2e6a4ddc1f7183e20c24d6c61f0c661f043df86150b5a26b44dc8d9f099a2e724dcc9830262261a4d6c5ad0ca22c624d0c79d0202194430f86330f7e1c342d6886f0fa226844a849a38e1a3234561496b8636262a3a2c98910b225aa220c6510a1e11043a2496b80361294678861f0c661efc38686510c2a25ac3e885af12a21d7c4d0c4cd1591247e328891e933b16b43af498990b2006c4c4499ba49e4bec09b49899312187c4c8c651131b16b4437498b858e09048c88331102126066468ac690b313cc42c887f164d216642c801b0c3e))))) (q (q (q (ReplayFast.packedGroup 6 0x62c07c8d0e85d70a7c41041cb8036072c016835505d60da45158a6b18050da640d83690a1e2d721b4cc3b182e118461742eb97fa338c61a8cad10360baa1aac4f306a90d763df88ff0f790d561aa81cb06b716d46cd8a2b1102250426983578c720db40584355805a2914279802d17fa206c671835b18ae1f0a175c5d91825072e0168b0b13de2bac2bc82eb03962c14267815b10d221b41a38a8d15ea18cc24987c50f8e1a343c1891c83970bac0168b0b13de2bac33881cb161e2a342bc85210f720e4c3df8adf0ee22bd469a84d51029098633887cd0672098420242eb95d62584269802d161616ec4f7857913e22a3443742e18be62704437420190a2101206ec29f0bd501760908478805b00b4557802d149e006c4f6805d05d603742478cd114822314170863281bb18543ab886f234217c430e82cd15e901764f6801b0c6e1efc386805d1a3202c41ab84a509e611e446e835d0581017600d80dd00ba00b428a89ed0cae0b0c21e846d055a02c429986690402009c44f4201894a11e4085810d112e080447788c506aa0a8c669435d82020da2150c0bd01ea1582016c02d10fe0a821abc0b116f61ca457b402d8c5e017415083570ce600b42e183230b2614ba016c35700ba006c1508cc10c661efc0168d190c2a27b4663875e805b00b4013435789e60a82016c02d12190bae3288c0c85c318543e08a390262263a150c01b0c2a0a841758cc10c661efc1ab82ad10de2454170435780ba16ac4f6838306b90bae150805d0036330431987c50d1a0eb417582d50c1a0ab43b1886f06ae23ba175c2a1075a006c660847505d61944520886e88eb330431987c50f261efc30a8c0d0ca2367c437878d135600544e243ad8b560d7468282d486bb16dc2d682eb97ce12545e142a1803618dc3df82a105d60d741d68caf14650eb602e85ab13da0e0e2998a270c1a146428b847486bb0a8400d86370f8a1a3466085b7070619441ae80b087071f941568cc88543017400d86370f8a1a3417582d50c1a3304156876313da0a4c1508357a2560802175c01b0c6e1f143c982eb18062fa45ff801517890bae00d86370f7e1f1434686150b6e0bac6cf8d8d13890bae2db8b0f138e134c12942e193422232150c8ef152a21e2145c651182d05662d685b717cd04e641a8e1481b30c8417a84de80bb017443f80d882131834084847681b3017452780dd02b20ce406c801b05ea0a2c2e18cc1027230aa145c5330c02183430388188273346430a8caf0271056602e8a4f01b2037400d82f50952214c0ac8295039e0a2c65785488517170c1758762839f10140e1c67b05d105661b78d0508e104e64f6875e81b3017416a860d0ec6036496186850541036602e82d50c1a14cc33484f901b9017631788df006e073c24780dd00ba036414581c30216071c17087fe81b3073c24780dd05ea042c0e3873101b204e202ec62f11be0172040c3ad0fee2f5202ec0dd039e123c0ac862f00ba47d41ab8515058a020441843578c5e123c2c988528103236c040405d83860bd432b82c317f20174379843c82b30bd40ac41cf8c5e237c0e780dd06420bd408581c7111e062a121c00d06ae0e0a0e7c2430a2a1d8c06e824305e627b400d8d191196183c0e742438c5e237c06e81cf0c1e006c4f68caf121210145fc8243107600bc42e81528c1f22fc40345498c2a34644f6838085d7152417541cf839e0c84317860f1116199426f41cf839e14543b180dd039e006c1798d190cd627b4465ccaf016119ae06e862f111619a427c42c5858a232a0e7c62f039e199444541cf839e0c8430784de839f18bc46f860f02b218bc4f6860f01ba006c02e8caf121105660e784a5100e10e40ac452f8a5e181c33549099a323304149405d86320ce4484836f0c02017243cc8790525237e2e1888a89f30bd427c47f7892a303a307c2f501bb037430787f709e6298c220801b0c2a26243af886f0f7e2e4c27888de8517170c32b828a8c1f1fdc06e844100362944013860f131202c4247896f156e21fc4874939899e0e0246fcb250c6d0a2e1459152906f16b446f47f7803620dc3fb8c81106d0a2e145890d8ec604246a448df8b6e2dba41bc01b0c3e29445758837121911062d6844081bb29bc08780dd14a229bc49c8a4f14c6203446f89ed17261f0a49cca510036364c30f801b1952243658789f11319237e486848f14de293c528801b13ee18cc3df87c50d1a24e446f870d003629e43b1860d19792436537810f12b6037618f85c30ec6183428b851901b9005e00b8b0e91bf27d4497890d13f1037646f80dd08e924e64f18b0f127227aa4adc01b14a2256c30f86310f7e1c344f68a7114b5293e2c38ae692b727b430a86370f7e1c344ad8a71149e253448f8b0e88eb12a423a495b8e1a1854538895b15c629fe6cf8b0e94f3187c4f6880f110221ba538cc8d101a094a52dca5b195227c40584a6f94a2115a0acc6710a164b8c0ac4a51821e19c400d8807094a073c21c8a5105aa214c30685870ec614cc5c989ed0cd2139414a92e306e529a614f89ee94a3043c40384391ac213aa520c8cd092a1e324c7c98f092a269251cc7c10f7e18540988d9f179a125460449a197da26843af435d99f60d72519c61517da1d7a518ca31092e2b523f5c3130fd60ea41ff4a3195de125456c49c38cf6) (ReplayFast.packedGroup 6 0x39470f804f034a01b20e0c9171f05069620980f9817a4a9a036c39b0496093413d8fe2809f1a5494f80e51c3e037c75780eb206e410c036904101f20f7c181903f038a01a4125824d0a3e3f8c027902a81f3410c03681a5208101b607c90450d26489c0d6904b104e359c23e853700da411a0d2d04301f21a643708695253e039470f80e91f7a037c75780eb206e07040d284ed12ca0a8c0e2903e8383070481f41a5a08a06b4825859d0a962f242a9864b142e124c50e40f983c6410c07c81a483c703a47de81ad2096096425981e281f303a47de81ad2096096406580eb206e037c75780e51c3e083c77786990dc21a4c02980bb0d120a14140903d205609f40da815b02be3e0c07c830c84fb03ac14d9036841f1a5494f816503fa02341078fe284f7466c8154259832a064c82383f52079078e82086990dc206b482580e51c3e014c0748fbd01be3abc07590370196078c2138691208613f41fa84e7207a3e0c1a482a683c71a4c039840d207a0fd482381d586b23cba0d6c1d5208a06b40d241c1853e07120d6c0e91f7a065406f8eaf01ca387c21880cb01d640dc14381d5208a40fc02987a12582078c82483e904b21dfc0d686050dde410c0e0824b239509664008e1e83ab40fc0759037050e039470f805301be3abc01c807301d23ef406583d70bbe1a4c0ea9047086206543a641d581ca037c75780e91f7a40fc70f803907ae07542ef420fa056092c8cd41d58d2603ac81b828701ca387c02980df1d5e01cc0748fbd019607543a681911e5d075605d80b7085e10ac8209043081209648c741ad80e6387c01c87f911d1069682384fd231d067632190a8827b18a466f40b38aba1562053c1f50566402a006c7a52255002e3138644800f181c2e1852d0cae001c00581ef0491002e30586070bfe182429940078c0e350c331899b0b86001c053827c800f198c2e18d03000e002c13d813d01ed002e4cd841304964d0405991f30dce457c00686c30d5e1af436586cf23a6002c1be84db0ade1aec3aa85a1033902ce4cd824b0165063646186b681674d048f986e7001a1abc35e86c10d6e1b2c8e9818f01ae1b8c00585a10856075435d40078b86266c36480070826031c0c680b300621d6c6849219268206b40d286e723a61b0c35e86c10d6e1acc36786cb0dc6220c89884d901ae01549dd92fe8167170c68181ef1336092c0f8820f26820a340c686070c1247cc373838f001a1b2c35e86c10d6e0e8428981ad23a6104406b8d3f01660a4435d428d834a47cc006420f8cc6266c20985c304f603dc8e983f30dce1b8c35886f10d861abc35e8059085e010414687b1041e1ada43bc5b70e49218e1fc8ed08c7b19ec31e45338a66198430947b58b5a16dc5e1469f8f6a1eb21f8c3f119f1023e1be841509b61a7c04741bd837a055a42ec77d03e5214e00d85ea905b18a417b82ec8c8f189c32343078a2a161431391cd060d173614f85cc856f22ac37f91a10f0a0ada2e6c2550b9a1ca2335c66b1059214630b861915b520d62da83d2905b283414f8a74862f2b7c3948b6883e307c40f78034844b0b2418b42238446089473482211c450896112821f20c9088e8568e39044640e23e1c7c32151206e02c8079084e4a0240cd09d20a2087c72a481592f2304a095c3c10255201e2da89d48fff21dc54347f78b0217aa3f2c33f0019055630c81548a97152c2ce42d7818e02ec9a783e905ad10b6673802c86b3490c9138489085a0d6416e47c3992e3d0c23e8f3e8f6b1ed43e18e150902379a3e1c835043e218a3dad00309023ca23d1cc9d1e790fc65ca83f084d709ac15942f185e2273c1518a0685e30aa417847638f6a103a38ec62913451a0e34182d08d5b175c27088d913051a46820842d208d075602b81d48c8f1614323466b85520a8c4e946398a32180416a460f84820b12144c519021625620eac1d505122272203c4a7235d0eee1dd84068a33170c28c81ef0a6518063068a67048d15e631485788be71334613441d883a14646c142b98a220ae220ec90b0962107200ac56b0029176651f858f2015172e15984e30b2a402a2d7c577127d073e19c81cf0c560bb22bcc66d226915863488456802b005467d45498dde108a00ac7a3002914be61e84cf18090f1630b83c48a430574393451d84822e8228bcc85161d137e2b984df091e33440a744df9b1e137a27cc03316bd137e26f863688eb0fa4238444d83ea072a1aed0f90a8641521adc4a9105a31920a7c14f021d0676915819c829f15cc1ad814f08ea16bc32888a106ad0d6e1ad814f0b5e194433884f9117211342d7865106ae22d41ae861f198a13344b8444d941e113227cc4f908eb053c50785af0ca2113642f886e829f0d6c28b85c5138e053c4148c3b0b6a1344226414f99ca2e3c0a78c3b0c66134423a414f8e56053c0a08c2e8a2f147c5878ccf0eda366c4eb44f99b261db453244d58e3a134466143ef87de1324266894887df2a4c268894686b7147c2b9835b07de13541f78ab10c3e18cc26fc7bf0f16226c58744d58af2278a1f7c5bb12460fbc2dd82e109a625821aec6330a1e0d7223ac6ad0f7d113663783ad855a21ba1c1c6390bda17d437b42c58a3a0b121b6ccef13c10da6270844f196e003422692e282df13340b740c58c3203121aac5ad0b9505260c781488317)) (q (ReplayFast.packedGroup 6 0x12040d3904509fe457201fc0471dde3cbc07780552086410421380131f7a013c209903f082a3abc01f877f02be411c21c814e8087010c12787470e96461c34e820d1a1900fe0238eef01de0154821842700263ef4022810301b604a40ad8f83208a065c1e48481091a032c35a40138026065402a9043008e3bbc81f8043007e03f402983c707d60f7470f904101a6019c960881a80b310843d7836a80a7011c777903f0086004c02a904300b23e0c078815d097a014c082405981fa40fc009819500aa410c0238eef1a7a0164276808d1d5e01b406980d71c3e40dc02280ed0fda09b4032406d80da3cba046c41502c501b607e80590a0a13b401f80471dde40fc02180552086004c214819500f2013c07783a5019e119c0ad8eaf091241042458031003e055c05088b9013d016601f80552086011c77780130852065403c804f08be10dc8208059011a4a0492e80b480cb05ec97d4061886e4db2029c6b903a500fe009804f007e018470f806500a630fc820405380a6004a032c3e107d6410423e904480c302b40238eef207e010c009806100ca0f1c033869300da0754820406d808e3bbc1ee9045033e3cba032c047207e004c03290410976122a032c0ad00aa410c214817d0a6e1a5c036403f9e5e40fc0238eef002634ec0308e1f007e3abc3d380471dde03bc02a904308520f1c1f0815f208101868c3869924ba1b7c05680471dde40fc0218013032a013c030806700ca1dfc1e3843708be13b40dd834705324d3c81b40fd808e06c409940cf882a1402009c013028d023e0788f828027004c823408d819e034c43a8eae8027013c21c801309fa117a009c3c700aa410c0469041084e01e40238eef009e40fc21c83eb07d2387c8248021019206ac7c18f2f02ba004a046c04f088613f41014055828e12cc08f8eaf01fa3ef40238eef02ca40fc0218147011e104c0468e1f0efe015208fc41f01fa3ef4047814681fb051c027811f1d5e10d420f80fc823f051c094811f078e1bbc3bf411f808e051c777813f1f0605840948e1f207e010c02a8413023d057e16e84890d8e1d2c127414f8a0611720a4c6f9208d051e0238478823f011c7778f8302c2387c066804f207e1214822843501fb141c22e403f808e3bbc0778165007e4d5c69d408d88260fcc20f808d207e3abc35186a524ba1b8408f8f83068203f208fc0471dde123c07883cb029212dc47b8f2e81fb03f40d5854081fb41040238eef208e02d60ca80531a1a3cba047c435009e023c70f83eb08b5023e21a80471dde013c069808f0d321b8405a815b02ca1eac75740b5886a013c22e84ed09fa06dc0ca9046811f034c0238eef007610d40278067078e116a046c0471dde104c20f86cd1d5d01be0c7807500b210bc374405389123cba023cf2f207e014c822804f008e0f1c1eb806e808f023c82080531a7a011c0468e1f08e2180c3088384811b014c0308136808f02340238503208d011e0238f8300a6411404684ed08fe1534634404782ea02d48238053208a11fc0479041207e0234276804f1f7a011c70f80910d321da424d4047808e279a05ac053021625f42384091807a177a047d03f00a64114085808d09da0f2423880fd1e5e12046b4876524860d6447b81c1208d014e81f80b5011a048c70f814f1d5e00e4066814709da141c27e84371f7a411c0ca811f2086023c7c1805312ca0d1c0858811035240f41a4920d206d014e0668039011e3e0c03e8415032a014c0278d3d0dbe1b7436d92c1253e17549e2823901220a5c82480c905ae40da047c15f011d047e0a3811f0ddd02d6125804f011a042c0918e1f029e3abc01c814709da141c27e8505086e0f747de90470f5e065405a82df02be208c7c1414f9fc60234027810b100a335c2e28d3d04e21fb20a3d03f011a141c7de84fd208e048c70f80d320820f3401e806703aa1a4a08fc4a10119015640080cd037d004e21c803d2082008402a804f01a606446a993c502fa1a4c29e80130e9a0fd481e80c9065606ac0a38f828227387c035880106060d149a08eae8197489c92183b10022044a037c06f1c3d0236027808d207e032c1398459208e047c091877f12d1047e8239041208a0f2423e8bc8819740fc065904306fa023402783c70952411408588051d5e010420a83990e761cfc913869d1002387c1f0904118723cba065c08d009e10d422e408d8826032c08f808d1f79032e0858413208a2c0c81f847101960f1c0d283e11c3e00f48228f2f11c204dc8af8175208e3e0c23f88f70d7e1b1c39e872d029e0e7a0d2d045160640fc06583c708e2042c209904106f63cbc470848109c2411c1ac873b0eca0e5c0a7c14f0939032e245904107922f242408f2e811b013c0918e1f207e034c04680cb11761dfa065c0d3011a00f403386950e7a20fc1cc904106f2122a046c03d078e0f740338839208101b62e8904a809f032c06f80e51d5e387c01c804f00ce1dfc0d6904b01d640dc0728e1f01be3abc02782390b9e00e40658067078e152a027c1ad2096039470f80bd009e1dfc81f83d905ca4122027c1ad209603a47de804f032a4c04823404f8d321b8434a929f0d26004c0728e1f01d23ef406f8eaf01d640dc065804f1dde05940fe81b5011a3f8c12583492056166c0ef903d05fe10cc2e98f82809f03ac81b80df1d5e) (q (ReplayFast.packedGroup 6 0x241c49c416382c62c120d2c6570fc9068e9c7827e833f0b445364197806a0b246c54181830200d20cac51d004d06463128c18831f077463c418183c2077c511919e82bf057c4de417f8302110c171858922f905b65568abc82d714ac2c8407b85f601ea0acc5b9194d020614f836680f719bc479405582d601ec247801b00aa0a2c040817b02b205b20bdc9bb09e605d2040c0810b5a3172040c07b091e006c040405580f605ec156805482f712540b5848f02f619f40bec7b5137620aa0bdc44f119e1b4431c89ec82ef197c1b4850a82eb2c0c1ed85c10fa505ae00d87bb020205d4587816b00f6040400d83830cb2123c2da8c1102b226ec06e8a8e82eb19443dd810100f6006c0b585ad02db0d5c57a416b892618743418b04825b11bc23681f1025905a617a81ce810311e4080838315e901ee03d84f3010101ee03d801b02d2187431987bf0f1605ac44d89c682d71334617801b0c3a21120b4c07b091e006c0b4850f02d613346628b030c661efc3de847108f21844576876d11fe2a2c4428b7482d701ec4ab8d9d126d01ee040816b02da26944d384cb00f623320b6c4d3099a2f8c03d8c0682d70204247861d02d611e4080886105822e043dc416b80f622f20b4c9a9099a30220b2c65b10f5020604088a082c74c545c1408190fe02020b0c8a1055a006c54882bb1679057e26b89b282bb1ca45c1414f961e006c44d41498c2e14920a3c521069d050e00d8632827f143464685670e9d00ee2d6856d007504ce2da85750726149a076c0ed17b104b65b6802c82530c4c4c88bc8824f18a43c0411f8b0a1e0208ac51b077502461eb8090822707dc4c0411183ee1072047c6c90cc2198c32f8d0b10ba09a438d81a90e1e07e40478d1a820b012c229405d825a0172081c5b904ad03f626786a881e314644ac40ef8672098401b871e81db161418391cb0b8634aa071c0070285037630c8b8d1165036e6658016811318842b88b46810f0fe42d8814102da0c2498a81930e221c2c389879723464ae436b913b098a09bc0b885f708d211ac11a82370112021c2d284310ea5035e06b85bd0546096c30c80db05a205940b58cf281b71c54386865d0e5e05a43f140d78b7a186437f87030b3e468439982d1059a1f8c2fa81670cb9035614f8bb30599033e2b69094819716dc3fb40b59c66190c71f40af855208ac3ea86ec815b143c1f340ab8cae0c7462f80268017161400540a18b6a185c3ab4019805600643ba81f2811f099c0038706811b134c2df875680ff360c0fb810880f70f6c2e084a5021a2c0c4dd875b013e31dc39a406d80361182035ce4d043e425a032cd4d1c9901862da83d70a4d015600d84c280a716d45aa85f510a900ee2e482a90bc9004601d805300aa00443b680590b6a01842f787410a4501862da84e480b30a8c14f89de807707d40298055002216d401d8d8f14a60aa42e5887f1286296426682e0807721ec4e5401180a601540fa82b30cd60164030858f0b2a14dc008806505fa0b4c7db811d024e3bac7948e0d0076187424986330f921cdc1a9814b175900ee077803b078e04548c3869900ce02ac05783b507be400a032c66b03ea0acc7fe401180c2165433581f5056601940358e0d00da3ca41e385df0d2a1cf43499243022200441ce900080db00f4800406b83ea0b4c17e8ffc80cb01841f6859480c319ac02a80a680b319ac0298055199e238a02ac05300a20bf415985730cd607d47fe405380a6015450c89d880ab0acc50a81f50b963ff417e80531a422de402a83fb161219748a0823100861cdc3818715045a280404287e304b60b44161832702ca0c3c18e85af137d015602c857700aa21fc49f4055899a28d2029c2b303ea28542e585d916f22c240298061142a0acc02a8aab142a0acc7fe82fd00ca2b3c427852880cb2934257900709da0b4c1e3853700ca133424f876b23e22bec42782b70dda1ecc1134065801a21fc4af400d909e0032030ca1503ea0acc2e58b791612015402cc5f310fe26fa02acd210701014e15981f5142a172c6908b79161201543ae80530d1a2a8406e8a4280ab21fc4d84053856607d450a8d2116f22c243ae883300861a348958a5c809f20cc28b40478b5a16e454c404394222b3c08b8bb0807f008403d807f0d0a1c5c4254029842a00a2018d1151daa10548914013a07e00c41e380471dde010c70f803b007e004c7de8d3d086e0f7c7f1804f0d2a200403581131d5e0c0c0bf80e3084a142423d404f808e3bbc0218e1f00aa410c1be803100760f1c7f180131f7a013c39e91ff0732104c20a8eaf191e056c0bb808f091900c60098fbd00a600c40a4405380a640fc0218e1f00263ef402783d70b464112018c03f00a6462c00f80471dde010c70f80131f7a013c69e80311a02200406a8eaf206e0164071403180aa410c030803f00a6462c018903f06fa004c7de86930e72136c7c181a302a607244b44061807e013c0304053886e00fa021c147002604a47de403fa082004c7de8f2f008600fc2408129208900fe02a904320823cbc01f8053104e0f1c021804f03723f8a029c0471dde03bc02a904306fe109c02787430e8e4b7c8c38401022a0b7447b862305a6411c7c1903d00fa0b6411f87488087011c7778e1f1e5e03bc02a90432082109c0098fbd207e1dfc0af8043208e) (ReplayFast.packedGroup 6 0x27b4477808680b30134007800100a201640138cae809b005c00786570a2a18ac1618613085a170402640638f9a13cc339404d88da195c315875b009a07cc10982a11602027a02cc9ed010d00d60f7860e8033001c068400f800201d43df870d001e0064168810107b601d43df870d0e52014451680588033000403a87bf0e1a1ca4007801900a207dc11988a311321fbc02a834c8033145421681ef001e000403a87bf0e1a180401a864f000e01d43df870d0e52237441b805106ad003e007832313361454216800100ea1efc38687290f8a1a3441b8019051100d628a862b0d4e184a00cc019052a214a007c06303ee005c00080750f7e1c3428a842d00c6472c11e86a7013200d44a585c123961d6c04a85151b0611dc304800f197e10ec683845e80c7015400080750f7e1c343948a2d04a613cc5bd4017800201d43df870d00a20b3c27b85ab002e21fc394805991ba021a00bc4f70cd21454278842d00d2161c31582c3141620f48ce855910fe4bd4379400180020b3c27889ed00aa01445878651002e295447d887f1285005e000807500a2224400b82f500d1005e5878651059e01d43e08615158a023443f89508003145421680750f8a1a340288001002e018c02c851514ce07bc25287f080c7000457a8adf15d62b444f784950b6e338202cca5f0b7201642f5401780ea1f1c3c1800114622c143e086150152005c06d85b900b227c407385990ead005e0e68b0480030d1c03a87c50d1a4c743df87710f7a014430a81c90ce2005c2e180d101c627c45878a6d00022bd443489ef15be018c03c8aeb0c3a08a4115835508ca0fe489d828303b20aac0a28b610ee21d64610841903360e441ca80c8802f073c02a8016839f072403a87bf0dfa2c3c42f80ef13de297c4ba8ac0802f014400b41c980ea1f1c3c18b051462072405481cd95ee13d20e4ca31160a01d43e387830392266c0548ccb09e907265188b0500ea1efc30a82f3038a2d242dc875f09921ff44f240db960a28c406d81c594ae01b452c40db80a2266c06d418380ea1efc30a875f0ca6018a03ac05100e9039e028849711c5021e1ab85ed0bea4aba039c073010d0326039875280d3293c28a85871aaa060c2cd852d0cca191c034805100420b3c0e28213087e073c1dc84090aaa32ac0e480e7067603249b881cd025d039e334866506de0dc496180e71ac9073e2c391d31159072650a826b211641bc84790971d6e10542d08c00838b161c28a862b0fe5060e28a8587149e18ac6aa82c305de084c0f984a90ff501a62c38069030610ec15840698b0e07140c182cf081243742aa8587059e0f1c28a851f07ba0f848ba8e4b15ce35548668d7f1d7a01a420a830311a24b0c1d54183838a161c16785150c561564456840907ba45d45738d55006e35fc41d818311aa2a9a0e2c1c50b8e14542c382cf00aa35544f6835e838b161c45683dd00aa438a0e0cd2314f60aa44ed41a18bb6155a0ced0cd124e43520c9cc75022d03560e387d6811306748564061991a26b200aca3700c230c400a8bcf06da30a457e806316960af42bb8843185d018e0308c31002a2f3c03184071755018e0318c2d011230a42868a370aee16d40f582a90e8102260308c31002a0db45e74063802a2f3c03088e51861018657e8015179e0184080879c80c3006c16887150f9233143194015946e0054618858300c218dc3df870d00c6323457e4063946e0054618858300c218dc3df870d15fa1ca45bf80d5185a2d2c0b48bab055201cc51b80151862160c03086370f8a4c7411382050456018c3df870d0e52186c3de87610f2623e46278c5b193e17e42fd8193066e4edc605822f011210c48d840d5969618ac29b80d517562bf451b82a9002a30c42c180610c6e1f2439b87c5263a1efc3868871263e04ce0c982270e52075c147833703fe084206aca37002a30c42c180610c6e1efc38682f515fa1ca41768b7e802b12ac00a8a3700f62eac15481c516960684336800b18522bf406a8c6302662dfc45c8bee834328dc03d8bab038a2d2c00a8581055201841e38c2306c626cc0e081c91af642e42c2863f08ae30a40d080d4839301ec9a741c5946e01ec5d582a900c20be40e0d34f212102d605a8e3c815f0c7462f4015981630b400a8c2e80c301846188495181501862478a37015e30a42bd807b1756018457e40af946e123c03d8bab015e2d2c6058491184619b40058c2d007630ba057cd411846124460540618552018405740d595fa0b4c0e084ab057a0d1c28f8a97146e0acc0fa85751412035403090068383137c61841718b7206cc0b841bf905e3ff20ddc0e5037240520dbc57717b504de16d8136836318a453941719b2a33aa0b7cae912be022c52e414380363354160801680f32b444148ac080ef19444ce407380e601dc0a180730c3a23aa03bc7bf12421e6c386807900ee16b42d485f9059a21b2081c601087901d602a863680e705bc4828103100623f4266807500f201cc4758465098e1de436c898702e105be0818803036201d403c807311fa22dc0d9816f08ca23aa081c1b109e606dc01381b700e601dc45b884d1152040c43641b793362414469807500f201cc47e88eb060209e4393410392da1c842cf8102836b128c03d41b1835624a20d6c4a700f506ae255807a8353147c3178010834f)))) (q (q (ReplayFast.packedGroup 6 0x10c17a86ac800b12a40d6871902fa199c2b1867f000a063c4e1400585f2175c27080150ca618443068bfb027a04dc002804f09aa153c4d740058026175c499854f000a3124032821f1f2e12f4849404f809e05544f4854f161d01a602384a9160617143ad80970106340c418879d08e21844442887f023e04041098449089e01a44728043802a194c58489dd1362062c3ab877b0086468436b817302c501a617a880905d1011e2548b030f3a11c430888850202005430a805100ea1efc3e0870d089e058c230805914da16b498a8b76805b00b4105809f008e040c034811f937605d2034c103013e17042528069012b152421b85e880d3040c04f804707b61294628915d024a0404637853500aa18c43df870d033e0034034811f18e2025208fc00d0206027c02383db024a1294628915d00d20404637853500aa18c43df870d033e047c6c38094823f457403483cd1b0a025600a8095110e13341ab40f1803618dc3df870d1902047c531880d088221ba04fc04708ae341c08080550285011e0818047021e071c085825101e1011e0878321008e00b427981c70216009c3be8189047a06f2023c103001a13cc4cd84bf004e011c5828d93169d011e0238d19092e05240584047813e125c023402d820600b446487b71af1047e2f8861f059a2ae2081c4df0c5e040c2718d9316a5040e26f8b0a8197032c00640ef8ad60032076c4d30153006c05440d7894a05ea042c035020501c618d870680d3432c72483cd21a5017e1f7844f11dd00360428bdd023e003403880ed00e22b7c08f8a1f01de19b4006805f17b62cb4251807b17320edc3f3806905be265c06b8a80823f047c077857900e1047e0428bdd00e20bdc50f8adf023e2f6c5cc81270ac616d415487d50a51049e038812701dd047e03880ef0c52047a077cadf010a03bc038815d03562e5a077c0ef00e2066432f8718833303bc038819910e606d20ccc199036b05745cc419997aa01c450f856303322f6c077800d00be19bc4169151022e1344369891913290666038819901dd05760428bdd01de01c40ae81998b0a05f625581b082bb287c5ed814d8b6a0aa43ea85770a5104ce080898a81df01c40d580ef173102be057887081df2b7c59682bd17aa017c077899702660d940a4c4c9002904ce2db882b13362f12077c0ef0b5a2f7a077c61900be36543978199143d021656f8bdf0b5a03bc596808500be0e243c98895143d03be5ef80850a6e01c402f8adf0c32287c460856d0b5a01dc32e87a50e2a179c1548b99105a0c5a057c1490e5d021600a84cd0992265c2798bd480d3195c057400d95be01a45cc8085001a2f6c2e08bc50c3232348d0881d002902163348661001a2f6c332870715020a8c2e08bc517be18642d5805f165a287c09982eb058605f42fd80150996450c1738155029a0212006c0ef150201a45cc815d001905f614e86690b560ebc16683270e223334187415d8aee287a077c5c500be2f1450f811709960052034c06917bd02062bb891880d301c417d866500e201a45ed864717ba03bc2b68a1e80d301a403883510ac606d2034c15d143e05f42b68b67010201a42e181b6810317040db406994fa01a45948add191a1c442cf807100f62f0404089930946009a0bec15d00e2158c17d868682bb0574077c5c10cd219943308707143e01c403d85ab00be2b7c5408bc50c320a7c49c80ee82bb01a45ed8adf0d022cb2034c15d0b8621445ed866900e21714439856305ee01ec24786650b56017c0be81bf178601a45e841bf80e221cc2b1882d16d206d648c8ade82fb06d4038415d943e01c4416813397be2b7c5b485cd150103be2518bd480e32f8430a805f003603bc0e480710ebe21f43df807516ad01c65f0807101de04cc5ed84a502f904ce02f84df00ea05243df40ef82ba2f840388adf00362f7c077810f17320b4c03a87bf0f8a1f2450f870d263a1cdc1548871263e04d409940ef9b262cb403a87bf0e1a03bc18b415d932e0266266801480e306fc0ae80710e8a266c2b4407181322f6c0ae81bf17c2006c0e5899b005a01c402a81ef19aa18044b141cb97c2006c04c8bdb037e1aac1ed810100aa33520aec09917b606fc5f081cb00ea1efc3e0870d039a0574355894b07b5057632d8615004e073c02c815c839f1ca45b141cd837e166458241cb97c2006c5968d9315bd06fe5f081cb0036185402f882b0ebe06fa0e5c09917b62f8430a805f0392261459580750f7e1c343af87b5022604040cf41c98036185402f85ad00ee06fe43787bf0c3e01d459640998fea2f8203fc59300fd018e3af86590ca2018c58740618f7e1c343e086150132207403041a794da1ca441b419b8ca60ef20c5c95f0d4225fa0afc1bf1d3d05160fa90148233194c48140e784d2072a06dc321031635b2064c0010b2502a62db8086813f29b464088f0813332343948b12809b0fc460a804d023102560af89aa811b1c3432a8729126901e60ae8b0480d3069c152406380a2021a02cc65307ed01364da835c802f16e4118400f88da1a2a000c62b001e013412582010c5e005c2e0806300ea1efc386800105a204041ed8017802e003c026824b000201d40288b010f8a1a342dc80870f1a218414f87f6809b003c32b85150c560b0c309804d01e600d4300404d80020144026805909e6) (q (ReplayFast.packedGroup 6 0x2b92031c01b0759013e67488d6804718bc023810f000619cc034802300fe013c2e180750f7e1854046806305be25ea03fc5c30c5e19cc08780750f7e1c343e08615002a1f3402c80788047008c2d68bb68047011c2d68c3b021e01d43e48737004621c4034807f0366244203fc5b70b5a266c6014069838205e403f810e808f011c034407f80ea1f14346885280d3008c00a82ad00d213cc49e80850b6e01fc3ed8ab880ff16dc03f40859672300c30f86f480d3000c00a802300ea1efc3cd800100d2021458782cb1619021600a85b7055a132c03fc01b06ad01a603a87bf0f361c346018aeb17fe1ca409a87a916e60aa41168405173d0146095800c808f000c002804f0059000e02380550006304c30e89531889011e0118003188a13cc028810316a635f43df8771000a000c0238bfc80a3000c2798c35002a132462285ad0305011e0348c128047014401184ed008e009c00d86151102292c4ed89410b66247c3f087bf0c3e01d44fd40519496014401680750f8a1a34023807f00b600343cf8a4880a3292c00d80230c2a001402a86370f7e28ac2678076808f01fc02889ef008e008c00d86370f7e1f1c66a870d0ee21e0c00a87291262051c4ff405193de011c01184ed092e124c00680050036203c04380050b6e2882023c87f008e27bc011802d00ea1efc386872913fa133c05440478c5e00140234023804601fc028804f800a18bc027405180a2008c03a87bf0c2a021453f89e2810b01fc01180750f7e1c343e08615059a0b442fa81010696289440b9333094a04b400a89cd0231014602889408047008c028c4f31479008e4f78023000a0142011c00d0afa008a03fc00314890146028885901da24ba028c9e310b227d2011cd9313f5000e30a800309be01d43e080230029000e26f80750f7e1e2c2b980031136300a001c07f012e0c6c32b80050b8a137c00180b3013a0312001c08509be01d43df807f000604cc2af400380fe025c18d84df01e6021403a87bf0b8a000c2af81011a2e11dc3ad846f01360602001c07f0b8a025c32b831b09be0b0c079800500a2147c317827f0b2e026c1208247000611c409184b1001a111c0928d77013d03162e282c30636195c059825f062a26dc37989b908ed02ce211843518fe1fb4619409f8b1a067204bc4df00a2021402a8d1902ca2ea2001cd030005023e3728a26810b137c03a87bf0f16053a03fc1a909be0bd40d484df0a3e18bc02881f5202a1654002844c80db04c400a405789e60c8432b86610cbe005402b806d068609dc0e380d906e60ddc95a823f0bfa4a9c0c281210f3101b60e387d70642015c0e3807f013a1824279806d17e21e9a036d26300da04bc36782fb01ce236203fc6610cae34b4685818680af0c840e3807f0cbe071c32b84f30642056c1a380d906e64ad48e680db0bfa027413192a7010a1adc0c686c10d761b3c36592b1249a015c2ea8486810b071c32b83210cbe0dcc06c837702424c0c0c2407f84d2023c0c3406d99ba090a034c015102a1e2202fc5c306360b0c0f78241166210144e1405b81e60b0c32b8084809f03240884047805a000403f401180fe001622780110df60044253807b0e4611b430884631b420db4002810d008e23d4457804f110a36641d38734809f016c00a86530202208c0278887102a25dc30c8806809f016c2708015009e1384809405b802a194c4b384c919961f64062885a809f0cfc329804f218620d40aa404f91da0cfc8618f9f0026246c501814102d9011e0088da1094e1c8c23686110c1a180c09080470c8a0ccc333804f1372221441d80b2809f004425387230c06011c32286651a06368408e807b09c2001402d40478022368408e84a700f61384080836d000a158c31f84511142011c681804f05be016e19f8823035e0d82027c0111b42335c6cc404789c2005432985ab0b8a07d40aa8887161e32144898fba8023113c43f8011002a00143ce8101009e16ac2e0804713622c24329877b0cba1ddc38a82d1160a257c55f8d5715e5011e00a8653008d013e3ce8101089e0044002805f00b6013c66d84b500361bda027c05f002a132402d879d009e040432980050036364c03680dd14c1016e02f879d089e2c1443f8ccb0c2a0434027873507e612a42388463002a221c02d85b90389017e588887f089e26c43ce810d009e1cd41f984a908e2118c080801500be1dcc260405f889e2362027cd0306b61464254847108c61e74080844f10fe004400a8653000a013c26f8c6f00aa006c3ec8b530526229c536404f961200543298191136231344ee8c470a1e4524021cb11057e2e42008c87f089e00543298005002216ac2e08043008f137c02a801b0fb202c2021c9b1000a00442e085ab002a194c25484711612118c3ab8c47162230646268b590a1e1dba008c0150ca6340c02189b111b20044254879d021a0d6c238896b08c61cd41f984c10eee2de4584877a8087001463784df0c2a340c00a865300aa006c31887c100221f643ce835b12d6333c3ab40118952047a002c4a908e2180c3ce810d10fe047c00281f508a211243478c7f0ea21c6400882f505da47d43e58809056a00840af805f10923214423400580d2011c2548b030b8a1d6c04b80831a0620c443f879d020e11c4308888502ae047c08681010892113c20f8375000a) (ReplayFast.packedGroup 6 0x170c00d85c1005a005c0ba8031099e2c145c185cd01090066003803f000a17140fa8018807f048c043801b0002041c08b4031811a015a00cc2f502f1001e00a82f5000e0064076815d09c2025c030802d07f232dc86d4019800e002427b8456800f002431580050032232403b820b0062001c60f846d022a0924157845e80630bd400280c322ba00540ae90d321960034724401f9c8e432400690d0803300142ca84e300320bd40a24019800a100c07d84e30002321401640098032010c004801f000a1a5c07880410062010c00c8009003e001465b800e8063010c00c8009003e170c0188d2b07c62c0a018c0190086002400f80f10bae022a00fc5930222115a00cc043010600642b18021003e12840a582d503f611b433481310242076a00fc019008603c42eb809b0889006607885d70062020c0218019007e007c002814b00960daa00fc0050082001400f800f01f2028a01fc3df01050066018808300320f7c01f40198106001402191cb0a5600b4073809b130e0b540608829071a180c308801502ea00643b188628137472c041808b800a010600a802d081e0574270912107f201e201fc023024a010c01685110106001408c803f0b4e1e6c3d28ead0bce00b40928083000a046404e8d332036105c15c403f9d5a147c126901b20424034020837b258631640ad873b244e12a481287dd09d6409a018c083000a0464021812501ce175c0788dc5006200fc298810901f60c2a018c02d0a2200148e5808b21763164212825d081600c404d812d02ea151c202809e81170014045840b013a35fc018409d800a04b414f809c8117001405e80c7233642246bf83cf00623b54126809c810704942c980ef0106175c07890288107049407785930086472c1e0811108ae021c0458143010602a2045c9871e1243549b88121006e088a041c0430b2604940778111010e115c4c3802302320a7c16887110b3e096c041873101160062021c58f02be28fc09280010a1a010c00d808703d616d43c887150e5201d402d813e8087000428681f5021e006c698852313321e4407d871502c6010c16640c189420014304817708e6103c08d80e0802f008c00b8074812b151467d4077812a115a02dc82d00ee20b4060805b01b605a400d840517f204ec07d865704ca1cac00a815d02dd0306202833905ea070a03bc01b025605f430c80fb005a039c2d683890f1e01dc202822d010e05cc5d1862b0182000203bc619025603ec014807702c22abc0004161825603ec0738117010d01de01680770f2a0584092417d82fa04ac050c0e7000202843c2802d0a1e07ac043417d803600b42d680e70256016403f80d90b8603ec30c838902fa19743cb82c3006a016c30081250f5208b41228c2500c505f6095801b01f600a40738ca6814303ec050417b857a00a2056c02d01ce02b2097c02f058e467c0ef89b702a5022e0458ca08127344c0498157025d05e62718595202905ce09281730059018604d823100c105d604e805701361734030417381e20ae20b7c6530c321974225819a827f00a409f808682db142c4a284ea82d313cc0b14165827a0c120b1c12b004d04de2328068825713cc4cd887f08ad0306202805b0c79006608c80fb025500260af81630b8607ec060815f0b86006495384f302ca21ac0b183ed026e0024395416582c6057c2e1831f116218e2060c0c102be18e40b1c1250b2603bc0af85c301e2175c6e3872a82bf0494000898702bd058644a808682bf0f9400d412b82aa04aa045c07900b2022c011415d80c6135c03440978992132c04b415b878e0e72033c3c700cd03161e380c481670f1c05940b1878e02c2006c3cd0019055e1e8800c829f0f5c0064149879200320a3c3d50019050e1d4800c827b1244006405f8b02003201ac03500bd04de28c8216820b0414052408d899e023207dc09900b1001e464851503ee001c0f880fb022504d62ba800c8267426c7cc84bd213d04c61998050825f3fd4751824d200504b600280568003000462340438002010a095c00102dd049e0008190807f000401f41258002312a091c0010a5d046600089f2821f00045bc4107800208ea081c001142903ce0008bd281e3000445240ed800213ba073c0011929037600083fc81b700044ee40d9800224aa064c0011249031600084988167000424e40b18002127a054c00115e5027e0008b36813b0004544409b80022ba204bc00117e902360008a3a810f0004526408580022a6a03fc001177101e60008c0480eb00045c8406980023062031c001187901860008b7080b300044e44057800228a202ac00114b9013e000895e808f0004697402d80023132014c00116b1008e0008aaa80370004588401185522c8a001c29f055229da000c0030052000400a80290006006c02380230c5e004403a87bf0e1a01e43e08615034e016200dc023055a011c450802900ea1efc38680030036015401680b0804700a40b48022805b069c502819e8053008c0238003003618bc016800500d2018402780550c5a32243df870d01e2015c35380290a320424300861280c300b40028069008e006c031802700aa18dc030804e80c701a45c9802d000a011c65789ed00c501a6001802d008e006c278858700aa01a40b084e109524492034c87f0059013e00d8c890f8a1a34587804f19f6))) (q (ReplayFast.packedGroup 6 0x176c65f408d811a084c068c033017a00ac017801d095a032e07a80d0811b02f4019918b01d202f405d802f01d6037c06581a30cce0c8c18d8151011a00a400a80f301de05b4275810b10ca04f407c40cb81be03ac0958129010e036401480cb020e038c04981f502721eb40ab81491c25024e5be91cd0125032e06c802b005e007425680bb006603d40658b7d044a2e84379412f8292053c71c412d9c6e42840ab90a4812f006404b412b805600bc00e84ad013602f401980d91a1207a42ed80d0821f043c014869f020d04a604d802b005e007425680bd0066462c0d0410b89ae0022018c10b003224b2008c0310021049e01889d0803700c400d40178062005a092c03126bd023e018808e800700c400141238062204a055c0310fd500060558000816b02d4000411b8362000208cc03105e102260448000822b05fc000400b80160002089c0310349044601881c0821f00c409440a78062029a084c03119e9041e0188a02820700c497440fd8e3a000207dc0310dd503e6018832881e700c418940f18aca0002077c031123503b601883d281cf00c41ff40e380620eca070c7810001037601888c681b700c410440d980622a8a06bc031062103560188cb481a3240400040cb98f60002064cc5f0001031e018934e81871c2400040c1a32e0002059d175000102be0188324815b193400040a98c8a0002051c63f000102863368000813f18ec000409d8c52000204dc627000102662538000812f00c44a8409580620cfa046c0310679022e0188ad0810f161400040858b120002041c58b00010206321800080ff192c000407b8c92000203cc031176901d6320800080e700c44b9406d85f20002034c36d0001019e03384dd0165018e0188ba480c300c44e1405b859209046524039806207d400281c10566011c74e8f291c1a033401c80670d321da405980b108fe13b433b900880b311c402bc4ab0001010600080410df62502020c03100aa276c4f786191426010451e80150ca605c202aca4b0b5a220451789ef0c32010451e8055145603f43bb85e1002901560188a2f13de18640208a3d142600144cd813d0e4a2502027c03103ea07041598d20808f00c40fa81c10566401a020c04f148a011c51585bb008227ba027c00106da0004336804b001629240778a2f0c42050c52587050a220252025c4a30001011e06b8a45000a04d400089ef1a8227ec3408a4a80830004336871913f6261c30c87d1234201b2004c0010df6002201dc6fb000100260188001175e303c255803b008228f415480090b0a30dc1c38143000200c42558c5122ba4d3c3e1400982220022020c031175e2c144de8c35147a1ccc388819310e2059c168403b808200ec51e4041947a000434684ab0552032c08f8bf68077017c154868d0fbe17aa00cc03115a2000401d804109562bd44f7801900be2c14336800b1616185c2da809913e2286a020c00100620db41978b0515a227bc0208b0a807700c40008ad115ea011c585836d00762c1426881b3027a13ec3c3873710e227ba01dc00100622c3401d8ad0808f00040188b0d15a2011c0d98b050077350455c89ef00762c3a023c03115a2005432984cd015e27ba021c0010956341c08e800680330aa400c40418b6a15dc241403f857e0af458e403183560002016c63508ad00a6014802d1ca2053c87a402d8292003472a4029a1de393c0ab90ea804738cc0a7908a80370f4c2b38a02802f0acc0e0900a801f000403d81d112750026000836d08ad001e000866d1ac205b2000c00f00c6000401180fb002e001c0be805900ea006c25289bb00f216dc003801702fa041c30c800908c60054420802c804704ac00b400f802e04ac00b8001000e003c00280790a3205f403f80d900b2006c30081070c3211c42478876801f03ec2768001002e008c03c81f7183e044c300810108e2123c0168651001e0fcc00a84b7006202a2011c007002e05f403f806900b2041c09e801b0c3221da00cc13d06c5005e00c801501ba005c01f8023054600a4329807902d2208402c403f8052194c003816901f600fc02a804107121a3408185ea807f00a401f888900830014000856301de3624092403f8e6605a407d80010ca61d7430c804f0fc606cc06b8b04805301d4011801b0e521c442cf82a304aa00b2000c029003600040168081010d00a6050816900e90066003807e80130afc3ff4007802a0064003800909e603ec016801b0ce2261c0648059010e01d404080730002038c03c4019800e0024016801b130e195c06880010a1e224c04340098012006c06e80fb0ca6001c4c38154801313cc003c0690032002400a815d000e041c00d80630c3204f42648165066a04ec0a080dd01aa016200cc00700e900260028015000e011c016809702ba041c00d86190f9e01e48d183f9184201a2003c00700120c6400c801b005200fc00a80e7005a18640b180fb024e0104464800101b6143c0bd8137229101060ae80e7005a00140b180fb025e003c00080db015a32140a3833501e5003e00285c5065a0f6c03b800f096100fe0b180e7005a006c07d8c6d1a2e0404018c5ad02a900a602380e7005a006c30c816301f61f3c8d1806900f200540ae87888033058c07d80070036008c01480e702b1005e30c801a800f0024315800700b60802003c0070032) (q (ReplayFast.packedGroup 6 0x40118037001613b404a847108f2182430880150006138400780f3027a135c73a9111001a209488d400f904a00a2005c001002203e4025802b09e6005407780130016002400780ec8027004407c8025003e000402580171a0e013400c885708e205b4063810d017e091c2798095238a086c087816b0192004c057401f802203e4025802c802f004407c804b0002005c054860305a9005e008806901da001404385bb01e6000406180e70c42158c23a8463002a194c1e2803f005500460128017012a0044025804d1a0e006400f40118022303a00bc001018602540088031181e115404c847908ea0fb41ef8005004e1b54279816d103e201410d81030d2e010406280170ece3c6478f8f4f1e7a01bc7ab40418d36206449b4017818a1d943b492430d3223dc6fd804d103e3dc40488fa08023025400880170073001404c803107be19dc1f84031813200b200bc01700ae00b60008023960e02a200bc095006a00dc23884790c121844412801e8023012c04a8025009a006423c8471002a031c016801f00d2113c1c58697009602543d1810109e600c44678653012a008c5c58017099a3244008804080471a8418484cb0972008c8804031812e0aa4018402d809611e400080c3003f000c01440198096000458181148003199c332800101f60022000c00900020d6c00080050cce1994016803b08f2031c40581a280031994010800900720284016801908ae01dc5818001003e117c21d855b0261000e09080028073028c0014037813e000a01ac081000500b603a8002804f047400140258a7e000a010c06d0005005e49882a900e5003e2668653022e0152004c003006e015c0048563001e005c23c81210222009a00bc0030012003c02b806d0dde044c04f84710c222092007c01900d207d4002801700ae00dc0108127200e383405887690d3200ec007900101223eda010c4f300ae00140528069007100260018057001201a401084f301e2041409080388043002403481f5000a005c02b8037024e401c05380b100421da41ad8699003a0064706836b1d3a400406693c480330174001400980ae002458380e08013002400bc03b004a001401681f50032005c02f8040803300ec012802d006e158c6678003000a015c5818479002a04040908653099205542458019128629a4013402d80ae047a012c02500d200b2012c025007600dc542804f09da015c01a8cf1008d00d600181f500da025c00c894d128629a4654894f1a3e02e2012c03b006e009401a806903ea2a1402181010092011c00c892d128629a44ae80451a3e15dc4334049806a01a4027404789da055406a899f029a203a022c01912a9010e02b8478806b0094016c4ed08ad009601d84ed00ae0014012807d106200bc6288152804b000c000800500ae00ec276806d08e211e43088cd718a2158433480d68003001402b800080472ffc2e48c028007015c001401f8cce19945be91cd0249004655c805316a5000e0638011013602cc042807b0142000a008c041002201e400f82a921220094846841b004500960a4908a803f007c0088b0d00f20104041814d1881007e0088079161a01040608003029a01a462040138a321642008c011003e19e40888ffc802301040098207004a01fc04e8011019d009601283ed0082004c103800301fa2d040088143070e4232012c5d7008208741818013040e009401683df004500b60208011013a03f403d866507be00b2012c01300d601942a187e8803f19ec10d8679013a15fc03d400388ae007c0018701004a239c3d381492196422c072847d08be046421a80f6804b007c1968003218a051c0dd867f003a20c2000c0b7000220c200fc01f000635dc01a401f813601ec3328077006a000e001809b016601ec042866519fa01dc00f4003818e010400180250086039410e40258cf24042001c0410092000c362901121c623b4041809d00f619940234003804a012433d80412122000c21f82750afe011433f80ac809342440208013043a404411080490cfe438a021c21d03724042012c5d700b6434401290e500a2438c02180470cca01ec04e821a808f011c03d809d11da4042021c0830286010a023c667008e19e4030405b80a2438c21b83c306ea020c27c901080a3158c03f809d00a2175c87285390a764344009821906e9014608490910bc6175c872402d886e0e8c016404d8142142a021c5c9182d00d601a8e43029e431201ac14902ae3902015ca47011500060728000804f04b4097808901690006026803300560074013805b01d202ec01a8001032a19940b64035806a03a405d808d015500d6021859100a1009e02880430b22013406c8035009a02f405d84eb0126009c055c11f08ad024e0508d7280a3010c0198050809b010c06580bd0bba03ac06d8033077e02ec08d821b012613a402681070156088a065c0e90176023422b80430b2202f42e08033243200b2044c00d0111024e05d80e9011b02840b6408782462ce2021c04303ce0342021c08d00861714094808703ea023402185c5019647d409480dd01ea00ac017801d095a0b140f6855101be024c07180288197023407a8669005600bc00e84ad017a00cc164830f03ca032a021c09b011a199403d804308ad03d606d809b011a00cc00e8661005600bc25680bd0592184c8c580d9017a) (ReplayFast.packedGroup 3 0x590006000430180570151000e0028003000e0024047835b003a00bc01982c70482065c198803b02a5001e00580350012000c00080251172001a005c0090006000445c8456800b000c32b800100e20022001c021004a002c98b80030132001400584ed012a0034007802d08ea031c33a801508da03fc26b840f00c604ca007c00d001603cc26b8014801b00543298003000a000406180690016025400680f301da039c04384650c4216ec015801b007e0f12006c09909da440c7e5800d1cae034c878803d0072019a006c09900020fb4011400380ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37790 : (runProg 6 (evenMask 217) (s37790,get4 s37790 0) p37790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h18 h28 h30 h40 h56 h63 h64 h75 h76 h84 h87 h90 h98 h104 h106 h107 h109 h110 h117 h120 h127
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s37790 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4118 u63 63) u127 127),(R (R Z7514 u18 18) u98 98),(R u1 Z4 1)⟩,⟨Z919,(R Z5113 u84 84),Z919,Z919⟩,⟨Z1894,(R Z5748 u117 117),Z1894,Z1894⟩,⟨(R u121 Z2955 121),Z6778,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4346,Z7674,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5257 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z6008,Z2198,Z2198⟩,⟨Z3323,Z6895,Z3323,Z3323⟩⟩,⟨⟨Z440,Z4668,Z7786,Z440⟩,⟨Z1459,(R (R Z5399 u90 90) u117 117),Z1459,Z1459⟩,⟨(R u104 Z2488 104),Z6300,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3531,(R Z7149 u98 98),Z3531,Z3531⟩⟩,⟨⟨Z695,(R (R Z4978 u63 63) u127 127),Z695,Z695⟩,⟨(R u1 Z1677 1),(R Z5568 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u56 Z2685 56),Z6532,(R u56 Z2685 56),(R u56 Z2685 56)⟩,⟨Z3760,Z7320,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4166 u84 84),(R Z7551 u18 18),(R u65 Z24 65)⟩,⟨Z977,(R (R Z5139 u84 84) u107 107),Z977,Z977⟩,⟨(R u104 Z1966 104),(R Z5821 u109 109),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3032 57),Z6809,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z295,Z4400,(R Z7705 u98 98),Z295⟩,⟨Z1196,Z5301,Z1196,Z1196⟩,⟨(R u106 Z2279 106),Z6095,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3373,(R Z6950 u18 18),Z3373,Z3373⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z4719 u63 63) u117 117) u127 127),Z7841,(R u76 Z586 76)⟩,⟨(R u126 Z1542 126),Z5432,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2581,(R Z6359 u18 18),Z2581,Z2581⟩,⟨Z3594,(R Z7195 u75 75),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z725 7),(R Z5008 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1765,(R Z5618 u107 107),Z1765,Z1765⟩,⟨Z2735,Z6588,Z2735,Z2735⟩,⟨Z3823,(R Z7362 u98 98),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4218 u107 107),(R Z7590 u28 28),(R u1 Z42 1)⟩,⟨Z1054,(R (R Z5179 u84 84) u117 117),Z1054,Z1054⟩,⟨(R u71 Z2019 71),(R (R Z5856 u63 63) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3116,(R (R Z6840 u28 28) u98 98),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z326 71),Z4496,(R Z7737 u28 28),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2316,(R Z6184 u75 75),Z2316,Z2316⟩,⟨Z3425,Z7005,Z3425,Z3425⟩⟩,⟨⟨Z609,(R (R (R Z4920 u63 63) u84 84) u127 127),Z609,Z609⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R (R Z5480 u63 63) u107 107) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2631,(R Z6420 u98 98),Z2631,Z2631⟩,⟨Z3642,(R Z7242 u75 75),Z3642,Z3642⟩⟩,⟨⟨Z788,(R (R Z5046 u63 63) u127 127),Z788,Z788⟩,⟨(R Z1815 u107 107),Z5658,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2815 126),Z6700,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3860,Z7428,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z141,(R Z4290 u90 90),Z7614,Z141⟩,⟨Z1106,(R Z5213 u107 107),Z1106,Z1106⟩,⟨(R (R u104 Z2082 104) u120 120),(R Z5964 u75 75),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u126 Z3197 126),(R Z6861 u98 98),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4602 u107 107),(R Z7763 u28 28),(R u71 Z365 71)⟩,⟨Z1361,(R (R Z5365 u90 90) u109 109),Z1361,Z1361⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6245,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3472,Z7059,Z3472,Z3472⟩⟩,⟨⟨Z657,(R (R (R Z4951 u63 63) u90 90) u127 127),Z657,Z657⟩,⟨Z1644,(R (R Z5520 u63 63) u127 127),Z1644,Z1644⟩,⟨Z2665,Z6471,Z2665,Z2665⟩,⟨Z3716,(R Z7275 u75 75),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5076 u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1851 104),(R (R Z5707 u63 63) u127 127),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u56 Z2882 56),Z6744,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨(R Z4050 u84 84),(R Z7490 u18 18),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4126 u84 84) u90 90),(R Z7519 u18 18),(R u1 Z10 1)⟩,⟨Z938,(R (R Z5119 u84 84) u109 109),Z938,Z938⟩,⟨(R Z1919 u109 109),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2959 121),(R Z6793 u18 18),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z265,(R Z4354 u117 117),Z7687,Z265⟩,⟨(R u7 Z1141 7),Z5266,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,(R Z6036 u75 75),Z2207,Z2207⟩,⟨Z3328,(R Z6911 u75 75),Z3328,Z3328⟩⟩,⟨⟨(R u106 Z473 106),Z4674,(R Z7799 u98 98),(R u106 Z473 106)⟩,⟨(R Z1470 u30 30),(R Z5406 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u104 Z2500 104),Z6316,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3548,Z7156,Z3548,Z3548⟩⟩,⟨⟨(R Z703 u110 110),Z4984,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1701 65),(R Z5577 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2700,(R Z6544 u28 28),Z2700,Z2700⟩,⟨Z3775,Z7326,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4172 u84 84),(R Z7566 u18 18),(R u65 Z28 65)⟩,⟨(R (R Z994 u18 18) u28 28),(R Z5146 u84 84),(R (R Z994 u18 18) u28 28),(R (R Z994 u18 18) u28 28)⟩,⟨(R u7 Z1992 7),(R (R (R Z5827 u63 63) u109 109) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),(R Z6819 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4419 u63 63) u127 127),Z7714,(R u7 Z302 7)⟩,⟨(R u56 Z1200 56),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u106 (R u76 Z2283 76) 106),Z6112,(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,⟨Z3382,(R Z6956 u18 18),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4731 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1554,Z5449,Z1554,Z1554⟩,⟨Z2590,(R (R Z6372 u18 18) u98 98),Z2590,Z2590⟩,⟨Z3610,(R (R Z7204 u18 18) u75 75),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5025 u107 107) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1773,(R (R Z5628 u109 109) u117 117),Z1773,Z1773⟩,⟨Z2744,(R Z6604 u98 98),Z2744,Z2744⟩,⟨Z3829,(R Z7371 u98 98),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4240 u117 117),(R Z7595 u28 28),(R u65 Z64 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R u104 Z2057 104),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R Z3120 u122 122),(R Z6845 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4524 u109 109),(R (R Z7744 u28 28) u98 98),(R (R u71 Z333 71) u87 87)⟩,⟨(R u121 Z1280 121),(R (R Z5344 u90 90) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2351 62),(R Z6200 u75 75),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3441,Z7016,Z3441,Z3441⟩⟩,⟨⟨Z621,Z4930,Z621,Z621⟩,⟨Z1614,(R (R Z5484 u109 109) u117 117),Z1614,Z1614⟩,⟨Z2643,Z6428,Z2643,Z2643⟩,⟨Z3649,(R (R Z7251 u28 28) u75 75),Z3649,Z3649⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5056 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1820,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1820,Z1820⟩,⟨(R u56 Z2826 56),(R Z6714 u75 75),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3864,Z7457,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z164,(R (R (R Z4309 u63 63) u90 90) u127 127),Z7620,Z164⟩,⟨Z1114,Z5224,Z1114,Z1114⟩,⟨(R u57 Z2100 57),Z5977,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3208 126),Z6867,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z7768 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1388 u75 75),(R Z5371 u90 90),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6260,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3503,Z7076,Z3503,Z3503⟩⟩,⟨⟨Z667,Z4959,Z667,Z667⟩,⟨Z1651,(R (R Z5531 u63 63) u127 127),Z1651,Z1651⟩,⟨(R u56 Z2671 56),Z6488,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3729,(R Z7287 u75 75),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5082 u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1861 104),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z6755 u75 75),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨(R Z4060 u90 90),(R Z7495 u18 18),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4136 u84 84),(R (R Z7527 u18 18) u28 28),(R u1 Z16 1)⟩,⟨Z943,(R Z5125 u84 84),Z943,Z943⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5803 u107 107) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2963 121),(R Z6797 u18 18),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z270,(R (R Z4366 u63 63) u127 127),(R Z7693 u28 28),Z270⟩,⟨(R u7 Z1148 7),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2247,Z6052,Z2247,Z2247⟩,⟨Z3341,(R Z6922 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z514 u12 12),(R Z4696 u117 117),(R Z7812 u98 98),(R Z514 u12 12)⟩,⟨Z1496,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1496,Z1496⟩,⟨(R u57 Z2518 57),Z6327,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,(R (R Z7174 u18 18) u75 75),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),Z4995,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1713,(R (R Z5586 u63 63) u127 127),Z1713,Z1713⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6560 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3783,(R Z7333 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4186 u63 63) u84 84) u127 127),Z7575,(R u65 Z32 65)⟩,⟨Z1028,(R (R Z5165 u84 84) u109 109),Z1028,Z1028⟩,⟨(R u7 Z1997 7),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3092 u64 64),Z6826,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4453 u117 117),Z7720,(R u7 Z309 7)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5316 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u76 Z2287 76),Z6128,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3388,Z6965,Z3388,Z3388⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R Z4907 u84 84),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨Z1574,(R Z5456 u109 109),Z1574,Z1574⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z6395 u18 18),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,⟨Z3616,(R Z7218 u75 75),Z3616,Z3616⟩⟩,⟨⟨Z758,(R Z5034 u109 109),Z758,Z758⟩,⟨Z1787,Z5641,Z1787,Z1787⟩,⟨(R u62 Z2780 62),Z6640,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3835,Z7392,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z88,(R Z4254 u90 90),Z7601,Z88⟩,⟨Z1086,(R Z5194 u90 90),Z1086,Z1086⟩,⟨(R u104 Z2069 104),Z5906,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6849,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4548,(R Z7750 u28 28),(R u7 Z337 7)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,⟨(R u62 Z2364 62),(R Z6211 u75 75),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3447,Z7026,Z3447,Z3447⟩⟩,⟨⟨Z646,(R Z4939 u90 90),Z646,Z646⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5495 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2649,Z6445,Z2649,Z2649⟩,⟨Z3665,(R Z7259 u75 75),Z3665,Z3665⟩⟩,⟨⟨Z808,(R Z5066 u84 84),Z808,Z808⟩,⟨Z1827,(R Z5689 u117 117),Z1827,Z1827⟩,⟨(R u56 Z2832 56),Z6724,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3874,(R Z7464 u98 98),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z194,Z4316,Z7634,Z194⟩,⟨Z1119,(R Z5239 u109 109),Z1119,Z1119⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R Z5991 u28 28),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,⟨(R u126 Z3306 126),Z6872,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4632 u109 109),(R Z7773 u98 98),(R u1 Z392 1)⟩,⟨(R Z1392 u75 75),(R (R Z5384 u90 90) u107 107),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2461,Z6271,Z2461,Z2461⟩,⟨Z3517,Z7101,Z3517,Z3517⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4965 u63 63) u127 127),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1655,Z5540,Z1655,Z1655⟩,⟨Z2676,(R Z6504 u98 98),Z2676,Z2676⟩,⟨Z3735,Z7298,Z3735,Z3735⟩⟩,⟨⟨Z909,(R Z5088 u84 84),Z909,Z909⟩,⟨(R Z1868 u98 98),Z5732,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u57 Z2941 57),(R Z6760 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4076,(R (R Z7502 u18 18) u28 28),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4154 u84 84) u107 107),(R (R Z7540 u18 18) u98 98),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),(R Z5132 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1945 u40 40),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6802 u18 18),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z291,Z4380,Z7698,Z291⟩,⟨Z1187,(R Z5294 u117 117),Z1187,Z1187⟩,⟨(R Z2263 u42 42),Z6068,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3355,Z6937,Z3355,Z3355⟩⟩,⟨⟨Z519,(R (R Z4708 u63 63) u127 127),Z7821,Z519⟩,⟨(R u126 Z1530 126),Z5426,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),Z6348,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,(R Z7179 u75 75),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z719 7),(R Z5003 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1734 u42 42),(R (R Z5597 u63 63) u127 127),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2723,Z6576,Z2723,Z2723⟩,⟨Z3801,Z7344,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4196,Z7581,(R u1 Z36 1)⟩,⟨Z1044,(R Z5172 u84 84),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5848 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3105,Z6832,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4468 u63 63) u127 127),Z7728,(R u71 Z319 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5326 u63 63) u90 90) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2304,Z6168,Z2304,Z2304⟩,⟨Z3415,Z6986,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z4913 u84 84) u109 109),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1580,(R (R Z5463 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2619,Z6407,Z2619,Z2619⟩,⟨Z3620,(R (R Z7228 u28 28) u75 75),Z3620,Z3620⟩⟩,⟨⟨Z782,(R Z5038 u117 117),Z782,Z782⟩,⟨Z1797,(R (R Z5652 u63 63) u127 127),Z1797,Z1797⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6660,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3841,(R Z7405 u18 18),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4270 u90 90),(R Z7605 u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1101 u18 18) u30 30),(R (R Z5200 u90 90) u109 109),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u104 Z2078 104),Z5942,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u62 Z3181 62),(R Z6856 u98 98),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4594 u107 107),(R Z7755 u28 28),(R u71 Z361 71)⟩,⟨Z1355,(R Z5356 u90 90),Z1355,Z1355⟩,⟨Z2403,(R Z6232 u75 75),Z2403,Z2403⟩,⟨Z3458,(R Z7038 u75 75),Z3458,Z3458⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4944 u90 90) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1638,(R (R Z5508 u63 63) u127 127),Z1638,Z1638⟩,⟨Z2661,Z6460,Z2661,Z2661⟩,⟨Z3672,(R (R Z7265 u75 75) u98 98),Z3672,Z3672⟩⟩,⟨⟨(R u1 Z827 1),(R Z5071 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1834,Z5696,Z1834,Z1834⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6738 u28 28),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,⟨Z3878,Z7476,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4334 u107 107),Z7654,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,Z5245,Z1125,Z1125⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),Z6001,(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,⟨Z3319,Z6882,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4645 u63 63) u109 109) u127 127),Z7780,(R u65 Z418 65)⟩,⟨(R u76 Z1430 76),(R (R Z5391 u90 90) u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6284,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3524,(R Z7131 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z683,(R Z4971 u109 109),Z683,Z683⟩,⟨Z1659,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1659,Z1659⟩,⟨Z2681,Z6512,Z2681,Z2681⟩,⟨Z3741,(R Z7309 u18 18),Z3741,Z3741⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5098 u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1879,(R Z5739 u117 117),Z1879,Z1879⟩,⟨(R u57 Z2946 57),Z6768,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4100,(R Z7508 u18 18),Z4100,Z4100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4119 u63 63) u127 127),(R Z7515 u18 18),(R u1 Z5 1)⟩,⟨Z922,(R (R (R Z5114 u63 63) u84 84) u127 127),Z922,Z922⟩,⟨Z1895,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1895,Z1895⟩,⟨(R u121 Z2956 121),(R Z6779 u18 18),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,Z4348,Z7675,Z247⟩,⟨(R u7 Z1135 7),(R Z5260 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2200,Z6020,Z2200,Z2200⟩,⟨Z3324,(R Z6901 u75 75),Z3324,Z3324⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4670 u63 63) u127 127),Z7791,(R Z461 u12 12)⟩,⟨Z1461,(R Z5401 u90 90),Z1461,Z1461⟩,⟨(R u104 Z2489 104),Z6304,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3534,Z7152,Z3534,Z3534⟩⟩,⟨⟨(R Z700 u110 110),Z4980,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u1 Z1678 1),(R (R Z5571 u63 63) u127 127),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2686,(R Z6536 u28 28),Z2686,Z2686⟩,⟨Z3762,(R Z7322 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4168 u84 84),(R Z7554 u18 18),(R u65 Z25 65)⟩,⟨Z980,(R (R Z5140 u84 84) u109 109),Z980,Z980⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R (R Z5822 u63 63) u109 109) u127 127),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R u57 Z3033 57),Z6811,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z296,(R Z4408 u117 117),(R Z7706 u98 98),Z296⟩,⟨(R u56 Z1197 56),(R (R Z5302 u63 63) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u106 Z2280 106),Z6100,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3375,(R Z6952 u18 18),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R Z4720 u63 63) u117 117) u127 127),Z7842,(R u76 Z587 76)⟩,⟨(R u126 Z1546 126),(R (R Z5442 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2582 u18 18),(R Z6360 u18 18),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3596,(R Z7196 u75 75),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5011 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1766,(R (R Z5621 u107 107) u117 117),Z1766,Z1766⟩,⟨Z2738,Z6592,Z2738,Z2738⟩,⟨Z3826,Z7364,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4224 u109 109),(R Z7591 u28 28),(R u1 Z44 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5181 u84 84),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u71 Z2021 71),(R Z5858 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3117,(R Z6841 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z327 71),(R Z4500 u117 117),(R Z7738 u28 28),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),(R Z5340 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2318,(R Z6188 u75 75),Z2318,Z2318⟩,⟨Z3427,(R Z7009 u98 98),Z3427,Z3427⟩⟩,⟨⟨Z615,(R Z4921 u90 90),Z615,Z615⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5481 u109 109),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2632,Z6424,Z2632,Z2632⟩,⟨Z3644,(R Z7245 u75 75),Z3644,Z3644⟩⟩,⟨⟨(R u76 Z790 76),(R Z5047 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1816 u107 107),(R Z5659 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2816 126),Z6708,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3861,Z7438,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z160,(R Z4296 u90 90),Z7615,Z160⟩,⟨Z1108,(R Z5218 u117 117),Z1108,Z1108⟩,⟨Z2083,Z5968,Z2083,Z2083⟩,⟨(R u126 Z3199 126),Z6863,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4603 u107 107),(R Z7764 u28 28),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),(R Z5366 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6248,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3498,Z7062,Z3498,Z3498⟩⟩,⟨⟨Z659,Z4952,Z659,Z659⟩,⟨Z1646,(R Z5524 u109 109),Z1646,Z1646⟩,⟨Z2666,Z6472,Z2666,Z2666⟩,⟨Z3722,(R Z7279 u75 75),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5077 u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1852,(R (R Z5717 u107 107) u109 109),Z1852,Z1852⟩,⟨(R u56 Z2885 56),Z6745,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨(R Z4052 u84 84),(R (R Z7491 u18 18) u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4128 u84 84) u90 90),(R Z7520 u18 18),(R u1 Z11 1)⟩,⟨Z940,(R Z5120 u84 84),Z940,Z940⟩,⟨(R Z1920 u117 117),(R (R (R (R Z5795 u63 63) u107 107) u109 109) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2960 121),(R Z6794 u18 18),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z267,(R Z4356 u117 117),(R (R Z7689 u28 28) u98 98),Z267⟩,⟨(R u7 Z1143 7),(R (R Z5277 u107 107) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2208,Z6040,Z2208,Z2208⟩,⟨Z3333,(R Z6918 u18 18),Z3333,Z3333⟩⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R Z4680 u117 117),(R Z7801 u98 98),(R u106 (R u76 Z479 76) 106)⟩,⟨(R Z1472 u30 30),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2503 u110 110),(R Z6320 u98 98),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3563,Z7159,Z3563,Z3563⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4990 u63 63) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1703 65),(R (R Z5580 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2706,(R Z6545 u28 28),Z2706,Z2706⟩,⟨Z3776,Z7329,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4176 u84 84) u117 117),(R Z7568 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z996 u18 18) u28 28),(R (R (R Z5147 u63 63) u84 84) u127 127),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R u7 Z1993 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),Z6820,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4420 u63 63) u127 127),Z7715,(R u7 Z304 7)⟩,⟨(R u56 Z1201 56),(R (R Z5312 u63 63) u127 127),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6116 u18 18),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨Z3384,(R Z6957 u18 18),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4732 u63 63) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1555,(R Z5450 u117 117),Z1555,Z1555⟩,⟨Z2599,(R Z6376 u18 18),Z2599,Z2599⟩,⟨Z3611,(R (R Z7209 u18 18) u75 75),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1776,(R (R (R Z5631 u63 63) u109 109) u127 127),Z1776,Z1776⟩,⟨Z2772,(R Z6620 u98 98),Z2772,Z2772⟩,⟨Z3830,Z7377,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4248,(R Z7596 u28 28),(R u65 Z66 65)⟩,⟨Z1076,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1076,Z1076⟩,⟨(R u104 Z2058 104),(R (R Z5868 u63 63) u127 127),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R Z3121 u122 122),(R Z6846 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z334,Z4528,(R (R Z7745 u28 28) u98 98),Z334⟩,⟨(R Z1282 u90 90),(R Z5345 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u62 Z2356 62),(R (R Z6204 u75 75) u98 98),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,Z7023,Z3443,Z3443⟩⟩,⟨⟨Z623,(R Z4933 u117 117),Z623,Z623⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R (R Z5487 u63 63) u109 109) u127 127),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2645,Z6436,Z2645,Z2645⟩,⟨Z3651,(R (R Z7253 u28 28) u75 75),Z3651,Z3651⟩⟩,⟨⟨Z800,(R (R Z5057 u84 84) u90 90),Z800,Z800⟩,⟨Z1821,(R Z5680 u109 109),Z1821,Z1821⟩,⟨(R u56 Z2828 56),(R Z6717 u18 18),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3866,Z7458,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4310 u63 63) u90 90) u127 127),Z7621,(R Z165 u12 12)⟩,⟨Z1115,(R Z5227 u109 109),Z1115,Z1115⟩,⟨(R u57 Z2102 57),Z5980,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6868,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4619 u63 63) u107 107) u127 127),(R Z7769 u98 98),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1389,(R (R (R Z5372 u63 63) u90 90) u127 127),Z1389,Z1389⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6264 u98 98),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3505,(R Z7084 u18 18),Z3505,Z3505⟩⟩,⟨⟨Z670,Z4960,Z670,Z670⟩,⟨Z1652,(R Z5534 u109 109),Z1652,Z1652⟩,⟨(R u56 Z2672 56),Z6492,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3730,(R Z7290 u75 75),Z3730,Z3730⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5083 u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1862 104),(R Z5725 u109 109),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R Z6756 u75 75) u98 98),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z4062,(R Z7497 u18 18),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4142 u84 84),(R (R Z7528 u18 18) u28 28),(R u1 Z17 1)⟩,⟨Z958,(R (R (R Z5126 u63 63) u84 84) u127 127),Z958,Z958⟩,⟨Z1924,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1924,Z1924⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6798 u18 18) u98 98),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z271,(R (R Z4368 u63 63) u127 127),(R Z7694 u28 28),Z271⟩,⟨(R u7 Z1149 7),(R Z5285 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2248,Z6056,Z2248,Z2248⟩,⟨Z3351,Z6923,Z3351,Z3351⟩⟩,⟨⟨(R Z515 u12 12),Z4704,(R Z7813 u98 98),(R Z515 u12 12)⟩,⟨Z1497,Z5420,Z1497,Z1497⟩,⟨(R u57 Z2521 57),Z6328,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3569,(R Z7175 u75 75),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),Z4997,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1724,(R Z5589 u107 107),Z1724,Z1724⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6564 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3784,Z7334,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4188 u63 63) u84 84) u127 127),Z7576,(R u65 Z33 65)⟩,⟨Z1032,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1032,Z1032⟩,⟨(R Z1998 u40 40),(R Z5839 u117 117),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6829 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4464,Z7721,(R u7 Z314 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5318 u90 90) u107 107),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u76 Z2288 76),Z6136,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3390,(R Z6972 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R Z4908 u84 84),(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨(R Z1577 u63 63),Z5457,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z6397 u18 18),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,⟨Z3617,(R Z7220 u75 75),Z3617,Z3617⟩⟩,⟨⟨Z774,(R (R (R Z5035 u63 63) u109 109) u127 127),Z774,Z774⟩,⟨Z1788,(R (R Z5642 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u62 Z2781 62),Z6644,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3837,Z7396,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4256 u90 90),Z7602,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1092,(R Z5195 u90 90),Z1092,Z1092⟩,⟨(R u104 Z2071 104),Z5910,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6850,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4551 u63 63) u127 127),(R Z7751 u28 28),(R u7 Z339 7)⟩,⟨Z1341,(R Z5352 u90 90),Z1341,Z1341⟩,⟨(R u62 Z2368 62),(R Z6212 u75 75),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3451,Z7031,Z3451,Z3451⟩⟩,⟨⟨(R Z647 u109 109),(R Z4940 u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5498 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2656,Z6448,Z2656,Z2656⟩,⟨Z3666,(R Z7261 u75 75),Z3666,Z3666⟩⟩,⟨⟨Z811,(R Z5067 u84 84),Z811,Z811⟩,⟨Z1828,Z5691,Z1828,Z1828⟩,⟨Z2837,Z6725,Z2837,Z2837⟩,⟨Z3875,Z7468,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4319,Z7637,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,Z5240,Z1121,Z1121⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z5992 u28 28),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),Z6873,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4633 u109 109) u117 117),Z7776,(R u1 Z398 1)⟩,⟨(R Z1393 u75 75),(R (R Z5388 u90 90) u107 107),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2467,Z6272,Z2467,Z2467⟩,⟨Z3519,Z7112,Z3519,Z3519⟩⟩,⟨⟨(R Z678 u30 30),Z4966,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1656,(R (R Z5541 u63 63) u127 127),Z1656,Z1656⟩,⟨(R u56 Z2677 56),Z6508,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3737,Z7301,Z3737,Z3737⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5090 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R Z5734 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2942 57),(R Z6761 u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4080,(R Z7503 u18 18),Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4156 u84 84) u107 107),(R (R Z7545 u18 18) u98 98),(R u65 Z21 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5133 u84 84),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z1948 u40 40),(R Z5817 u109 109),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z3020 57),(R Z6804 u18 18),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z292,(R Z4388 u107 107),Z7699,Z292⟩,⟨(R u56 Z1191 56),Z5296,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R (R Z2264 u12 12) u42 42),Z6076,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3357,Z6940,Z3357,Z3357⟩⟩,⟨⟨(R u76 Z583 76),(R Z4716 u117 117),Z7827,(R u76 Z583 76)⟩,⟨(R u126 Z1535 126),(R Z5427 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2547 121),(R Z6352 u18 18),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3589,(R Z7182 u75 75),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z720 7),(R Z5004 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1735,(R Z5599 u107 107),Z1735,Z1735⟩,⟨Z2729,Z6577,Z2729,Z2729⟩,⟨Z3803,Z7347,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4200,Z7582,(R u1 Z37 1)⟩,⟨Z1046,(R Z5176 u84 84),Z1046,Z1046⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3106,Z6833,Z3106,Z3106⟩⟩,⟨⟨(R u71 Z320 71),Z4472,Z7732,(R u71 Z320 71)⟩,⟨Z1235,(R (R Z5332 u90 90) u109 109),Z1235,Z1235⟩,⟨Z2308,(R Z6172 u75 75),Z2308,Z2308⟩,⟨Z3417,(R Z6995 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z599,(R Z4914 u84 84),Z599,Z599⟩,⟨Z1585,(R (R Z5473 u107 107) u109 109),Z1585,Z1585⟩,⟨Z2620,Z6408,Z2620,Z2620⟩,⟨Z3632,(R Z7232 u75 75),Z3632,Z3632⟩⟩,⟨⟨(R Z783 u12 12),Z5040,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1803,(R Z5654 u107 107),Z1803,Z1803⟩,⟨(R u62 Z2789 62),Z6664,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3854,(R Z7408 u18 18),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4278 u90 90) u107 107),(R Z7606 u98 98),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1102 u18 18) u30 30),(R (R Z5204 u90 90) u117 117),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R (R u104 Z2079 104) u120 120),Z5950,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u62 Z3191 62),(R Z6857 u98 98),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4596 u107 107),(R Z7756 u28 28),(R u71 Z362 71)⟩,⟨Z1358,(R Z5357 u90 90),Z1358,Z1358⟩,⟨Z2412,Z6236,Z2412,Z2412⟩,⟨Z3469,(R Z7047 u75 75),Z3469,Z3469⟩⟩,⟨⟨Z652,(R Z4945 u90 90),Z652,Z652⟩,⟨Z1639,Z5509,Z1639,Z1639⟩,⟨Z2662,(R Z6464 u98 98),Z2662,Z2662⟩,⟨Z3675,(R (R Z7266 u75 75) u98 98),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1838,(R (R Z5697 u63 63) u127 127),Z1838,Z1838⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6740 u98 98),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3879,Z7477,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4336 u107 107),(R Z7661 u98 98),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,(R (R Z5246 u63 63) u127 127),Z1126,Z1126⟩,⟨Z2193,Z6004,Z2193,Z2193⟩,⟨Z3320,(R Z6884 u75 75),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4646 u63 63) u109 109) u127 127),Z7781,(R u65 Z421 65)⟩,⟨(R u76 Z1439 76),(R (R Z5395 u90 90) u109 109),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6288,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3527,Z7139,Z3527,Z3527⟩⟩,⟨⟨Z686,Z4972,Z686,Z686⟩,⟨(R u1 Z1663 1),(R Z5559 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2682,Z6520,Z2682,Z2682⟩,⟨Z3754,(R (R Z7310 u18 18) u28 28),Z3754,Z3754⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5101 u63 63) u84 84) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1885,Z5741,Z1885,Z1885⟩,⟨(R u57 Z2947 57),Z6770,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4104,(R Z7510 u18 18),Z4104,Z4104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4120 u63 63) u127 127),(R Z7516 u18 18),(R u1 Z6 1)⟩,⟨Z924,(R Z5116 u84 84),Z924,Z924⟩,⟨Z1897,(R (R Z5752 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z6782,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z261,Z4350,Z7676,Z261⟩,⟨(R u7 Z1137 7),Z5262,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2202,Z6028,Z2202,Z2202⟩,⟨Z3325,(R Z6902 u75 75),Z3325,Z3325⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4671 u63 63) u127 127),Z7796,(R (R Z462 u12 12) u42 42)⟩,⟨Z1464,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1464,Z1464⟩,⟨(R u104 Z2497 104),Z6308,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3545,Z7154,Z3545,Z3545⟩⟩,⟨⟨(R Z701 u110 110),(R Z4982 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1698 65),Z5575,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2694,(R (R Z6539 u28 28) u98 98),Z2694,Z2694⟩,⟨Z3763,Z7323,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4170 u84 84),(R Z7563 u18 18),(R u65 Z26 65)⟩,⟨Z989,(R Z5141 u84 84),Z989,Z989⟩,⟨Z1977,(R (R Z5824 u109 109) u117 117),Z1977,Z1977⟩,⟨(R u57 Z3034 57),Z6812,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z297,Z4416,(R Z7708 u98 98),Z297⟩,⟨(R u56 Z1198 56),(R (R Z5306 u63 63) u127 127),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R Z6104 u75 75),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨Z3376,(R Z6953 u18 18),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4729 u63 63) u127 127),Z7849,(R u76 Z588 76)⟩,⟨(R Z1547 u90 90),(R Z5445 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2585 u18 18),(R (R Z6364 u18 18) u28 28),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3608,(R (R Z7202 u18 18) u75 75),Z3608,Z3608⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5021 u107 107) u109 109),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1770,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1770,Z1770⟩,⟨Z2740,Z6596,Z2740,Z2740⟩,⟨Z3827,Z7366,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4228,(R Z7593 u28 28),(R u65 Z62 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R (R Z5182 u63 63) u84 84) u127 127),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R u71 Z2022 71),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3118 u122 122),(R Z6842 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z329 71),Z4506,(R (R Z7741 u28 28) u98 98),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R Z5341 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2319,(R Z6192 u75 75),Z2319,Z2319⟩,⟨Z3428,(R Z7010 u98 98),Z3428,Z3428⟩⟩,⟨⟨Z618,Z4926,Z618,Z618⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5482 u109 109),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2634,Z6425,Z2634,Z2634⟩,⟨Z3645,(R (R Z7248 u28 28) u75 75),Z3645,Z3645⟩⟩,⟨⟨(R u76 Z791 76),(R (R Z5050 u63 63) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1817 u107 107),(R (R Z5662 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2818 126),Z6709,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3862,(R Z7447 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4306 u90 90),Z7616,(R Z162 u12 12)⟩,⟨Z1109,(R (R Z5221 u63 63) u127 127),Z1109,Z1109⟩,⟨(R u57 Z2095 57),Z5972,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3201 126),Z6865,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4608 u107 107) u117 117),(R Z7765 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1364 u28 28),(R Z5368 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6252,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3500,Z7070,Z3500,Z3500⟩⟩,⟨⟨Z663,Z4955,Z663,Z663⟩,⟨Z1649,Z5525,Z1649,Z1649⟩,⟨(R u56 Z2667 56),Z6480,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3725,(R Z7280 u75 75),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5080 u84 84) u90 90) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1853,(R Z5718 u107 107),Z1853,Z1853⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6748 u75 75),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z4056,(R Z7492 u18 18),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4130 u84 84),(R Z7521 u18 18),(R u1 Z13 1)⟩,⟨Z941,(R Z5121 u84 84),Z941,Z941⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5798 u107 107) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2961 121),(R Z6795 u18 18),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z268,Z4362,(R Z7690 u28 28),Z268⟩,⟨(R u7 Z1145 7),(R Z5280 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,Z6044,Z2210,Z2210⟩,⟨Z3335,Z6919,Z3335,Z3335⟩⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4686,(R Z7804 u98 98),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1487,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1487,Z1487⟩,⟨(R u57 Z2509 57),Z6324,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3564,Z7161,Z3564,Z3564⟩⟩,⟨⟨Z705,Z4991,Z705,Z705⟩,⟨(R u65 Z1704 65),(R Z5582 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2713 u120 120),(R Z6547 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3778,Z7330,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4182 u84 84),Z7569,(R u65 Z30 65)⟩,⟨Z1023,(R (R Z5159 u84 84) u107 107),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6822,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4434 u107 107),Z7716,(R u7 Z305 7)⟩,⟨Z1203,(R Z5313 u90 90),Z1203,Z1203⟩,⟨Z2285,Z6120,Z2285,Z2285⟩,⟨Z3385,(R Z6958 u18 18),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4905 u84 84) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1564,(R (R Z5453 u63 63) u127 127),Z1564,Z1564⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z6380 u18 18),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,⟨Z3613,(R (R Z7212 u18 18) u75 75),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R Z5030 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1777,Z5632,Z1777,Z1777⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6628 u98 98),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3832,Z7384,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4251 u63 63) u127 127),Z7598,(R u65 Z67 65)⟩,⟨Z1079,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1079,Z1079⟩,⟨(R u104 Z2061 104),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R Z3123 u122 122),(R Z6847 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4530,(R (R Z7746 u28 28) u98 98),(R u7 Z335 7)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R Z5346 u90 90),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨(R u62 Z2358 62),(R Z6208 u75 75),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3445,Z7024,Z3445,Z3445⟩⟩,⟨⟨Z625,(R Z4937 u90 90),Z625,Z625⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5488,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2646,Z6440,Z2646,Z2646⟩,⟨Z3661,(R (R Z7254 u28 28) u75 75),Z3661,Z3661⟩⟩,⟨⟨(R u76 Z801 76),(R Z5062 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1822,(R (R Z5683 u109 109) u117 117),Z1822,Z1822⟩,⟨(R u56 Z2829 56),Z6720,(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3868,(R Z7461 u98 98),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4311 u63 63) u90 90) u127 127),Z7627,(R Z166 u12 12)⟩,⟨Z1116,(R (R Z5234 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5984,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3302 126),Z6870,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z387,(R (R (R Z4620 u63 63) u107 107) u127 127),(R Z7770 u98 98),Z387⟩,⟨(R Z1390 u75 75),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2454,Z6268,Z2454,Z2454⟩,⟨Z3509,(R Z7089 u18 18),Z3509,Z3509⟩⟩,⟨⟨(R Z675 u30 30),Z4961,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1653,Z5535,Z1653,Z1653⟩,⟨(R u56 Z2673 56),(R Z6496 u28 28),(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3732,Z7294,Z3732,Z3732⟩⟩,⟨⟨Z859,(R (R Z5086 u84 84) u90 90),Z859,Z859⟩,⟨(R u104 Z1863 104),(R (R Z5728 u109 109) u117 117),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 Z2938 57),(R Z6757 u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4064,(R Z7499 u18 18),Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4146 u84 84),(R (R Z7529 u18 18) u28 28),(R u1 Z18 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5129 u84 84) u107 107),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1931,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6799 u18 18),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z288,Z4369,(R Z7695 u28 28),Z288⟩,⟨Z1182,(R (R Z5288 u109 109) u117 117),Z1182,Z1182⟩,⟨Z2250,Z6060,Z2250,Z2250⟩,⟨Z3352,Z6926,Z3352,Z3352⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4706 u63 63) u127 127),(R Z7817 u98 98),(R Z517 u12 12)⟩,⟨Z1498,(R Z5423 u109 109),Z1498,Z1498⟩,⟨(R u121 Z2535 121),Z6336,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z7176 u75 75),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R Z4998 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1725,Z5591,Z1725,Z1725⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6568 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3786,Z7337,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4192 u90 90),Z7577,(R u65 Z34 65)⟩,⟨Z1038,(R (R Z5170 u84 84) u109 109),Z1038,Z1038⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z5842 u63 63) u127 127),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6830,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4466 u63 63) u127 127),Z7722,(R u7 Z317 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5319 u90 90) u109 109),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2297,Z6148,Z2297,Z2297⟩,⟨Z3412,Z6976,Z3412,Z3412⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z4910 u84 84),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨(R Z1578 u63 63),(R Z5460 u117 117),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2612 u98 98) u122 122),(R Z6400 u18 18),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,⟨Z3618,(R Z7221 u75 75),Z3618,Z3618⟩⟩,⟨⟨(R Z779 u12 12),Z5036,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1790,(R (R Z5646 u63 63) u127 127),Z1790,Z1790⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6648,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3839,(R Z7398 u18 18),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4260 u90 90),Z7603,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z5197 u90 90),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨(R u104 Z2074 104),Z5918,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6852,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4590 u107 107) u109 109),(R Z7752 u28 28),(R u7 Z340 7)⟩,⟨Z1352,(R (R Z5354 u90 90) u107 107),Z1352,Z1352⟩,⟨Z2401,(R Z6220 u75 75),Z2401,Z2401⟩,⟨Z3454,Z7036,Z3454,Z3454⟩⟩,⟨⟨(R Z649 u109 109),(R Z4941 u90 90),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1633,(R (R Z5502 u63 63) u127 127),Z1633,Z1633⟩,⟨Z2658,Z6452,Z2658,Z2658⟩,⟨Z3668,(R Z7262 u75 75),Z3668,Z3668⟩⟩,⟨⟨(R u1 Z823 1),(R Z5068 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,(R (R Z5692 u63 63) u127 127),Z1832,Z1832⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6731 u75 75),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3876,Z7470,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4322,(R Z7646 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,Z5241,Z1123,Z1123⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),Z5996,(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,⟨Z3317,Z6878,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4636 u109 109) u117 117),Z7778,(R u1 Z401 1)⟩,⟨(R u76 Z1426 76),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6280,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3521,Z7122,Z3521,Z3521⟩⟩,⟨⟨Z679,Z4967,Z679,Z679⟩,⟨Z1657,(R (R Z5551 u107 107) u109 109),Z1657,Z1657⟩,⟨(R u56 Z2678 56),Z6509,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3738,(R Z7307 u18 18),Z3738,Z3738⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5091 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1876,Z5736,Z1876,Z1876⟩,⟨(R u57 Z2944 57),(R Z6765 u18 18),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4092 u109 109),(R Z7505 u18 18),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4158 u84 84) u109 109),(R Z7546 u18 18),(R u65 Z22 65)⟩,⟨(R Z969 u87 87),(R Z5136 u84 84),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u104 Z1953 104),(R Z5818 u109 109),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3021 57),Z6806,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z293,(R Z4392 u109 109),Z7701,Z293⟩,⟨Z1193,(R (R Z5297 u63 63) u127 127),Z1193,Z1193⟩,⟨(R (R Z2266 u12 12) u42 42),Z6080,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3359,(R Z6948 u18 18),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z4717 u63 63) u117 117) u127 127),Z7828,(R u76 Z584 76)⟩,⟨(R u126 Z1536 126),(R (R Z5430 u63 63) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2548 121),(R Z6356 u18 18),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3591,(R Z7185 u75 75),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z722 7),Z5005,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1736 u42 42),(R Z5600 u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2731,Z6579,Z2731,Z2731⟩,⟨Z3805,(R Z7356 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4208,(R Z7588 u28 28),(R u1 Z39 1)⟩,⟨Z1047,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1047,Z1047⟩,⟨(R u71 Z2016 71),(R (R Z5852 u63 63) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3114,Z6835,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z322 71),(R Z4478 u107 107),(R Z7734 u28 28),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),(R Z5335 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R Z6176 u75 75),Z2310,Z2310⟩,⟨Z3422,(R Z6999 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z605,(R Z4915 u84 84),Z605,Z605⟩,⟨(R Z1600 u87 87),(R Z5474 u107 107),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2623,(R Z6412 u28 28),Z2623,Z2623⟩,⟨Z3633,(R Z7239 u75 75),Z3633,Z3633⟩⟩,⟨⟨(R u76 Z785 76),(R (R Z5041 u63 63) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1813 u107 107),(R Z5655 u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2790 62),Z6672,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3858,(R Z7413 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4282 u90 90) u109 109),(R Z7608 u98 98),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5206 u90 90),Z1103,Z1103⟩,⟨(R (R u104 Z2080 104) u120 120),Z5956,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6859 u98 98),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4598 u107 107),(R Z7757 u28 28),(R u71 Z363 71)⟩,⟨Z1359,(R Z5358 u90 90),Z1359,Z1359⟩,⟨(R Z2425 u63 63),(R Z6240 u18 18),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3470,Z7055,Z3470,Z3470⟩⟩,⟨⟨Z653,(R Z4946 u90 90),Z653,Z653⟩,⟨Z1640,(R Z5513 u109 109),Z1640,Z1640⟩,⟨Z2663,Z6468,Z2663,Z2663⟩,⟨Z3682,(R (R Z7268 u75 75) u98 98),Z3682,Z3682⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5074 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1849 104),(R (R Z5701 u63 63) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6741,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨Z3881,Z7483,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4340 u109 109),(R Z7663 u98 98),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,Z5253,Z1127,Z1127⟩,⟨Z2194,Z6005,Z2194,Z2194⟩,⟨Z3321,Z6889,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4647 u63 63) u109 109) u127 127),Z7783,(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R (R Z5396 u63 63) u90 90) u109 109) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u104 Z2485 104),Z6292,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3528,(R Z7146 u98 98),Z3528,Z3528⟩⟩,⟨⟨Z689,(R Z4975 u117 117),Z689,Z689⟩,⟨(R u1 Z1666 1),(R (R Z5562 u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2683 56),Z6524,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3756,(R Z7314 u18 18),Z3756,Z3756⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5104 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1888,(R (R Z5742 u63 63) u127 127),Z1888,Z1888⟩,⟨(R u57 Z2948 57),Z6772,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4108 u117 117),(R (R Z7512 u18 18) u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4124 u84 84),(R Z7518 u18 18),(R u1 Z7 1)⟩,⟨Z926,(R (R Z5118 u84 84) u107 107),Z926,Z926⟩,⟨Z1898,(R (R Z5790 u107 107) u109 109),Z1898,Z1898⟩,⟨(R u121 Z2958 121),Z6787,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z262,Z4352,Z7677,Z262⟩,⟨(R u7 Z1139 7),(R Z5264 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2206,Z6032,Z2206,Z2206⟩,⟨Z3326,(R (R Z6903 u18 18) u75 75),Z3326,Z3326⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z4672 u63 63) u127 127),(R Z7797 u98 98),(R u106 (R u76 Z470 76) 106)⟩,⟨(R Z1469 u30 30),(R (R Z5404 u90 90) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u104 Z2498 104),(R Z6312 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3547,Z7155,Z3547,Z3547⟩⟩,⟨⟨(R Z702 u110 110),(R Z4983 u109 109),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1700 65),(R (R Z5576 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2695,(R Z6543 u28 28),Z2695,Z2695⟩,⟨Z3764,Z7325,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4171 u84 84),(R Z7565 u18 18),(R u65 Z27 65)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z5142 u84 84),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨(R u7 Z1990 7),(R Z5826 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z6817,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z298,(R (R Z4418 u63 63) u127 127),Z7712,Z298⟩,⟨Z1199,(R Z5308 u117 117),Z1199,Z1199⟩,⟨(R u106 Z2282 106),Z6108,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3378,(R Z6955 u18 18),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4730 u63 63) u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1553,Z5447,Z1553,Z1553⟩,⟨(R Z2586 u18 18),(R Z6368 u18 18),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3609,(R (R Z7203 u18 18) u75 75),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z740 71),(R Z5023 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1771,(R Z5625 u109 109),Z1771,Z1771⟩,⟨Z2741,Z6600,Z2741,Z2741⟩,⟨Z3828,Z7367,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4232,(R Z7594 u28 28),(R u65 Z63 65)⟩,⟨(R Z1074 u117 117),(R Z5185 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2023 71),(R (R Z5862 u63 63) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3119 u122 122),(R Z6844 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4510 u63 63) u127 127),(R (R Z7742 u28 28) u98 98),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),(R (R Z5343 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2320,(R (R Z6196 u28 28) u75 75),Z2320,Z2320⟩,⟨Z3430,(R Z7012 u98 98),Z3430,Z3430⟩⟩,⟨⟨Z620,(R Z4929 u109 109),Z620,Z620⟩,⟨Z1606,(R Z5483 u109 109),Z1606,Z1606⟩,⟨Z2635,Z6427,Z2635,Z2635⟩,⟨Z3647,(R (R Z7250 u28 28) u75 75),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1818,(R (R Z5676 u107 107) u117 117),Z1818,Z1818⟩,⟨Z2825,Z6712,Z2825,Z2825⟩,⟨Z3863,Z7455,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4308 u90 90),Z7619,(R Z163 u12 12)⟩,⟨Z1113,Z5222,Z1113,Z1113⟩,⟨(R u57 Z2097 57),(R Z5976 u18 18),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3203 126),Z6866,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4616 u107 107),(R Z7767 u28 28),(R u71 Z368 71)⟩,⟨Z1372,(R (R Z5369 u90 90) u117 117),Z1372,Z1372⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6256 u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3501,Z7073,Z3501,Z3501⟩⟩,⟨⟨Z665,(R Z4958 u109 109),Z665,Z665⟩,⟨Z1650,Z5527,Z1650,Z1650⟩,⟨Z2670,Z6484,Z2670,Z2670⟩,⟨Z3727,(R Z7281 u75 75),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5081 u84 84) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1854,(R (R Z5721 u107 107) u117 117),Z1854,Z1854⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z6750 u18 18) u75 75),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨(R Z4058 u90 90),(R Z7494 u18 18),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4132 u84 84),(R (R Z7525 u18 18) u28 28),(R u1 Z15 1)⟩,⟨Z942,(R (R Z5123 u84 84) u117 117),Z942,Z942⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2962 121),(R (R Z6796 u18 18) u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z269,Z4364,(R Z7691 u28 28),Z269⟩,⟨(R u7 Z1146 7),(R (R Z5281 u107 107) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2242,(R Z6048 u18 18),Z2242,Z2242⟩,⟨Z3339,Z6920,Z3339,Z3339⟩⟩,⟨⟨(R u106 Z484 106),Z4688,(R Z7806 u98 98),(R u106 Z484 106)⟩,⟨Z1495,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1495,Z1495⟩,⟨(R u57 Z2512 57),Z6325,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3566,(R Z7173 u75 75),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),(R Z4994 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1706 u98 98),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6548 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3780,Z7332,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4184 u84 84),Z7572,(R u65 Z31 65)⟩,⟨Z1027,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z1027,Z1027⟩,⟨(R u7 Z1996 7),(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z6823,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z306 7),(R Z4440 u109 109),Z7719,(R u7 Z306 7)⟩,⟨Z1222,(R Z5315 u90 90),Z1222,Z1222⟩,⟨(R u76 Z2286 76),Z6124,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3386,(R Z6961 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R Z4906 u84 84),(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨Z1565,(R Z5455 u107 107),Z1565,Z1565⟩,⟨(R Z2608 u122 122),(R Z6392 u18 18),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3615,(R (R Z7217 u28 28) u75 75),Z3615,Z3615⟩⟩,⟨⟨(R Z754 u75 75),(R (R Z5032 u109 109) u117 117),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1782,(R (R Z5637 u63 63) u127 127),Z1782,Z1782⟩,⟨(R u62 Z2777 62),Z6632,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3833,Z7387,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4252 u63 63) u127 127),Z7599,(R u65 Z69 65)⟩,⟨Z1080,(R Z5193 u90 90),Z1080,Z1080⟩,⟨(R u104 Z2067 104),Z5902,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3124,(R Z6848 u98 98),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z336 7),(R Z4540 u117 117),(R Z7748 u28 28),(R u7 Z336 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5350 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2362 62),(R Z6209 u75 75),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3446,Z7025,Z3446,Z3446⟩⟩,⟨⟨Z626,(R Z4938 u90 90),Z626,Z626⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5493 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2647,Z6444,Z2647,Z2647⟩,⟨Z3663,(R Z7258 u75 75),Z3663,Z3663⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5064 u84 84) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1826,(R (R (R Z5686 u63 63) u109 109) u127 127),Z1826,Z1826⟩,⟨(R u56 Z2831 56),Z6722,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3873,(R Z7462 u98 98),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4312 u63 63) u90 90) u127 127),(R Z7633 u28 28),(R Z190 u84 84)⟩,⟨Z1118,(R Z5238 u107 107),Z1118,Z1118⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5988,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3303 126),Z6871,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4624 u109 109),(R Z7772 u98 98),(R u1 Z389 1)⟩,⟨(R Z1391 u75 75),(R (R Z5383 u90 90) u107 107),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2458,Z6269,Z2458,Z2458⟩,⟨Z3512,(R Z7097 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R Z676 u30 30),(R Z4962 u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1654,(R Z5538 u117 117),Z1654,Z1654⟩,⟨Z2675,Z6500,Z2675,Z2675⟩,⟨Z3733,Z7295,Z3733,Z3733⟩⟩,⟨⟨Z897,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z897,Z897⟩,⟨Z1864,(R (R (R Z5731 u63 63) u109 109) u127 127),Z1864,Z1864⟩,⟨(R u57 Z2939 57),(R Z6758 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4068,(R Z7501 u18 18),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4148 u84 84),(R Z7533 u18 18),(R u65 Z19 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5131 u84 84),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1942,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1942,Z1942⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6800 u18 18),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z289,Z4376,(R Z7696 u28 28),Z289⟩,⟨Z1183,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1183,Z1183⟩,⟨Z2259,(R Z6064 u28 28),Z2259,Z2259⟩,⟨Z3353,Z6934,Z3353,Z3353⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4707 u63 63) u127 127),Z7820,(R Z518 u12 12)⟩,⟨Z1499,Z5424,Z1499,Z1499⟩,⟨(R u121 Z2541 121),Z6340,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R (R Z7178 u28 28) u75 75),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5001 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1733 u42 42),Z5593,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2722,(R Z6572 u98 98),Z2722,Z2722⟩,⟨Z3789,(R Z7343 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z35,Z4194,(R Z7578 u28 28),Z35⟩,⟨Z1041,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1041,Z1041⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z5846 u63 63) u127 127),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6831 u98 98),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4467 u63 63) u127 127),Z7727,(R u71 Z318 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5320 u90 90),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2299,Z6160,Z2299,Z2299⟩,⟨Z3413,(R Z6982 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),(R (R Z4912 u84 84) u107 107),(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨(R Z1579 u63 63),Z5462,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2613,Z6404,Z2613,Z2613⟩,⟨Z3619,(R Z7224 u75 75),Z3619,Z3619⟩⟩,⟨⟨(R Z780 u12 12),Z5037,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1791,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1791,Z1791⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6652,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3840,(R Z7400 u18 18),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4266 u90 90),Z7604,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1100 u30 30),(R (R Z5199 u90 90) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R u104 Z2077 104) u120 120),Z5930,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6853,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4592 u107 107) u109 109),(R Z7753 u28 28),(R u7 Z342 7)⟩,⟨Z1353,(R (R Z5355 u90 90) u109 109),Z1353,Z1353⟩,⟨Z2402,(R Z6224 u75 75),Z2402,Z2402⟩,⟨Z3456,(R Z7037 u75 75),Z3456,Z3456⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4943 u90 90) u107 107),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1637,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1637,Z1637⟩,⟨Z2660,(R Z6456 u28 28),Z2660,Z2660⟩,⟨Z3670,(R Z7264 u75 75),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5069 u84 84) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1833,(R Z5694 u117 117),Z1833,Z1833⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6733,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨Z3877,Z7475,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4326,(R Z7650 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,Z5242,Z1124,Z1124⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R Z6000 u98 98),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,⟨Z3318,Z6879,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z405 1),(R Z4644 u109 109),Z7779,(R u1 Z405 1)⟩,⟨Z1427,(R (R Z5390 u90 90) u109 109),Z1427,Z1427⟩,⟨(R Z2477 u64 64),Z6281,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3522,(R Z7130 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z680,Z4968,Z680,Z680⟩,⟨Z1658,(R (R Z5555 u107 107) u117 117),Z1658,Z1658⟩,⟨(R u56 Z2679 56),Z6511,(R u56 Z2679 56),(R u56 Z2679 56)⟩,⟨Z3739,(R Z7308 u18 18),Z3739,Z3739⟩⟩,⟨⟨(R Z913 u84 84),(R Z5097 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1877,(R (R Z5737 u63 63) u127 127),Z1877,Z1877⟩,⟨(R u57 Z2945 57),Z6767,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4098,(R Z7506 u18 18),Z4098,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4160 u84 84) u109 109),(R Z7548 u18 18),(R u65 Z23 65)⟩,⟨Z976,(R (R (R Z5137 u63 63) u84 84) u127 127),Z976,Z976⟩,⟨(R u104 Z1954 104),(R (R Z5819 u109 109) u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3022 57),(R Z6808 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z294,Z4396,Z7702,Z294⟩,⟨(R u56 Z1195 56),(R Z5299 u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6092,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3372,(R (R Z6949 u18 18) u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z585 76),(R (R (R Z4718 u63 63) u117 117) u127 127),Z7837,(R u76 Z585 76)⟩,⟨(R u126 Z1541 126),Z5431,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2560,(R Z6357 u18 18),Z2560,Z2560⟩,⟨Z3593,(R Z7193 u75 75),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z723 7),Z5006,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1738 u42 42),(R (R Z5607 u63 63) u127 127),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2732,Z6580,Z2732,Z2732⟩,⟨Z3806,(R Z7359 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4212,(R (R Z7589 u28 28) u98 98),(R u1 Z40 1)⟩,⟨Z1049,(R Z5178 u84 84),Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z5855,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3115,Z6837,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z324 71),(R Z4484 u109 109),(R Z7735 u28 28),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R Z5338 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,(R (R Z6180 u18 18) u75 75),Z2313,Z2313⟩,⟨Z3424,Z7003,Z3424,Z3424⟩⟩,⟨⟨Z606,(R Z4919 u84 84),Z606,Z606⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5475 u107 107),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2626,Z6416,Z2626,Z2626⟩,⟨Z3641,(R Z7241 u75 75),Z3641,Z3641⟩⟩,⟨⟨Z787,Z5045,Z787,Z787⟩,⟨Z1814,Z5656,Z1814,Z1814⟩,⟨(R u62 Z2792 62),Z6692,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3859,Z7417,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4284 u90 90) u109 109),Z7612,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R (R (R Z5207 u63 63) u90 90) u127 127),Z1105,Z1105⟩,⟨(R (R u104 Z2081 104) u120 120),Z5960,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u126 Z3195 126),(R Z6860 u98 98),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4600 u107 107),(R Z7758 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1360,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1360,Z1360⟩,⟨(R Z2427 u63 63),Z6244,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3471,Z7056,Z3471,Z3471⟩⟩,⟨⟨Z654,(R Z4950 u90 90),Z654,Z654⟩,⟨Z1643,(R Z5517 u117 117),Z1643,Z1643⟩,⟨Z2664,Z6469,Z2664,Z2664⟩,⟨Z3684,(R Z7274 u75 75),Z3684,Z3684⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5075 u84 84) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u104 Z1850 104),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6742,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3966,(R Z7489 u18 18),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4344,Z7667,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,(R Z5254 u117 117),Z1128,Z1128⟩,⟨Z2196,Z6007,Z2196,Z2196⟩,⟨Z3322,Z6892,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4648 u63 63) u109 109) u127 127),Z7785,(R u65 Z431 65)⟩,⟨Z1447,(R Z5397 u90 90),Z1447,Z1447⟩,⟨Z2487,(R Z6296 u18 18),Z2487,Z2487⟩,⟨Z3530,(R Z7148 u98 98),Z3530,Z3530⟩⟩,⟨⟨Z692,Z4977,Z692,Z692⟩,⟨(R u1 Z1672 1),(R (R (R Z5565 u63 63) u109 109) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2684 56),Z6528,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3759,(R Z7317 u18 18),Z3759,Z3759⟩⟩,⟨⟨Z917,(R (R Z5106 u84 84) u107 107),Z917,Z917⟩,⟨Z1893,(R (R Z5746 u63 63) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2954 121),Z6773,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4116,(R Z7513 u18 18),Z4116,Z4116⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37790 ok37790)
