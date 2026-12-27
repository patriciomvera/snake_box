import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s18468 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126456722931776) (lf 155653) (lf 155653)) (node (lf 105016045559963) (lf 1130511271360757822) (lf 105016045559963) (lf 105016045559963)) (lf 893035) (lf 14228185172)) (node (node (lf 1695879) (lf 8486511180285328752694) (lf 1695879) (lf 1695879)) (node (lf 1630279) (lf 972858889681436692) (lf 1630279) (lf 1630279)) (lf 1007723) (lf 100061598367768)) (node (node (lf 14832345229) (lf 1117009263874195540) (lf 14832345229) (lf 14832345229)) (node (lf 9002984002601856041108) (lf 972888576092618800) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3522861) (lf 900805693153017884)) (node (node (lf 837764100167843978) (lf 137998776008726) (lf 837764100167843978) (lf 837764100167843978)) (lf 14832803997) (lf 3285391) (lf 126455380754476))) (node (node (node (lf 1597575) (lf 125358553464916) (lf 1597575) (lf 1597575)) (node (lf 69823350956091) (lf 138002266177610) (lf 69823350956091) (lf 69823350956091)) (lf 2056437) (lf 1008906381149601846)) (node (node (lf 14161240211) (lf 1035930175722438714) (lf 14161240211) (lf 14161240211)) (node (lf 13490512069) (lf 7969876227838769135638) (lf 13490512069) (lf 13490512069)) (lf 14093884496544902529118) (lf 1008916274136809496)) (node (node (lf 1335331) (lf 136347495776342) (lf 1335331) (lf 1335331)) (node (lf 53332287348761) (lf 7305793463174249873470) (lf 53332287348761) (lf 53332287348761)) (lf 3547567) (lf 11543085096)) (node (node (lf 103365704188044) (lf 1130511268944838682) (lf 103365704188044) (lf 103365704188044)) (lf 1843421) (lf 3187075) (lf 900814489246040108))) (node (node (node (lf 11074183301) (lf 16643981402) (lf 11074183301) (lf 11074183301)) (node (lf 21475369008) (lf 666609718046916620) (lf 21475369008) (lf 21475369008)) (lf 958549) (lf 139647037456474)) (node (node (lf 10256777044239291965458) (lf 1116998268757917760) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 12249124504285399777292) (lf 972867685371478052) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 3227913) (lf 139646433181720)) (node (node (lf 55528357437477) (lf 9371981940512506298464) (lf 55528357437477) (lf 55528357437477)) (lf 136904298930389) (lf 3473749) (lf 864791188308672552)) (node (node (lf 1466419) (lf 137999849750566) (lf 1466419) (lf 1466419)) (lf 15369789605) (lf 9060024344) (lf 1026915280154820652))) (node (node (node (lf 614411) (lf 837769592289312822) (lf 614411) (lf 614411)) (node (lf 15235342531) (lf 7305586274501646270484) (lf 15235342531) (lf 15235342531)) (lf 16712130791) (lf 1035922479140667416)) (node (node (lf 102814874558611) (lf 1117002666804428872) (lf 102814874558611) (lf 102814874558611)) (node (lf 1728595) (lf 972878685722574886) (lf 1728595) (lf 1728595)) (lf 3227927) (lf 109961632350236)) (node (node (lf 126455045701766) (lf 1130507969470382092) (lf 126455045701766) (lf 126455045701766)) (lf 104576584825608357357961242) (lf 3440993) (lf 139646433181736)) (node (node (lf 105015642742935) (lf 1130514568553513002) (lf 105015642742935) (lf 105015642742935)) (lf 2040039) (lf 9060401192) (lf 136351656640566)))) (node (node (node (node (lf 548875) (lf 116561655005256) (lf 548875) (lf 548875)) (node (lf 9224227824150619963546) (lf 138001460740158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 892973) (lf 1138774)) (node (node (lf 401425) (lf 9371972910223507357750) (lf 401425) (lf 401425)) (node (lf 12027736550504854511682) (lf 7969732112650693017622) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 2056379) (lf 102260353220632)) (node (node (lf 2080595991) (lf 9150593983432754987092) (lf 2080595991) (lf 2080595991)) (node (lf 52232775720983) (lf 972881985465417790) (lf 52232775720983) (lf 52232775720983)) (lf 3309873) (lf 9371846795140289593372)) (node (node (lf 26941055131661) (lf 1130512368188047382) (lf 26941055131661) (lf 26941055131661)) (lf 69825498701911) (lf 3359091) (lf 8412535047308448284716))) (node (node (node (lf 1335443) (lf 139652204838996) (lf 1335443) (lf 1335443)) (node (lf 106115691405495) (lf 5534689831825006821388) (lf 106115691405495) (lf 106115691405495)) (lf 2023651) (lf 1116994971498381370)) (node (node (lf 46730922074117) (lf 8486511182484352008250) (lf 46730922074117) (lf 46730922074117)) (node (lf 1646789) (lf 6272631660065350516762) (lf 1646789) (lf 1646789)) (lf 140204511772862) (lf 116554273030168)) (node (node (lf 6644129827) (lf 1117015860944044122) (lf 6644129827) (lf 6644129827)) (node (lf 53332287332425) (lf 7969903275824812474438) (lf 53332287332425) (lf 53332287332425)) (lf 3260743) (lf 12885426216)) (node (node (lf 7449485359) (lf 137999044821018) (lf 7449485359) (lf 7449485359)) (lf 7181492323) (lf 3416479) (lf 954857684774584364))) (node (node (node (lf 1237127) (lf 15033253984) (lf 1237127) (lf 1237127)) (node (lf 106115624304824) (lf 693631311650439180) (lf 106115624304824) (lf 106115624304824)) (lf 2023543) (lf 136348770959466)) (node (node (lf 12215050374) (lf 1144019866924826688) (lf 12215050374) (lf 12215050374)) (node (lf 6375989323) (lf 101166076510244) (lf 6375989323) (lf 6375989323)) (lf 3195149) (lf 136347495776280)) (node (node (lf 125905692565637) (lf 9372063008604333998182) (lf 125905692565637) (lf 125905692565637)) (lf 123159866671304) (lf 3424599) (lf 1035930175722176552)) (node (node (lf 12550824099) (lf 1130511269750145062) (lf 12550824099) (lf 12550824099)) (lf 61029808365607) (lf 9060401176) (lf 1144008871808679980))) (node (node (node (lf 1663115) (lf 9371846809433940754486) (lf 1663115) (lf 1663115)) (node (lf 5704851525) (lf 7305658332095684329492) (lf 5704851525) (lf 5704851525)) (lf 16577781943) (lf 13422362648)) (node (node (lf 102264984453258) (lf 1144024264971337800) (lf 102264984453258) (lf 102264984453258)) (node (lf 14295916739) (lf 7969876236634862157862) (lf 14295916739) (lf 14295916739)) (lf 3162395) (lf 123155772080156)) (node (node (lf 2751782949) (lf 1130493676355878932) (lf 2751782949) (lf 2751782949)) (lf 6510321755) (lf 3391845) (lf 136347495776296)) (node (node (lf 136902151184567) (lf 138001460478000) (lf 136902151184567) (lf 136902151184567)) (lf 1876169) (lf 9060565032) (lf 12482953274)))) (node (node (node (node (lf 9518817198302440800260) (lf 125357748158536) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 12685107373) (lf 138001863524420) (lf 12685107373) (lf 12685107373)) (lf 1007735) (lf 15301640203)) (node (node (lf 1812127763) (lf 1144014369366818870) (lf 1812127763) (lf 1812127763)) (node (lf 1035941177416278150) (lf 972859988790083606) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2056413) (lf 954868679756480536)) (node (node (lf 6375596055) (lf 136347495645270) (lf 6375596055) (lf 6375596055)) (node (lf 103367511432038939215151126) (lf 972886383511928902) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391803) (lf 1035913683048022044)) (node (node (lf 11068532859376786292772) (lf 137998776385558) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 69825364451359) (lf 3252619) (lf 8264979109117012951084))) (node (node (node (lf 106501) (lf 15435874390) (lf 106501) (lf 106501)) (node (lf 105565935583414) (lf 6272559594774731063308) (lf 105565935583414) (lf 105565935583414)) (lf 2056403) (lf 1008916276754251848)) (node (node (lf 954848892909928580) (lf 9372062984415078187066) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 99740291233317385788735498) (lf 7305793443383040573466) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3195139) (lf 6040502296)) (node (node (lf 15235063971) (lf 126450951569498) (lf 15235063971) (lf 15235063971)) (lf 48933972287513) (lf 3490121) (lf 737320)) (node (node (lf 4228243495) (lf 137999715532836) (lf 4228243495) (lf 4228243495)) (lf 15504007331) (lf 3539325) (lf 1035922479141011500))) (node (node (node (lf 4899282961) (lf 136354743648356) (lf 4899282961) (lf 4899282961)) (node (lf 6644342851) (lf 7453250294686092181516) (lf 6644342851) (lf 6644342851)) (lf 8121147447) (lf 85767678558232)) (node (node (lf 1269787) (lf 1144019866924957760) (lf 1269787) (lf 1269787)) (node (lf 7449862223) (lf 972867686848200740) (lf 7449862223) (lf 7449862223)) (lf 3211535) (lf 1116978477548240924)) (node (node (lf 125355399856260) (lf 1103463281961631756) (lf 125355399856260) (lf 125355399856260)) (lf 1117015867454554312) (lf 3391835) (lf 1117002666804314152)) (node (node (lf 34638307581975) (lf 1103500667102363686) (lf 34638307581975) (lf 34638307581975)) (lf 13208400242012121219110) (lf 954848892238331932) (lf 109963377180726))) (node (node (node (lf 85771370446980) (lf 1008906378532274230) (lf 85771370446980) (lf 85771370446980)) (node (lf 125908377182403) (lf 972858889278455828) (lf 125908377182403) (lf 125908377182403)) (lf 206716307161204) (lf 15033171992)) (node (node (lf 10537361557) (lf 9150620998433449492552) (lf 10537361557) (lf 10537361557)) (node (lf 102762974726248130400632900) (lf 972870983906361386) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3195173) (lf 139648446742556)) (node (node (lf 58827831877675) (lf 1130507970007253012) (lf 58827831877675) (lf 58827831877675)) (lf 6510321749) (lf 3539301) (lf 102266124582956)) (node (node (lf 16644513974) (lf 134704670638128) (lf 16644513974) (lf 16644513974)) (lf 61030076801099) (lf 11543863340) (lf 12483117114)))) (node (node (node (node (lf 1335429) (lf 139651399532616) (lf 1335429) (lf 1335429)) (node (lf 12684992669) (lf 138001997611078) (lf 12684992669) (lf 12684992669)) (lf 1007699) (lf 16644104312)) (node (node (lf 14161191059) (lf 954865381355978810) (lf 14161191059) (lf 14161191059)) (node (lf 4899528773) (lf 101165136855062) (lf 4899528773) (lf 4899528773)) (lf 137455329837244) (lf 1116998268757737496)) (node (node (lf 1835164) (lf 125351439925334) (lf 1835164) (lf 1835164)) (node (lf 66526426882133) (lf 111063023337546) (lf 66526426882133) (lf 66526426882133)) (lf 3375425) (lf 1008892085552283676)) (node (node (lf 103915460010125) (lf 1130496975293464602) (lf 103915460010125) (lf 103915460010125)) (lf 1585320401457348696) (lf 3449251) (lf 8265006130714777223212))) (node (node (node (lf 2483134469) (lf 15033172058) (lf 2483134469) (lf 2483134469)) (node (lf 139650796044470) (lf 7305577262904345001996) (lf 139650796044470) (lf 139650796044470)) (lf 1728691) (lf 126450683002891)) (node (node (lf 116558702747780) (lf 954868679890862144) (lf 116558702747780) (lf 116558702747780)) (node (lf 113263322349706) (lf 7969741127546529169444) (lf 113263322349706) (lf 113263322349706)) (lf 3547567) (lf 136347495612440)) (node (node (lf 12013887651) (lf 139646433312858) (lf 12013887651) (lf 12013887651)) (lf 66526963769369) (lf 3490125) (lf 868392)) (node (node (lf 91880723694654925561987088) (lf 1103500666968145956) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 13134604253569890156580) (lf 3441023) (lf 1035922479141044268))) (node (node (node (lf 1188989886728896516) (lf 16643981418) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 14161584323) (lf 972878683977744396) (lf 14161584323) (lf 14161584323)) (lf 7986798679) (lf 136347495235608)) (node (node (lf 85231410240267290920763402) (lf 9150539933640156676168) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1695945) (lf 972868784883105830) (lf 1695945) (lf 1695945)) (lf 3326223) (lf 9150359765465805717532)) (node (node (lf 10847144907794660253730) (lf 1130496974353940492) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 52232909905947) (lf 3277151) (lf 136347495612456)) (node (node (lf 11437512780695877238806) (lf 138000118186026) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15503777959) (lf 1105960) (lf 123157516910646))) (node (node (node (lf 647185) (lf 1026920777310224438) (lf 647185) (lf 647185)) (node (lf 954873085387358340) (lf 7305793440084505690132) (lf 954873085387358340) (lf 954873085387358340)) (lf 16711884985) (lf 16643981336)) (node (node (lf 86322065875085) (lf 9372062992111659581512) (lf 86322065875085) (lf 86322065875085)) (node (lf 119311307415701) (lf 12348932144) (lf 119311307415701) (lf 119311307415701)) (lf 3309863) (lf 8265006121918684200988)) (node (node (lf 90068884532267569981440010) (lf 1130488178931875862) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6241820701) (lf 3359083) (lf 11543429164)) (node (node (lf 34638576050203) (lf 138002266783818) (lf 34638576050203) (lf 34638576050203)) (lf 109412288176133265261609034) (lf 12214919222) (lf 12885606464))))) (node (node (node (node (node (lf 286725) (lf 12885770304) (lf 286725) (lf 286725)) (node (lf 105015911276715) (lf 1130512370872401982) (lf 105015911276715) (lf 105015911276715)) (lf 7315742765) (lf 14227767307)) (node (node (lf 13825556614) (lf 9150593966940080570422) (lf 13825556614) (lf 13825556614)) (node (lf 56630687899719) (lf 7969687076654419230742) (lf 56630687899719) (lf 56630687899719)) (lf 1007707) (lf 1144014369366392856)) (node (node (lf 103914386137229) (lf 1008922871206723668) (lf 103914386137229) (lf 103914386137229)) (node (lf 9003002017000365523092) (lf 118753564753968) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178801) (lf 900805693421453340)) (node (node (lf 102266058326154) (lf 138001058545686) (lf 102266058326154) (lf 102266058326154)) (lf 123160135106716) (lf 3309935) (lf 11543593004))) (node (node (node (lf 1204363) (lf 126458065109076) (lf 1204363) (lf 1204363)) (node (lf 69823350956087) (lf 134704670687320) (lf 69823350956087) (lf 69823350956087)) (lf 2007267) (lf 102263641817146)) (node (node (lf 1220629) (lf 102261695660090) (lf 1220629) (lf 1220629)) (node (lf 1646791) (lf 7969885235038023893014) (lf 1646791) (lf 1646791)) (lf 14093884496544902529086) (lf 1117002666804314136)) (node (node (lf 2885984291) (lf 139646433312854) (lf 2885984291) (lf 2885984291)) (node (lf 66526426882121) (lf 7969885257028256448574) (lf 66526426882121) (lf 66526426882121)) (lf 3162439) (lf 1116987273641295912)) (node (node (lf 3288719403) (lf 1130512368456482842) (lf 3288719403) (lf 3288719403)) (lf 1843417) (lf 3219847) (lf 900814490588217388))) (node (node (node (lf 13221666949) (lf 17046683738) (lf 13221666949) (lf 13221666949)) (node (lf 12953575613) (lf 7969669056758351577100) (lf 12953575613) (lf 12953575613)) (lf 2040053) (lf 139647305891930)) (node (node (lf 100065692762246) (lf 1144019866924793920) (lf 100065692762246) (lf 100065692762246)) (node (lf 1495254456089477132) (lf 882806693040783396) (lf 1495254456089477132) (lf 1495254456089477132)) (lf 3260681) (lf 123152416636952)) (node (node (lf 10773096719422698307588) (lf 1144037459111002208) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 136903762026697) (lf 3490133) (lf 1035927976698888232)) (node (node (lf 3959873587) (lf 134702523793446) (lf 3959873587) (lf 3959873587)) (lf 15369543845) (lf 1105944) (lf 9150611975841031946284))) (node (node (node (lf 1155211) (lf 7379562420672666271798) (lf 1155211) (lf 1155211)) (node (lf 14161633475) (lf 7969669061156398088212) (lf 14161633475) (lf 14161633475)) (lf 16712130743) (lf 12214255640)) (node (node (lf 85772310036618) (lf 1144024264971305032) (lf 85772310036618) (lf 85772310036618)) (node (lf 5839167571) (lf 101166210596902) (lf 5839167571) (lf 5839167571)) (lf 3277079) (lf 116558702215196)) (node (node (lf 1035927981061849222) (lf 137998105427980) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 104576584825608357357895706) (lf 3490145) (lf 1117015860944044072)) (node (node (lf 9076653869361651925158) (lf 138000118562858) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892553) (lf 9060433960) (lf 139650191573046)))) (node (node (node (node (lf 286739) (lf 13422477384) (lf 286739) (lf 286739)) (node (lf 9224218816401005428890) (lf 138001460871230) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 69826438324327) (lf 1106010)) (node (node (lf 1204243) (lf 1035927976967716918) (lf 1204243) (lf 1204243)) (node (lf 927851487757353094) (lf 747680004737122326) (lf 927851487757353094) (lf 927851487757353094)) (lf 1007725) (lf 102261695397912)) (node (node (lf 4228112411) (lf 9371954912317672259668) (lf 4228112411) (lf 4228112411)) (node (lf 48934106488855) (lf 891820490707484740) (lf 48934106488855) (lf 48934106488855)) (lf 3359031) (lf 85767947468828)) (node (node (lf 24741897609229) (lf 1130514567211335702) (lf 24741897609229) (lf 24741897609229)) (lf 53332690001951) (lf 3391859) (lf 7379535393577343860780))) (node (node (node (lf 1597587) (lf 737366) (lf 1597587) (lf 1597587)) (node (lf 140200686117051) (lf 5682263784414951669772) (lf 140200686117051) (lf 140200686117051)) (lf 2023635) (lf 1144016568994218042)) (node (node (lf 10182728842672787832836) (lf 1008908578226700346) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1777865) (lf 738675004505620506) (lf 1777865) (lf 1777865)) (lf 140204511772862) (lf 1008922871206674456)) (node (node (lf 11208532131) (lf 1144037459110920282) (lf 11208532131) (lf 11208532131)) (node (lf 66526963769429) (lf 972886377472131142) (lf 66526963769429) (lf 66526963769429)) (lf 3293511) (lf 13422362664)) (node (node (lf 3154468903) (lf 137999044952090) (lf 3154468903) (lf 3154468903)) (lf 15504023779) (lf 3441021) (lf 954857686116761644))) (node (node (node (lf 1368199) (lf 136354475212896) (lf 1368199) (lf 1368199)) (node (lf 1597507) (lf 7969732107153134878732) (lf 1597507) (lf 1597507)) (lf 8523817079) (lf 10469212184)) (node (node (lf 1677910037) (lf 8486529200181396406336) (lf 1677910037) (lf 1677910037)) (node (lf 7449731147) (lf 891802892481642532) (lf 7449731147) (lf 7449731147)) (lf 3244301) (lf 139646433312792)) (node (node (lf 94569074278532) (lf 1144050653250650218) (lf 94569074278532) (lf 94569074278532)) (lf 136354476007636) (lf 3277145) (lf 102261695397928)) (node (node (lf 837769598262853778) (lf 1103490771497566246) (lf 837769598262853778) (lf 837769598262853778)) (lf 65428391780391) (lf 123154362794008) (lf 9372062976718496792620))) (node (node (node (lf 3020136461) (lf 8265096208204882935862) (lf 3020136461) (lf 3020136461)) (node (lf 6778593349) (lf 7969741118750436147220) (lf 6778593349) (lf 6778593349)) (lf 1144050661371723958) (lf 14227767320)) (node (node (lf 1286173) (lf 9150593976835685220424) (lf 1286173) (lf 1286173)) (node (lf 14295916691) (lf 7969885243834116915238) (lf 14295916691) (lf 14295916691)) (lf 3195163) (lf 125354795368476)) (node (node (lf 3288670247) (lf 1130494775867523092) (lf 3288670247) (lf 3288670247)) (lf 6241869909) (lf 3424613) (lf 139646433312808)) (node (node (lf 12886417590) (lf 134703328297008) (lf 12886417590) (lf 12886417590)) (lf 16711983305) (lf 136348502523944) (lf 12482986042)))) (node (node (node (node (lf 1106053) (lf 126457259802696) (lf 1106053) (lf 1106053)) (node (lf 12685107357) (lf 1130514570432561222) (lf 12685107357) (lf 12685107357)) (lf 974947) (lf 15436144742)) (node (node (lf 10134659219) (lf 9372062982216054931510) (lf 10134659219) (lf 10134659219)) (node (lf 1035941177349128326) (lf 891813891356016662) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2056381) (lf 105558888153112)) (node (node (lf 6375858207) (lf 139646433181782) (lf 6375858207) (lf 6375858207)) (node (lf 1777753) (lf 108863999950918) (lf 1777753) (lf 1777753)) (lf 3506491) (lf 85769021243420)) (node (node (lf 11068532857727317475340) (lf 137998776516630) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 105785658228184424664121374) (lf 3375481) (lf 8486340038001930223660))) (node (node (node (lf 172037) (lf 868438) (lf 172037) (lf 172037)) (node (lf 1144019871287689398) (lf 666609713886167052) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 2056371) (lf 9060434006)) (node (node (lf 116558702747794) (lf 900825484362317888) (lf 116558702747794) (lf 116558702747794)) (node (lf 113263322349706) (lf 7969885237237047148570) (lf 113263322349706) (lf 113263322349706)) (lf 3252619) (lf 123151745466392)) (node (node (lf 11476983971) (lf 1117019159478976602) (lf 11476983971) (lf 11476983971)) (lf 66526426865689) (lf 3195211) (lf 15033172008)) (node (node (lf 7449468967) (lf 101166076616740) (lf 7449468967) (lf 7449468967)) (lf 1876069) (lf 3359103) (lf 1116987273641639980))) (node (node (node (lf 4899282969) (lf 139653278580836) (lf 4899282969) (lf 4899282969)) (node (lf 5033746499) (lf 7969759128750899150860) (lf 5033746499) (lf 5033746499)) (lf 8523800679) (lf 1144000075715018776)) (node (node (lf 50029859676187) (lf 954873077937373256) (lf 50029859676187) (lf 50029859676187)) (node (lf 1695947) (lf 828755801064947750) (lf 1695947) (lf 1695947)) (lf 3244303) (lf 1144000075715117084)) (node (node (lf 125355869642884) (lf 1130484879725854732) (lf 125355869642884) (lf 125355869642884)) (lf 52233044189259) (lf 3440987) (lf 1026937269984591912)) (node (node (lf 65425170161703) (lf 1130522264866586662) (lf 65425170161703) (lf 65425170161703)) (lf 13208400238163494748198) (lf 1116978478823964700) (lf 116560447045686))) (node (node (node (lf 94567463469188) (lf 1026920777310191670) (lf 94567463469188) (lf 94567463469188)) (node (lf 125908377215173) (lf 882806691967041556) (lf 125908377215173) (lf 125908377215173)) (lf 1693419988264583256) (lf 15301640216)) (node (node (lf 10537361549) (lf 9371981927318366765128) (lf 10537361549) (lf 10537361549)) (node (lf 102762974726248130400632852) (lf 972878685991010346) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3227941) (lf 7379535384781250838556)) (node (node (lf 90067113590792198824411146) (lf 1130512368053829652) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 794717) (lf 3359079) (lf 105564659515436)) (node (node (lf 136352328261814) (lf 16845094960) (lf 136352328261814) (lf 136352328261814)) (lf 61030076801067) (lf 94567328989228) (lf 136351925076026)))) (node (node (node (node (lf 1597573) (lf 14227783764) (lf 1597573) (lf 1597573)) (node (lf 864795044787617948) (lf 138001997742150) (lf 864795044787617948) (lf 864795044787617948)) (lf 811091) (lf 16643981323)) (node (node (lf 10403111059) (lf 1144016568389910586) (lf 10403111059) (lf 10403111059)) (node (lf 5973286983) (lf 101165136986134) (lf 5973286983) (lf 5973286983)) (lf 2089087) (lf 1144019866924613656)) (node (node (lf 15033958556) (lf 1144039658134208598) (lf 15033958556) (lf 15033958556)) (node (lf 48934106603545) (lf 118759604600920) (lf 48934106603545) (lf 48934106603545)) (lf 3408193) (lf 9150593952646429409308)) (node (node (lf 103365704237220) (lf 137999044444186) (lf 103365704237220) (lf 103365704237220)) (lf 1585320401457348696) (lf 3473785) (lf 8486367059599694495788))) (node (node (node (lf 10000375941) (lf 15301640282) (lf 10000375941) (lf 10000375941)) (node (lf 1581121) (lf 7453151215494289850380) (lf 1581121) (lf 1581121)) (lf 9224480056518695862450) (lf 139647037456470)) (node (node (lf 47832447000599) (lf 9150539929242110165056) (lf 47832447000599) (lf 47832447000599)) (node (lf 6241738821) (lf 7969759141945038684196) (lf 6241738821) (lf 6241738821)) (lf 3383707) (lf 139646433148952)) (node (node (lf 15235113123) (lf 1144050653250650202) (lf 15235113123) (lf 15235113123)) (lf 66526426767385) (lf 3375445) (lf 16643981352)) (node (node (lf 11215841098488869093392) (lf 137999715909668) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 107598678076771388835266596) (lf 3473791) (lf 94565114265644))) (node (node (node (lf 106507) (lf 17046683754) (lf 106507) (lf 106507)) (node (lf 15235326147) (lf 101164465897484) (lf 15235326147) (lf 15235326147)) (lf 7986798647) (lf 11543085080)) (node (node (lf 85232590831888008332066826) (lf 9371900862525073948744) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1843407) (lf 882806693175001126) (lf 1843407) (lf 1843407)) (lf 3195157) (lf 100066027552796)) (node (node (lf 10847144912193109426215) (lf 76973666074636) (lf 10847144912193109426215) (lf 10847144912193109426215)) (lf 52232909840411) (lf 3318163) (lf 126450683035688)) (node (node (lf 105015777091751) (lf 138001058709546) (lf 105015777091751) (lf 105015777091751)) (lf 1108012517094375590) (lf 327691) (lf 125356540198966))) (node (node (node (lf 385055) (lf 1116992771199811638) (lf 385055) (lf 385055)) (node (lf 1026930679425286276) (lf 7969876226739257507860) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1121531563521802424) (lf 17046683672)) (node (node (lf 10537312397) (lf 116554273046612) (lf 10537312397) (lf 10537312397)) (node (lf 121510330671253) (lf 891820483057057840) (lf 121510330671253) (lf 121510330671253)) (lf 3326247) (lf 8486367050803601473564)) (node (node (lf 102815948431523) (lf 1130493676490096662) (lf 102815948431523) (lf 102815948431523)) (lf 761885) (lf 3391851) (lf 11543461932)) (node (node (lf 11585104751532957909034) (lf 134704671424600) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 109412288176133265261609002) (lf 12483354682) (lf 12885639232))))) (node (node (node (node (node (lf 548869) (lf 136352327729216) (lf 548869) (lf 548869)) (node (lf 9224227824150620029098) (lf 1130514569895690302) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 893029) (lf 1106006)) (node (node (lf 139277) (lf 8486529194683838267446) (lf 139277) (lf 139277)) (node (lf 12027664488512367419458) (lf 6125057705276382412822) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 1007675) (lf 864793387331960856)) (node (node (lf 121506572181645) (lf 116555346821204) (lf 121506572181645) (lf 121506572181645)) (node (lf 9003002018649834291348) (lf 882809992917844030) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211569) (lf 8265042150715703230492)) (node (node (lf 1417261) (lf 1130507970141470742) (lf 1417261) (lf 1417261)) (lf 53332690034775) (lf 3342703) (lf 136350985551916))) (node (node (node (lf 1335435) (lf 14227947604) (lf 1335435) (lf 1335435)) (node (lf 69823216705591) (lf 134704670818392) (lf 69823216705591) (lf 69823216705591)) (lf 2007219) (lf 102263910252602)) (node (node (lf 46730922074131) (lf 1116994970223067194) (lf 46730922074131) (lf 46730922074131)) (node (lf 14564270279) (lf 7969903249436533407766) (lf 14564270279) (lf 14564270279)) (lf 14093884496544902398014) (lf 1144024264971190296)) (node (node (lf 2886000675) (lf 1144050653250650198) (lf 2886000675) (lf 2886000675)) (node (lf 48934106505241) (lf 891820484667686980) (lf 48934106505241) (lf 48934106505241)) (lf 3211591) (lf 12214255656)) (node (node (lf 3288719399) (lf 1130514567479771162) (lf 3288719399) (lf 3288719399)) (lf 6913040483) (lf 3375485) (lf 9150485875051465343020))) (node (node (node (lf 13221798021) (lf 125359358771296) (lf 13221798021) (lf 13221798021)) (node (lf 12953575609) (lf 6051225687487578062860) (lf 12953575609) (lf 12953575609)) (lf 2007269) (lf 1035951068658057312)) (node (node (lf 10134634630) (lf 1008911876090445888) (lf 10134634630) (lf 10134634630)) (node (lf 1695823) (lf 891813892295540772) (lf 1695823) (lf 1695823)) (lf 3293449) (lf 1117015860944044056)) (node (node (lf 10773348923200854310916) (lf 9372063005305799114848) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 136904298930377) (lf 3359063) (lf 864793387331960872)) (node (node (lf 12550856883) (lf 138001058676774) (lf 12550856883) (lf 12550856883)) (lf 1099004218327990436) (lf 100064618266648) (lf 9371972904725949218860))) (node (node (node (lf 1269899) (lf 900819987072614454) (lf 1269899) (lf 1269899)) (node (lf 15235375299) (lf 7969732111551181389844) (lf 15235375299) (lf 15235375299)) (lf 17114783975) (lf 12482723864)) (node (node (lf 102265051635850) (lf 109958277054536) (lf 102265051635850) (lf 102265051635850)) (node (lf 6107603027) (lf 101166210727974) (lf 6107603027) (lf 6107603027)) (lf 3293463) (lf 10469687324)) (node (node (lf 126456052375686) (lf 1130485979774369812) (lf 126456052375686) (lf 126456052375686)) (lf 104576584816600607743361050) (lf 3514795) (lf 1117019159478976552)) (node (node (lf 9076626847213796245654) (lf 138000118693930) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16711999689) (lf 123154362794024) (lf 105565599039546)))) (node (node (node (node (lf 548883) (lf 13422510152) (lf 548883) (lf 548883)) (node (lf 9224227823600260169882) (lf 1103490773510832196) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 13503516619794991923246) (lf 737291)) (node (node (lf 1543675923) (lf 9150620988537844842550) (lf 1543675923) (lf 1543675923)) (node (lf 8486430125394151096454) (lf 828753600967917590) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 893021) (lf 1144016568389681176)) (node (node (lf 6375596059) (lf 9372062998708729348180) (lf 6375596059) (lf 6375596059)) (node (lf 52232641372183) (lf 972885284000301124) (lf 52232641372183) (lf 52232641372183)) (lf 3408183) (lf 1008892084881113116)) (node (node (lf 26941055082509) (lf 1103500666028621846) (lf 26941055082509) (lf 26941055082509)) (lf 52232909938767) (lf 3424627) (lf 837764094462738476))) (node (node (node (lf 1597603) (lf 15033172054) (lf 1597603) (lf 1597603)) (node (lf 140200686117047) (lf 6051198665889813790732) (lf 140200686117047) (lf 140200686117047)) (lf 2023603) (lf 1144016569262653498)) (node (node (lf 117108525670533) (lf 9371972912422530613306) (lf 117108525670533) (lf 117108525670533)) (node (lf 1663051) (lf 828753601236353050) (lf 1663051) (lf 1663051)) (lf 17114808510) (lf 116555346771992)) (node (node (lf 11476967587) (lf 1035953265466703962) (lf 11476967587) (lf 11476967587)) (lf 53332287332377) (lf 3342663) (lf 14227767336)) (node (node (lf 4228243499) (lf 1130494776941264932) (lf 4228243499) (lf 4228243499)) (lf 15369789635) (lf 3473789) (lf 94564040491052))) (node (node (node (lf 1630343) (lf 139653010145376) (lf 1630343) (lf 1630343)) (node (lf 4765294659) (lf 738667312084975628) (lf 4765294659) (lf 4765294659)) (lf 8121147495) (lf 900805692213133336)) (node (node (lf 5972893719) (lf 1026926275271098432) (lf 5972893719) (lf 5972893719)) (node (lf 6375989319) (lf 891802893555384356) (lf 6375989319) (lf 6375989319)) (lf 3293453) (lf 1144050653250650136)) (node (node (lf 125355869642914) (lf 138002266234954) (lf 125355869642914) (lf 125355869642914)) (lf 136354006204616) (lf 3342681) (lf 954873077803057192)) (node (node (lf 1499191) (lf 1130512369261789222) (lf 1499191) (lf 1499191)) (lf 61029808136231) (lf 126452897726488) (lf 102266795671606))) (node (node (node (lf 80999653353768227677749252) (lf 8486457137089800208438) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55531042054213) (lf 7969759133148945661972) (lf 55531042054213) (lf 55531042054213)) (lf 2039929) (lf 704536)) (node (node (lf 15944730714125) (lf 9371954905720602493000) (lf 15944730714125) (lf 15944730714125)) (node (lf 116562394103954) (lf 7969903258232626429990) (lf 116562394103954) (lf 116562394103954)) (lf 3277083) (lf 126454307012636)) (node (node (lf 3288670245) (lf 1130496974890811412) (lf 3288670245) (lf 3288670245)) (lf 761947) (lf 3457381) (lf 1144050653250650152)) (node (node (lf 136352328261814) (lf 138001997414448) (lf 136352328261814) (lf 136352328261814)) (lf 2040009) (lf 136348770959400) (lf 123157785346106)))) (node (node (node (node (lf 1138821) (lf 13422641224) (lf 1138821) (lf 1138821)) (node (lf 12953559213) (lf 1103500669249847366) (lf 12953559213) (lf 12953559213)) (lf 974931) (lf 15435874315)) (node (node (lf 10403094675) (lf 7379562422871689527354) (lf 10403094675) (lf 10403094675)) (node (lf 1646665) (lf 909828289865531414) (lf 1646665) (lf 1646665)) (lf 2007229) (lf 1008911876090232856)) (node (node (lf 15101075613) (lf 1026943867054456918) (lf 15101075613) (lf 15101075613)) (node (lf 53332287348821) (lf 108864000081990) (lf 53332287348821) (lf 53332287348821)) (lf 3277119) (lf 1144000075715526684)) (node (node (lf 11068532859376786243596) (lf 1130493676758532122) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 105785658223678075989245982) (lf 3408249) (lf 837764095804915756))) (node (node (node (lf 303109) (lf 16643981398) (lf 303109) (lf 303109)) (node (lf 139650863194298) (lf 828743704692031500) (lf 139650863194298) (lf 139650863194298)) (lf 1859795) (lf 123154362794070)) (node (node (lf 116558232961156) (lf 9150485886046581620800) (lf 116558232961156) (lf 116558232961156)) (node (lf 13826089098) (lf 828753601907441700) (lf 13826089098) (lf 13826089098)) (lf 3260675) (lf 125351037157400)) (node (node (lf 12013854883) (lf 1144040757645852762) (lf 12013854883) (lf 12013854883)) (lf 66526963769417) (lf 3260747) (lf 15301640232)) (node (node (lf 7449600047) (lf 138001058660388) (lf 7449600047) (lf 7449600047)) (lf 13134604257418382426180) (lf 3383707) (lf 1008900880974168108))) (node (node (node (lf 1188972293469110276) (lf 136354877866086) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 13356277955) (lf 972854491231944716) (lf 13356277955) (lf 13356277955)) (lf 8523800663) (lf 327704)) (node (node (lf 50031738724379) (lf 8265096218100487585864) (lf 50031738724379) (lf 50031738724379)) (node (lf 1695943) (lf 101166210220070) (lf 1695943) (lf 1695943)) (lf 3260687) (lf 94568469331996)) (node (node (lf 56628540153895) (lf 1130493675819008012) (lf 56628540153895) (lf 56628540153895)) (lf 52233044189211) (lf 3473755) (lf 1117009263874179112)) (node (node (lf 11437512784544503578662) (lf 137999850127398) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15504007367) (lf 1144000076588236828) (lf 12214517814))) (node (node (node (lf 94568470126730) (lf 1035927976699150390) (lf 94568470126730) (lf 94568470126730)) (node (lf 125908377182341) (lf 891813891221798932) (lf 125908377182341) (lf 125908377182341)) (lf 206716307144792) (lf 15435874328)) (node (node (lf 12684861595) (lf 1117002666804592712) (lf 12684861595) (lf 12684861595)) (node (lf 117112149942421) (lf 111063023042608) (lf 117112149942421) (lf 117112149942421)) (lf 3162407) (lf 7379562406379015110684)) (node (node (lf 90068884478223274941366282) (lf 1130514567077117972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 6510321693) (lf 3408231) (lf 109962706092076)) (node (node (lf 16644571321) (lf 16845226032) (lf 16644571321) (lf 16644571321)) (lf 61030076604459) (lf 1116987274916986924) (lf 109964048269376)))) (node (node (node (node (lf 1204359) (lf 14227816532) (lf 1204359) (lf 1204359)) (node (lf 1564735) (lf 111058526912586) (lf 1564735) (lf 1564735)) (lf 111830139851395718072385586) (lf 17046757502)) (node (node (lf 12013723795) (lf 1008908577555562554) (lf 12013723795) (lf 12013723795)) (node (lf 5973286981) (lf 7969849206241004863510) (lf 5973286981) (lf 5973286981)) (lf 69826975227967) (lf 954873077803057176)) (node (node (lf 15033958556) (lf 1117019159478976598) (lf 15033958556) (lf 15033958556)) (node (lf 53332287348809) (lf 118759604731992) (lf 53332287348809) (lf 53332287348809)) (lf 3440961) (lf 9371954881531346681884)) (node (node (lf 103365704237196) (lf 138001058578458) (lf 103365704237196) (lf 103365704237196)) (lf 193520556818520) (lf 3506553) (lf 864785693569187884))) (node (node (node (lf 11074117765) (lf 15435874394) (lf 11074117765) (lf 11074117765)) (node (lf 175926223028272) (lf 7969660049559096819724) (lf 175926223028272) (lf 175926223028272)) (lf 991349) (lf 9329000538)) (node (node (lf 10256632915856673923090) (lf 1008911876090413120) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 5033730061) (lf 101166076002340) (lf 5033730061) (lf 5033730061)) (lf 3178761) (lf 123151745499160)) (node (node (lf 8338730055520019054755) (lf 9371972933313251541088) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103971162662587912732344344) (lf 3391829) (lf 17046683688)) (node (node (lf 11215908654132681342992) (lf 137999716040740) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 13134604257418382180388) (lf 3506559) (lf 1008900881645305900))) (node (node (node (lf 221195) (lf 139654620758136) (lf 221195) (lf 221195)) (node (lf 13624729795) (lf 7969885229540465754124) (lf 13624729795) (lf 13624729795)) (lf 7986667575) (lf 900814488306286616)) (node (node (lf 85232590957989897477251082) (lf 1008916274136924232) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1843401) (lf 891813892429758502) (lf 1843401) (lf 1843401)) (lf 3162391) (lf 102265050841116)) (node (node (lf 10847144912193109418018) (lf 137998104920076) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 50033349713947) (lf 3375457) (lf 7114276904)) (node (node (lf 105015777091735) (lf 1130507971483648042) (lf 105015777091735) (lf 105015777091735)) (lf 1892581) (lf 100064618266664) (lf 126456051843126))) (node (node (node (lf 9961593105864873607178) (lf 1144014369366687798) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 8412670170696942895236) (lf 7969885233938512265236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056315) (lf 837769590141796376)) (node (node (lf 12684861589) (lf 1008922871206690900) (lf 12684861589) (lf 12684861589)) (node (lf 9003002018649834406084) (lf 972885277557686320) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3195179) (lf 864776897476165660)) (node (node (lf 94569476931722) (lf 1130494776001740822) (lf 94569476931722) (lf 94569476931722)) (lf 15101305045) (lf 3441003) (lf 123156845821996)) (node (node (lf 11585104751532957909018) (lf 138003206307928) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 109412288167125515646877738) (lf 12885426187) (lf 123158187999296))))) (node (node (node (node (node (lf 286731) (lf 139650862661696) (lf 286731) (lf 286731)) (node (lf 9224227824150620029082) (lf 1103500668712976446) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315693613) (lf 704523)) (node (node (lf 3288473613) (lf 1026920777712959542) (lf 3288473613) (lf 3288473613)) (node (lf 12027736546106405347394) (lf 738672805482364950) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 2089211) (lf 954865381221548056)) (node (node (lf 8117414155484147122316) (lf 1117009263874228308) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 52232775721031) (lf 891817192172601406) (lf 52232775721031) (lf 52232775721031)) (lf 3244337) (lf 9150485866255372320796)) (node (node (lf 26941055131685) (lf 1103490770423824406) (lf 26941055131685) (lf 26941055131685)) (lf 69825498701915) (lf 3482023) (lf 139649520484396))) (node (node (node (lf 1597579) (lf 136353669906516) (lf 1597579) (lf 1597579)) (node (lf 96114251522628260181950494) (lf 16845226078) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 2056439) (lf 102263910383674)) (node (node (lf 46731190542357) (lf 1144016568389943354) (lf 46731190542357) (lf 46731190542357)) (node (lf 14564270277) (lf 972859989193064470) (lf 14564270277) (lf 14564270277)) (lf 17114808566) (lf 116554004594712)) (node (node (lf 3422904355) (lf 1026943867054456922) (lf 3422904355) (lf 3422904355)) (node (lf 66526426882073) (lf 972885277960503364) (lf 66526426882073) (lf 66526426882073)) (lf 3227975) (lf 12482723880)) (node (node (lf 4228259887) (lf 1130522264061280282) (lf 4228259887) (lf 4228259887)) (lf 7181475939) (lf 3391869) (lf 9371846803936382615596))) (node (node (node (lf 882795696851353733) (lf 126458870415456) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12953559225) (lf 6272586616372495335436) (lf 12953559225) (lf 12953559225)) (lf 2007253) (lf 1144037459715145824)) (node (node (lf 100065692762246) (lf 1026926274868363328) (lf 100065692762246) (lf 100065692762246)) (node (lf 5302214727) (lf 972878685588357156) (lf 5302214727) (lf 5302214727)) (lf 3178765) (lf 1144037459110920216)) (node (node (lf 125905692565667) (lf 1117018059967381604) (lf 125905692565667) (lf 125905692565667)) (lf 1117015867454554312) (lf 3408215) (lf 102260621656104)) (node (node (lf 12282388627) (lf 1130507971215212582) (lf 12282388627) (lf 12282388627)) (lf 1892455) (lf 109960223064088) (lf 1116987273641803820))) (node (node (node (lf 1400971) (lf 8265042165009354391606) (lf 1400971) (lf 1400971)) (node (lf 1613893) (lf 828753600833699860) (lf 1613893) (lf 1613893)) (lf 17114783927) (lf 12885426200)) (node (node (lf 837755303000948874) (lf 1117002666804461640) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 6107619411) (lf 7305793449980110340134) (lf 6107619411) (lf 6107619411)) (lf 3326231) (lf 10469720092)) (node (node (lf 1035927981061849222) (lf 1130488178797658132) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1810525) (lf 3375461) (lf 1144040757645852712)) (node (node (lf 9076653868811560468630) (lf 16845832240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2040037) (lf 126450682626059) (lf 109963645616186)))) (node (node (node (node (lf 548899) (lf 123158724870216) (lf 548899) (lf 548899)) (node (lf 12953559227) (lf 1103500669115629636) (lf 12953559227) (lf 12953559227)) (lf 13503584176538181550126) (lf 15033491552)) (node (node (lf 1812111379) (lf 9371981917422762115126) (lf 1812111379) (lf 1812111379)) (node (lf 1035937878814244998) (lf 7969741119849947774998) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1711434936395595868) (lf 900825483422728216)) (node (node (lf 4228112407) (lf 125351037190230) (lf 4228112407) (lf 4228112407)) (node (lf 103367511432038939215151174) (lf 909835988728627270) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3522871) (lf 1144000075715493916)) (node (node (lf 59926672416805) (lf 1130522263792844822) (lf 59926672416805) (lf 59926672416805)) (lf 69825364451415) (lf 3506547) (lf 837764094731173932))) (node (node (node (lf 7158066364012550996100) (lf 15301640278) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 140200551866551) (lf 6124985642184786214924) (lf 140200551866551) (lf 140200551866551)) (lf 2056419) (lf 109960223178824)) (node (node (lf 85771907383428) (lf 1144016568390074426) (lf 85771907383428) (lf 85771907383428)) (node (lf 7181393995) (lf 972878684917268506) (lf 7181393995) (lf 7181393995)) (lf 3187075) (lf 1117009263874179096)) (node (node (lf 12013838499) (lf 1144039658134208602) (lf 12013838499) (lf 12013838499)) (lf 66526426865737) (lf 3408201) (lf 704552)) (node (node (lf 7449468971) (lf 1130496975964553252) (lf 7449468971) (lf 7449468971)) (lf 15369789603) (lf 3506557) (lf 1026915279752052780))) (node (node (node (lf 4899151889) (lf 15301689444) (lf 4899151889) (lf 4899151889)) (node (lf 5033730115) (lf 828753600296828940) (lf 5033730115) (lf 5033730115)) (lf 8121147479) (lf 954848888546885656)) (node (node (lf 5972893717) (lf 9371972915721065496640) (lf 5972893717) (lf 5972893717)) (node (lf 7449731143) (lf 972867685774458916) (lf 7449731143) (lf 7449731143)) (lf 3162383) (lf 10469310492)) (node (node (lf 1026915284114751620) (lf 16845283422) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 136354476007624) (lf 3359067) (lf 1026930672914726952)) (node (node (lf 34638307680295) (lf 1130514568285077542) (lf 34638307680295) (lf 34638307680295)) (lf 13208400242012121219142) (lf 10469212171) (lf 105565330604086))) (node (node (node (lf 774704907278172292) (lf 100061598629942) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6778691653) (lf 891794094777827348) (lf 6778691653) (lf 6778691653)) (lf 1693419988264583256) (lf 737304)) (node (node (lf 1279072873654468620) (lf 9371972920119112007752) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1744981) (lf 101166478655530) (lf 1744981) (lf 1744981)) (lf 3375389) (lf 136349911810076)) (node (node (lf 1400875) (lf 137998641790996) (lf 1400875) (lf 1400875)) (lf 6241869853) (lf 3506533) (lf 100067101294636)) (node (node (lf 136352328261814) (lf 138002265882672) (lf 136352328261814) (lf 136352328261814)) (lf 136354878750920) (lf 11543085067) (lf 125356808634426)))) (node (node (node (node (lf 1204357) (lf 136352864600136) (lf 1204357) (lf 1204357)) (node (lf 12953559197) (lf 134703462727750) (lf 12953559197) (lf 12953559197)) (lf 1007715) (lf 1138794)) (node (node (lf 12013707411) (lf 9371846811632964010042) (lf 12013707411) (lf 12013707411)) (node (lf 48933166964805) (lf 972878684648833046) (lf 48933166964805) (lf 48933166964805)) (lf 1810621) (lf 105560230330392)) (node (node (lf 1573020) (lf 1117015860944044118) (lf 1573020) (lf 1573020)) (node (lf 48934106603593) (lf 972888582535184458) (lf 48934106603593) (lf 48934106603593)) (lf 3350935) (lf 8486511165991677591580)) (node (node (lf 95119232770189) (lf 1130494776270176282) (lf 95119232770189) (lf 95119232770189)) (lf 1843297) (lf 3424633) (lf 864785692495446060))) (node (node (node (lf 565253) (lf 17046683734) (lf 565253) (lf 565253)) (node (lf 139650863194294) (lf 7010429357724455305228) (lf 139650863194294) (lf 139650863194294)) (lf 1859763) (lf 126452897726550)) (node (node (lf 954848892909928580) (lf 9371846814931498893376) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13624688778) (lf 7305658340891777351716) (lf 13624688778) (lf 13624688778)) (lf 3318163) (lf 7114244120)) (node (node (lf 15235080355) (lf 136347495776346) (lf 15235080355) (lf 15235080355)) (lf 53332287234073) (lf 3457357) (lf 15435874344)) (node (node (lf 35737416605737) (lf 1130514568150859812) (lf 35737416605737) (lf 35737416605737)) (lf 13134604257418382426148) (lf 3408255) (lf 1026915279752085548))) (node (node (node (lf 1188989885655154692) (lf 139653412798566) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 13624713411) (lf 891813890684928012) (lf 13624713411) (lf 13624713411)) (lf 8523800631) (lf 5771690008)) (node (node (lf 50031738740763) (lf 954873079279550536) (lf 50031738740763) (lf 50031738740763)) (node (lf 13893198023) (lf 891803990382477350) (lf 13893198023) (lf 13893198023)) (lf 3293455) (lf 774704903854850076)) (node (node (lf 10846928735012546469922) (lf 1130494775330652172) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 51133398212635) (lf 3490139) (lf 6040502312)) (node (node (lf 11437512784544503578646) (lf 137999850258470) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 16577781959) (lf 94567060045864) (lf 12214550582))) (node (node (node (lf 253969) (lf 1116992771199778870) (lf 253969) (lf 253969)) (node (lf 1026937276696404162) (lf 972878684514615316) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16712130745) (lf 868376)) (node (node (lf 14832345243) (lf 1144024264971468872) (lf 14832345243) (lf 14832345243)) (node (lf 121510599237829) (lf 118759604551728) (lf 121510599237829) (lf 121510599237829)) (lf 3227943) (lf 864776896133988380)) (node (node (lf 90068884532267570048622602) (lf 137998642298900) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 761941) (lf 3457383) (lf 116559775957036)) (node (node (lf 1531963) (lf 138001461477438) (lf 1531963) (lf 1531963)) (lf 58830516477995) (lf 1144008872681259052) (lf 116561118134336)))) (node (node (node (node (lf 1335431) (lf 123159530176596) (lf 1335431) (lf 1335431)) (node (lf 35738356244535) (lf 138002266046538) (lf 35738356244535) (lf 35738356244535)) (lf 2023669) (lf 100064618528822)) (node (node (lf 14161207443) (lf 1026922976333479994) (lf 14161207443) (lf 14161207443)) (node (lf 1477229061188665412) (lf 7305793441184017317910) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 69826438225983) (lf 109956934729752)) (node (node (lf 1835200) (lf 1144040757645852758) (lf 1835200) (lf 1835200)) (node (lf 66526963769431) (lf 12348932190) (lf 66526963769431) (lf 66526963769431)) (lf 3522881) (lf 1144000075715657756)) (node (node (lf 846771849111306380) (lf 1130507970409906202) (lf 846771849111306380) (lf 846771849111306380)) (lf 193520556802136) (lf 3539321) (lf 7822320301741961707564))) (node (node (node (lf 13221601413) (lf 868442) (lf 13221601413) (lf 13221601413)) (node (lf 21475369022) (lf 666609716973174796) (lf 21475369022) (lf 21475369022)) (lf 958565) (lf 136348770959450)) (node (node (lf 10256777031044749778962) (lf 1026926274868330560) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1495254456089526340) (lf 891802890870849572) (lf 1495254456089526340) (lf 1495254456089526340)) (lf 3211529) (lf 7114276888)) (node (node (lf 1351717) (lf 9150621011627589025888) (lf 1351717) (lf 1351717)) (lf 123709622493385) (lf 3424597) (lf 837769590141796392)) (node (node (lf 11215908654132681310224) (lf 1130496976098770982) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 15369789637) (lf 1105931) (lf 9150593961442522431532))) (node (node (node (lf 352267) (lf 7379535399074901999670) (lf 352267) (lf 352267)) (node (lf 14161600707) (lf 828744804740546580) (lf 14161600707) (lf 14161600707)) (lf 17114800375) (lf 94563771711512)) (node (node (lf 85232590957989897410068490) (lf 109958277021768) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15034073288) (lf 909828290939273254) (lf 15034073288) (lf 15034073288)) (lf 3211543) (lf 105563585773596)) (node (node (lf 100066766635142) (lf 138001058463756) (lf 100066766635142) (lf 100066766635142)) (lf 104576584825608357357961290) (lf 3408225) (lf 136347495645224)) (node (node (lf 101717107859607) (lf 1130512369530224682) (lf 101717107859607) (lf 101717107859607)) (lf 16711999717) (lf 109960223064104) (lf 12214681654))) (node (node (node (lf 1695883) (lf 8412724203990356328502) (lf 1695883) (lf 1695883)) (node (lf 1026937276696404100) (lf 891794096388620308) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1040507) (lf 864791188308672536)) (node (node (lf 12684861581) (lf 116555346788436) (lf 12684861581) (lf 12684861581)) (node (lf 9003002018649834406036) (lf 972886377069330480) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3457325) (lf 9371810766343270563868)) (node (node (lf 102266125508746) (lf 1130496975025029142) (lf 102266125508746) (lf 102266125508746)) (lf 15101304989) (lf 3457387) (lf 125355869110316)) (node (node (lf 11585104749883086422042) (lf 16845832302) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 7315742821) (lf 13422878792) (lf 125357211287616))))))
set_option maxRecDepth 524288 in
private def p18468 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1042438115017226a419f88f7071e2392210c4870d961afc1c789a88517266c39c816d132a303c4b3804102d6265c095899d02a20f0c5e981df12f21a5c4cf8491084210c44d382fd019a02e4356828b0d6e045418a86c28517121c244868a84ab013416a825505151a5e0ed8c0c8a3b165c28e468b8d961a2c1108696981f2f4c4ce87390cee032c4bc81df181b265c0b5899a9817264424f8992981311c4603c48f0b2a16a42d34bd397a6301c24387df044a216a5d9c04917652f4e5e98c0789121fc25e9cbd30fbd30162258470980716dc2a8c5a90aa12f4e601847d180a2dfc5e985b6980b20fc1c7883297a716a42888bd29807121c42d45978b32165a600c4d700f926164cf8153130914f62d4853c894b11541c484a497ff0b2c5054bf380ca12240bf495582de2f044aa895d031626c207cc0650912025407c80e697a7070c11281fc8b6716d42d98b86976b26641fa89a487232ed40b589c481af035c1c889a88be7278c4ef85f302222f4a5b1c16d135926be1ed8b6716c525564d7895512b112ce4f08b6713bd12be0d4807d09a612cc27b84cf095e140c5f94bc580ce12240bf8183030a04845e24bf38912121c5f98ba482b72e940ad83cd13bd2ff64bf896d17f7032c05e49af831a06244d74bf983ba2fda260c59109812fde02480c897d305ac5f44bf587ea273a5f9c1cd04662fc611d81be97df01f45ea80c097db0c344ea4beb8746047a15ac069056901ce031807292ab061c4aa4be9806601525f3c489090e10cc2138bb503ca08e25f2c9cf079a284a5cfcb9f03752f8e0e68ba4968f265c4d283cd16ce268a2c4c41d091e2d1c2c444bb897612925f0c9e3021a01845f0808900f92f86244848709a612cc27b815b039a08e25efc5a309f92d8e4e789f901122d8a5eec087031a06ea4f3c2d313cd12de16582cf1425001627a84f9095e12dc25e852b00092f6e269807c979f01f426784d3095e12cc25e8527000b001402c4bcb8b22149a4fcc12502b1279e03182b4936b094c1868288930727bc5b389ec82a701940a944c996ce2862143c28717762ebc5da84c913b5257e27080bc8be7022c0488b3d133113264f389ff050e2ed45dd8489090e08d411c81e10992257a000c055000202f2264c983031206bc02f804b099204240438189047606bc02f85f301060b145ed45f380d217cc1fa89f8899308ec4ce8b3d176e005c01480eb029626d40438039179601b40dc84c90b4614124f3cbb513cd2f3603482d301050a1e0258bcd02562f3c1434bd589c216442694287979a018c5e4804b13fe122424382350472020c11d81e117822f540c28bd7050e279c0d482c501122f6e03e84d7037a142625b8508850f260c084899c800b00141434bd780ba017c4cc4bd5825600f40a54bcd80c62f2402589ff0912121c11a82390476076c0f0808317822f345ea89db1306279c4ce81af02122f5a5ecc40b0f012f5e02e82c501122e825eac9e7136a061c4ed44dd8b4213725e9c30d01812f460258bcf83b6057a276c58109d92f3624484870472076c4da8bcb82da279a5e4c4890266060a5e3c1cd04762efa5e2c1a50912121c03e8ba109a608ec259823309ee07340ab407180c601c25e1c10901792f060798bb6977f06e45b08156977b168c2754bbb892612240ce81a11773019c09681828a47168429149ff976a27fa5dbc48900ca03925dac489090e091411a4bb38126030a5d8c0bd00aa13742d084bc89b7168c26d4baf89122eb6033817e975712dc27c4ba98b6e15ee2d4857a974713e403e84b709ad054e2448ba2829b053400c8152974f122424381dd048a08ca5d2c12502ad2e8e04d80e8974306e45cfc07d0a0616842674b9d859a0b2450d8b6714412e6e025812b02bd2e6617c80b4972f012c0958160972b112c2518b3b967611ba5c9c04d04aa0a3a5c8c01b005a052a5c7c4a3097716cc25d85a58b4a123a59ec4890a1f019407444b988962cf209bc4b90a1d04d609a813708752e36223849897170dd41cd4b89889a11ba5c3c44b16f52e1622c8283061d2e0e231844303d211ea5c0cb55005d2dfe22b84a48a1716d42854b7d8a7a16a42af4b7b88fe12922c6c0bb03ad153e2c6841c8a7f166429f44ef8a9e16d427744a9890e117c25445138aae15942894b798a762dde2da854e8a8b16d42a241c98912081c10481c902f92dd622e8321062302ec1884b73842e12625b8c46f0732165c2cc856096df110418b82e305e12db600b802b04f12dae1058067025a05f25b4c22b040d2d9e03482d704ba0ae25b2c093015d2d8e0dd8b6189ea1684281420b8912082a5afc48716bb085424c4b5b809a0a2a5acc52907af160427143d5851a0f541eb843a96af123c2b585990b552d56097813108752d4e02682d705152d4623c8350969f110c22f847a969b0e8424c42b380d2095c1594b4b85aa0134150825505190ace16982b296930db424182af08020d7c247854f168f16d42d24b45887a11c41db8b438b2a15a62d485689683123c27f85870b592cfe241836d055e0d9259ec47109462cee2c98b398b6a16ca239c43d089e0c9c23940a18142038a59bc43d066a11d259ac43d08a211ca599c2e905d600ba598c4850386087c0fd41678266059a597c36909060e14173835e965b0c74596446f887a11ba596c283053d) (ReplayFast.packedGroup 6 0x35c213842f05020f6c1e5805d176201f4269859109ee133c2d085030be612240b5815b00ce2e7c0df818510c206040e6812102ad056e1408487091227940ad83cd1142089449a417f830605fc0908185136117ce06b85f313ea124c4f6898305aa30644ec83f50eba0a8c47280530d7d124e14389c113ea124c217842709120a041e683db126222843ad8169132a05bc1fa817113de1ee44f3819c8be701744f4810b13ea06d403e84d70ab6160c2f989ed05aa01344f489f5036a27cc207c49f081e0a8c1e382908be727a408580d70d6e1ab42f989d89363017403e84d30b2213dc06b816b1742055c0e688608d6f0a04213842f07b6121c4f489c113ea27cc24f83cd126917ce02e84f900fa13442d184eb02de035c24486b70c46037c04580910be526b64f9830d1301253e4f4862b13e925365d881af835e27fa03fc07f0912060c0bf8121030a2efa2f9c0c51301145628a85f30c7a1dae31584f48c7b0b54501462b890e12240fc849f114d17ce16a8a1a8a2b0b544ef44f5891228644f18a2716ce07e45d18a1e895f035c02e8a2713c6136450f847d84a60ac21e5c10b021a2822093c12713c50f260338b650c790e5624f8395126a0c1c14189d3055623a2001c07d099e168425e805900062e721cac49f07290ae601582b6839f01f45ea80be836301a415c41af835206cc4e0418f80ce13442d184b1099e168425e805d0912060c00c8029024204b44d6803502da004402c808f05360a644b589d31732272206cc1a70362270206bc4d9035e035c04489f281af06bc5138a1f05960364504812713c60fd406b828713a9035e0d78a27024e278c02e80d1090e12244f9816b0ed612bc06b874a824f121c244806717922ebc4ea8183047208d40c281b3024204b40e6823b137605a40ab84f50b42140c0dc89f281b306bc51382cb00ba042c0da807d09a2168c27584fd031e1ab44f183f503f2049c0bc800b01b1063e0d78a270596017408581b500fa13442d184fd13aa063c4f183f503f204940bc418f835e275451382cb00ba042c1ab835d13e605ac03381b500fa134c2c884f7129e11f42448b9f030a0604090812d173a055c4dd83cb0792073c0c78588835f06bc26cc2d305690d664ff8a0a86ab13842438489047207342f9897f174e276a113c9d7143627d4508816b006e0a6402c41d380fa135c2ad8583081d06be1ad8a2106aa0d6443e810d00ba25344f081af044e136450283f300fa134426984d50b4616442c084fd09ee145414381d289b32784243848903f2127c316862b0105089e1ad8a21129a27840d7887d021a017411383f300f9089e1ad8a21129a27840d784870912134c2c884f7044e281411c81cd183a0a1c4e7422789aa160428a82d51426020451081af021a07e424f822709b20734064494d86b6288443e810d00ba0fcc60589b087e702244f741d3835e121c24489cf03a6281411c81cd1839074e4e78125035e2534086805d08fa07e424f817302f2089c20183f303a526c624480671792060c4e7801f005a048409681b3136e01f40b48035099e2e742d083c713622f9260ecba502d627ba605c08100fe0d6c510887d021a017424384891792060c4e78029024204b40d989b700fa05a4269859109ee055c0e680c30472302c0e88a0496c305ac5b08ba492bb0224042895c8983130403e4c1b82d62e7260cc48900ce060c00f8c1780ce020a260c4d30982016260ac3d90521304e1d182de9227289c18689929137121c4ee897f13c62794186849f122513665108a1f093e226a24ec993141602440fc80de82ef136403e412786de07e423e848709120fd41ad835d115e05dc0bc894f093a049a605c99106b6262a4bdcbd7090e12244bd88a701be0244605497b92f607e44bf89e3093e0c341ca4c11819602fa44dc4870912229c44d835b061a262a5dac0e5176a26aa158c3f5056113960d684e4981f07340af41278252049c204858892bf16444af44b7896e286c1638a20981b133c03e4c0589f2069c4ee4bd397ae26645e8c12517392ec65d881b3036a271a5d8c9d70362282a264c4c9143d26c625e89b083a7074c0e7858897470fd44514b9d974605625b2c3f513b92d865b081be93630a3414a80588b1716a42c5841c8e7f088439f4861890e1224430821f0446229a4d3c30d135113e60d681a313d103e6018803312ae03e44b544e5836a2792000c0010ab613e40ab800b00062ec2000c4c509ca000243ec2d117392186243848910fa0884430499d93d207444c04995891226c45dc89d892f725ec4d540c78092031a4bdc1f913c925a6096819c92cf024c4aac049018914b628b852c91ef03ec5b246c389a201f235bc9d903f227a2356c06717911a5e0958bd08d170214036805709971304265451183f205ca210c36905ce0e141b0428b870a24f2072c28b01ca2f045dd419f887a3012072c28b02a6067c210897b00ca122407280f112d2032c33b4421851610840a58029167912460db824088430194244801701d1067e39c816d027e0a2c0328b3d178200a40cf8bf3084225544ec44218516019409f8bc1167a00a43c1819f892612240c1819e854b16a4288428b90661ce44cd899d051611e45e9816b132e077c4bc8421069e26a4152830d1345108639c842100a6266c4ce8c0f12ce05b44ca847903ea)) (q (ReplayFast.packedGroup 6 0x14003c00702b101fe00580e501861ab406b815302e6030c35680d7091201940748095011600a4113815309ca01fc4c5897513c2032c02f80dd00fa21f450f40dd809605fa03fc0c30d5a035c244806501d20254045802b0052089c0a984e500fe018406e812700f9037600580e50d5a056c02584d30b22138406e83f5181e2ff206ec4cf0b4212f40258977143600cc0658057052a0f6414740c38016014403f8bb10186122403280e9012a089c0a980dd0562260a06ecbb100fe030c06e80f9024f0b241658a2681f32fcc0c2806109120194074809501162edc075822702a601f426784d30b42164426384bd09c2049c0ab80f912fa25ac03680cb12ae01540cb8b6282af01841aa4127930225bc09389c081bb05d406e40c3801626ac06b899b134a268c4cb8061059601440b5808900ce002c244807d099e134c2d085910a0613dc061897903a20e540ab40c382d602240338489018600a40c081850375030e02680c480ff002c07280c30d5a035c0a9822702e6139406b848900ca03a404a808b02a60a0425b800b01ca063c030807d09a61644270815b00fe0fd44898c1112ed01fe4b6807f13c5056e0ad8992831f27844c58975143e017c065830d039d030e005805117620ad40328153044e1224074808b012a0a0425b839100fa134c2c884e1049e2ec415a81530722122403280e9011610cc21381e7044e0a0425b80c3031e2fcc1aac18506a90e462138281085e0f6c0308a211316287c5f2830d0c710d560b58b9e831f27bc4ce8981135a01845f740c3856a054c1138281096e063c06180dd13de017c0928be518350ad61408427085e0f6c00589ab132e0f34005899b02d6121c4d4849f0ecd00064c4800112e50ac64e7898b12ea05ac000c1d101960002113cbc112b9063e12982c700c20364244806501d20254045815300fa133c26884d30b42168c2c884bd0962138427b818f044e093e4be896b17da3042113c48900ca03a404a808b02a60494008803312de25940b581d11749063e244806501d202540a989d912da25fc0c789be837f13e460289d8831f032c5f441758912019407480950116054c00580e500c20b2c1fa89bf12da25fc06581d1017a138c2c084d500fa02145e0895881bb002c028848900ca03a404a808b02a62794513817500be21f4271858109aa01f404280dc81af002c5da40c3884e10bc14083db13c6035c061417f82be134c0e6895e82eb264c4bb812713ad05ce08789931316056e1fa897e824f07445fd40dd9782258a06bc9e5079a26fa061c48713ca26fc4bf849f03a2223a03fc30d1821016629184bc80a3043c089899102a626a2005c0d70016022402c895d13ce0fcc4ff849313da0b5460c89d907ea01443ae40598016022406b8059129e27ca028c0510546239202cc0d700160224243895d13d227d44ec806313e62f2424f86b713da1d8400580d7090e014415188e88017002c43e8a27059e0b2c264400b81ae17cc00589ff050e253402c8391085e109c24384890e8e1d843ae840b02e20fd44d7875a80b3002c143894d13fe17cc06b842f084e121c02c8c19137e05ac3b0875d08161d6c1ed828117c212ca02cc00b050e25344ff805d00b201f4086812680b3121c00584890472073411a823b0be60b54143894d09a616441aa8059031e273202cc16b00fd003611c81cd046a08ec5b0400b8be6035c02e83cb00b21ab4602807d09a2168c27584fd0a66030c0bf800b06b2280c5b38a0507920fd4158800d001e036c0ba80eb030a062403a8960801730141e5805d091207e431280df01ba002c04780eb02e606140c481870ed6056a0bfc0c3079601742f980590d5a301403e84d10b4614cc06b817f06b211f426c8a0482ff030c1e5805d0be601643568c0500fa13442d1853309fa13ac06b848903f2189406f80dd0016023c0758173030a06240c3815b0c5612ba0adc97712c626f4020806e8187016435680d713b6030c28a89df0193012c1518c148187016435689dd079601742f98c0500fa13542c0855909a2168c275804b01ae034406180c912f5030e35681df113501661e585f301ae01745d8807d099e134426985a10b46164428184eb0a6613dc0ad80590186280c4e3835916ce05ac50289f905620f1c1278b4b1401030e06b816f0a2a2ec424481f911460ad40618bf513ad030e1e5805d01ae07e406f808b0912188c24388a702d62e944fc81cd037e030c24e405982b60f2c02e8bb100fa133c2d084bd0be605fc501863d138e2774026816b044e2d2c500803700b1089e0338489078e1afa0bfc15b079601745d8807d09ae156c2c1817f13ae273402682d5081e27520bfc3cb176205fc11341bf8912102c4518221037d016602c82950521089e0ad80d7090e27944ef8515009a13d424f8643010505fe03385f3091205fa0adc3cb00ba2ec403e84d30b2213dc26885a309fa13ac26785a1097a17cc140815b044e07e44e3835902d60f344fc4227884e10bc1ed80d700ba121c24488a3114e189406f80dd1142002c04780eb081605cc4bb8227030a0624021806f12c5056e5d883cb0be60174244815b138e27741ac816b00ce0f3435fcb9d072b04840c08185173d056e06b8427085e0a041ed83cb00ba2ec403e84d50b021564243815b13ae0e544ea418f85a6063c12989ce82b7) (ReplayFast.packedGroup 6 0xed2116c467045a059a3aec26b07691d6e1d28405076a0afc17f856e8587082415a82c28ea70da41c3835e8e9b101c0a081b703291afe01f806e8d6f2b6c14c8adc8d172b4c56f83f515c918f610e863988ca059a315c1410779189600084988c47117c0b94617839610ea2f9c5650735081610285f186020bc22f3c381042e2e322dec33f024116d610a806300ce06722d9c3a7076d169e031806700ca035403585a71492061c52345b1855e0fe22d7c2af06bd16b617282f28b1b11742c645ab86e6081a2d4c2af07f9169e031806700ca291455481891555168e10482b10769168615c83fa804b0054012815089e313c41fd45998be2100c30b459183ae04de09b859e8b1f167459a4589870e0d82295c52b05e1161e099816082771d4c135874c827304e409d843a8b0b154427f458380e60864038458188a60f222bfc12d030115e62d985928aef2d0c1f943bb874e0eea2b9c43d0adb301c59a456b98060d8205ac0410169132e265806c8acb0c14113456388d210ea2adc09b018d15661fd821d02de038a2abc41307b1153e11481c501c5153659c83d88a970e941db454985c60c5417945438522159a29cc3050b7914de1be849881730df409040b38172005c0594533872215f2298c44304ff086424c427784ee006c13f452b8602089a293c3870a430da41cd44e987fe13a228fc53d0ad20ed420d82f08a2f09cc0a9451584120ae41fe4511843a05d2280c53d071213fe2af839886c70e1c1b144fd8602167423744f980ba018427082e50aa614fc17944f7889611ba27ac211093113861b584e089e7147411f44f185720822275c21d047d13a6030805f09c51396603846e89c70e9c1fe44e185ca0d92003c52b17962eac0038bda89af0184165835889ab005c0a544d3807e01c2060c30d08f62d6406044d189a22bfc14e8afa89a30a6414d8afc817b043c0e880bc899f00fc03944c987021262130c46702e5097e130825f0875131e18480be878b0f142a9835e897700a405744b9839a2fda25bc03b00e112d61d18b5081570934142408f811e02aa259c2a316b512c616a8b5a895f0b5416f4103820612620ccc199093104160828070895b00b413d44ab88861262253c03d033203fc03744a5807601ba12dc4a300e1096612d82590875128e07f84a18202126224ec03d00e103ee01d80fb00e1124e23f84ba87ab01341ea448f80be144223ec06108f911ee16489b488eb016c345447188fe12e2210c47f1729107623f8b7e881f12245b443fd89020ff21fdc48107f50fe624083f886c7120c1b1435f89060d7a1dcc43f07710eee21f83ba81b7017406d40df80ba037a036c05b00d90bce22082f282f3017c0bc43f3887a11c21ecc47f094107ee24281fa86cb120c1b2436189060d820ffc48503fd07f624281fc879710f423a42f188820bc21e4c47f09450ef621f83bc876b10fc1da43b7887e0eda1e2c5990a9d0e562cc8548872316642b5420d8b5208321aec59109e50d662d08c0c86af148428f43558a421402182c5650ac50c0e2b28556860315942a142ff8aca14e217ec5650a610ae62c3857e856f161c2bb42b58b0e14da158c5870ad90a4e2da8578852316d42b9428f8a2e1612146c5170a990a1e2c08558850316042a5424f8b4613c2125c5b1091d089e2d7848e841b169c24742098b5a123a103c5ab091d08162c7841c802312d400841bf81222f0a064c2d5019106be2418420832f11fc252415f8096057a0c7c069056d058e025816282c3012c0b04165809605920c1c067030505f6033817c8303019c0c0417f890e12b20bac489040d05ce24384a682cf121c255415b888e0bfa0acc04d051901be031806e80eb018c03a4157888a0f120a9c4470609049e22383008243111c17e40f9888e0c0a074c44308f5039e244820c81cb122410440e389120812050c0650141037603280e281b3019407340d7809a0a3a062c04d0521030e12e8b5280ff012c0b3407d8b0e13fa03dc08917d101de10a819a80a30134149400d87121eb2005c5a109d100161ae83570b11000e1738b48800300041438005000601dc03d80010016121c2448997133605ac0068067175e060c0c28235047204845e3400d8016000c03b807b0002121c244800d1331000e0008051050e00140018b670002002c2178427132e268c4cd816b034a27fc1ed82cf079a2f4c2f38bc480070004143800300a3089c044800b1335000e00081af000600160a98be70001000e000821d0016266c4d2899700060b2c1ac400382d6002c4d280610002121c244807d178a134c4cc859109ee2f8c11c400180161224000899f00ca03a40158003056e2812001c00b0002039400189c70d5a27741fa83588007002c0008985000604445044003800227a40058985133e122403280e9012a25c4065822717d212f42d084cf034a01845ff807c8003002c03f800100961ab40df805116ce01a40058489000600144d1400380d2122400180050016266c4bc8bd713560224167807d09a6164429382d30362092c12b89a10532269c142400385a606c401580c48003002c02880d900fe2d9c03482ad00161224001898313462734044815301d205ac04a8000800701fc03484890006001615c80e880070364156800b1356266c4cb8b47059e02240b582d30362095c4d082990006))) (q (q (ReplayFast.packedGroup 6 0xb400d80de93230ea420583f893170e9c24085a2931301ac160498784de00823e0c20f038a08a40ba4265880a10243e04257881218aa06fc26504ae037a4c2c15707d209e24c1c3191059103e216840e930308bc447497f84de172a4bec3890be5098e13181b092f71cdc39e8739081616024bcc481074e0ffc4bbcb57076d1916322861089eb122427a435f871e0d7a4bac3850be525ce22a838f092525c61c4890e92df025405748a3887a10fc42845138446228a0ffc51303fd170622785c092db00a40c144e387fe138a4b5c45704460f223f8c3010add0f6e23283da8b731fc42dc48df86320cbc46f4965813603722ffc47f0bfd258e22584c70af925862ca83ca92bf0c5c416495d85ca13845bc82f092af006c0a843cf85060f3a4a6c12d02ad25262278836914713cc59a41498292055a3f8c597033d1d9e21e8441104d17fe1068595033d002e00585fe8eb7112c5a246ad871220ca322c43f0a2918de1948315101518be18f86a68a2b12041ff83a70a2918ae23f85eb889613922f4cc070795178e42883ff10b1178624284810fe1177e0f689fa8baf0ca419588168b9311fc240885a8b830c7c27245bd86560cb433c456584d61d6a060c11101810e361ff838c891f0ffc3b3436386d20d8a0d6c1ad091d11f6163847c88eb00c423a4471887a11c22a4c37d0b79141604d8954883b088c20e44f986e21522265c36b09f1103e107840e884f017403089a516ce268c02f89990d5a265c4d5842f084e132a082c03b0209132e1e683db0c29131e2cb83f2896b0504203854a87d700a400b8150877704ac0b1415d824a05721c6c26f07750d661be815a84ff11642278455129108d6018823484fb1b34029876c8297112c0a5425b826605f211ac08509960152100c3eb02d617220fbc23504c208c209ac6cf0daa050437540bd86fe09fa040c13502c101ee18d8321064e2422010c4050769002e040829505be18dc05e800b00420a5414d804905322a844ab898d000224c40258a8f152205ac03d8a43169a18ac544818d022e08642eb41bf86d60b94178414b96760f6207ac565073d037e0a58156817b141406585c28043141401080cb0c6e002c024829b152d0086005829b052a0204024802118262a5a010c29500160a6c0408c130016253458d401382220c3405f400b8c6e1414024804d00162a4c0658b1104022c4a005c63700160a540268021002609ec1f383c3056617042f085eb0bc617a42ef82af165101ee13e801304b5002e282862f07420134000807b1262002a03dc295088e12d4322400b809a000414a804b00922fac26880890c8a131c5518aeb0196023403d81a5097a137400580bd1646228c5a680f516562acc086805d037e0d6405f81cd071a08c40fb80de898f013414a808100960124067829d153e2b9c046807b097a137416f804d00922a7c0258ae7017a2c840008b4d01ea2c94558810d098d24d611085788b8324d402685c10b9305a455f42018612172207ac01d01ea080406c49578042004c1be8278929f10d407c494d861a1722453c0f300e118d60b88b308a0b0a5428283a31145188614d829d16151416282829500420074009862f06fe0df413c8635016e188231ac01d002602dc026829b053a29e2310c04d14fa0a6453d4505852a0124000850505320a6c4a68621114e298a310c6350a0a0c3414a800105320a6c310894f12ba29c2310c94d0096229c535450580020134025850514d2272c4534505800201340248505130e229c530450580020a54026895714de1344282862092af05ac31a89570002013453e8a15114d25760b585e092af0c242f04931848e1262322ca15053a283231ac2950c6a18dc49882990536255c3228b2692af18d431b8931129f141414a8299053618944a6c27d141d06ae0d589f8926318d431b8930926b05ac2e0493180020a540268b2b142e0a745928645114f141424c45798af2067a282c01d002603f4057424f849e141213ec0210026111c222827c8c8b008400982fb04f116b61b585ac8c6f0e8c3174635809a29fc14a88a305360e8c5404631874e0ffc1db462f852a228a315c3c3114d1886010801304f6187e22284988bcb112c1ec45dd84422e1a2e6c4070c5517162e28ab902da2b622e5c2e305e1171e1858a848b83013402583eb956e05b456b401f823e18dc498804b0092004c00f81e907d6170454783e702a22ae456c816d0bb9170630285c30642183a1f5c63703d20fac2e383e50b82187a2e3c5c70b9618d419b862e8b970c8419286308b8f172c2e3831d0b910fae31b893100920fac548816b0bb10fae4518013003e0fac0a881e90bba17160b58169158117062e083210c4219140aa85e48b8317042e685c48c6f24c4024804d16362c4c54c829b06160fb4317461f8c6e187c0aa85e092630aac451455d823e085c08c454d8a9a15722e6c1550b99244e10e84a88bbb17042f080bb0bb923960b581691579229e009801f02a1228e04082de8bbf0c8c18f85df05ba1792450c21102e9093612682970509226e1c08120911f119c0b344fb848a091c071415d83560572206c09f018d0a3e27d828f081921f613a804102ad21864aa81e68a9f083c2a744ef8ce61bac053882081df13bc07747ad8912083c24c476b88ca05ca3aec4050eb91d9e1368761874e) (ReplayFast.packedGroup 6 0xc20e83810f59107623f843f03c6084c1b98265041a081c2a3853f083a27fc21f8362800710fc2b2883710b6210c4fc800285fb0bf42b74457905e213c3ed867305ce2dd42a38551055e1d4a20ec82b103a0c544bf424b8aae0fea002c2b5000a0dcc13285650b92092c41d885312e2107442782af09b2287220ec213041a0d8c2db8919083a221c0cb424b919a233c46382af12e226bc1f088ca800b0ad42b2824b06d210fc13285c9042613ac22b838706c608342db841d10660da421f85a516ee08342db8213032e2cbc10e800513be0e941f0888a88af0da421f85c90b4a2ddc42d82af134100161b485a516ee08342db8455032e06bc22b800489d710fc461843f04260d8c4014457843a03440e0817484970ad42b285c90ff6210c1b9843f04ca083428d824b08ae17cc27589de85830abc160458586d20c842c245f38d0217cc437424b8712003412587569187230c464897911a1276e0658a90910f08744ef88868a9b15341cd45f3864217ca006c387001926c61c383890d61266e205879a932f0e9c1fd490986aa15c22d0c209074e16821e8c15507a1159650482b50aca213c2b283ed056a0dcc408883b055e20bc18e89e48acb0dcc1f682b504ca159440a883f087e120c4f086768acb0fb415a82650aca24243fd456584ca1594484c481087e083428d84eb095115963fa82af0aca0f8440041bf855e09bc0df89090a82034415c899b041525e617389ec90c3213c137886084cb1004132495f85ce0e144ed81ae925710fc4bc48dd9256234c190869c8d43257c46e831b0d410ad61f382b492c710f4315424b932e092a1a9c35312c524ae18e83370d4d1406194850116dd13fe19484fe9207284c01f81068d5b0b9c1c28b748a5709a4295458f83b6038a27ec029005a0bb2072c22b01c913861b985fe892718ac42142b587d20ad2180c37712050ad62c484930bae138427e83730602205c413884110b20b9415782b48603124c27084fd0b12175c501876712560c043eb83730ad90c061b9858914061d9c180856d0fa10c061728269056a06fc15783010b1e1f7a27fc2e504d20ad40df82af0a7a1ab427f492b8926138427e83730b12175c50187670ac7301c59a87d289fb175c40787d91096207c27e8838857f0b941578329056b09a417882bf056a150227ec26908a213f40df401189da0042270c9810926175c4d88a170ece0ddc2c48a03038a1224113820d060616542708563108113862c4821309c22184068826712562dac0ab456386ee20341348b890a56158c41e4589880210243c144e18b121384157885a942f0ddc40788390f7a09a443049b18926207441282af07ba26c2509c073020d09e600c802d04f1158e170856292070dcc1b68902932b10542954563888a0eac2b1458985ca16223dec40108121ef2485c3870f2d241624184811209236e485833511b524ae21b83af125508f60db823c92bb205c4258329104d24261b5895c8baf24242eb81c90d5e01ec480490992122654509490991fa242419188d4942723ac18b89168d5b1ab442d4a11863e202a505c841063e20aa504c45f13d127fe41986770fbe27fc1738b74940b27d44258835064219e2501c483090220fa500c451089e1f524ffc83f070a20ca4fcc9f910860e1441b49f987120e1c41549f593e619c4193882c93e70ce418f866c93df10f42f441c986720c7c19a869e81c3084c4d280e10391274e4e98327067623724e9c6a106461aca0e4c21312aa274a072c0e500ce0722207c40f13d127b61c28b48839308ac0e449d3838a08bc23389d303cd27a6115816693cf16945bb8b3e86c70abc1b147c9880210243e44975890625d2471c31f066a238a4f2c3850b0b161459749e388e6248a4f0c33701e915661d4840b0ab216024e3c40108121f1a249c38104261114244849888370abc4d74353833e17fc2c98b3906a60f621b1c369090216945bb820905720e1c1b1875301a2106c20a83fd092605bc4e3435f85ce0d7a4efc463038a096e109825a934b0714117817490c3120c4d2425b82ea038c070825b10c127761c48b8a93b7154c1ca8b7492e30e1c4b849cd870e107222bc457139927661c78387122d275e1b9836d10712756109849893a7096c07149cf908e0da441e49cd8446124a495c17d0415222621e856d111121fe1b9892a90f321fc1b4887892570db449548c586e60db446249cb889a113c48f49c9887a13924e3c21d01c92646021827a92c7258c4c849c182821cca38dc37b06e61c6a37cc37306f61be24dfc37306f61c724dec37306f61ba24ddc37b0dd526de022804101f114465c380d10a2126d62058991175216024a6c94d02f926c640e88290eee207c4118403070e26ba2bbc3ff0aee1d824d7c99117520f624d6c4070419123e136848f0be317c42b749ab845605fa4a6c3af129926a6202826f0a55269e194826d05e10f66205845307b12696172852a8a3f09bc28f4915871e24524d1c141168926865978836933f029c33d499d861a28fa4cdc16f09c5078e0e2854f0452118c0f4825b03c526661d2844d16890f3e1d4840b079d265e1ab8490932b0c6419788dc8a571104295451590ba102c42a439197b21e1a06fc0df031d0e3622683f2858309bc2008441044e081c28a82ff07220b040c5838c9327082415c899081bf)) (q (ReplayFast.packedGroup 6 0x2b0227fc4ff030e063452944ff9496062455d42bf8ada1e4207ac11501ea111410b81b38702189207ac217088a189427f82170d7a06cc07a81470306067207ac3670ece14fc2e48767057e1a644e380f510951a6627b859d060a1a620d9c4ff01ee0d9c10b86bd0f821acc001818509b2092410e8b9b0bae0d440d986b190961d4c35841b386a206cc2bccae115ee05ac39e41b388422abc5708a5915ee2c5c2bc808502d6017408681b305922e7a26ac02909a91e7e48882af12411e66576816b160113fe10b844509fe189234cc39f0f7a258a15fc5c90ece0afa27fc5d70d7a13fc10b81a10ece0d9c2e482bf8f9217a415f44ff8d7a085c0d0836709fe212c3de87670c5513fe3b38699138e209c42084ff102d1e2600c802d13091ace3e081f08a7f0ca429f86b312b91ac63aa86b10ed11a662c4862a8adb1a643c783870ad91e0e3de862a8ec710c424c475793b224441c489288ea72bdc0b58ae08e8b1eec20587b88e83088435a46918d221f2a39fc23d12f51b0648587988d7b040422280ff0c491aee110823e8d6b1e1411e873a8d67146c20185fe857f206449d890d128a0afc4a546b18ebe0afc3a845918896164427b46a98442217a346c68d0e7e1d0212cc25911ca2ad20e4c1c913a51a9e0f2809f08751a464a581711161052e0a58691126a1a663c9840b0f291a464cd879c8a7f14fc4ae425982da0962346c223044a1d12340c9f9101d197e22286248c8f0dcc1cf46418306066a31dcae102d22b1a15fc401057d15ae3238641070a18ea289c5130ad50ca6194865f11b50ca647c890d0652251232fc32f065623b232ec21f0d1918de4d886bd071e1aca2f5c63711b9179636083850d7509664728ad48397072c12c44ab86fe12aa2e6c097013210ea235c46b087517063b18155127d16e6226891e8b6f0fcc0cf89ca8b670884238456d8b7217922b5c56b1175144e28983190a260ccc34945118a220c6419986b08a2722e419386908a231aa419388fa8663144c2888331063623822b5c8c106361a622b2c815064620ca2b1c819064620da2abc32f06761a9a2a3c5470f420cec32f454786460c9c32e453f8a7e0cbc18c87a08a7f1ea4191879e8a37237c46b832311fd144e48086af064a2362288c6a3062e1ae2275c3a70eb90fc650183f1107d13961b68842846b063411a41bf837e111c1fcc00306c312241bf89d486230e9c1fc425b871e0c42102c115000506fe10281bf038a0d8441f848309d62092102c25b037e07140e0836109020e9c21f837704de13943bd876f05ca114410244e5858215aa1fbc0bb152d096e0df81c506c220741b683ff090210fc2b141bf837e20941bb826510c220fa0dfc21307ee096c0df877a84b70fdc10981bf06c2096c421844b0a210fde12d8361103a0ffc21f882906da18aa1f8c36d09c9096e1b0825b07e20fdc41f848309d70dac3c1843f080e151a1fbc25b042606fc3bd87d708a2038439843f187e2096e233822f04b50fc640e836d06c2146c482843f0ada081c2cb8b890ed621b2188c2e706210d861f883610a7e209a1f8c00304260dfc24484aa86c724240ca436186da0ddc483430386da0ddc40e42b584d61732125c38102b5000e00182b5108a0ad4001884f06e60ad418183610802071421681c10a26000c4f484eb087a20ec1b1882f089625c423782e7090216542c985510af6162c59c8b2f07ee0fc4125436186e60d82275c31f09d50d8e24087c508062222181c51300060ad42ab85650a26000c15a821306060d842468369125e243c225831f08de16542c9857b167215640cb892d043a11a412d43618aca144c00182b504260d8c20187c50f5e1edc006844b063e0d821b1c5650a2610f42408003056a084c2d2890f06c6246a275c3390d690c0e2b2851300060ad4181887906d2231c49784eb121d0c0e2b285130902000c15a82130b66100c3c487c50f5e1edc1c4831f05ce0c0c59a45b3887a08342d285b7121e246c45f89cd10e5155e0e285568acb26042b245a5887a17022b2c51300060ad42abc77f13e60dcc2d94513856a000c2d24511844e1cc2275c31f0a25124e240836d13cd000e00189f50925000e00188490926000c3be882d089e1592249c0030aad0d86173846f060716542c98551167214441b0422787fe050427540e1874e0ffc4d1400381c2000c50240e189260da42418681087e084c0708783080e089c1818369090615b43ef8833035e17ac06889a510b5038624986810ea603841ff843f0eae0ffc1b4843f12ea20da3abc3690c551d4e2498681087e1d4c4bc87d48ea70ffc1b48483087e15b2249c75309361a0421f80030ef6282c1b9840709251d4e3a9898110851d4e34080030ef6282c1b9856a8d031a04001843f10b225e441a4681800621022f9c40707fe1f1a2d9c43d0902100c2b687da8b4b000c428456b880e10fc501856d0fad115e22b83ca8acb0ffc4e084ea8aaf000c42545478ada1f7a20eca0306560dc420e453f8f0a210416088588a37101c1ff87aa89d711bc22bcb430b65107621f84e483c70d0c474400383c6000c15a884483c7000c0f18848800b087400242c189020b020f1c003023e28244268839105a10fc173838f1691001622a82e7071e15ac5bd4003800a078c2b282b50006214c4b884571075000e0028443056a) (q (ReplayFast.packedGroup 6 0x7401180291482003c04182d505a628e451f8a3b093e0d6c073853508fa187451840e7947e0b4c51d835b00f213b414380db072603ac1cb8118801f2904073809b145601740ed810b02be28bc0078c01175600ac09283cd096228e2092c21d02be28bc04e809b0052187451884b902b9003e16782cb001d039e073846917ed039e1e38a41013628ac085821d02be28bc04f809d03b6005c014895312a210ec1d5861d1462039c09281f90ab606b40bc818507ea28ec0d88619029e28b40a08a3f02ce127c45641b180560b140d8455b80ba076c5ef855b0d8518760c188a102f9057e30e802902bd076e316802902be18b452081b503b518b651781a5146512c615184b0827304e40c14055811201520edc1db146d156e1688a3e839b07340af41e19452078451b400f9476003c51c410d822204342ad8a288c57031c5144627859a28fa30ec1df1469076e0ed8a348c33017c5e8455b8ab628aa307c3f10cba1a6a1f8c3f10d05181632d86d5014e1dda2efc03b016d16f622185de815316f4221844701520c5418f88268153110c0548319109517de1d082de87e30fc433f45d5933e1bc22e8c2230d510c3e173830e89270dcc40742f38802124a032c2e306320bca031c17100d2018c033806500d6294452382af01aa189a2d3c37b06ee174228bc37f0c0909ee1be833f0a2d009e31686430bee169c2ea4015804e005413d460b890210041bd820c8c0b121c24c414984ea05222dec443088e206c2de882c8c031ccc42281410ef902a6223881e80b3016405445fb88161b222fcc0d5101917a61d285a28bcb0ffc4c544f388a213ca2e5c6370bca1b1a1e8c45b07a1170e2238219099116fe0a08630895b07943538954849f08ac12441d5803212b20dcc13f1689061e0aa81d4828702240d18123006a061c0b681b9049e050a2d7c44f070a2dc22d2c37f01b9168624b819c87170e041c5456b80860482297c2e70b5d148622d81550c55031616a80c4817f05044284055806a0152048c091017d11ce04880da87cb09ec01580ae80ab05b402a42558542095216bc03100ad097600b825c83fb070c0fe425d805609ea0e5c02d0056072a099c13302bd01462308164801f0b5c12e8050801300240078b9c87370e14290438b96660482128c2b70b75090e21e837b0bfd08c61d382b1057216941db41fb887a0dec2f441d7887e1682094c2cd049902a61638253050902961218498809314f429740118022181200fcae103a22c22008c0110bf20734307804b0092002c2e1832101762a3c54b81f107ca1ac2008c5f908ba07342b5839b0c1e0c4c239801f07160e140b3821d0b8602ec2df800b06861804220837105c6182c11885fb03ae12140e1850d0b160a9429e84f90b9602a405380a504a207f40fd80db02520042305c39b13d2047a239c5c30bf211742b5839b0176047c30c84730b26142c0ebc16713d208742fd81c303ad17e62b585f9045a047a2b5c61d0c0a15ac22a801f0c1e1864305831f06d22dc2309c37304190e6e1cd811e8bb303540d7439b8c0a183c1cd86330892119430984670bf2176418f846f0b26142c0bf821d045617ec0eac1c303a91ac630985d982aa17621cdc60f0c0a1874319831f09ee1674182860f0c0a18741c4839b06d2182a319c60f0c32181400f845f071218722b5c60f0ad60e241c386328d330dc41958b708cfb2b741868ae28c57070c10f81d48b730ffc2b4857b0a9616962bc813f02de066a2c0c94f02ad0c461ff83108af30ffc4cb456d890e187a2b2c3ff0ec1095e23f82568a7f10fc4d64539873214e45bd451b86da081a058c04316da02c2279c4f307e5140653b80cb152d13961b8850089c308843f343f1844219f2194c40102970dcc2d240f58296086407a83810cbd03d61ee814b04321114312837f06a203d41b381f50296086435e84d907e206742c3832909c22574358432986a20ca42bc44e186a207d43b384e10a3610042ff44e1962e296415e8b0c87e3052c35e83c3043206821c8c3af0f110d4e13f85b882970f7422280f509ca052c1b089c709c221720a5c14b0ac6111407a814b09ca0d841a9839107e114661578730832305c40c84391833e167c1ab839087e30fc428ac19f0843088427943538842102421e88010ff60d4c2b243918d760e42272c14b09ca2174471884c89cb000c07a853f0392052a1c8c4910d31052e1ee844502960d841c887c904ae217421e84e50bd10e4607a814b088a0d841c889c709c320143f982211082215442c82af13690e4607a814b088a0d841c884f70b3e0d5c2c98b3909c215b421e84090c560db43f544e1887a1024315836d0ff50e46225843d08420e441f8c43d0f2a1e3c1f88792884310f43cd87970f3a0fc6200835287230884210858907220fc215fc72d04d21caa0a5c14b10ba000c3e48257087a21fc2f44257890a1204457414b87ba000c07a814b100a1fcc11087410a322ce442a88590a2a16020a5c00301ea052c270843d118a095a0a5c2bf0d82052a34cc43d0e961d243a3840306a5138627b859f06ae164c59c84e10adb088439f44e1887a13843de88ab113a0d4c45442bf887a052c15f822108421d141c3836d0f0514fe402884b0fe6088435a85191672065c41a44e1887a102427044ff95e62bdc0c48a58831713fc5788a550316) (ReplayFast.packedGroup 6 0x1f443f3821f03b61a3c02588b283b716440ed421f8a7220620d6c21f10c6087c0d68894843f11a410f85d110d10d964b281e683ff0abc17380d503fe0d922f9c5c3000503be07783648be3219c1b488648bd7101440845798ace0a4c2bc45e582e2138a2eac37b06e61c120fbc1f702fd16c60a08810820f143c08345af84ce054a2c8c8170cd20c9c405458d86d216ba2c2ca11101d115e22b82848083059c21684b88017002c020438b80160e2a041c00b010500be005802e8abf002c599455b8aea0f422abc42902e5154e55284791529107609f892a829710240a5423f843e08fa010c37704de107420984150be2008224fc333093d06460c886308a9b12d40a081b7032306442b845398c4614de3b583ee86230abc188449f838e258200ec9870fe2007223ec49f08f914d65888ae1079a2c72008c2150c3d002e008800a8a6710042d841df85c6077a008c2dd002101ce05e80728a5f276c538452b950e05a4545451b8906146a20ec4050839149620285e88a3f10140f1401f803e2a5a28ec46101d10ee61d283b882a70e040a9450386f2029c0324041888e173417a80408623159429983108a030fd457a44d793f2135c41c419186aa0642108c1730471038e10880e281170df40a9407b80f6022a1dcc2b1056e0ee40b483d2807b00f40a844ed8612024226bc84d071e20b225fc915127912e6115820f01c512ce39e84b182821e1a24fc1c911d60c84351410f880e06dc0a0810e88fb072435c88e1066e245a14fc5f30f86100c4a34049862e2dbc024829e88f710fc2f244698ba2225a219c16b027510962ea88288487100412144238cf21bbc0538826827310b42128433087204e20cbc225032d0e4e3ab893a838f10141c940d18702034204dc1c7013510861b889a680a3118c02841918806064220bc36d0a5d06fe1d981be87570df41d541ab884606aa16bc08505ad04a6183812886a711b41a9415f81e2057a160c36b0581096e22a825a86a7112c1a9439b842a0682198c20b0661039610780e4854310f44204287854212ba020c04117010246084809083a7044c24f81d2835710a421b842f0355075e35d851d03ad0a161438849050a2164419831f089e11bc2ce8305073620fa17ec2fd1659103610f83b087ef117414183a502aa0f4a0c3c45b030d0fc61c38538876b113c34c43b1838616321d5c34102b5027e1a089550126027c1ac439d881a2ecc0ad439386ee147a1b1c3770a550cb621e85fe86530e941e842cb864e0fda143c67705ba0a1c40a42c9887e0e942028b570eb90a3e1d2875c8513111c29b428780a61ce2142c3ed102a1ce4029867684bf0854124419580d60dec5a08194849f0ec40c1422386960b741a6420b84160c8c2ab420b84160c9c19988d284171a7418c869e83cb17ac35088d50d560c9447e41d982aa02ec0ec4081810207920fcc45103c710f460441e1841e093a0efc4850386162a0edc42109ed075e19c84f6839b097c5ad41b184de202209dc13b036209a43a741b184de04ea0d7c6ed1046029c33a40798a4a12fc142807900ad06b610f8225116d069615184ae82f3081c20b83b482bf025406e40d1906e0df4068817902be069415781af128a06b436641af868623b435281ad870a16120d2c1e31275057e068837d06ce0c4c0af8843034a0e1442641ab84be035a0d2c2e70a5e154c2a883950abe2e141ce894082bf0df414a83e1069d03460af837d0626250c49c86cb12460e14173839d0abe15842a88395035e2dd406880d5112222bc3e0811a82f30df40bc894312721b2c0d285610b2e278a0d2c3130736248a0bcc37d109a1724194883682bf1c7c38a82af06fa1c741b3831313ca1c3a0aec3870a99053e3ab8944824b0cac4e4410f86c60eda086c3ff03ad042e41d87310ef612d441e409b8f82153c114809b0b0e079a073c41716890366227882a818300ac00d80ae80f701ec0608333067223f2060c07b122e01ec19689008117022c36286af062a1ae204ec501019a033c52f408b8116260c355408b865618ba026c217041e0362002c20b01c60344002404b844a070c05d83270b2100d618c801c80470d3c0ad401d85c609bc1bb82f0801f084c2448447099100261f8860f044608943424007803a001c51c8035004628ec520800714720b540268c1714620fd40078a2f001228cc0d2816b051e06aa01ac3c701890076003801c8047001c5b38a388013001c51c804d147e0b245e68a3a800f001c004895501ce28a2003c00912aa2904519800f145e28a40d28089059e2674003401d854628e2007c04b146602245e68a3b00c2032451c800f058e05b45168a3514822e5c34b8b9b03be06a41e38a371452043c5ed8bcb08f628fa007ca3f1466002400e829b147a290400781a90112135c28181a917e22faa00ec2c700c228cc0448a41035200745e784c1078e00d45cb8a2c801f003c088862a803b0434007c11102260782004c10b1472189c51f8009145e00a4007801d078e0582007c009013a28ba004c0091465001e1e6816b000d0026044800f145204440858a39061a076c0b58007079a2902003c00700120a2200ec10b1472003c514808b003a008c04182d3147e030451d410b85aa00ac25940e7822228fa04ec0290399003e0078a3717f228d2007c09b1456042c10e809d0116))))) (q (q (q (ReplayFast.packedGroup 6 0x9a41418048838f076c0e3836d06f61c5438583cf0e2107ce34d81fd06f61bdc1e786fa83df0db4337419786f6065a0ecc37b06da1b5a0e3c36d01b105e61f985950b2e15a40bc41bf8752102c1e841ad892e16020cbc36d0dcd00d61b9870c801f0c040f14009850a003c0048662801f00d400483270fa90026007800908a210f41f985970cde162428d400f806a0cec236859105ba003a056c64f06321942004c009015a114421e83f30596165209ac3230cd902e632883230c9902b601a833b064e002423680ad07d21642056c481105e0ffc37286991055003e4fa8034801300d423681ef00121614228846d13ea003c0df8672801f0fcc2ca8551062615dc133815301722ecc33682e90cde063c20b82af06122a52004c0350b0a00d419d8327001208641898447026a27d428b800f015a06b427940ad8c1209cc13d8549015a10d41c58147828e055a09ac035067611b44fa800f05ba065a004c46d006a04d40ec851308da07bc0e3844709e202f4119800913ed076601a846d001e144a0e3c695063e1a4a09ac03508da144c01a8339064e11b409a88bd0702086416e856c826b071c344803506760c9c228846d032e04d401a8339064e22f20e3c03508da144c244803506720c9c22380bd117904d645f83f30b2a120421e83a70aee162c1338134806b0a140e380350f9e0f2c2cf83570e4a12443b741c7806a071c1e58595087a182c36d41c7880211b401a81c7048206fc33b869e838f00d40ec87db079616540e387d283b300d41e5859d060a086414484f10fb21f8c29387d6826b0b842a44035826a00d4228846f0b2a10f411381d905961144237859503e610f430580530dc107ce24087210d9e100c0fc836f0e61076608d845108de165423681f3087a076415282cb8c16192a152c45108de165421e860b08da0d3416586e483b31114228846f0b26142c2ca843d06fa13d4305848a826b00d409a844506c209041f483dd08a211bc2c9850b0b360adc2ca82a503b20cfc1a586350d0e014c3f3434b869619843c9840d0f610d2e1d481550a420f4c3c582830f190cfe09a8035088a0d8412083dd03b211442378595054a1c8431a872683b3114423785930a16165415287290cce1f94346880103860762120c445000202f209ac45108de16541528035088a04d41fc82410d0e11141fc845108de1654152846d07d21a341a7850284b70fa41a742418902100446289ee844f0fa401a41bf843204961c08124826b11b401a813506ce12042008572826b0864092c3e90ad900d6228843d08de165409285f3024a00d4228846f0b3e0d5c39a813509221dfa09ac45108de164c2a2882f043219cc41d825b0d5a214c4228517083e05ca092c035024a04d41ff84810c8627ba09ac45108de16542b4863107fe1204223811b06fa06fc27a813513de0dbc113423f8caa050432d422788a211bc2cf8357048205b439841bf88a211bc24083ff0b3e0d5c2c9850b091627bc1b7823f0fd5049601a845108de164c2858595054a0cfc2c68125069606fc113434b88da07cc11185bc824b114423785950b1a0ffc240846d0696140c33881250cd516360e3881a8a0711b40f982ca867f11442378595006a164c28582a5023e012c0df858d044f1a1c2068771044e1c9a025c219051100d63ff845108de165401a87f90a7a012c36f86670a061fda025c45108de16542b4869d088e1a841be84f508a211bc3fc85930a16166c15b833f0fea1ca433387e507ee012c1d888010c7a201a350c0350df20ffc34fc48113dd00d6228846f0b2a15a401a869c8b7b16f44fe80bc8d3b1ffc318872902821dca01ac4510d3a1ffc10c846f0b2a14f414487f9006a1fda144c00105111a763ff845109020ffc46281e28d13070c3f245f38c161baa165cbf705950cfe23681ef067e199a2c6c1bf0d1913c624385c289171b9436f864b081a1b72195c4890be50086195802081cf10440734203863e163209cc20302710dc624084f082f310fc0bc415d86d20572092c37102490436240810c81cf122c07346878cb618d433243338d0e0c6419986888d0f1a1c19388988d370dec37f469986de07e234bc37b06da1c4a32bc37b0cad0cfe19f82cb018e2ecc1758358897f25c425f468f88a21134442468d850a1fe43f487790c6a1f52319c44d0c651a1620582848d072204195886c8cff11145b9467786e60ddc435465d83e209220e9c2d103a5195e1b987188c870ddc1bd86e28c6f19cc193882e8c67113c22888748c1f183c0cd456d8ada03d2317c40908021e8a316c36d101918ae346873c8793112c1e4441988320bc2313c44f089a20c2040c429086e10bc21a844512ce020230ec401050918661b9837b0e2d183e24e819c8bff08844b945f988020abc4c944bf897e249a2f8c2d901051746191833b0cad00f60cd803d033915ae2b5815a8b0b161433583271035161618c83330cd9073616a81cc876b0e241da419588120652112c47f171d07f61bd86f483b70dec1b68702832f205c0cb87d103b6164427b8595054a16143f382250bf207f22c2c6f30c9a012c38041db8fa2065c29c88ef0e121144501840506f6078a0cbc1db0b0a087c27b8593167217440cb87e68ba3219c22588650be20e1c5b84197901e065c405423187fe08c20edc11503b511a60b7807683b7) (ReplayFast.packedGroup 6 0x82070ca0102860a1421e83f301c2165430586d4824711b4091802082870084116846d000e0084091877f13761bac14287db0fde05c40e1882f03fe20ea091c22d03e20782032c3130b5d011e4f8816d137100860328047000e214c0918143109a0084058882882870454091c0650de20dec0038853080a02062e4894903c501960238065050a067c2ca857b0ad2166c10a8077046205bc20584e309d60abc40683e3107901960238065010202c600085c28103001c375824305090196003882100ca21141da882e80cb0454003882106ee067c2ca853d09de01944174047800e02c402384170e7a12c4040884d06e6039e073848b03c5020608a8080810f18c41424081800e02c4023873d0962039c3c38417087a1bc41bd8b570a960ad442b83e31031011e0588047010e101c0cf859508fe10f405c8080810f045404340b9833e16542b485bf0509021e0588047033e165423f8086808f067c2cb847f087a101402385ab0ef9011e08a80468163001c42980070162099408a814b108902c6003877f089611fc20489bb03c5026e41480211099021e0cb853e808f101402340818c261cca023c1d9065900d610b865c801f0ddc1978269008d001e1ee800704c2003a003c549000d009e1418a5c800f003c130800707d2158c1f480070c3a14bc196400786a611bc2ce8305000e009c4df85c903c610041cf8942804f001c1f480270c3a095c0fd87090a1e1b4a013c007004e0df422284f50f920d4c237859b056e0fa42e4808103c5001e003835308de166c15b83e90c3a0cb429386570c320dec1e78034800f009c043800707d211141be84f50c3a0cb41a9846f0b360adc1bd835301360a1437286ed08160f3c23882210de5026e0f986fc810f0fa41a9846f0b360adc2c4832d0103071c34b4047887a011c2ca846f08222652023c53d0831009e321861d1406189c0f1400787d2003c116846d01ea0204013800703920f74003800f01020c4c0438547017201ac204837b04ae0df4222843d0cbe0004498804704ce0b0a043c37d0f8202841ac856b12dd02062368331000d00be13c833e800f0f7423680070356001c0178027823208540d08445067210bc013402f801e08b40178118808f055c04081ac805f001c1be84450f5a16241a98257032e078a003c007001e11b411680f4800f003c0038215033600bc0d040398452060a017c039005e10a4013c4d302ad001e236800f004e001c10782290491009e0078027038a083c114854f0f82144c28281e70852055c13c817c80730e440c1402788da001e01383510722060411d807501660ecc0c58605000e29945368a710072048c0d18087037a141c1ae8144805f153c0bd8229038a05841b2402788da0d34058800f088a055c21483af0136009c10a8640804f02c4222800f02ae10a41d7809b030202cc013801700de050a013c0b1088a003c0ab8429013608b40598157075a0ebc03a8047005e169c2cc8963004d026e04d8334816311b4058834d842e082a058c5170d7e02c45b68279001e11140a18181066b0cd43d64143847611b41a6818b0c0a29c4532814314d914be1bd80b981720cec19387008a2f085426981a0866b16943e041ab842e04920a5c3730659003e29783350356003c2368125042608643e6876f0fb21f54242814a866b06ac004846d07220cd403b85170a41003e0d58009001e11142a48b5f02020e6a007c1ab0012003c10b846d0249003e29781ab000611442c485e1001d152623685208a5f06ac236820b042e002228bc9ab03050cd61ee846d0356002410b820b06021624142848108f9082e22285170a4106ae19a81ab07d2082a19ac1ab0c860a14200852e840728040f141ab87d20cd4004846d035601dc09981f104b106ae0d587330e62080c3974335835615242c483dd066a11344de84a48a5f10f41e5852f0b29152621e81ab0b120f2c2ca89bd0a5f280c10644a59406078a0d5c3e906fa00240d582150cbd06ae1ee81aa84e320ac06a86e4835709c41be846d03e2000430f833f035a055c0b184a5035614ba29dcac702da2bda138c2710d7e11b40f880d702ca14be12c872b0e421cdc367872f00d60a0c52b433590260cd44234527940617544f7441988320832292c37b13110d961b288a08a430fa407a45138b0e163a287c0530ca510ee19089dc827b10ec09e855e8a1b12742d045038da201ac39145018af218c2279c20d0a1a148223ec9ef08fa078a268c1410725125e1d385b90ab51176137852488b3117443b84591119117622d845d12391246287890280c719242e986290bea018c31f4417880a105a245c413072511f622684510d05105e20487c4881b10fc2f443d391ea0abc47343d186ee26a21d8c0c701390e4e21f89768717120c24288a485170a2c497414f8eae053c1c9838512490ba6174868a86970f0c1f7424184821da2065c0cb15010cfe1d78156854b0a9423e42cb8ba20b2a152c1c905490ce61be8b5c819b2b840668a8c83fb18840fe413788de04dc1d84337959e05b4581431f863e05ac297431f94d6032c5474319969a0462174c16b15de140457c42e189a205ac574829915d50b2e32c83250eb10a961528337063a1ae2152c6c5064a245a13dc30d16290906157875e83fb07f45864227852214ea0fec29916210126134804883f3)) (q (ReplayFast.packedGroup 6 0x4c075803b002a2b7c56e82530062016403c8a4f09b603cc0478aac8027004c5fb81190746004c4e189c500d200ac1ac8ae114ce00c408b8bf70a0a1f045c18aad084602b428880d5066500ee009803b17ee0e8c048403b95ba062457040138056299c546808d002a2b7c56e82c70062004c56d86b700aa2b8a009ca8d15ba004c527801515be00c401d806d15c100ee042802b14ce023400a8adf058e018401882a7074600ec57181110206073a009ca8d007e134c45380eb155a04240158a67011a005456f801309be2ef406d835b15c5004e0158a67011a2b74018801280af12bc0398070802b024c00a401380262b8a02ac013061a139c29680aa802b2b8c156801501122b5200acadf0056299c019803105a6005416f829500ae12f429182a915c22b6c0948b6715b9005600a8ae10056299c019803115b60a7402b84bd0a4604a40618adc802b005455a803115aa0964572808903520154262850917ba06ec5278185099d0056154802b008a0f0c16d809704ee00540ea855f1826056a04bc2df06fa09da04acab500622b5412c823481270b4c1558c128123047c116818c807712bc33e402b8586024c56e89c3138a00ec015809701320b5415a403b81222b6c07f8ae1053a2b8c0af8aad01fe2b84066839700620c2427684e707ae0a34261833d05de00ec01882d70bbe293a049c03b096e293c07f8ae101222b6c14b803105ae12f429180ce8123095456e80ff15c20a6c07f803b09a6293c12a8add00862b8401882d7097a130c26e828101e20bbc05b8093012a2a34556830b012103c607f8ae1019a0e5c0188189067900ee4e289c3019a03c4527803b00e503c607d8adb01d603340788aad058600c408483a315c62b8427684df177a11cc1ad82b315bd040e57281a915a903ee07d8ae101ff0e8c06640fb858603fc07d40c385ba030a07dc1030a52033c56e82bd01f5040e01883d7012203c455640cf82522b8a066c0cd01d6080c14a80310206293c56a80cf08e9040e06681051386271408140cd819a02ca101c203019a07945704203819a0d220dec2cb07dd03fe1848ae281f72d9c56f40cd81fe2b6c06684af15c603ec35b86810c460d3a07dcae315ba2b8414b83071015033607d82ab15c22b7c1518add019a2b8a07dc2d305be03ec1558ae0831b00c42e58ae281f70b4c16f80ff0626098c5b3812115ba03ec0c4c30715c503ee0828a4f15ba0a5456d803115ca0b5c16784bd0a460932066c031060e033407d8a4e81ff0a1c56e82f915c20bec02180311386271426c8ae315be0c1c24c8583149e033614d805880db0a6c185805980b20b5a018c2e90746046407580cd149e00c40428ae515aa06a4067806d099a14240de823b17d5033e0c28189031a2b4c1018ab4819b033407f81011386271424c40cd82320e8c57080cd019e299c01d88f685d72d740a642e995c20334067896714cd0b2e1e182588587259c54642b585460f52124cb9109aa0bb201cc03904910ac61b483f081ef03dc3d6427b963e09ec54d428b88b6114c4494279887a0fa41ee817b04e318bc6034267878609da0b5c16b0b89099614a80c484bf006425d424f95922be40c68a5a817f1cec05f8784826f0b9c1c78136849704fc01040e3838a038a121c22f02cd08e621f88108367304c2fb893103f905ee1f9819f089a23ca0bcc4e10fe9054e10a860e81f323c447c840b11e901961c0824b02a60bac248404b80ca012c07c826713ae10140bc40f980ca08640d98381088e1d8c07c4065876609940d9817b050a1204032836d03e501960bc806513dd05ee1d98265036611b41f1823904ce0ef4158859b02f60f2a11cc1530626115a0d9c0fd088e06ca118c035001108a6499887b02aa1d7a0f0c1e1097e246a101c203029a11141b08bac8443112c0f14203800615fa0a1c36d0285080627e8b5483c312fc145416b83c208040b6816b0b8d0786100830b0a5501a621581e080cf01a403385ed05d21922013c7510eca1d6428182cb004d065638387a5036e06520a3c3af028d052621a81490abd07fe220880883f713e45be843a83e71cc40a0877a83cf11fc4be4039833a0684096803883c310d421c84ac838710fc1bb845c824709ac17e828e81c30b8c18b848e8137038450a402d805a255a01ac46d076600d40108025024500d60cd846d0136111c1c087ad047200d204dc021027e078404d81c3033d078608a819a83b3101c26841d388da0fba0e3c1f104bd070e2ca81b58ad2021a0cdc405033506b64de81e28337062c09f819701cd062e0cd80071376001c0cd818b0c3a0cb4417844f03c6121442989810fdd06ae1ff8284834b01ac3a6419b8336062c4c081a3832e1014040c32d0101066e14285e1032e101421e81e3082a113c3f4882b04e20bca0c5c021001105e621e8179082610442d14181890a0e4a0bdc59106460cec336414b82b615ac1f28120828b121c2f34143890217e209bc483078903be1b780ee826706d40e940e18532283a010c021045a001c010846d01c216d4091c1730be211941f740e18246001c07080030bc209944eb820282470454070c021045a00840708077000e11b40918133135616d40d281370be20fba09bc24f07b5048e2da82db01050386010822d01c2048c39381430e4a114410e872f0caa0c9c09b414382fe) (ReplayFast.packedGroup 6 0x215c04c811501d6035a04cc0510a3a20c2047c3e707da03a4051842b1706023c093405181d2028c2158b8300a2049c1f683e7011f09741d8803280a30144047851d1706059400981550e590146028808f169e20dc04c80d70e7a0b8c1f683e71032214c1fb8227084102660288b4f05de04542124051811e03a404c80fb00a200ea07dc1150d9e029c019409985de0c0404c83ed07ce202c417826d105e11fc202840c8133035c18a83891635023e07f80e90146112428e8b8307da0f9c3ea87dd0e4a1f443ed8283011e1f4c07d82e3062e09b41bc82f101321502047c3e707da03a42158b830756049c047825d076103fe5a78b830fc503ee28e8b830faa1b6c3ee811501ae0fb41f387d102461f6a07ccb8307c201fc2e240e78a320a12034c9f501f60a141ff84810b0a03e40f180e7089e113409f8069106103ee008863681f30db44158327006503ce1ff822081e31cb405386ce8087010c06080af13220efc2e640eb84d21392071c4090a4903363198458816f1704441408d801e035c4258733011a1f6401a81f1108a0f7442381550159023606b800f011a0fa405b8847001e033411686851099033606b8671109602dc407833b108e113423785950af602dc4238839050a02e61d48532816f0f7406b800f011b0234422407f877601fc03b400f850a038c40780eb1096100405b800f103d02de0668847017203ac4258285019a211c02580b681d703341f0884681c703341f18846819b035c42580090c3a02941e380d7019a212c2db85950af621343fe82850752102c1fd85b308e205bc3f680db843a038a066c0cd01af0fb4407873301ab014c01940cd909610f422680cd06020fcc2ca82850902100410640cf880216a2066c0a509e21ba4425843d071a1654305828481730f7442240a5814a211c05c83e11095029605c884b07ce0a144228601014a24ac06787ec814b1df40b883b30172212c3998601096a153428085670ffa102c285884d014a08b43ec40c3896a150c0df40b98efa0a142018481018602e4423844d0359030e3be84090172211c06180d506ce033424380b9108e11343be83f30b3e0d5c33f87fd0012223c10e823d0e65035605c8847089a1292066c84d08fe02e4423844d0efa03540668845080e06b2066c3e9019903563be846d081202e442385210187030c42240b987ba211411883dd108a1df43998601017208b431c87fd045e06dc3f68191050902e61ee87330efa211405c884c819f000c4de40cd8efa2134225847f08da10f407a86e9098e01e2046c22d050a0e9c202884b011a2132061c601133102de4de841d031502b60b28012814b244c0c3409984da0ee204ac423033613ba049c1cb132102465a782450951019610b820500c900ce01980110ce20dcc1f3867907d219a459b8597087a0a142408401040d00c604880310ce20044019c673005600cc33c40318cf619a4018867301260f9c33c40938cd204d40158673002219c427b859d060a191a048c3ed0cf200ac1f48672811f19c4018c373076611fc018867300560f8433c403387da0f8433a86730c4619ec33684550cd20a3c2b38291079e0a12015c46d011e00ac019867a811f08c414283a707fe08b433d808d84961d6a018c2c90ce900ae33c802b0cea0a141d3819f0b2a15a41f1875d0cd100ae14283a707fe19e4118808f0cce0e342ca85930af62ce4018867b011a102c0154031850a0e9c1ff844d168a04fc01f8031031609bc278866a811f19e4118808f045a19ea047c679071a16542bd8285074e0ffc2268b45027e0234205846907f5023633c844b0cb6101c23f81ef03c502161f3852080e7102c0df825112d501b6201832c80cf0a14205885c80230e84033808d00ce0fa40428115093a00040088b91088a1eb42bf861f048e0f0c1ee806d05b6056408a83a3036618bc0ed832d0f4e158c27f406d80ce11141f4808507ce2e441e183dd05b6035c00081b3102d019e04883a305b602141f483c307ba0f9c09f8445011e024c1b08b9101ae019c03683e9140601cc0ed827880cf05fc1178b9703da00240338082812711140478001169a0f9c10d81f70a4102461f38085093a129c105408f888a02141d183e907860f741f38001017a0314047817308ce07b400481fd102d023e1ee83e9018a021422284f507460f0c1f381f503fa095c1ee83e907ce202c40b81db04fe18740f1408587ce02140488007011d0246123844507421892047c3e9010a04541ee8855011a0e84000801100ea023c04880f904fa014c2fd409195f205b4564408f8ed21db4391840b049d0236243844502fe0e84052408587d2111408b836103ee03d2039c0730ea101e61bd8409040d01ce50187a50e0e22d403581b712b60652036c1f503f901a6025818a80b321543ac82830ea1015e259885280ab08fc339403f8aee0a1201dc155002500ce130800880630fcc2ca857b050a0e9c1ff800908ce196c01883fd02e2090c3324031850a15dc1f985950cb6120415d853e80570f242d983fb043a19940b780e280371cbc0a08778802b11341454013802a0a8c0094015802600c45ad801b00562b6c00a8adf1386271415e8057149d00c616a801280570954009c9c51386004c01586b715ba0a6c57083a30aba12845278beb052a03ac2f38267012900ae0158a670066))) (q (q (ReplayFast.packedGroup 6 0xbc0248817050a175c41388410802018200bc1ed0012005a020c085005d00661f483e7003200bc13080f480330f9c00a81ed07ba059400c800707d20f9c1ee8011037a00bc10c8125008100be0088015023900661ee814702c60f9c00a81ed000e005e009885500ca1cea00ac015011600bc04282150c1e060c00c8071009d00561f483e7002a018c1f381c700de00bc0428445042a126400a83c100ee051c1ee83e7002216d409c8383029211aa00ac077028e00bc04283e707ba01bc008808d042a11141cd8157086a10bc21b8499020a01c41c1818b002e049c42a818301ba0c4c068801502ea0874158887b0ebe017c49b4077805e02141e1851680df00bc10a8077033a021424e402f87ce03ac115802f088a2d7c24385e7011e2ee41cd84d301cd00be4d5806f07d226ac01783dd045a01fc062801100ee0f9c1e184d90bae0d1c020879905c20f4a047c50d00ed00be0c18bb9005d01be1ee822d08da03ac10e8011011a03341f481c908de164c285859d060a11145af8367073201bc1c280ba80df20c43f4872f030e1f52031c48701ea12745dd4059850a1e04201846d00b20a14240806913dd016600880a506020dd4376803b0a410126278803a808708b401d83e900220f9c1a3804309aa00cc05a895503ea0272021c03b07d200441f383dd0722001c0b080410bae0d1c0fa863a80830c0439587550eb20164024403b82e6009e01180df08ca119c22f83e9018a07b400488550022009c1dd84d50076004c04780c704f60f34589402790aa009c5878b19079a02b2013c8550f3e0f4c1208283158a05a40564023808209cc13a8145090e11141ee83e7077e0d2c0038023085610e44f48bad00c604f4116816480470f9c0208033004e008c17b822d03e22fdc04e4023808200441f382730046009e020827307ba0f9c1a580071726051413a806f0022121c22282f904be010c0b08467054a009c0f8863a80832534057822b008102be008855702ae0f9c07c81730856051426a80af01ed03e62ab822d07ce004443e80fb01f2084207dc01110fa0f9c0b380f9885603de12d812681e310f42e4820680b7016c09940ef80b61302076c05b02ed00fe07683b30a7203bc40c844b007e062c02580d481df0ecc29c817b0b262ce440c828510260f64405838f101903b609f81b50b2a0172028c1010002128c298805081d708b40e340e7828e060a06ac26b0361017e200805e81a70e1c1c788708187126c04880c181aa1cc205dc7d7107a1cc40c387ea81270d040054091908602440498539016f0fb4420409387d22032048c80d01220fa404940a3802220ea050c011090e111c1be82ea812708b401a883a81230244406809307d220ea049c7eb090a10141d980d907e6078c2ca8303032e15a4278804b021502464c08008809b0134233845f0cb9023e42a8229016e0e1401d406582aa1f8201dc87700761d62030c2e506c5017e0df8575056e15ec2dd855880b70a1402f805b09d215f42cb805c80bf018402f80650b2a15ec0478615050a0ea420083fc811f0f74308408b888a1f0407b820f09120c62032c05b00bb01a41e5405b80ca173c02e806100b6183430382e701dd019630d8065023e0dfc045853100b6017c24484270122023c4ac40919782109a045c0650bfa17bc02d80110c220f8430a83a5021e176a032c0650c36022c10b80010955023e4b68b3c8117186c0058313011600cc2e780a709961832045c0650c36002c1a0860280cb186c06b83e706e6018402f86450509014622383510bae27ea027c969034101164db8150805b0e940ec402580aa13bc302814101e1002e1f083e717062fdc047800b07da07940278b83006600941dd83eb016a0c7a012c0330146023c00581e5009e2e0c07c808b151202ec075400b80ca02441c0800b004a0f0c0904025812210c42f3400b81220534005889b0862170a005c051004a00b40a683eb0122085c1c08443008a0544096812f026211dc000800b033213ec0834091811e0462032c065011f01440008443048e2d32045c0530b621dd2032c0a300660234190804f0122135c19b404f814600cc027832507da1caa027c04f00ca03040518b83176600cc39280bb01ce063c2a9404f8126023c07f8185018601940288033014608ec07d80bb14c6091454e8a910bb61cc40d383ed0e56013c05080ed01a6290c5d084d3058a022c16f40a181762a0c4af80d701420eaa07fcb830e4a2e0c051806501862fdc01980bb0e4201ac03a8a4281870194367408f8066019407880b301462e0c047872501762fdc531409397062fda047c03301460c6c3964065814600cc0328321022a035a032c3e701fe01941f6827680cb030c5c18bf7131e170c221838100ca01445c1847707da023c04940ff81862e0c5fb898f042e110c55084c907da04ea07dcb830e49030e5c180a3006602ec39240a38e5e0fb401980531015006e00d882e811f14c41024051811e0f9c028882f0e5e2e0c3ea8b4f106e028c3bc80c30509028e10a82850816125a028c3ed011e014428e8b8301f61c9439580a3006503ee1f6808f0a3a2e0c0198165007603ae02987d0814702ec141832504ca2a8c5d98a7c8133110c1d08b5c811f1474047851d01aa1cda047c3ed10250146028851d011e06bc28e805107da204c0478823169e) (ReplayFast.packedGroup 6 0x22c04780910ed602241f483ed00e2053403c8065006201dc0f683a513660e4a04ac26b0039024604589ab0075023e0b9845f010d022e044822d023500ee311808b002e006601d801881171dac03c80311146101404780770102022c01e805b00ba017c24284f2811f00c4202876b00f20e94044808d00ba0dcc0c0408b8112121c18085c300c90226311801105ba14da043c0870102047a043c0810002008408b40818102014e019801d00a600f2041c0b102320854144408185b216d4041407f874e05bc067403180622142033c03100cd01e6018885480ef00c405f407380620e2a038c031053d01be018842280db00c4348406980622762032c0310e35018e018883480c300c436c405f8062201202ec0310fe5016e01887e080b300c4413405180621efa027c0310f9501360188924809700c44a2404980622172023c0310f6501060188784807f00c4377403d80621cea01cc5e300631874003805d0b2e10f428d402d868a002a015c3170039009e1f382768047009c0e64021804e02f200ac0270931003e0138b4c800f001c061873107da0036018800980a60072003c015000e210c00c80491076001c0488841001211341f985950ad20a3a004c015000e210c42080190046005400388430032012441d40079082001c00488410936005402e85950b26165c2bd8b39050a00342018021001e1fac0788213038a15641818023809620f2007c841001a0084142805d0b2a15a42b2857b00da0aec2f2400d850a2104006800f0056008c3f68373005900ae42080070a2a1fea007c285108201742ca8569000e00cc01587fb09d6075c00e82dd001d00ae3f5800d801a0a14420801700561234016402b804e0714420805d0b262ce42ca857b002a0864142855906c2126c01589cf010100ae013801506c2210424d802b124e0dcc040402b850a210423f801500960c04079400d804e005400683f90f1d00360038797108201742c98b390bba003442087b5002200fc3db4021893600e441d4007807a00ac1d28841000e210c2258021080a06e2015c841007a005441e804b103a127c015403f80ba16542b481f3010d00f641d8841000e00e62908014806b09ac16e801c802b00cc01a80a3002900d601c80350122036423f81970a3d00e601a80b7003900de01384f4802b005408d40238022227a00ac0150046210402e8007108611fc2cb82a10dce01e43bd4015802a20ec0118841000e068a011c0230182007201ac0530e61008e14a80910dce002c1a18345006620740468023105500b6200832c804f11142238027003a00fc016827701360a7414d8a0c805b00b401f8027007a11142238277141e032421989d0805b00fc013801d088a111c4f882770071009e22184470446009c16e80a8804f288c1518a15059a009c503811313e2069c0448295144a0f8c02d804d079a00dc4e880ef0b0e00d40234027883e0a8c16e82950082013c0b980a9144627c450a8a2505a202240d4802d131a0c340888027015500b60ee802c809f111c16e844300f601361548a0e808300f42218447044627ea01fc443088e088a01ec443088e01ec16e8330806b111424a812b006900e614e89ea806b00f40a6402d888a110c0a7823103c1009e29680ec8047029c0fd401d80460f84409802307ce0a1400e8027081600b401a862d102204340b78152803b0a1400e872b0aea00e401381bf0fa1007601183e7102210fc3168a03003900e60138453005a18b401183e7102208e41d28039050a0ffc1b88041044a05bc06d40398d0a009a01ac0270d0a00b401a802708a618b401183e70472204410c8285101a0ffc01f804d008204540288038809b008c1f3881108860d8419580d5062100fe01183e7047207a401f8489008305e4112403f8046086440684ab0b86035c0f2815c806b1f441428035004e1cac03987f4806b009c142880d0002179c0ff8142805b008c1f3862d14062044395802d0ee900be00085e6805311e4561402780460f9c10f4023902e008c0088493102e009c21e8a0304e20172013c027002e2042013c81700ba16541d9843d140617ac249820c804700fc408401d8356083200cc17308be119c00e80270032008c41a885110820a141b580e105ba205a013c0110031008e22f8023104d006600c802388ce0076003800880330064180845f104e117c41a846510aa008c42883a50039008e1f481f9102d006622f807a800f00bc00a802f002200bc003802700320f7411685e1137a162423e4019804600ba003c22d005e001c1e08145005e001c01384d50032111424382010492185a013c9e9003300bc008842d003208ac07284b902fa00a40264019889201a42378595005e009c180846708ca178400c847c805f08b401780350422059a01ac9e9005f08b40178069089200d423785930a8a02343ed883b105e1ab4019402f822a01643b5804f093600bc14a8091045a00d4347806908de02342ca85510dd601043f740598ed6126c0178295012201a411680350d1e062c050803508da025423785950a7a16b4410404f831608ac4f483eb009a103a020c5d9105d00be3b581d2803318cc21e828500b2100c1d4876f0ee21de40ef8776802f0f9c020802f130200641ee83bb002a005a017c011005e01a414285e113ae10044f7402f80820f9c1f480110716)) (q (ReplayFast.packedGroup 5 0x64215803f018a01240b2802703aa0974009802f005215ac06381510072001c012825903a2023c39e80d3162501360b28258803f00c401680c5003a006401f804d008e0594013853500520e74017801f0e8501363a983bb0a75012e014839c8093023c0448b0a801300e4004862a800b027c0024047969e0012021c009023d01060048bea807f118c002403d88c20012019c009046500be0048236803303a4002400b83d6002600283ed000a002c23c8005005e00f4059800b06920064019803f14e6002401782be807f0014017803d0166002c1a48019006609dc1ef80090e6e2e4c397806514e900f6002802f001604541a4402f800a024c017811880732c240478089160e2e4c5824027804e001201acacb011e2b3a018c3e1000900b61f6800480530014005838106fa046a00bc3e7000900460028093022d00160438007002e0014001808507d2004402580290812011c030805108aa02740218561072a0f7401a80788053000c204804e802f005c0488003000a0044025807908360a1200bc3dd000b001c1b68091000e018c00b8005007200a4018843f0bfe017200bc087008200c421f801700720244014847f007d00a6014805e803b2c3400e8b10805300a41f1803d005e00b201ec03d00620254024403d87ba00a601483e900a500ee0048032806b01941874029805200b40418070805300a4016808300ee000c03c8031074a0edc2b38291007a019c194805a805300b4041807100ee00c4142802d0106000c03c83a5076e159c1498007019e02e4014803a805b000c01a83010ece18740164035806a016201fc03f041201f404c4049802e022c018403b881601b201ac0870082004401882850582001a016c049011a018c03d81e6800b02440038063050a0abc1b68031074e10fc109803b06be07042aa82b9019e05bc00240298a9e01fc1424025952e023c5494019822a00d401680010032045401a801100de002c012814d09de01bc13b80d5005100b6016806e806b045400880930102053403b8031006a010403883bd0ade15c417f8355012600440188035010201c403a8285009a01ac071819307ea2932026c093007d012e034804b070a013204ec38900862e2a04dc38f000d02660d2803c8123000c024401d85320072047c29b0039022614e801c80e70c9400e406585060072021c31d003900ee22a813680330264040401786f600fa001c623000600ec00b804300e201cc001803b002e010c3b58079011200c41d2807713ae0e4a00bc01909e201640018073002e00c43b581c300f1000e04380190112000a00cc62300ca023c3b5801907dd022e23d828480cb) (q (ReplayFast.packedGroup 3 0x343428836801b2b340478ad08017005c005805500ae01cc1c780cb154d002e00b814d006a0e3c006873c8003005c17a8029029603f4000800f008500260058041005a002401880c5004a004c00c8065002e053400e827703aa012c0b1816b0e6d00660048031004a0062009c009006200940098019802e0534026872e802700c40628b130136004a004c025005a00c40138047018a007400b8019003e10ac16d809704ee075401b8045006609640044027804a009c0b2401d80920072009c013004f00f400c4013808e215c0098165004b00fc00c4013808e1cf40098155008e006401f87e2803f007c02380170062) (ReplayFast.packedGroup 2 0x2000c00b802d000a1cb439a873d08fe1cbc01582e307a10016016803a8003000c016804100520014090800102b5001602180110862010c0108431001200fc21c8023008600140038031008200a400b8015029a03f400588310036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18468 : (runProg 6 (evenMask 217) (s18468,get4 s18468 0) p18468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h38 h64 h68 h76 h79 h80 h84 h87 h90 h102 h104 h107 h109 h111 h116 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u16 := (R u80 Z758 80)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have good : Claims4 f s18468 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5347 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1476,Z6572,Z1476,Z1476⟩,(R u62 (R u38 Z2780 38) 62),(R (R Z4274 u26 26) u90 90)⟩,⟨⟨(R u71 Z329 71),Z5489,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1765,(R Z7167 u111 111),Z1765,Z1765⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4805 u76 76) u109 109)⟩,⟨⟨(R u80 Z693 80),(R Z5759 u107 107),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z2186,(R Z7719 u88 88),Z2186,Z2186⟩,Z3534,(R Z4993 u107 107)⟩,⟨⟨(R Z1074 u117 117),(R Z6192 u88 88),(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u126 Z2393 126),Z3823,(R (R Z5203 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5376 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1557,(R Z6672 u119 119),Z1557,Z1557⟩,(R u121 Z2950 121),Z4342⟩,⟨⟨(R u65 Z431 65),(R Z5561 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u104 Z1845 104),Z7268,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R Z3232 u64 64),(R Z4842 u76 76)⟩,⟨⟨Z811,(R (R Z5812 u107 107) u117 117),Z811,Z811⟩,⟨Z2249,Z7769,Z2249,Z2249⟩,Z3620,(R (R (R Z5057 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z1128 u88 88) u118 118),Z6264,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,(R u104 (R u80 Z2495 80) 104),Z3866,(R Z5249 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5395 u26 26) u90 90) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6900 u119 119),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4646 u109 109)⟩,⟨⟨(R Z519 u3 3),(R Z5623 u107 107),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u38 Z1949 38),(R Z7518 u88 88),(R u38 Z1949 38),(R u38 Z1949 38)⟩,Z3353,(R (R Z4882 u76 76) u109 109)⟩,⟨⟨Z877,Z5846,Z877,Z877⟩,Z2280,Z3712,(R Z5089 u84 84)⟩,⟨⟨Z1235,(R Z6408 u88 88),Z1235,Z1235⟩,(R u116 Z2590 116),(R (R Z3978 u76 76) u84 84),(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5423 u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z1701 65),Z7046,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z3046 121),(R Z4779 u76 76)⟩,⟨⟨Z631,(R Z5678 u107 107),Z631,Z631⟩,⟨Z2083,(R Z7593 u28 28),Z2083,Z2083⟩,Z3425,(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6068,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,Z2318,Z3760,(R (R Z5171 u84 84) u109 109)⟩,⟨⟨Z1384,Z6472,Z1384,Z1384⟩,(R u120 (R u116 Z2697 116) 120),(R (R Z4154 u84 84) u107 107),(R (R Z5325 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5353 u26 26) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1497,(R Z6592 u111 111),Z1497,Z1497⟩,(R u62 (R u38 Z2792 38) 62),(R (R (R Z4280 u26 26) u90 90) u107 107)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),Z5498,(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R Z1791 u3 3),Z7211,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4817 u76 76) u107 107)⟩,⟨⟨(R u7 Z716 7),Z5772,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2196,(R Z7737 u28 28),Z2196,Z2196⟩,Z3550,Z5001⟩,⟨⟨Z1079,Z6208,Z1079,Z1079⟩,Z2407,Z3833,Z5216⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5381 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1580,Z6884,Z1580,Z1580⟩,(R u121 Z2955 121),Z4416⟩,⟨⟨Z455,Z5567,Z455,Z455⟩,⟨(R u116 (R u104 Z1856 104) 116),Z7308,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,(R (R Z3259 u119 119) u128 128),(R (R Z4860 u76 76) u109 109)⟩,⟨⟨(R u1 Z830 1),(R Z5821 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2253,Z7819,Z2253,Z2253⟩,Z3647,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z1139 7),(R Z6284 u111 111),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2518 57),Z3875,(R Z5268 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6921 u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,Z3018,(R Z4716 u117 117)⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z5631 u109 109),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R u7 Z1992 7),(R (R Z7530 u28 28) u119 119),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3373,(R (R Z4899 u76 76) u117 117)⟩,⟨⟨Z909,Z5868,Z909,Z909⟩,(R (R Z2290 u76 76) u107 107),Z3719,(R Z5110 u84 84)⟩,⟨⟨(R u121 Z1279 121),Z6420,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2626,(R (R Z4014 u76 76) u107 107),(R Z5309 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5453,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u38 Z1723 38),Z7100,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u121 Z3059 121),(R (R (R Z4787 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5686 u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u121 Z2117 121),Z7608,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3441,(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R u4 Z973 4),Z6116,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u62 Z2351 62),Z3776,(R (R Z5188 u84 84) u117 117)⟩,⟨⟨Z1427,(R Z6500 u88 88),Z1427,Z1427⟩,(R u120 (R u116 Z2704 116) 120),(R (R Z4174 u84 84) u117 117),(R (R (R Z5331 u26 26) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z5357 u26 26) u90 90),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u126 Z1535 126),(R Z6628 u119 119),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u57 Z2938 57),(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z5505 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1816 u107 107),(R Z7244 u88 88),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u126 Z3198 126),(R Z4828 u76 76)⟩,⟨⟨(R u7 Z723 7),(R (R Z5794 u107 107) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2212,(R Z7750 u28 28),Z2212,Z2212⟩,Z3591,(R Z5031 u109 109)⟩,⟨⟨(R Z1098 u30 30),(R Z6224 u111 111),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2417,Z3854,Z5228⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1600 u79 79) u87 87),Z6889,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,(R u121 Z2959 121),Z4486⟩,⟨⟨(R Z488 u76 76),Z5586,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1897,Z7370,Z1897,Z1897⟩,Z3319,(R (R (R Z4868 u76 76) u107 107) u109 109)⟩,⟨⟨(R u65 Z847 65),(R (R Z5828 u109 109) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2257,Z3658,(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109)⟩,⟨⟨(R u7 Z1146 7),(R Z6360 u88 88),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2548 121),Z3879,(R Z5280 u107 107)⟩⟩,⟨⟨⟨(R u4 Z160 4),(R (R Z5406 u26 26) u90 90),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R u1 Z1669 1),Z6976,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u57 Z3022 57),(R (R Z4742 u76 76) u107 107)⟩,⟨⟨Z599,(R Z5649 u117 117),Z599,Z599⟩,⟨(R u7 Z1997 7),(R Z7563 u119 119),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3384,(R Z4919 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6030,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2294 u76 76),Z3735,(R Z5136 u84 84)⟩,⟨⟨Z1358,Z6434,Z1358,Z1358⟩,(R Z2635 u52 52),Z4084,(R (R Z5315 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R Z5474 u107 107),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1746,(R Z7124 u88 88),Z1746,Z1746⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z4792 u26 26) u76 76) u90 90)⟩,⟨⟨(R u80 Z679 80),Z5700,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z2157,(R Z7639 u88 88),Z2157,Z2157⟩,Z3489,(R (R Z4951 u26 26) u90 90)⟩,⟨⟨Z1032,Z6136,Z1032,Z1032⟩,(R u62 Z2360 62),Z3783,(R (R Z5194 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6518 u88 88),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2731,(R (R Z4192 u26 26) u90 90),(R (R (R Z5336 u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5362 u26 26) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u126 Z1546 126),(R Z6644 u111 111),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2943 57),(R (R Z4306 u26 26) u90 90)⟩,⟨⟨(R u65 Z422 65),(R Z5542 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u4 Z1822 4),(R (R Z7254 u28 28) u111 111),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z4836 u76 76)⟩,⟨⟨(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R (R Z5803 u107 107) u117 117),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z806 u72 72) u76 76) u79 79) 80)⟩,⟨Z2245,(R (R Z7758 u28 28) u119 119),Z2245,Z2245⟩,Z3614,(R Z5038 u117 117)⟩,⟨⟨Z1119,Z6248,Z1119,Z1119⟩,(R (R Z2475 u40 40) u64 64),Z3861,Z5240⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1605 u79 79) u87 87),Z6894,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,(R u121 Z2963 121),(R Z4603 u107 107)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5608 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),Z7497,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,Z3339,(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R Z5834 u109 109) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2261,Z3677,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩,⟨⟨Z1203,Z6386,Z1203,Z1203⟩,(R Z2584 u52 52),Z3883,(R Z5287 u109 109)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u65 Z1694 65),(R Z6997 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3032 57),(R (R Z4766 u76 76) u84 84)⟩,⟨⟨Z620,Z5670,Z620,Z620⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z7584 u88 88),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,Z3390,Z4935⟩,⟨⟨(R Z940 u3 3),Z6056,(R Z940 u3 3),(R Z940 u3 3)⟩,Z2308,Z3754,(R (R Z5163 u84 84) u107 107)⟩,⟨⟨(R Z1365 u28 28),(R Z6452 u88 88),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u116 Z2649 116),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z5320 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z5482 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1760 u102 102),Z7145,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u116 Z3117 116),(R (R (R Z4797 u26 26) u76 76) u90 90)⟩,⟨⟨Z683,Z5707,Z683,Z683⟩,⟨Z2177,(R (R (R Z7696 u28 28) u88 88) u119 119),Z2177,Z2177⟩,Z3505,Z4984⟩,⟨⟨Z1049,Z6172,Z1049,Z1049⟩,(R u62 Z2367 62),Z3801,(R (R (R Z5199 u26 26) u90 90) u107 107)⟩,⟨⟨Z1461,(R Z6548 u28 28),Z1461,Z1461⟩,Z2740,(R (R Z4254 u26 26) u90 90),(R (R (R Z5343 u26 26) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1484,Z6576,Z1484,Z1484⟩,(R u62 Z2781 62),(R (R Z4275 u26 26) u90 90)⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),Z5492,(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87),(R (R (R (R u71 Z333 71) u72 72) u79 79) u87 87)⟩,⟨Z1773,Z7184,Z1773,Z1773⟩,(R u62 (R u57 Z3130 57) 62),(R Z4812 u76 76)⟩,⟨⟨Z695,(R Z5761 u109 109),Z695,Z695⟩,⟨Z2187,(R (R Z7727 u88 88) u111 111),Z2187,Z2187⟩,Z3545,(R Z4994 u109 109)⟩,⟨⟨(R (R Z1075 u87 87) u117 117),(R Z6196 u28 28),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,(R (R Z2396 u102 102) u109 109),Z3824,(R (R (R Z5204 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5377 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1560,(R Z6690 u111 111),Z1560,Z1560⟩,(R u121 Z2951 121),(R Z4390 u109 109)⟩,⟨⟨Z440,(R (R Z5562 u109 109) u117 117),Z440,Z440⟩,⟨(R u116 (R u104 Z1850 104) 116),Z7274,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,(R Z3233 u64 64),(R Z4847 u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z5813 u107 107) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2250,Z7778,Z2250,Z2250⟩,Z3642,(R Z5071 u84 84)⟩,⟨⟨(R u7 Z1132 7),Z6268,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u104 (R u80 Z2498 80) 104),Z3868,(R Z5254 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5396 u26 26) u90 90) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u80 Z1635 80),Z6913,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4648 u109 109)⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5624 u107 107),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z7523 u28 28),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,Z3355,(R (R Z4885 u76 76) u117 117)⟩,⟨⟨(R Z885 u26 26),(R Z5849 u117 117),(R Z885 u26 26),(R Z885 u26 26)⟩,Z2282,Z3713,(R Z5097 u84 84)⟩,⟨⟨(R u57 Z1248 57),(R Z6410 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u116 Z2602 116),(R (R (R Z3986 u26 26) u76 76) u90 90),Z5301⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5431,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z1703 65),Z7049,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z3048 121),(R (R (R Z4784 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5679 u107 107),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u57 Z2086 57),(R (R Z7594 u28 28) u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3427,(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R Z967 u84 84),(R Z6100 u119 119),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2319,Z3762,(R Z5176 u84 84)⟩,⟨⟨Z1389,(R Z6484 u111 111),Z1389,Z1389⟩,(R u120 (R u116 Z2698 116) 120),(R (R Z4158 u84 84) u109 109),(R (R Z5326 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1498,(R Z6600 u119 119),Z1498,Z1498⟩,Z2836,(R (R (R Z4282 u26 26) u90 90) u109 109)⟩,⟨⟨Z387,(R Z5499 u117 117),Z387,Z387⟩,⟨(R Z1813 u107 107),(R Z7216 u88 88),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u62 Z3181 62),(R (R Z4822 u76 76) u117 117)⟩,⟨⟨(R u7 Z719 7),Z5773,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2198,(R Z7741 u28 28),Z2198,Z2198⟩,Z3572,(R (R Z5021 u107 107) u109 109)⟩,⟨⟨Z1082,Z6212,Z1082,Z1082⟩,Z2408,Z3835,Z5223⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1583,Z6885,Z1583,Z1583⟩,(R u121 Z2956 121),Z4418⟩,⟨⟨(R Z461 u26 26),(R Z5568 u117 117),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z7309 u88 88),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,(R (R Z3260 u111 111) u128 128),(R Z4861 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5822 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2254,(R Z7827 u111 111),Z2254,Z2254⟩,Z3649,(R (R (R Z5076 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z1141 7),(R Z6292 u119 119),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2535 121),Z3876,(R Z5273 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5401 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1659,Z6955,Z1659,Z1659⟩,(R u57 Z3019 57),(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨(R u4 Z548 4),Z5638,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u7 Z1993 7),(R Z7549 u111 111),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3375,(R (R Z4900 u76 76) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5871 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R (R Z2291 u76 76) u107 107),Z3729,(R (R Z5111 u84 84) u117 117)⟩,⟨⟨(R Z1282 u90 90),Z6422,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2631,(R Z4022 u76 76),Z5312⟩⟩,⟨⟨⟨(R u38 Z267 38),Z5466,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u38 Z1724 38),Z7103,(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R Z3069 u107 107),(R (R (R Z4789 u26 26) u76 76) u90 90)⟩,⟨⟨Z652,Z5691,Z652,Z652⟩,⟨(R u121 Z2119 121),Z7614,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3443,(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R u4 Z976 4),Z6120,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u62 Z2354 62),Z3778,(R (R Z5189 u84 84) u117 117)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6502 u88 88),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u116 Z2706 116),(R Z4182 u84 84),(R (R (R Z5332 u26 26) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5358 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u126 Z1536 126),Z6632,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u57 Z2939 57),(R (R Z4294 u26 26) u90 90)⟩,⟨⟨(R u65 Z415 65),Z5508,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1817 u107 107),(R Z7250 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 Z3199 126),(R (R Z4829 u76 76) u107 107)⟩,⟨⟨(R u7 Z725 7),(R (R Z5795 u107 107) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2242,(R (R Z7751 u28 28) u111 111),Z2242,Z2242⟩,Z3595,(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R Z1101 u30 30),(R Z6232 u119 119),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2425,Z3858,Z5230⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1601 u87 87),(R Z6890 u88 88),(R Z1601 u87 87),(R Z1601 u87 87)⟩,(R u121 Z2960 121),(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5589 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1919 u102 102) u109 109),Z7379,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,Z3322,(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z5830 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2258,Z3663,(R (R (R Z5081 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z1148 7),(R Z6363 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2560,Z3880,(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R u4 Z161 4),(R (R Z5407 u26 26) u90 90),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u1 Z1672 1),Z6978,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z3029 57),(R Z4750 u76 76)⟩,⟨⟨Z603,(R Z5663 u107 107),Z603,Z603⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7568 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3385,(R Z4920 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6032,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2297,Z3737,(R Z5151 u84 84)⟩,⟨⟨Z1359,Z6436,Z1359,Z1359⟩,(R Z2637 u52 52),Z4116,(R (R Z5317 u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R Z5475 u107 107),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1752,(R Z7129 u28 28),Z1752,Z1752⟩,(R (R Z3094 u28 28) u64 64),(R (R (R Z4793 u26 26) u76 76) u90 90)⟩,⟨⟨(R u80 Z680 80),Z5701,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z2159,(R Z7648 u28 28),Z2159,Z2159⟩,Z3491,Z4967⟩,⟨⟨Z1044,Z6144,Z1044,Z1044⟩,(R u62 (R u38 Z2362 38) 62),Z3784,(R (R Z5195 u26 26) u90 90)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R (R Z6524 u88 88) u111 111),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2732,(R Z4240 u117 117),(R (R Z5338 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1547 u90 90),(R Z6652 u119 119),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u57 Z2945 57),(R (R Z4307 u26 26) u90 90)⟩,⟨⟨(R u65 Z424 65),(R Z5558 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u4 Z1827 4),(R (R Z7256 u28 28) u119 119),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z3211,(R Z4837 u76 76)⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R Z5806 u107 107),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z2246,(R (R Z7763 u28 28) u111 111),Z2246,Z2246⟩,Z3615,Z5040⟩,⟨⟨(R (R Z1124 u88 88) u118 118),(R Z6252 u88 88),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,(R (R Z2477 u16 16) u64 64),Z3862,Z5242⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1606,Z6895,Z1606,Z1606⟩,(R u121 Z2964 121),(R Z4618 u107 107)⟩,⟨⟨Z503,Z5615,Z503,Z503⟩,⟨(R u38 Z1929 38),Z7508,(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z3341,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨(R u65 Z856 65),(R Z5837 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2262,Z3707,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z1205 u56 56),(R Z6392 u111 111),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2585,Z3884,(R (R Z5288 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z1695 65),(R (R Z7000 u28 28) u119 119),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3033 57),(R (R (R Z4768 u26 26) u76 76) u90 90)⟩,⟨⟨Z621,Z5671,Z621,Z621⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z7589 u28 28),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3413,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R Z942 u3 3),(R Z6057 u88 88),(R Z942 u3 3),(R Z942 u3 3)⟩,Z2310,Z3756,(R (R Z5167 u84 84) u109 109)⟩,⟨⟨Z1372,(R Z6456 u28 28),Z1372,Z1372⟩,(R Z2665 u119 119),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R Z5321 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5486 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1761 u102 102),Z7148,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z3120 u128 128),(R (R (R Z4798 u26 26) u76 76) u90 90)⟩,⟨⟨(R u80 Z689 80),(R (R Z5753 u107 107) u109 109),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z2180,(R Z7705 u88 88),Z2180,Z2180⟩,Z3506,Z4986⟩,⟨⟨Z1054,Z6180,Z1054,Z1054⟩,(R u62 (R u38 Z2368 38) 62),Z3803,(R (R (R Z5200 u26 26) u90 90) u109 109)⟩,⟨⟨(R Z1469 u30 30),(R Z6554 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2741,(R (R Z4258 u26 26) u90 90),(R (R (R Z5344 u26 26) u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5350 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1495,Z6580,Z1495,Z1495⟩,(R u62 (R u38 Z2789 38) 62),(R (R (R Z4278 u26 26) u90 90) u107 107)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z5494,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R Z1787 u3 3),Z7202,(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4813 u76 76)⟩,⟨⟨Z696,(R (R Z5764 u109 109) u117 117),Z696,Z696⟩,⟨Z2188,(R Z7733 u28 28),Z2188,Z2188⟩,Z3546,Z4995⟩,⟨⟨Z1076,Z6200,Z1076,Z1076⟩,Z2402,Z3825,(R (R Z5206 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1566,(R Z6698 u119 119),Z1566,Z1566⟩,(R u121 Z2953 121),(R Z4392 u109 109)⟩,⟨⟨Z444,(R Z5564 u109 109),Z444,Z444⟩,⟨(R u116 Z1852 116),Z7279,(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R Z3234 u64 64),(R Z4848 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5816 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2251,(R Z7800 u111 111),Z2251,Z2251⟩,Z3644,(R (R (R Z5073 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z1135 7),Z6272,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2509 57),Z3873,Z5256⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5397 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u80 Z1638 80),Z6918,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u126 (R u121 Z2996 121) 126),Z4654⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z5625 u109 109),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1977,(R Z7524 u28 28),Z1977,Z1977⟩,Z3357,(R Z4887 u76 76)⟩,⟨⟨(R Z889 u26 26),Z5852,(R Z889 u26 26),(R Z889 u26 26)⟩,Z2285,Z3716,(R Z5102 u84 84)⟩,⟨⟨(R u121 Z1274 121),(R Z6412 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2611 u118 118),(R Z3990 u76 76),Z5302⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5446 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z1704 65),Z7091,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z3055 121),(R (R (R Z4785 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R (R Z5683 u109 109) u117 117),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u57 Z2089 57),(R (R Z7596 u28 28) u119 119),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3428,(R (R (R Z4943 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z6104,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,Z2320,Z3763,(R Z5185 u84 84)⟩,⟨⟨Z1391,(R Z6492 u119 119),Z1391,Z1391⟩,(R u116 Z2700 116),(R Z4162 u84 84),(R (R Z5327 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5355 u26 26) u90 90) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1499,Z6602,Z1499,Z1499⟩,(R Z2848 u56 56),(R (R (R Z4283 u26 26) u90 90) u109 109)⟩,⟨⟨(R u1 Z389 1),Z5501,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1814,(R Z7217 u28 28),Z1814,Z1814⟩,(R u62 Z3191 62),(R Z4825 u76 76)⟩,⟨⟨(R u7 Z720 7),Z5788,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2207,(R Z7744 u28 28),Z2207,Z2207⟩,Z3574,(R Z5022 u107 107)⟩,⟨⟨Z1088,Z6218,Z1088,Z1088⟩,Z2412,Z3837,(R Z5226 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1586,Z6887,Z1586,Z1586⟩,(R u121 Z2957 121),Z4420⟩,⟨⟨Z484,Z5576,Z484,Z484⟩,⟨Z1871,(R Z7322 u28 28),Z1871,Z1871⟩,(R (R (R Z3261 u111 111) u119 119) u128 128),(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z5823 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2255,Z3651,(R (R (R Z5078 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z1143 7),Z6352,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2541 121),Z3877,(R (R Z5277 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5402 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z1663 1),(R Z6958 u119 119),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z3020 57),(R Z4739 u76 76)⟩,⟨⟨(R u4 Z555 4),(R Z5639 u117 117),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u7 Z1995 7),(R Z7551 u119 119),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3378,(R Z4903 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5930,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R Z2292 u76 76) u107 107),Z3732,(R Z5128 u84 84)⟩,⟨⟨Z1341,Z6424,Z1341,Z1341⟩,Z2632,(R Z4030 u76 76),(R (R Z5313 u26 26) u90 90)⟩⟩,⟨⟨⟨Z268,Z5468,Z268,Z268⟩,⟨Z1726,Z7114,Z1726,Z1726⟩,Z3071,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩,⟨⟨Z657,Z5692,Z657,Z657⟩,⟨(R (R Z2131 u107 107) u109 109),Z7619,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3446,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R u4 Z982 4),Z6124,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u62 (R u38 Z2356 38) 62),Z3780,(R Z5192 u84 84)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R Z6508 u88 88),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u120 (R u116 Z2709 116) 120),(R Z4184 u84 84),(R (R Z5333 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u126 Z1541 126),Z6638,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u57 Z2940 57),(R (R Z4295 u26 26) u90 90)⟩,⟨⟨(R u65 Z418 65),Z5509,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1818,(R Z7251 u28 28),Z1818,Z1818⟩,(R u126 Z3206 126),(R Z4831 u76 76)⟩,⟨⟨(R u80 Z800 80),(R Z5796 u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z2243,(R (R Z7753 u28 28) u119 119),Z2243,Z2243⟩,Z3610,(R Z5035 u109 109)⟩,⟨⟨(R Z1102 u30 30),Z6240,(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2427,Z3859,(R Z5231 u117 117)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1603 u79 79) u87 87),(R Z6891 u28 28),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,(R u121 Z2961 121),(R Z4594 u107 107)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5596,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R Z7491 u28 28),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,Z3323,(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u65 Z851 65),(R Z5831 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2259,Z3666,(R (R (R Z5082 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z1149 7),(R Z6364 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2581 u52 52),Z3881,(R Z5285 u109 109)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R (R Z5410 u26 26) u90 90),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u65 Z1689 65),(R Z6988 u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z3030 57),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨Z609,Z5665,Z609,Z609⟩,⟨(R u104 (R u71 Z2010 71) 104),(R (R Z7578 u28 28) u88 88),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3386,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z926,Z6048,Z926,Z926⟩,Z2299,Z3738,(R Z5155 u84 84)⟩,⟨⟨(R Z1363 u28 28),(R Z6440 u111 111),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u116 Z2642 116),Z4120,(R (R (R Z5318 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),(R Z5476 u107 107),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1758,(R Z7130 u28 28),Z1758,Z1758⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z4794 u26 26) u76 76) u90 90)⟩,⟨⟨(R u80 Z681 80),(R Z5703 u117 117),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z2171,(R (R Z7691 u28 28) u88 88),Z2171,Z2171⟩,Z3498,Z4979⟩,⟨⟨Z1046,Z6148,Z1046,Z1046⟩,(R u62 Z2364 62),Z3786,(R (R Z5196 u26 26) u90 90)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z6532 u88 88) u119 119),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2735,Z4248,(R (R Z5340 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1553,(R Z6661 u111 111),Z1553,Z1553⟩,(R u57 Z2948 57),(R (R Z4310 u26 26) u90 90)⟩,⟨⟨(R u65 Z427 65),(R Z5559 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u4 Z1833 4),Z7261,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z3229,(R Z4839 u76 76)⟩,⟨⟨(R u80 (R (R Z808 u72 72) u79 79) 80),(R Z5809 u107 107),(R u80 (R (R Z808 u72 72) u79 79) 80),(R u80 (R (R Z808 u72 72) u79 79) 80)⟩,⟨Z2247,(R (R Z7765 u28 28) u119 119),Z2247,Z2247⟩,Z3616,Z5041⟩,⟨⟨(R (R Z1126 u88 88) u118 118),(R Z6256 u28 28),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,(R (R (R Z2479 u16 16) u40 40) u64 64),Z3863,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6897,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R Z514 u3 3),(R Z5618 u107 107),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u38 Z1931 38),(R (R Z7512 u28 28) u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3351,(R (R Z4876 u76 76) u109 109)⟩,⟨⟨Z859,Z5842,Z859,Z859⟩,Z2264,Z3708,(R (R (R Z5087 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z1206 u56 56),(R Z6400 u119 119),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R Z2586 u52 52),Z3885,(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5417 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z1698 65),Z7018,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3034 57),(R Z4772 u76 76)⟩,⟨⟨Z623,(R Z5673 u107 107),Z623,Z623⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z7590 u28 28),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,Z3422,(R (R Z4938 u26 26) u90 90)⟩,⟨⟨(R Z943 u3 3),(R Z6060 u88 88),(R Z943 u3 3),(R Z943 u3 3)⟩,Z2313,Z3758,(R (R (R Z5168 u84 84) u109 109) u117 117)⟩,⟨⟨Z1373,Z6460,Z1373,Z1373⟩,(R u120 (R u116 Z2693 116) 120),(R Z4130 u84 84),(R (R Z5322 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R Z317 u3 3) 7),(R Z5487 u109 109),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1762,Z7154,Z1762,Z1762⟩,Z3124,(R Z4799 u76 76)⟩,⟨⟨(R u80 Z690 80),(R Z5754 u107 107),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z2183,(R Z7708 u88 88),Z2183,Z2183⟩,Z3519,(R Z4987 u117 117)⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z6184,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,(R u126 Z2386 126),Z3805,(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R Z1470 u30 30),(R Z6556 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2744,(R (R Z4263 u26 26) u90 90),(R (R Z5345 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5351 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1496,Z6586,Z1496,Z1496⟩,(R u62 Z2790 62),(R (R (R Z4279 u26 26) u90 90) u107 107)⟩,⟨⟨(R u7 Z337 7),(R Z5495 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1788 u3 3),(R Z7204 u88 88),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u126 (R u121 Z3151 121) 126),(R Z4816 u76 76)⟩,⟨⟨Z703,(R Z5766 u109 109),Z703,Z703⟩,⟨Z2194,(R Z7734 u28 28),Z2194,Z2194⟩,Z3547,Z5000⟩,⟨⟨Z1077,Z6206,Z1077,Z1077⟩,Z2404,Z3830,(R (R Z5207 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5380 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1579,(R (R Z6708 u111 111) u119 119),Z1579,Z1579⟩,(R u121 Z2954 121),(R Z4408 u117 117)⟩,⟨⟨Z453,(R Z5565 u109 109),Z453,Z453⟩,⟨(R u104 Z1855 104),(R Z7287 u111 111),(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R (R (R Z3258 u111 111) u119 119) u128 128),(R (R Z4859 u76 76) u107 107)⟩,⟨⟨(R u1 Z828 1),(R Z5817 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2252,(R Z7812 u111 111),Z2252,Z2252⟩,Z3645,(R (R (R Z5074 u26 26) u84 84) u90 90)⟩,⟨⟨(R u7 Z1137 7),Z6280,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2512 57),Z3874,Z5257⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5398 u26 26) u90 90),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u80 Z1644 80),Z6920,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u126 (R u121 Z2997 121) 126),Z4670⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5626 u109 109),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u7 Z1990 7),(R Z7527 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3372,(R Z4888 u76 76)⟩,⟨⟨Z897,(R Z5858 u117 117),Z897,Z897⟩,(R Z2289 u107 107),Z3718,(R (R Z5107 u84 84) u109 109)⟩,⟨⟨(R u121 Z1277 121),Z6416,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2613,(R Z4002 u76 76),(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5447,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1712,(R Z7097 u28 28),Z1712,Z1712⟩,(R u121 Z3057 121),(R (R (R Z4786 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z650 u109 109),(R Z5685 u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u57 Z2095 57),Z7605,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3430,(R (R (R Z4944 u26 26) u90 90) u109 109)⟩,⟨⟨(R Z969 u87 87),Z6108,(R Z969 u87 87),(R Z969 u87 87)⟩,Z2348,Z3775,(R Z5186 u84 84)⟩,⟨⟨Z1393,(R (R Z6496 u28 28) u88 88),Z1393,Z1393⟩,(R u120 (R u116 Z2703 116) 120),(R Z4171 u84 84),(R (R Z5328 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5356 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u126 Z1530 126),Z6614,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R Z2850 u56 56),(R (R Z4286 u26 26) u90 90)⟩,⟨⟨(R u1 Z392 1),Z5502,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1815 u107 107),Z7223,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4826 u76 76)⟩,⟨⟨(R u7 Z722 7),(R (R Z5790 u107 107) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2210,(R Z7748 u28 28),Z2210,Z2210⟩,Z3579,(R Z5028 u107 107)⟩,⟨⟨Z1089,Z6220,Z1089,Z1089⟩,Z2413,Z3840,(R Z5227 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1592,Z6888,Z1592,Z1592⟩,(R u121 Z2958 121),(R Z4478 u107 107)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5583 u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u38 Z1879 38),(R Z7358 u28 28),(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z3318,(R Z4866 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5827 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2256,Z3653,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩,⟨⟨(R u7 Z1145 7),Z6356,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2542 121),Z3878,(R Z5279 u107 107)⟩⟩,⟨⟨⟨(R u4 Z159 4),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨(R u1 Z1666 1),(R Z6961 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z3021 57),(R Z4741 u76 76)⟩,⟨⟨(R u4 Z561 4),Z5642,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u7 Z1996 7),(R Z7561 u111 111),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3382,(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z5942 u111 111),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z2293 u76 76) u107 107),Z3733,(R Z5132 u84 84)⟩,⟨⟨Z1352,Z6428,Z1352,Z1352⟩,(R Z2634 u52 52),(R (R Z4059 u26 26) u90 90),(R (R Z5314 u26 26) u90 90)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z5473 u107 107) u109 109),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u38 Z1729 38),(R Z7121 u88 88),(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R (R Z3092 u52 52) u64 64),(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109)⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z5697,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z2136,(R (R Z7633 u28 28) u88 88),Z2136,Z2136⟩,Z3451,(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z1023,(R Z6128 u88 88),Z1023,Z1023⟩,(R u62 Z2358 62),Z3782,(R (R Z5193 u26 26) u90 90)⟩,⟨⟨(R (R Z1443 u76 76) u90 90),(R Z6512 u88 88),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z4191 u26 26) u90 90),(R (R Z5334 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5361 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u126 Z1542 126),(R Z6642 u111 111),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u57 Z2942 57),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨(R u65 Z421 65),Z5531,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1820,(R Z7253 u28 28),Z1820,Z1820⟩,(R u126 Z3209 126),(R (R Z4834 u76 76) u117 117)⟩,⟨⟨(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R Z5800 u107 107),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z805 u72 72) u76 76) u79 79) 80)⟩,⟨Z2244,(R Z7755 u28 28),Z2244,Z2244⟩,Z3613,Z5037⟩,⟨⟨Z1108,Z6244,Z1108,Z1108⟩,Z2454,Z3860,(R Z5239 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1604 u79 79) u87 87),Z6892,(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,(R u121 Z2962 121),(R Z4602 u107 107)⟩,⟨⟨(R Z491 u90 90),Z5597,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z7494,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,Z3326,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩,⟨⟨(R u65 Z853 65),(R (R Z5833 u109 109) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2260,Z3675,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩,⟨⟨Z1193,Z6380,Z1193,Z1193⟩,(R Z2582 u52 52),Z3882,(R Z5286 u109 109)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R (R Z5411 u26 26) u90 90),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u65 Z1692 65),(R Z6994 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3031 57),(R (R (R Z4759 u76 76) u84 84) u107 107)⟩,⟨⟨Z615,(R Z5668 u117 117),Z615,Z615⟩,⟨(R u71 Z2016 71),(R Z7581 u88 88),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3388,(R Z4929 u109 109)⟩,⟨⟨(R Z938 u3 3),Z6052,(R Z938 u3 3),(R Z938 u3 3)⟩,Z2304,Z3739,(R (R (R Z5157 u84 84) u107 107) u109 109)⟩,⟨⟨(R Z1364 u28 28),(R Z6448 u119 119),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u116 Z2647 116),(R Z4122 u84 84),(R (R (R Z5319 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5479 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1759 u102 102),(R Z7133 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u116 Z3106 116),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩,⟨⟨(R u80 Z682 80),(R Z5704 u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z2173,(R (R Z7693 u28 28) u88 88),Z2173,Z2173⟩,Z3501,(R Z4982 u107 107)⟩,⟨⟨Z1047,(R Z6168 u119 119),Z1047,Z1047⟩,(R u62 (R u38 Z2365 38) 62),Z3789,(R (R Z5198 u26 26) u90 90)⟩,⟨⟨Z1447,(R Z6536 u28 28),Z1447,Z1447⟩,Z2738,Z4252,(R (R Z5342 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5375 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1554,(R Z6664 u111 111),Z1554,Z1554⟩,(R u121 Z2949 121),(R Z4334 u107 107)⟩,⟨⟨(R u65 Z428 65),(R Z5560 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1839 u40 40) u52 52),Z7265,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,Z3231,(R (R Z4840 u76 76) u107 107)⟩,⟨⟨(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R Z5810 u107 107),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z809 u72 72) u76 76) u79 79) 80)⟩,⟨Z2248,(R (R (R Z7767 u28 28) u111 111) u119 119),Z2248,Z2248⟩,Z3619,(R Z5053 u117 117)⟩,⟨⟨(R Z1127 u118 118),Z6260,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R (R (R Z2480 u16 16) u40 40) u64 64),Z3864,Z5248⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6898 u111 111),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4644 u109 109)⟩,⟨⟨(R Z515 u3 3),(R Z5619 u107 107),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z7515 u88 88),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,Z3352,(R (R (R Z4879 u76 76) u109 109) u117 117)⟩,⟨⟨Z864,Z5845,Z864,Z864⟩,Z2279,Z3710,(R Z5088 u84 84)⟩,⟨⟨(R Z1207 u56 56),Z6404,(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u116 Z2589 116),(R (R Z3911 u26 26) u90 90),Z5296⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5419,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z1700 65),(R Z7043 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z3045 121),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨Z625,(R (R Z5676 u107 107) u117 117),Z625,Z625⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),(R Z7591 u28 28),(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,Z3424,(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z6064 u28 28),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,Z2316,Z3759,(R (R Z5170 u84 84) u109 109)⟩,⟨⟨Z1375,Z6468,Z1375,Z1375⟩,(R u116 Z2694 116),(R Z4142 u84 84),(R (R (R Z5323 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5488,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1764 u102 102),(R Z7155 u111 111),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u62 (R u57 Z3125 57) 62),(R Z4800 u76 76)⟩,⟨⟨(R u80 Z692 80),(R (R Z5757 u107 107) u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z2185,(R Z7714 u88 88),Z2185,Z2185⟩,Z3531,Z4990⟩,⟨⟨(R (R Z1073 u87 87) u117 117),Z6188,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,(R u126 Z2390 126),Z3806,(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R Z1472 u30 30),(R (R Z6568 u28 28) u119 119),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u62 Z2777 62),(R (R Z4266 u26 26) u90 90),(R (R Z5346 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18468 ok18468)
