import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s34422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981879282806915083) (lf 7010510433512864399392) (lf 57349)) (node (lf 1351717) (lf 8855337969871575646252) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 8633995070778330677320) (lf 57729796874311) (lf 57729796874311)) (node (lf 958549) (lf 666609716033650700) (lf 958549) (lf 958549))) (node (node (lf 221195) (lf 1138752) (lf 7305793448880598712356) (lf 221195)) (node (lf 11611234469) (lf 8265042163909842763828) (lf 11611234469) (lf 11611234469)) (node (lf 62127843434573) (lf 8855464092651374805076) (lf 62127843434573) (lf 62127843434573)) (node (lf 3227927) (lf 1071957875780075532) (lf 3227927) (lf 3227927))) (node (node (lf 10403094675) (lf 7379472334386467536924) (lf 8781559999676346351658) (lf 10403094675)) (node (lf 101716973740181) (lf 13422362678) (lf 101716973740181) (lf 101716973740181)) (node (lf 140202833862863) (lf 855777395541000234) (lf 140202833862863) (lf 140202833862863)) (node (lf 3375425) (lf 882806691967041556) (lf 3375425) (lf 3375425))) (node (node (lf 10477894764999764770828) (lf 119857237147676) (lf 7453376426261984362564) (lf 10477894764999764770828)) (node (lf 175926222913568) (lf 9371864826031473524794) (lf 175926222913568) (lf 175926222913568)) (node (lf 1630361895557480490) (lf 738665112659066888) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391851) (lf 7453376400973216923670) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1597575) (lf 954862086109429812) (lf 909828290536620064) (lf 1597575)) (node (lf 15369281669) (lf 128654404042796) (lf 15369281669) (lf 15369281669)) (node (lf 58829979639883) (lf 8265123239698251857992) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130745) (lf 7010456379322219577356) (lf 16712130745) (lf 16712130745))) (node (node (lf 112711552868493) (lf 1144024265575612488) (lf 7453277330577507614758) (lf 112711552868493)) (node (lf 4228243495) (lf 8412670159695316156468) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 131956428636256) (lf 14295916739) (lf 14295916739)) (node (lf 3490077) (lf 5682272796012252938260) (lf 3490077) (lf 3490077))) (node (node (lf 117108525670547) (lf 8855247889082935050268) (lf 8781560002974881234992) (lf 117108525670547)) (node (lf 1531963) (lf 1026937269984591926) (lf 1531963) (lf 1531963)) (node (lf 15101313184) (lf 7305541231908302716936) (lf 15101313184) (lf 15101313184)) (node (lf 3195211) (lf 909808493958610964) (lf 3195211) (lf 3195211))) (node (node (lf 2214846491) (lf 8634103132980131954716) (lf 999910174259544138) (lf 2214846491)) (node (lf 1613893) (lf 9371972912422530613306) (lf 1613893) (lf 1613893)) (node (lf 69826572574799) (lf 7305703361494888349704) (lf 69826572574799) (lf 69826572574799)) (node (lf 3408249) (lf 7453205266386399789082) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2483200005) (lf 109960223064118) (lf 8781541979780278698016) (lf 2483200005)) (node (lf 101166882275492) (lf 9372062976718496792620) (lf 101166882275492) (lf 101166882275492)) (node (lf 8634058123378647646346) (lf 9372026963314640552008) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1148553160883421374) (lf 720652911562194956) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1433739) (lf 16107044875) (lf 7305793449980110340134) (lf 1433739)) (node (lf 62126769446957) (lf 8634085131775761973300) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101239497) (lf 9150639022727563657306) (lf 15101239497) (lf 15101239497)) (node (lf 3244331) (lf 7453178241490100633620) (lf 3244331) (lf 3244331))) (node (node (lf 10604437638) (lf 9150422815860589019164) (lf 108863999836230) (lf 10604437638)) (node (lf 1532077) (lf 1117012562409111606) (lf 1532077) (lf 1532077)) (node (lf 13134604255219359170596) (lf 5903633718300100444168) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3539285) (lf 7010483406417541988374) (lf 3539285) (lf 3539285))) (node (node (lf 14966579355) (lf 8412526040109193527340) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311491) (lf 1117004865827602496) (lf 125907840311491) (lf 125907840311491)) (node (lf 1974385) (lf 8191210127429340741640) (lf 1974385) (lf 1974385)) (node (lf 3383707) (lf 8191120065332397817882) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 12483387450) (lf 7305676355290286866468) (lf 319495)) (node (lf 8633859947400709554314) (lf 8043618184630142189620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 9371972922318135263308) (lf 5436465227) (lf 5436465227)) (node (lf 3211529) (lf 7305676342096147333132) (lf 3211529) (lf 3211529))) (node (node (lf 5435957257) (lf 1117015862219309152) (lf 792726999885283370) (lf 5435957257)) (node (lf 3557187619) (lf 981886979388424246) (lf 3557187619) (lf 3557187619)) (node (lf 122610245001371) (lf 9372063010803357253738) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506485) (lf 828752501322055700) (lf 3506485) (lf 3506485))) (node (node (lf 120407060603027) (lf 8855337961075482624028) (lf 882809987549134910) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 954865381221597242) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400242012188328006) (lf 6051252706886319079432) (lf 13208400242012188328006) (lf 13208400242012188328006)) (node (lf 3514795) (lf 792716004769005590) (lf 3514795) (lf 3514795))) (node (node (lf 123156108132496) (lf 8043618180232095678508) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412670172895966150788) (lf 1053962166686400576) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 974947) (lf 8781559980984648679432) (lf 974947) (lf 974947)) (node (lf 981870490002604060) (lf 882790196339834906) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 548871) (lf 1053936880133685292) (lf 747685506053357600) (lf 548871)) (node (lf 10773132750418740527108) (lf 8633995055385167888428) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 8043735289215570313288) (lf 44535120437257) (lf 44535120437257)) (node (lf 991351) (lf 5903633720499123699724) (lf 991351) (lf 991351))) (node (node (lf 1269899) (lf 125351036977163) (lf 891802891542118436) (lf 1269899)) (node (lf 97318390243469) (lf 9150485879449511854132) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418185) (lf 9150639019429028773972) (lf 62127843418185) (lf 62127843418185)) (node (lf 3490073) (lf 8781505939988143390732) (lf 3490073) (lf 3490073))) (node (node (lf 12013723795) (lf 8412490002516081475612) (lf 101166881570864) (lf 12013723795)) (node (lf 12416622757) (lf 1080973869248479286) (lf 12416622757) (lf 12416622757)) (node (lf 1144037465621479630) (lf 104461457031230) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3506497) (lf 999900282278887444) (lf 3506497) (lf 3506497))) (node (node (lf 1279039888305586188) (lf 136349911810076) (lf 909834883848290372) (lf 1279039888305586188)) (node (lf 5570601027) (lf 8855392020763685584954) (lf 5570601027) (lf 5570601027)) (node (lf 129207851638955) (lf 7010510420318724866056) (lf 129207851638955) (lf 129207851638955)) (node (lf 3162479) (lf 8191264178321450680342) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1335443) (lf 12080734260) (lf 7305766425083811184672) (lf 1335443)) (node (lf 95668720124038) (lf 8265123224305089069100) (lf 95668720124038) (lf 95668720124038)) (node (lf 120410416455883) (lf 9150566955237920948296) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438225983) (lf 693631313797922828) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7527046280383705464964) (lf 1026932874555457612) (lf 891813892429758502) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 9371900851529957670964) (lf 12819243183) (lf 12819243183)) (node (lf 981901281160872082) (lf 131956697071716) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3277089) (lf 7010438369321756573716) (lf 3277089) (lf 3277089))) (node (node (lf 810733704834072708) (lf 85766202376220) (lf 909831590682116158) (lf 810733704834072708)) (node (lf 1414164371814629402) (lf 1144030862041055286) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6778806339) (lf 5682263782215928414216) (lf 6778806339) (lf 6778806339)) (node (lf 3490125) (lf 999880487445594132) (lf 3490125) (lf 3490125))) (node (node (lf 2080595991) (lf 9150638988642703196188) (lf 8781650089261079969866) (lf 2080595991)) (node (lf 55531042054213) (lf 9372062984415078187066) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507192090831) (lf 855785093397463048) (lf 132507192090831) (lf 132507192090831)) (node (lf 3506553) (lf 6272640667264605274138) (lf 3506553) (lf 3506553)))) (node (node (node (lf 10000343173) (lf 119852807667719) (lf 8781559994178788212768) (lf 10000343173)) (node (lf 101166882259080) (lf 918833285130797108) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535388921869) (lf 9150539935839179931724) (lf 44535388921869) (lf 44535388921869)) (node (lf 3252619) (lf 7010501415318493364236) (lf 3252619) (lf 3252619))) (node (node (lf 1695879) (lf 16643981323) (lf 891803991053746214) (lf 1695879)) (node (lf 11216124835161333678096) (lf 8855464075059188760628) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15034122440) (lf 9371972933313251541088) (lf 15034122440) (lf 15034122440)) (node (lf 3440941) (lf 6125039689778361270292) (lf 3440941) (lf 3440941))) (node (node (lf 2214764553) (lf 10469507100) (lf 111063023091786) (lf 2214764553)) (node (lf 1417373) (lf 1080987063388209206) (lf 1417373) (lf 1417373)) (node (lf 15369781444) (lf 828744803935240200) (lf 15369781444) (lf 15369781444)) (node (lf 3473755) (lf 8191075027137100775446) (lf 3473755) (lf 3473755))) (node (node (lf 1318945) (lf 837764092583657516) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 1026937269984591936) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129454063665) (lf 7453367386077380771848) (lf 62129454063665) (lf 62129454063665)) (node (lf 3506559) (lf 792718202181648410) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1368199) (lf 1053944576715079738) (lf 828759099465662500) (lf 1368199)) (node (lf 1417261) (lf 918833285130879028) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 9372062994310682837068) (lf 5302214727) (lf 5302214727)) (node (lf 3178765) (lf 828759097855049740) (lf 3178765) (lf 3178765))) (node (node (lf 9731940489) (lf 1144039658134208523) (lf 1071957877793341482) (lf 9731940489)) (node (lf 12148170915) (lf 109955995140150) (lf 12148170915) (lf 12148170915)) (node (lf 120410617757850) (lf 909801899371872264) (lf 120410617757850) (lf 120410617757850)) (node (lf 3424567) (lf 7453232284685629177876) (lf 3424567) (lf 3424567))) (node (node (lf 120409073901723) (lf 8412634117704157593628) (lf 8191246185913173721150) (lf 120409073901723)) (node (lf 140200551866543) (lf 1116994970222854202) (lf 140200551866543) (lf 140200551866543)) (node (lf 8121098345) (lf 828750301493461000) (lf 8121098345) (lf 8121098345)) (node (lf 3424613) (lf 909828289865531414) (lf 3424613) (lf 3424613))) (node (node (lf 2885984291) (lf 954857684640202796) (lf 2885984291) (lf 2885984291)) (node (lf 5302198343) (lf 1080987063388209216) (lf 5302198343) (lf 5302198343)) (node (lf 811059) (lf 5534689831825006821388) (lf 811059) (lf 811059)) (node (lf 1080949681804935196) (lf 8191264180520473935898) (lf 1080949681804935196) (lf 1080949681804935196))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144008872681259052) (lf 7305703374689027883040) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 8412670155297269645356) (lf 12148056227) (lf 12148056227)) (node (lf 110514274869385) (lf 9371900862525073948744) (lf 110514274869385) (lf 110514274869385)) (node (lf 974903) (lf 828744804203675660) (lf 974903) (lf 974903))) (node (node (lf 42333143932933) (lf 136347495432199) (lf 909817291662245924) (lf 42333143932933)) (node (lf 1433647) (lf 8265060178308352278580) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 123159932829786) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3244315) (lf 891789697402585100) (lf 3244315) (lf 3244315))) (node (node (lf 7748434236364146507923) (lf 810733698457960476) (lf 882802289357127728) (lf 7748434236364146507923)) (node (lf 828761849185206420) (lf 13690830902) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1144037465621381278) (lf 111058526994506) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3195205) (lf 855765298430066708) (lf 3195205) (lf 3195205))) (node (node (lf 86322065875085) (lf 8634058096983858167836) (lf 909835981749305414) (lf 86322065875085)) (node (lf 13624713411) (lf 125356808634426) (lf 13624713411) (lf 13624713411)) (node (lf 129207784521898) (lf 747672310303211528) (lf 129207784521898) (lf 129207784521898)) (node (lf 3457393) (lf 6051252716781923729434) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1089541) (lf 1053941278180196404) (lf 855771897110446112) (lf 1089541)) (node (lf 12416589991) (lf 8855446056262632734764) (lf 12416589991) (lf 12416589991)) (node (lf 129207314784459) (lf 8634103157169387765832) (lf 129207314784459) (lf 129207314784459)) (node (lf 1720444884026638398) (lf 6125039685380314759180) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 647215) (lf 14228185172) (lf 101166210678822) (lf 647215)) (node (lf 16040452267) (lf 128654940913716) (lf 16040452267) (lf 16040452267)) (node (lf 1531287650685304852) (lf 136355146301546) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3227941) (lf 5903651739295679725588) (lf 3227941) (lf 3227941))) (node (node (lf 7822230220957683957892) (lf 10469425180) (lf 1071961177267748926) (lf 7822230220957683957892)) (node (lf 12819325099) (lf 15704342582) (lf 12819325099) (lf 12819325099)) (node (lf 15369789635) (lf 6493920521460625080328) (lf 15369789635) (lf 15369789635)) (node (lf 3260753) (lf 5903651740395191353366) (lf 3260753) (lf 3260753))) (node (node (lf 6375596055) (lf 810742494550982700) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 981894675969933376) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140203773485263) (lf 101164197216264) (lf 140203773485263) (lf 140203773485263)) (node (lf 3375485) (lf 7453232287984164061210) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074117765) (lf 136348770959414) (lf 828753601907441700) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 1026919677798301748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495237412451287052) (lf 136353133035596) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3350935) (lf 738667311682322444) (lf 3350935) (lf 3350935))) (node (node (lf 7600842271574581133446) (lf 1026940571136852058) (lf 909818391173873702) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 9150666023434607001652) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 9372063005305799114848) (lf 1794139) (lf 1794139)) (node (lf 3211569) (lf 7010483405318030360596) (lf 3211569) (lf 3211569))) (node (node (lf 1269787) (lf 1116978477548437532) (lf 12348883024) (lf 1269787)) (node (lf 35738356244527) (lf 1080989262411497526) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369535652) (lf 675614717875765256) (lf 15369535652) (lf 15369535652)) (node (lf 3244383) (lf 7453223278585886048278) (lf 3244383) (lf 3244383))) (node (node (lf 6510092321) (lf 981879282806997036) (lf 6510092321) (lf 6510092321)) (node (lf 125908377247941) (lf 14630469696) (lf 125908377247941) (lf 125908377247941)) (node (lf 1657386792259289136) (lf 7453376393276635529224) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 85771235541020) (lf 101165405175834) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 4899086345) (lf 1144016569262653498) (lf 792723699739787300) (lf 4899086345)) (node (lf 26941055082509) (lf 1053941275965259828) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 131955623329876) (lf 7449862223) (lf 7449862223)) (node (lf 3293453) (lf 792710507210866700) (lf 3293453) (lf 3293453))) (node (node (lf 11879456905) (lf 1144042956669141003) (lf 8781505956480817807402) (lf 11879456905)) (node (lf 837768498751226002) (lf 119852807749686) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 69825498701915) (lf 765696606900404250) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440955) (lf 7453250299084138692628) (lf 3440955) (lf 3440955))) (node (node (lf 8043618172539944263818) (lf 9371864809538799108124) (lf 8191264200311683235902) (lf 8043618172539944263818)) (node (lf 139650796044446) (lf 8043681238323460374586) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454227529) (lf 7453205256490795139080) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424615) (lf 7305766419586253045782) (lf 3424615) (lf 3424615))) (node (node (lf 12013838499) (lf 1026915279751872556) (lf 12013838499) (lf 12013838499)) (node (lf 927851487757353094) (lf 1117018059967332416) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023635) (lf 6124985642184786214924) (lf 2023635) (lf 2023635)) (node (lf 810742500255236140) (lf 1071941381092147226) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 1335429) (lf 98965375156276) (lf 8781442900588476366880) (lf 1335429)) (node (lf 11611185285) (lf 9371900847131911159852) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 128656283091016) (lf 1663051) (lf 1663051)) (node (lf 1693419988264583272) (lf 6051225687487578062860) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 81000834017446539126980612) (lf 13422878792) (lf 7305676356389798494246) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 9150503893848021368884) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 136354072559706) (lf 1728595) (lf 1728595)) (node (lf 3375389) (lf 8191264172823892541452) (lf 3375389) (lf 3375389))) (node (node (lf 5704491029) (lf 98966515908636) (lf 891809490222497840) (lf 5704491029)) (node (lf 11437512784544503578646) (lf 1117004865827602486) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556818512) (lf 6051162634893771505672) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211591) (lf 882786896194338836) (lf 3211591) (lf 3211591))) (node (node (lf 10805813389) (lf 8634085118581622439964) (lf 999907975236288582) (lf 10805813389)) (node (lf 14161600707) (lf 8412724206189379584058) (lf 14161600707) (lf 14161600707)) (node (lf 69826572574827) (lf 6494019600652427411464) (lf 69826572574827) (lf 69826572574827)) (node (lf 3391859) (lf 828750302701420570) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630585349) (lf 102258474139659) (lf 882793494874718240) (lf 4630585349)) (node (lf 11879620745) (lf 9371972904725949218860) (lf 11879620745) (lf 11879620745)) (node (lf 129207314768067) (lf 8855491107652069310536) (lf 129207314768067) (lf 129207314768067)) (node (lf 140204243271902) (lf 7010483400919983849484) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1302673) (lf 1117009265149542484) (lf 7453340380972290916390) (lf 1302673)) (node (lf 1450033) (lf 8412697181293080428596) (lf 1450033) (lf 1450033)) (node (lf 14295916693) (lf 8412724223781565628506) (lf 14295916693) (lf 14295916693)) (node (lf 3260711) (lf 828747003763834900) (lf 3260711) (lf 3260711))) (node (node (lf 10256632915856606773254) (lf 1116978477548355612) (lf 999906881764573252) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 1008926169741606966) (lf 105015911211163) (lf 105015911211163)) (node (lf 1053967672365564066) (lf 7453151213295266594824) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3391829) (lf 693636812966674454) (lf 3391829) (lf 3391829))) (node (node (lf 12819112095) (lf 7822230229749414133804) (lf 12819112095) (lf 12819112095)) (node (lf 112713432342723) (lf 1144024264971190336) (lf 112713432342723) (lf 112713432342723)) (node (lf 1080995317913600174) (lf 7231979435594699227144) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3473789) (lf 7010528444612839030810) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221798021) (lf 102263910039610) (lf 747687703466000420) (lf 13221798021)) (node (lf 129204361732267) (lf 1144013269854765108) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758972044) (lf 8634085144969901506636) (lf 13758972044) (lf 13758972044)) (node (lf 3514795) (lf 8191102043237306908684) (lf 3514795) (lf 3514795))) (node (node (lf 3288473613) (lf 1026943867054456843) (lf 828759099868315690) (lf 3288473613)) (node (lf 1080961229026328720) (lf 900822184887795766) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558297154224209946) (lf 9150666049822886068324) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375413) (lf 720657309608706068) (lf 3375413) (lf 3375413))) (node (node (lf 85232590831888008332066826) (lf 8043681221830785957916) (lf 7305793463174249873470) (lf 85232590831888008332066826)) (node (lf 69823350956079) (lf 1117024657037197366) (lf 69823350956079) (lf 69823350956079)) (node (lf 7449944103) (lf 7305604282303086018568) (lf 7449944103) (lf 7449944103)) (node (lf 3408225) (lf 6494019608349008805910) (lf 3408225) (lf 3408225))) (node (node (lf 88521290514576) (lf 1116987273641377836) (lf 88521290514576) (lf 88521290514576)) (node (lf 8412670172896167502018) (lf 16107044928) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175186096) (lf 8781541966586139164680) (lf 16175186096) (lf 16175186096)) (node (lf 918820095219302428) (lf 8191210137324945391642) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 13490069641) (lf 112155286831115) (lf 101166076264484) (lf 13490069641)) (node (lf 1351106279510409228) (lf 7527172400960118521908) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 9150566961834990714964) (lf 14966972615) (lf 14966972615)) (node (lf 3244303) (lf 909828289194442764) (lf 3244303) (lf 3244303))) (node (node (lf 1812111379) (lf 1144046256076603504) (lf 8781541985277836836906) (lf 1812111379)) (node (lf 11363716796102272647188) (lf 136347495432246) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12913288357382577569822) (lf 87968782811168) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244351) (lf 7453277320681902964756) (lf 3244351) (lf 3244351))) (node (node (lf 18143888236565) (lf 8634031075386093895708) (lf 1071961172301447230) (lf 18143888236565)) (node (lf 35738356162593) (lf 7822338323837052616762) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076604459) (lf 6272631650169745866760) (lf 61030076604459) (lf 61030076604459)) (node (lf 3228009) (lf 7305793441184017317910) (lf 3228009) (lf 3228009))) (node (node (lf 15235080355) (lf 7822320301741961707564) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 1144050653250650176) (lf 1646665) (lf 1646665)) (node (lf 1728691) (lf 7010429357724455305228) (lf 1728691) (lf 1728691)) (node (lf 94562295316491) (lf 7453223284083444187168) (lf 94562295316491) (lf 94562295316491)))))) (node (node (node (node (node (lf 155653) (lf 981879286095626284) (lf 7305658338692754096160) (lf 155653)) (node (lf 29140078338053) (lf 7822338316140471222316) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453641) (lf 8855355999663247949896) (lf 44535120453641) (lf 44535120453641)) (node (lf 958517) (lf 8191020978444014092300) (lf 958517) (lf 958517))) (node (node (lf 352267) (lf 119852807749643) (lf 882795692287361060) (lf 352267)) (node (lf 95119232770189) (lf 8412616116499787612212) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843434569) (lf 9150611997831264501844) (lf 62127843434569) (lf 62127843434569)) (node (lf 3277079) (lf 7305766414088694906892) (lf 3277079) (lf 3277079))) (node (node (lf 12013707411) (lf 7822194192156302082076) (lf 855785096081817648) (lf 12013707411)) (node (lf 12148170917) (lf 981894675969933366) (lf 12148170917) (lf 12148170917)) (node (lf 140202833862815) (lf 909820591069544490) (lf 140202833862815) (lf 140202833862815)) (node (lf 3408193) (lf 891813891221798932) (lf 3408193) (lf 3408193))) (node (node (lf 1279039888305635348) (lf 123155772080156) (lf 891820483728162884) (lf 1279039888305635348)) (node (lf 1597507) (lf 116560715481146) (lf 1597507) (lf 1597507)) (node (lf 131407411962059) (lf 6272640657369000624136) (lf 131407411962059) (lf 131407411962059)) (node (lf 3441003) (lf 891795194960723990) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1204363) (lf 954862086377865268) (lf 101165807829024) (lf 1204363)) (node (lf 8412526040113556504708) (lf 131952938975276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 8412697192288196706376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712122552) (lf 7231817308207136849932) (lf 16712122552) (lf 16712122552))) (node (node (lf 112710479093893) (lf 13691347020) (lf 792724800862027814) (lf 112710479093893)) (node (lf 7449600047) (lf 8634031088580233429044) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 136354475212896) (lf 14295916691) (lf 14295916691)) (node (lf 3522845) (lf 6272568606372032331796) (lf 3522845) (lf 3522845))) (node (node (lf 117110136283283) (lf 9150395794262824747036) (lf 96764003221552) (lf 117110136283283)) (node (lf 34638576050203) (lf 1053958868151468086) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 7453115184498247565320) (lf 1859683) (lf 1859683)) (node (lf 3244363) (lf 8191264177221939052564) (lf 3244363) (lf 3244363))) (node (node (lf 2214846487) (lf 8855464061865049227292) (lf 111057654382666) (lf 2214846487)) (node (lf 55530505150531) (lf 9150639005135377612858) (lf 55530505150531) (lf 55530505150531)) (node (lf 8523735147) (lf 7453277314084833198088) (lf 8523735147) (lf 8523735147)) (node (lf 3424633) (lf 720660608143589402) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630683653) (lf 112159514787894) (lf 909815091028377632) (lf 4630683653)) (node (lf 96768164659336) (lf 837768490630168628) (lf 96768164659336) (lf 96768164659336)) (node (lf 8634058124478159274122) (lf 8412670172889455689804) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3162371) (lf 8191075021639542636556) (lf 3162371) (lf 3162371))) (node (node (lf 1695883) (lf 16107266160) (lf 882796791798988838) (lf 1695883)) (node (lf 11215908654132681342992) (lf 9150593965840568942644) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711950549) (lf 9150666044325327929434) (lf 16711950549) (lf 16711950549)) (node (lf 3260715) (lf 693635711844433940) (lf 3260715) (lf 3260715))) (node (node (lf 2214780949) (lf 9371783744745506291740) (lf 999907981276201030) (lf 2214780949)) (node (lf 1532061) (lf 1144034160575987766) (lf 1532061) (lf 1532061)) (node (lf 13134604253569890156580) (lf 6124994647185017716744) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3359067) (lf 7305631311597431685142) (lf 3359067) (lf 3359067))) (node (node (lf 12819095703) (lf 8633886968994110799916) (lf 12819095703) (lf 12819095703)) (node (lf 125908377182403) (lf 1144026463994478656) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856913489) (lf 855758702970912776) (lf 62129856913489) (lf 62129856913489)) (node (lf 3408255) (lf 765696606027989018) (lf 3408255) (lf 3408255)))) (node (node (node (lf 581639) (lf 981886982677020730) (lf 7453250307880231714852) (lf 581639)) (node (lf 8633913991695816810634) (lf 9150422829054728552500) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5436465223) (lf 9150639015030982262860) (lf 5436465223) (lf 5436465223)) (node (lf 3227913) (lf 7453250294686092181516) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 1144037459110920203) (lf 891813892698193962) (lf 3288604689)) (node (lf 3557187603) (lf 1008908577555300406) (lf 3557187603) (lf 3557187603)) (node (lf 122060489244874) (lf 9372063014101892137072) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522869) (lf 7453223277486374420500) (lf 3522869) (lf 3522869))) (node (node (lf 120409073885339) (lf 9150485866255372320796) (lf 8781532989073698357310) (lf 120409073885339)) (node (lf 96114251527134608856825886) (lf 12482773050) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7584161893) (lf 6125039683181291503624) (lf 7584161893) (lf 7584161893)) (node (lf 3539297) (lf 855785094336987158) (lf 3539297) (lf 3539297))) (node (node (lf 123156108116112) (lf 9150422824656682041388) (lf 123156108116112) (lf 123156108116112)) (node (lf 8412670172896167501956) (lf 1117012562409111616) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974931) (lf 999873890375827464) (lf 974931) (lf 974931)) (node (lf 1008892087766876188) (lf 7453376403172240179226) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 286731) (lf 1080958477897957420) (lf 7305676353091263610912) (lf 286731)) (node (lf 10773348923200854310916) (lf 9150503889449974857772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 8412670170690432434248) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147447) (lf 6051207673089068548108) (lf 8121147447) (lf 8121147447))) (node (node (lf 1400971) (lf 125353654517824) (lf 891802893152731172) (lf 1400971)) (node (lf 11879686285) (lf 9371846808334429126708) (lf 11879686285) (lf 11879686285)) (node (lf 62128917192781) (lf 9371999948313946046548) (lf 62128917192781) (lf 62128917192781)) (node (lf 3522841) (lf 7305793435686459179020) (lf 3522841) (lf 3522841))) (node (node (lf 14161207443) (lf 8633850931400998748188) (lf 1071957878195994672) (lf 14161207443)) (node (lf 12416622741) (lf 1117002666804314166) (lf 12416622741) (lf 12416622741)) (node (lf 1008928926708908190) (lf 999903578733396030) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522881) (lf 101165002719252) (lf 3522881) (lf 3522881))) (node (node (lf 88521223397525) (lf 139648446742556) (lf 999906875724660804) (lf 88521223397525)) (node (lf 5033746499) (lf 9150539925943575281722) (lf 5033746499) (lf 5033746499)) (node (lf 130857656139978) (lf 7231871349203642138632) (lf 130857656139978) (lf 130857656139978)) (node (lf 3285391) (lf 909809595080851478) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 981883684142137396) (lf 7453340377673756033056) (lf 1597587)) (node (lf 11879637157) (lf 9150566939844758159404) (lf 11879637157) (lf 11879637157)) (node (lf 129206509478091) (lf 8412724213885960978504) (lf 129206509478091) (lf 129206509478091)) (node (lf 1720444884563640414) (lf 8191048000041778364428) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7527046286980976582794) (lf 1053954472319729740) (lf 909828290939273254) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 119858847760436) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 136354743648356) (lf 1744981) (lf 1744981)) (node (lf 3326241) (lf 7453160227091591118868) (lf 3326241) (lf 3326241))) (node (node (lf 954848892909928580) (lf 900805692213346332) (lf 104465953325118) (lf 954848892909928580)) (node (lf 1414164371814563866) (lf 14630469686) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 876643) (lf 5903624711100845686792) (lf 876643) (lf 876643)) (node (lf 3178833) (lf 81370840432660) (lf 3178833) (lf 3178833))) (node (node (lf 4228112411) (lf 9371999917527620468764) (lf 1071967769371410506) (lf 4228112411)) (node (lf 55531042086981) (lf 918844280247222336) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192090799) (lf 882806691161735176) (lf 132507192090799) (lf 132507192090799)) (node (lf 3539321) (lf 6494001596149522546714) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074084997) (lf 123151745204235) (lf 87967910199328) (lf 11074084997)) (node (lf 1400875) (lf 954862082686631988) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9371900864724097204300) (lf 42336231399437) (lf 42336231399437)) (node (lf 3293443) (lf 7305649320498383061004) (lf 3293443) (lf 3293443))) (node (node (lf 1433759) (lf 16644137080) (lf 891803992664358950) (lf 1433759)) (node (lf 11879702701) (lf 9150611980239078457396) (lf 11879702701) (lf 11879702701)) (node (lf 16644833492) (lf 9150639026026098540640) (lf 16644833492) (lf 16644833492)) (node (lf 3457325) (lf 6272613642368306118676) (lf 3457325) (lf 3457325))) (node (node (lf 153933775552532) (lf 981870486714056732) (lf 999910180299456586) (lf 153933775552532)) (node (lf 102266662387868) (lf 1117015860944044086) (lf 102266662387868) (lf 102266662387868)) (node (lf 15369781412) (lf 7305586267904576503816) (lf 15369781412) (lf 15369781412)) (node (lf 3490139) (lf 720658410730946582) (lf 3490139) (lf 3490139))) (node (node (lf 4362346525) (lf 94562295398444) (lf 4362346525) (lf 4362346525)) (node (lf 125908377215173) (lf 1080980466318344256) (lf 125908377215173) (lf 125908377215173)) (node (lf 1657386792662138960) (lf 882780299124572168) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 3539327) (lf 8191147086930162090010) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1630343) (lf 1080966174479351866) (lf 7010555471708161441828) (lf 1630343)) (node (lf 26941055131685) (lf 12080119860) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 119860995244116) (lf 6375989323) (lf 6375989323)) (node (lf 3195149) (lf 7010555458514021908492) (lf 3195149) (lf 3195149))) (node (node (lf 10805715085) (lf 1144039659006836836) (lf 7305766430581369323562) (lf 10805715085)) (node (lf 12148170899) (lf 112155286831158) (lf 12148170899) (lf 12148170899)) (node (lf 999919527894007962) (lf 720652914045222924) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522871) (lf 747678907372978196) (lf 3522871) (lf 3522871))) (node (node (lf 120409073868947) (lf 8633995046589074866204) (lf 891817186803892286) (lf 120409073868947)) (node (lf 140200551866527) (lf 7527172404258653405242) (lf 140200551866527) (lf 140200551866527)) (node (lf 7584161865) (lf 7010483398720960593928) (lf 7584161865) (lf 7584161865)) (node (lf 3457381) (lf 101165136740374) (lf 3457381) (lf 3457381))) (node (node (lf 2886000675) (lf 11543248940) (lf 2886000675) (lf 2886000675)) (node (lf 5302181955) (lf 1117015860944044096) (lf 5302181955) (lf 5302181955)) (node (lf 679987) (lf 5682263784414951669772) (lf 679987) (lf 679987)) (node (lf 1116978478823964700) (lf 909811794104107034) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1106053) (lf 98965375074356) (lf 7453277327278972731424) (lf 1106053)) (node (lf 15369281699) (lf 8634031084182186917932) (lf 15369281699) (lf 15369281699)) (node (lf 13490512009) (lf 119860189937736) (lf 13490512009) (lf 13490512009)) (node (lf 17114800375) (lf 7453160222693544607756) (lf 17114800375) (lf 17114800375))) (node (node (lf 42334217805837) (lf 136348770959424) (lf 8781559996377811468324) (lf 42334217805837)) (node (lf 3288719403) (lf 8412634130898297126964) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298487312) (lf 125358956118106) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3277083) (lf 8191246158425383026700) (lf 3277083) (lf 3277083))) (node (node (lf 1220629) (lf 810733699129049116) (lf 882802290967740464) (lf 1220629)) (node (lf 34638307581975) (lf 1008918473160097846) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144036915530023070) (lf 5460866824533992112136) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3227973) (lf 855765300040679444) (lf 3227973) (lf 3227973))) (node (node (lf 10537361549) (lf 8855419025868775440412) (lf 8191264204709729747014) (lf 10537361549)) (node (lf 14161584323) (lf 131953878499386) (lf 14161584323) (lf 14161584323)) (node (lf 1071985919098699946) (lf 8191102041038283653128) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3482023) (lf 6125039693076896153626) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 1080962875944468532) (lf 7305793446681575456800) (lf 872488965)) (node (lf 11879637129) (lf 9150593961442522431532) (lf 11879637129) (lf 11879637129)) (node (lf 120410416439491) (lf 8855464086054305038408) (lf 120410416439491) (lf 120410416439491)) (node (lf 140204310388959) (lf 6272613637970259607564) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 81605370723245044590002182) (lf 14227767307) (lf 1071957877524906022) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 131953475846196) (lf 12819226791) (lf 12819226791)) (node (lf 12544308434414017740820) (lf 136355548954736) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162407) (lf 6051225691885624573972) (lf 3162407) (lf 3162407))) (node (node (lf 954862087519248516) (lf 981870486713974812) (lf 891820490707484740) (lf 954862087519248516)) (node (lf 12819325083) (lf 16107044918) (lf 12819325083) (lf 12819325083)) (node (lf 15369789603) (lf 828743704423596040) (lf 15369789603) (lf 15369789603)) (node (lf 3293521) (lf 7010456384819777716246) (lf 3293521) (lf 3293521))) (node (node (lf 6375858207) (lf 810742495222071340) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 1008916274136809536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140203773485231) (lf 999900281473581064) (lf 140203773485231) (lf 140203773485231)) (node (lf 3391869) (lf 747682205907861530) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221601413) (lf 139646432886795) (lf 7010510435711887654948) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 1053941275965177908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 139651667968076) (lf 112713566560397) (lf 112713566560397)) (node (lf 3416479) (lf 828753600296828940) (lf 3416479) (lf 3416479))) (node (node (lf 1187857) (lf 1053962168901124186) (lf 8781559997477323096102) (lf 1187857)) (node (lf 16174686381) (lf 9372026952319524274228) (lf 16174686381) (lf 16174686381)) (node (lf 52232909840411) (lf 8855491123045232099428) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244337) (lf 7231844334202947633172) (lf 3244337) (lf 3244337))) (node (node (lf 50031738724379) (lf 1144000075715313692) (lf 130854232637520) (lf 50031738724379)) (node (lf 35738356244511) (lf 1117018059967332406) (lf 35738356244511) (lf 35738356244511)) (node (lf 7047241767) (lf 5903651732698609958920) (lf 7047241767) (lf 7047241767)) (node (lf 3277151) (lf 738672809240461334) (lf 3277151) (lf 3277151))) (node (node (lf 87046201075363972919820304) (lf 1008900880973873196) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289221) (lf 15033172032) (lf 117111747289221) (lf 117111747289221)) (node (lf 1974510) (lf 891787498379329544) (lf 1974510) (lf 1974510)) (node (lf 837755301926486044) (lf 101165405372442) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 9740205138888510980100) (lf 109960223064128) (lf 792723701350400036) (lf 9740205138888510980100)) (node (lf 1351106279510458404) (lf 1080962874132135988) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198023) (lf 136353669906516) (lf 13893198023) (lf 13893198023)) (node (lf 3326221) (lf 855785093665898508) (lf 3326221) (lf 3326221))) (node (node (lf 11879587985) (lf 1144042957541720170) (lf 7453367404769078444074) (lf 11879587985)) (node (lf 1482805) (lf 123151745286198) (lf 1482805) (lf 1482805)) (node (lf 69825364451407) (lf 101165808132128) (lf 69825364451407) (lf 69825364451407)) (node (lf 3473723) (lf 765693305882492948) (lf 3473723) (lf 3473723))) (node (node (lf 8043618171440365453450) (lf 116558702215196) (lf 909831585313407038) (lf 8043618171440365453450)) (node (lf 1144019321196232862) (lf 8412616119798322495546) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500738633) (lf 720650712538939400) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457383) (lf 7453340372176197894166) (lf 3457383) (lf 3457383))) (node (node (lf 15235063971) (lf 1053936877918748716) (lf 15235063971) (lf 15235063971)) (node (lf 109964519030918) (lf 1144039658134208576) (lf 109964519030918) (lf 109964519030918)) (node (lf 2023603) (lf 6272559594774731063308) (lf 2023603) (lf 2023603)) (node (lf 94561624227851) (lf 8781650062872800903194) (lf 94561624227851) (lf 94561624227851))))) (node (node (node (node (lf 1597573) (lf 900818886352863239) (lf 855785095008075808) (lf 1597573)) (node (lf 15369347237) (lf 119858310889516) (lf 15369347237) (lf 15369347237)) (node (lf 50033081294923) (lf 131954818023496) (lf 50033081294923) (lf 50033081294923)) (node (lf 1693419988264583272) (lf 6125012663782550487052) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 81000834017453136398098442) (lf 13422911560) (lf 7453250308979743342630) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 116560312827956) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 139652607492186) (lf 6107603027) (lf 6107603027)) (node (lf 3391773) (lf 909804097522712588) (lf 3391773) (lf 3391773))) (node (node (lf 5704687637) (lf 8043591149838238384156) (lf 909823887121399856) (lf 5704687637)) (node (lf 11437512784544503480342) (lf 1144026463994478646) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 193520556818464) (lf 6124949611188743929864) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227975) (lf 882786897804951572) (lf 3227975) (lf 3227975))) (node (node (lf 10537312397) (lf 8855446047466539712540) (lf 108858631127110) (lf 10537312397)) (node (lf 15235342531) (lf 9371954898024021098554) (lf 15235342531) (lf 15235342531)) (node (lf 62129856929871) (lf 7305676339897124077576) (lf 62129856929871) (lf 62129856929871)) (node (lf 3424627) (lf 7010483408616565243930) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1409392645) (lf 102263909990454) (lf 7453376406470775062560) (lf 1409392645)) (node (lf 12416491657) (lf 9150638997438796218412) (lf 12416491657) (lf 12416491657)) (node (lf 8043708269824413548682) (lf 9150639012831959007304) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140204243271870) (lf 7231844329804901122060) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1433745) (lf 15033491552) (lf 8191210143922015158310) (lf 1433745)) (node (lf 35737416622125) (lf 8855419039062914973748) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 8855446081551400173658) (lf 117112149942421) (lf 117112149942421)) (node (lf 3309863) (lf 7010456383720266088468) (lf 3309863) (lf 3309863))) (node (node (lf 86871553228934) (lf 1144000075715231772) (lf 107764488405060) (lf 86871553228934)) (node (lf 102816351084699) (lf 1026940568519524406) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876069) (lf 666607517010395144) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 6125039690877872898070) (lf 3424597) (lf 3424597))) (node (node (lf 14966595743) (lf 98967589650476) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853827) (lf 954875276826345536) (lf 117111478853827) (lf 117111478853827)) (node (lf 9372026984762365821102) (lf 7305766411889671651336) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3506557) (lf 7305676349792728727578) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1105927) (lf 900822189115768890) (lf 747687705076613156) (lf 1105927)) (node (lf 129205167038635) (lf 837768491032854580) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713499443340) (lf 9150593979034708475980) (lf 112713499443340) (lf 112713499443340)) (node (lf 3547567) (lf 747674510937079820) (lf 3547567) (lf 3547567))) (node (node (lf 5435957261) (lf 1026943869671735392) (lf 7010555475006696325162) (lf 5435957261)) (node (lf 1466419) (lf 918836583665713206) (lf 1466419) (lf 1466419)) (node (lf 1558295504352788506) (lf 9372026978707803340900) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391797) (lf 720657311219318804) (lf 3391797) (lf 3391797))) (node (node (lf 85232590957989897477251082) (lf 8265042150715703230492) (lf 7453367415764194721854) (lf 85232590957989897477251082)) (node (lf 69823350956063) (lf 1144050653250650166) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047012391) (lf 7453178234893030866952) (lf 7047012391) (lf 7047012391)) (node (lf 3440993) (lf 7453250300183650320406) (lf 3440993) (lf 3440993))) (node (node (lf 1008894837821505680) (lf 1144008871808253996) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7822338331541218279556) (lf 16643981376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1974448) (lf 909801896888844296) (lf 1974448) (lf 1974448)) (node (lf 954848892238331932) (lf 8781505947684724785178) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 900799099506311300) (lf 112159514787904) (lf 7305766427282834440228) (lf 900799099506311300)) (node (lf 97318390292645) (lf 7822320306140008218676) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 9371927890719907987540) (lf 16040714439) (lf 16040714439)) (node (lf 3260687) (lf 101164465651724) (lf 3260687) (lf 3260687))) (node (node (lf 1812127763) (lf 1144050654123114616) (lf 909820588586516522) (lf 1812127763)) (node (lf 1387172460461588500) (lf 139646432968758) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123710025195727) (lf 909817292534661156) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277119) (lf 792714903646765076) (lf 3277119) (lf 3277119))) (node (node (lf 18143888236557) (lf 8855392004271011168284) (lf 999903577860980798) (lf 18143888236557)) (node (lf 175926223028272) (lf 8412634134196832010298) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630363545429098570) (lf 6493992579054663139336) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3309929) (lf 7453367393773962166294) (lf 3309929) (lf 3309929))) (node (node (lf 12013887651) (lf 109962706092076) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 7822338331533634011208) (lf 44535120453701) (lf 44535120453701)) (node (lf 135255098540210) (lf 7231790286609372577804) (lf 135255098540210) (lf 135255098540210)) (node (lf 94567328645164) (lf 738678306798600224) (lf 94567328645164) (lf 94567328645164)))))) (node (node (node (node (node (lf 286725) (lf 1008900880973791243) (lf 7453232291282698944544) (lf 286725)) (node (lf 55528894341157) (lf 112161729380396) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729259986953) (lf 9371864833728054919240) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023543) (lf 666609717644263436) (lf 2023543) (lf 2023543))) (node (node (lf 614411) (lf 119856096297024) (lf 882795693897973796) (lf 614411)) (node (lf 11611234445) (lf 8633977045384704884788) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192783) (lf 9371972926716181774420) (lf 62128917192783) (lf 62128917192783)) (node (lf 3293463) (lf 7453340366678639755276) (lf 3293463) (lf 3293463))) (node (node (lf 14161191059) (lf 8043555121041219354652) (lf 891813893100847152) (lf 14161191059)) (node (lf 12148170901) (lf 1008916274136809526) (lf 12148170901) (lf 12148170901)) (node (lf 140202699612367) (lf 111063023394890) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440961) (lf 909828289731313684) (lf 3440961) (lf 3440961))) (node (node (lf 1279039888305635340) (lf 128653330300956) (lf 891820485338775620) (lf 1279039888305635340)) (node (lf 4765294659) (lf 8043735281518988918842) (lf 4765294659) (lf 4765294659)) (node (lf 131407411962027) (lf 6494001586253917896712) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457387) (lf 891795196571336726) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1335435) (lf 12080701492) (lf 999900283084193824) (lf 1335435)) (node (lf 1368103) (lf 136350985551916) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 8634058121173113978952) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3113076) (lf 7305604284502109274124) (lf 3113076) (lf 3113076))) (node (node (lf 6346382602072256233604) (lf 981896878281670732) (lf 855785095410728998) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 8855392017465150701620) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 139653010145376) (lf 14698569923) (lf 14698569923)) (node (lf 3178785) (lf 6493929535256949604372) (lf 3178785) (lf 3178785))) (node (node (lf 117108525670533) (lf 9371756723147742019612) (lf 882809992917844030) (lf 117108525670533)) (node (lf 32439015923739) (lf 1080980466318344246) (lf 32439015923739) (lf 32439015923739)) (node (lf 827491) (lf 630578719991365640) (lf 827491) (lf 827491)) (node (lf 3342667) (lf 909808495569223700) (lf 3342667) (lf 3342667))) (node (node (lf 4228128799) (lf 9150611967044938924060) (lf 1071967769371213898) (lf 4228128799)) (node (lf 46734412161093) (lf 9371999934020294885434) (lf 46734412161093) (lf 46734412161093)) (node (lf 110621361578709332567638062) (lf 792708306576998408) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3449251) (lf 720660609754202138) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630814725) (lf 1105974) (lf 8191264183819008819232) (lf 4630814725)) (node (lf 101166211170440) (lf 98960341909556) (lf 101166211170440) (lf 101166211170440)) (node (lf 1679437) (lf 8634031101774372962380) (lf 1679437) (lf 1679437)) (node (lf 3195139) (lf 720652913172807692) (lf 3195139) (lf 3195139))) (node (node (lf 1302663) (lf 16643981319) (lf 882796793409601574) (lf 1302663)) (node (lf 11216124826914795126800) (lf 9371954894725486215220) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711852233) (lf 9372063002007264231514) (lf 16711852233) (lf 16711852233)) (node (lf 3309867) (lf 693635713455046676) (lf 3309867) (lf 3309867))) (node (node (lf 1543675913) (lf 900805692213428252) (lf 108864000032838) (lf 1543675913)) (node (lf 1482925) (lf 1026943867054456886) (lf 1482925) (lf 1482925)) (node (lf 13134604255219358924836) (lf 6272568599774962565128) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3391835) (lf 7453205264187376533526) (lf 3391835) (lf 3391835))) (node (node (lf 14966579351) (lf 9150395803058917769260) (lf 14966579351) (lf 14966579351)) (node (lf 117111747322053) (lf 14227767360) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129856913457) (lf 8781505937789120135176) (lf 62129856913457) (lf 62129856913457)) (node (lf 3441023) (lf 8781415875692177211418) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1122439) (lf 1008908580441292858) (lf 765702101975515172) (lf 1122439)) (node (lf 8633913990596238000266) (lf 9371783757939645825076) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6376005711) (lf 9371999943915899535436) (lf 6376005711) (lf 6376005711)) (node (lf 3293449) (lf 8191120057635816423436) (lf 3293449) (lf 3293449))) (node (node (lf 5436088337) (lf 1053967666459263076) (lf 909828291207708714) (lf 5436088337)) (node (lf 3959873587) (lf 1026922976333217846) (lf 3959873587) (lf 3959873587)) (node (lf 122060489244826) (lf 747672312786239496) (lf 122060489244826) (lf 122060489244826)) (node (lf 3359031) (lf 738671708118220820) (lf 3359031) (lf 3359031))) (node (node (lf 102815008776339) (lf 9371846795140289593372) (lf 7453376422963449479230) (lf 102815008776339)) (node (lf 96114251527134608588390430) (lf 1008908577555349562) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8121032805) (lf 6272613635771236352008) (lf 8121032805) (lf 8121032805)) (node (lf 3375461) (lf 882806692101259286) (lf 3375461) (lf 3375461))) (node (node (lf 1335331) (lf 9371783753541599313964) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 1026943867054456896) (lf 1630279) (lf 1630279)) (node (lf 974899) (lf 74773770665992) (lf 974899) (lf 974899)) (node (lf 1026906486276390940) (lf 8191246166121964421146) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 286739) (lf 1116987274916986924) (lf 7453250305681208459296) (lf 286739)) (node (lf 10773348927598900822020) (lf 116559775957036) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874249) (lf 8855392028460266979400) (lf 57729796874249) (lf 57729796874249)) (node (lf 1040503) (lf 6272568601973985820684) (lf 1040503) (lf 1040503))) (node (node (lf 1663115) (lf 128649974513675) (lf 909817290051633188) (lf 1663115)) (node (lf 11611185293) (lf 7822338320538517733428) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192777) (lf 9150666041026793046100) (lf 62128917192777) (lf 62128917192777)) (node (lf 3162395) (lf 882782498147827724) (lf 3162395) (lf 3162395))) (node (node (lf 12013756563) (lf 9150359765465805717532) (lf 7453340386469849055280) (lf 12013756563)) (node (lf 101716973625493) (lf 1144024264971190326) (lf 101716973625493) (lf 101716973625493)) (node (lf 1144037465621479582) (lf 1071961172771455038) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3547567) (lf 7305766418486741418004) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397517) (lf 8265123215508996046876) (lf 107759119499332) (lf 88521223397517)) (node (lf 6644359235) (lf 9371900854828492554298) (lf 6644359235) (lf 6644359235)) (node (lf 130857656139946) (lf 7305658325498614562824) (lf 130857656139946) (lf 130857656139946)) (node (lf 3309935) (lf 8781559988681230073878) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1597603) (lf 1026919680415924276) (lf 855771895499833376) (lf 1597603)) (node (lf 12416508069) (lf 8412724198492798189612) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 8855446071655795523656) (lf 120410282221763) (lf 120410282221763)) (node (lf 1720444884563640382) (lf 693631315408535564) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7527046286980775231620) (lf 1080976070084001868) (lf 101166210482214) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 123157382692916) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 139653278580836) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178789) (lf 675621313334919188) (lf 3178789) (lf 3178789))) (node (node (lf 954862087519248530) (lf 918820090991263772) (lf 999903583229689918) (lf 954862087519248530)) (node (lf 1414162721943142426) (lf 15033172022) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 811075) (lf 6124985639985762959368) (lf 811075) (lf 811075)) (node (lf 3211601) (lf 1071938082557263892) (lf 3211601) (lf 3211601))) (node (node (lf 6375596059) (lf 9150666010240467468316) (lf 122052770775120) (lf 6375596059)) (node (lf 46734412128261) (lf 954873077803057216) (lf 46734412128261) (lf 46734412128261)) (node (lf 140203907735759) (lf 891813890416492552) (lf 140203907735759) (lf 140203907735759)) (node (lf 3187075) (lf 828753601236353050) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 125351036895243) (lf 1071944679627030560) (lf 13221568645)) (node (lf 58827831877675) (lf 12080037940) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 123158993305676) (lf 44535388872717) (lf 44535388872717)) (node (lf 3318163) (lf 7453223273088327909388) (lf 3318163) (lf 3318163))) (node (node (lf 1695903) (lf 17046683659) (lf 909818389563260966) (lf 1695903)) (node (lf 132503030849709) (lf 9371972909123995729972) (lf 132503030849709) (lf 132503030849709)) (node (lf 16644735176) (lf 9371999954911015813216) (lf 16644735176) (lf 16644735176)) (node (lf 3522861) (lf 6493974571253223391252) (lf 3522861) (lf 3522861))) (node (node (lf 153933104447496) (lf 1026906483658850332) (lf 111063023288394) (lf 153933104447496)) (node (lf 1564735) (lf 1144037459110920246) (lf 1564735) (lf 1564735)) (node (lf 125909249589412) (lf 7453160220494521352200) (lf 125909249589412) (lf 125909249589412)) (node (lf 3162463) (lf 6272631657866327261206) (lf 3162463) (lf 3162463))) (node (node (lf 6509830173) (lf 900814488306368556) (lf 6509830173) (lf 6509830173)) (node (lf 117111478853765) (lf 1117009263874179136) (lf 117111478853765) (lf 117111478853765)) (node (lf 1657386792662138928) (lf 8191237149027105013768) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 774704907143184412) (lf 855785094605422618) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1122313) (lf 1116994971498381370) (lf 7305703376888051138596) (lf 1122313)) (node (lf 26941055131661) (lf 981883680853590068) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 123159530176596) (lf 7449731147) (lf 7449731147)) (node (lf 3244301) (lf 7305703363693911605260) (lf 3244301) (lf 3244301))) (node (node (lf 11879456909) (lf 1080992562758418538) (lf 7453340383171314171946) (lf 11879456909)) (node (lf 12550824099) (lf 116553870213174) (lf 12550824099) (lf 12550824099)) (node (lf 1826911) (lf 76973666336780) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 6494019607249497178132) (lf 3359035) (lf 3359035))) (node (node (lf 6862900449933387776138) (lf 8855355975473992138780) (lf 8781541996272953114686) (lf 6862900449933387776138)) (node (lf 105015844126878) (lf 7822320309438543102010) (lf 105015844126878) (lf 105015844126878)) (node (lf 8121032777) (lf 7231844327605877866504) (lf 8121032777) (lf 8121032777)) (node (lf 3506533) (lf 999900282413105174) (lf 3506533) (lf 3506533))) (node (node (lf 11208532131) (lf 981879282807078956) (lf 11208532131) (lf 11208532131)) (node (lf 12027628456416746422278) (lf 1144037459110920256) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13651122103079349665842) (lf 5903624713299868942348) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 1144000076588236828) (lf 999883785980477466) (lf 1144000076588236828) (lf 1144000076588236828))))) (node (node (node (node (lf 1138821) (lf 837768496066019380) (lf 792721500716531744) (lf 1138821)) (node (lf 125905692565667) (lf 8855392013067104190508) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490495625) (lf 123158724870216) (lf 13490495625) (lf 13490495625)) (node (lf 17047683319) (lf 675616916899020812) (lf 17047683319) (lf 17047683319))) (node (node (lf 80999653353768227677749252) (lf 139646432968715) (lf 90166933454884) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 8633995059783214399540) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298454544) (lf 128657491050586) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293467) (lf 891789699013197836) (lf 3293467) (lf 3293467))) (node (node (lf 29139004465171) (lf 7379508363183486566428) (lf 7453376415266868084784) (lf 29139004465171)) (node (lf 11437260579116744491030) (lf 1026932871938015286) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843297) (lf 5682227753418909384712) (lf 1843297) (lf 1843297)) (node (lf 3342661) (lf 8781505944386189901844) (lf 3342661) (lf 3342661))) (node (node (lf 88521223348365) (lf 9150566931048665137180) (lf 909835983359918150) (lf 88521223348365)) (node (lf 15235326147) (lf 136351925076026) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 747672311913824264) (lf 1957999) (lf 1957999)) (node (lf 3539313) (lf 6272613645666841002010) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1409359877) (lf 1116991672963498036) (lf 7453367399271520305184) (lf 1409359877)) (node (lf 12416508041) (lf 8855464070661142249516) (lf 12416508041) (lf 12416508041)) (node (lf 129206509461699) (lf 9150611991234194735176) (lf 129206509461699) (lf 129206509461699)) (node (lf 140204310388927) (lf 6493974566855176880140) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1187979) (lf 1053958870097805396) (lf 7231979452087373643814) (lf 1187979)) (node (lf 16040452263) (lf 136351522422836) (lf 16040452263) (lf 16040452263)) (node (lf 1531287650685190164) (lf 139654083887216) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3211559) (lf 6125012668180596998164) (lf 3211559) (lf 3211559))) (node (node (lf 1237015) (lf 1026906483658768412) (lf 909834889216999492) (lf 1237015)) (node (lf 105015911276715) (lf 16643981366) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772442819) (lf 7010429355525432049672) (lf 15772442819) (lf 15772442819)) (node (lf 3342673) (lf 7453178242589612261398) (lf 3342673) (lf 3342673))) (node (node (lf 10805829787) (lf 7379508371979579588652) (lf 10805829787) (lf 10805829787)) (node (lf 97926681115941660810297348) (lf 1026930672914726976) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144046262788374734) (lf 101164197412872) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3416479) (lf 8191102050933888303130) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 139647305891894) (lf 7305658340891777351716) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 1080962874132054068) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13758972100) (lf 8265123241897275113548) (lf 13758972100) (lf 13758972100)) (node (lf 3449251) (lf 7010510422517748121612) (lf 3449251) (lf 3449251))) (node (node (lf 1140957193) (lf 1080983766665396314) (lf 91266445082662) (lf 1140957193)) (node (lf 132503030833297) (lf 9372062981116543303732) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224275530) (lf 9150639028225121796196) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260721) (lf 7305631310497920057364) (lf 3260721) (lf 3260721))) (node (node (lf 50031738740763) (lf 7822320292945868685340) (lf 122058139566174) (lf 50031738740763)) (node (lf 69823350956091) (lf 1144039658134208566) (lf 69823350956091) (lf 69823350956091)) (node (lf 7986864233) (lf 6125012661583527231496) (lf 7986864233) (lf 7986864233)) (node (lf 3318163) (lf 828753600967917590) (lf 3318163) (lf 3318163))) (node (node (lf 123705863954589) (lf 1026915279751790636) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311429) (lf 15301640256) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175186096) (lf 8191246156226359771144) (lf 16175186096) (lf 16175186096)) (node (lf 85771235622940) (lf 7305766421785276301338) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 9731907717) (lf 109955995140107) (lf 855785095276511268) (lf 9731907717)) (node (lf 1351106279510458380) (lf 1116991671687970868) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 139652204838996) (lf 14966972619) (lf 14966972619)) (node (lf 3162383) (lf 882806691430170636) (lf 3162383) (lf 3162383))) (node (node (lf 792721505079361672) (lf 1117024658312331376) (lf 7453376411968333201450) (lf 792721505079361672)) (node (lf 1387172460461703204) (lf 125351036977206) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12913153249393756454942) (lf 855771897982861344) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522875) (lf 828759098391920660) (lf 3522875) (lf 3522875))) (node (node (lf 8043618172539877081226) (lf 8043735265026314502172) (lf 999903577189777470) (lf 8043618172539877081226)) (node (lf 139650795946142) (lf 8855337977568157040698) (lf 139650795946142) (lf 139650795946142)) (node (lf 13282196226605860028488) (lf 720650714149552136) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3178857) (lf 8191210135125922136086) (lf 3178857) (lf 3178857))) (node (node (lf 11476983971) (lf 1116987273641459756) (lf 11476983971) (lf 11476983971)) (node (lf 113263121064070) (lf 1117021358502264896) (lf 113263121064070) (lf 113263121064070)) (node (lf 1859795) (lf 6493920523659648335884) (lf 1859795) (lf 1859795)) (node (lf 94567328563244) (lf 6125057710773940551712) (lf 94567328563244) (lf 94567328563244))))) (node (node (node (node (lf 1204359) (lf 900818890580885556) (lf 882806692772347936) (lf 1204359)) (node (lf 12148056197) (lf 123156845821996) (lf 12148056197) (lf 12148056197)) (node (lf 50032947060803) (lf 136352864600136) (lf 50032947060803) (lf 50032947060803)) (node (lf 206716307161204) (lf 6272586616372495335436) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 112709673787525) (lf 981894679258415176) (lf 8781415882289246978086) (lf 112709673787525)) (node (lf 4228243499) (lf 8043735278220454035508) (lf 4228243499) (lf 4228243499)) (node (lf 6107586627) (lf 125359358771296) (lf 6107586627) (lf 6107586627)) (node (lf 3440925) (lf 76972793921548) (lf 3440925) (lf 3440925))) (node (node (lf 29139004465157) (lf 8412526031313100505116) (lf 8191264192615101841456) (lf 29139004465157)) (node (lf 16711622837) (lf 14227767350) (lf 16711622837) (lf 16711622837)) (node (lf 193520556703776) (lf 6272523563778688778248) (lf 193520556703776) (lf 193520556703776)) (node (lf 3342663) (lf 891794095449096212) (lf 3342663) (lf 3342663))) (node (node (lf 720662262378037388) (lf 9150593952646429409308) (lf 1071965570347958342) (lf 720662262378037388)) (node (lf 14161633475) (lf 8855464078357723643962) (lf 14161633475) (lf 14161633475)) (node (lf 8523751535) (lf 7453250292487068925960) (lf 8523751535) (lf 8523751535)) (node (lf 3539315) (lf 7231844337501482516506) (lf 3539315) (lf 3539315)))) (node (node (node (lf 2483134469) (lf 4295409675) (lf 891800692518862880) (lf 2483134469)) (node (lf 12416589961) (lf 9371999926323713490988) (lf 12416589961) (lf 12416589961)) (node (lf 8634004080183119200394) (lf 9371999941716876279880) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140204243140798) (lf 7305631306099873546252) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1695889) (lf 15033171979) (lf 855775195645329446) (lf 1695889)) (node (lf 62126769446959) (lf 9150566944242804670516) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295802005) (lf 9150593986731289870426) (lf 14295802005) (lf 14295802005)) (node (lf 3162411) (lf 7231817312605183361044) (lf 3162411) (lf 3162411))) (node (node (lf 86871553228934) (lf 837755296893321244) (lf 1071964475802632260) (lf 86871553228934)) (node (lf 855786745484361882) (lf 1053962166686400566) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731139018789) (lf 8191020976244990836744) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473749) (lf 6493974572352735019030) (lf 3473749) (lf 3473749))) (node (node (lf 10671579287) (lf 8043591158634331406380) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 13690830912) (lf 125907571876035) (lf 125907571876035)) (node (lf 1144046262788145326) (lf 7453340364479616499720) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3539325) (lf 7453250302382673575962) (lf 3539325) (lf 3539325)))) (node (node (node (lf 73735) (lf 918836587893719098) (lf 828755800930730020) (lf 73735)) (node (lf 129205167022243) (lf 7379535397975390371892) (lf 129205167022243) (lf 129205167022243)) (node (lf 13758922892) (lf 8634103159368411021388) (lf 13758922892) (lf 13758922892)) (node (lf 3383707) (lf 828755799320117260) (lf 3383707) (lf 3383707))) (node (node (lf 2214731785) (lf 1080987063388209163) (lf 7305703380186586021930) (lf 2214731785)) (node (lf 3691421747) (lf 954865381221548086) (lf 3691421747) (lf 3691421747)) (node (lf 122610245066955) (lf 9372063007504822370404) (lf 122610245066955) (lf 122610245066955)) (node (lf 3424565) (lf 6272631656766815633428) (lf 3424565) (lf 3424565))) (node (node (lf 85232590957989897410068490) (lf 8412616103305648078876) (lf 882809985938522174) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 900822184887844922) (lf 34638576148527) (lf 34638576148527)) (node (lf 6644359207) (lf 693629114774667272) (lf 6644359207) (lf 6644359207)) (node (lf 3473761) (lf 765694407004733462) (lf 3473761) (lf 3473761))) (node (node (lf 123156108132508) (lf 837764092986343468) (lf 123156108132508) (lf 123156108132508)) (node (lf 8412634141899923931268) (lf 17046683712) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 974965) (lf 8191264170624869285896) (lf 974965) (lf 974965)) (node (lf 10469212171) (lf 7453367395972985421850) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1138699) (lf 1105984) (lf 7453340379872779288612) (lf 1138699)) (node (lf 11879686315) (lf 109963242962996) (lf 11879686315) (lf 11879686315)) (node (lf 16040845519) (lf 8412724220483030745172) (lf 16040845519) (lf 16040845519)) (node (lf 3293455) (lf 999900281742016524) (lf 3293455) (lf 3293455))) (node (node (lf 5570256915) (lf 6641602571436743295004) (lf 8191264189316566958122) (lf 5570256915)) (node (lf 12416622771) (lf 918844280247222326) (lf 12416622771) (lf 12416622771)) (node (lf 140202833862875) (lf 101166210785318) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309887) (lf 792714905257377812) (lf 3309887) (lf 3309887))) (node (node (lf 15944730714125) (lf 9150539909450900865052) (lf 8781650082664010203198) (lf 15944730714125)) (node (lf 175926223028256) (lf 8855355991966666555450) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630363545429098538) (lf 7305649318299359805448) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3342697) (lf 882787995705966614) (lf 3342697) (lf 3342697))) (node (node (lf 15235113123) (lf 8043681230626878980140) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 112163608428616) (lf 57729259987013) (lf 57729259987013)) (node (lf 991349) (lf 7305577262904345001996) (lf 991349) (lf 991349)) (node (lf 918828887084204043) (lf 6272640670563140157472) (lf 918828887084204043) (lf 918828887084204043)))))) (node (node (node (node (node (lf 548869) (lf 1026915282369413164) (lf 747685504442744864) (lf 548869)) (node (lf 55528357404677) (lf 8412634126500250615852) (lf 55528357404677) (lf 55528357404677)) (node (lf 57729796874309) (lf 116561655005256) (lf 57729796874309) (lf 57729796874309)) (node (lf 8523817079) (lf 8781316788803793485836) (lf 8523817079) (lf 8523817079))) (node (node (lf 1155211) (lf 123151745286155) (lf 7453376408669798318116) (lf 1155211)) (node (lf 11879686309) (lf 8855337974269622157364) (lf 11879686309) (lf 11879686309)) (node (lf 53331750395977) (lf 8855491114249139077204) (lf 53331750395977) (lf 53331750395977)) (node (lf 3408153) (lf 8191210129628363997196) (lf 3408153) (lf 3408153))) (node (node (lf 10403111059) (lf 8264916049926136627228) (lf 909828291610361904) (lf 10403111059)) (node (lf 99517816152213) (lf 1026930672914726966) (lf 99517816152213) (lf 99517816152213)) (node (lf 140202699612319) (lf 909831586185822270) (lf 140202699612319) (lf 140202699612319)) (node (lf 3473729) (lf 101165002522644) (lf 3473729) (lf 3473729))) (node (node (lf 1279038238836817932) (lf 131951865233436) (lf 909834882237677636) (lf 1279038238836817932)) (node (lf 5033730115) (lf 8412670162993851039802) (lf 5033730115) (lf 5033730115)) (node (lf 131407411765419) (lf 828753600028393480) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539307) (lf 909809593470238742) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1597579) (lf 12080021515) (lf 101165808025632) (lf 1597579)) (node (lf 10846928735012479320070) (lf 139649520484396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113813212455107) (lf 8855419050058031251528) (lf 113813212455107) (lf 113813212455107)) (node (lf 2089087) (lf 7453178237092054122508) (lf 2089087) (lf 2089087))) (node (node (lf 7526974222789667537028) (lf 1008918476045942860) (lf 882806693175001126) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 9150539922645040398388) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 128658162139236) (lf 14698569875) (lf 14698569875)) (node (lf 3211553) (lf 828744804740546580) (lf 3211553) (lf 3211553))) (node (node (lf 117110136283269) (lf 837755296490635292) (lf 891817192172601406) (lf 117110136283269)) (node (lf 1414164371814629418) (lf 1117009263874179126) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 7181475939) (lf 630578721601978376) (lf 7181475939) (lf 7181475939)) (node (lf 3457357) (lf 8781559987581718446100) (lf 3457357) (lf 3457357))) (node (node (lf 6375612447) (lf 9371972895929856196636) (lf 999910174930747466) (lf 6375612447)) (node (lf 55530505183301) (lf 9150666026733141884986) (lf 55530505183301) (lf 55530505183301)) (node (lf 140203907735787) (lf 792708308187611144) (lf 140203907735787) (lf 140203907735787)) (node (lf 3473785) (lf 7453223280784909303834) (lf 3473785) (lf 3473785)))) (node (node (node (lf 9463472261) (lf 1138742) (lf 909815092638990368) (lf 9463472261)) (node (lf 101166882275464) (lf 900818886352879668) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388921925) (lf 8855392030659290234956) (lf 44535388921925) (lf 44535388921925)) (node (lf 3227907) (lf 828752500785184780) (lf 3227907) (lf 3227907))) (node (node (lf 1433735) (lf 16644104312) (lf 7453376409769309945894) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 8634103146174271488052) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16711950537) (lf 8634103170363527299168) (lf 16711950537) (lf 16711950537)) (node (lf 3391789) (lf 6051252713483388846100) (lf 3391789) (lf 3391789))) (node (node (lf 2214780937) (lf 954848888547180572) (lf 1071965575314260038) (lf 2214780937)) (node (lf 1482909) (lf 1053965465221333046) (lf 1482909) (lf 1482909)) (node (lf 125909316706469) (lf 6493929528659879837704) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440987) (lf 720658409120333846) (lf 3440987) (lf 3440987))) (node (node (lf 14966841503) (lf 9371756731943835041836) (lf 14966841503) (lf 14966841503)) (node (lf 125907840344261) (lf 981901273039798336) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129856716849) (lf 7305793433487435923464) (lf 62129856716849) (lf 62129856716849)) (node (lf 3473791) (lf 7453277323980437848090) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1237127) (lf 1026922978950807610) (lf 765702103586127908) (lf 1237127)) (node (lf 8633913991695749628042) (lf 900818886352961588) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449747535) (lf 9150666036628746534988) (lf 7449747535) (lf 7449747535)) (node (lf 3326217) (lf 765688909446594572) (lf 3326217) (lf 3326217))) (node (node (lf 5436219409) (lf 1080989264223535204) (lf 101166478917674) (lf 5436219409)) (node (lf 12550840499) (lf 1116994970222805046) (lf 12550840499) (lf 12550840499)) (node (lf 122060489179290) (lf 891787500862357512) (lf 122060489179290) (lf 122060489179290)) (node (lf 3408183) (lf 828753600833699860) (lf 3408183) (lf 3408183))) (node (node (lf 120407194820755) (lf 8265060165114212745244) (lf 891817185193279550) (lf 120407194820755)) (node (lf 96114251522628260181950494) (lf 1026922976333267002) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7047258185) (lf 6493974564656153624584) (lf 7047258185) (lf 7047258185)) (node (lf 3391845) (lf 891813891356016662) (lf 3391845) (lf 3391845))) (node (node (lf 2617548835) (lf 900814488306450476) (lf 2617548835) (lf 2617548835)) (node (lf 4899528771) (lf 1053965465221333056) (lf 4899528771) (lf 4899528771)) (node (lf 811091) (lf 999873891047030792) (lf 811091) (lf 811091)) (node (lf 1053928084040663068) (lf 909811792493494298) (lf 1053928084040663068) (lf 1053928084040663068))))) (node (node (node (node (lf 548899) (lf 1144008871808172043) (lf 7010555469509138186272) (lf 548899)) (node (lf 11611185315) (lf 8043735273822407524396) (lf 11611185315) (lf 11611185315)) (node (lf 13490512069) (lf 9150539933640156676168) (lf 13490512069) (lf 13490512069)) (node (lf 8523800631) (lf 6493929530858903093260) (lf 8523800631) (lf 8523800631))) (node (node (lf 1155085) (lf 128652189450304) (lf 8191264186018032074788) (lf 1155085)) (node (lf 792728653582860428) (lf 112162266251316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553310987325458780586000) (lf 9372026969911710318676) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195163) (lf 882782499758440460) (lf 3195163) (lf 3195163))) (node (node (lf 14161240211) (lf 9371720694350722990108) (lf 7305793455477668479024) (lf 14161240211)) (node (lf 12148056213) (lf 954875276826345526) (lf 12148056213) (lf 12148056213)) (node (lf 9371954918371161129118) (lf 111058526797898) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178821) (lf 7453340371076686266388) (lf 3178821) (lf 3178821))) (node (node (lf 10805813403) (lf 8412697168098940895260) (lf 999906876395864132) (lf 10805813403)) (node (lf 13356277955) (lf 123157785346106) (lf 13356277955) (lf 13356277955)) (node (lf 130857655943338) (lf 7453232278088559411208) (lf 130857655943338) (lf 130857655943338)) (node (lf 3408241) (lf 82470352060438) (lf 3408241) (lf 3408241)))) (node (node (node (lf 7158066364012550996100) (lf 1053941277911760948) (lf 8191210140623480274976) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 8634085127377715462188) (lf 11208532105) (lf 11208532105)) (node (lf 129206375243971) (lf 9371954905720602493000) (lf 129206375243971) (lf 129206375243971)) (node (lf 1720444884563509310) (lf 6051252709085342334988) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 253969) (lf 1117004865827602439) (lf 999900283486847014) (lf 253969)) (node (lf 12819226795) (lf 125356405981236) (lf 12819226795) (lf 12819226795)) (node (lf 1531287650685304900) (lf 131957099724906) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3195173) (lf 675621314945531924) (lf 3195173) (lf 3195173))) (node (node (lf 954862087049461892) (lf 954848888547098652) (lf 104465953521726) (lf 954862087049461892)) (node (lf 12819325107) (lf 15301640246) (lf 12819325107) (lf 12819325107)) (node (lf 15772459235) (lf 6272559592575707807752) (lf 15772459235) (lf 15772459235)) (node (lf 3244369) (lf 1071938082557460500) (lf 3244369) (lf 3244369))) (node (node (lf 4228112407) (lf 9372062967922403770396) (lf 130849266532432) (lf 4228112407)) (node (lf 55530505150469) (lf 13422362688) (lf 55530505150469) (lf 55530505150469)) (node (lf 140203907735727) (lf 909828288926007304) (lf 140203907735727) (lf 140203907735727)) (node (lf 3219847) (lf 7010510430214329516058) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 131948911968267) (lf 1071944679627227168) (lf 10000375941)) (node (lf 58827026554915) (lf 981883680853508148) (lf 58827026554915) (lf 58827026554915)) (node (lf 1495239061920104516) (lf 131955086458956) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3326211) (lf 738667310071709708) (lf 3326211) (lf 3326211))) (node (node (lf 1695919) (lf 17046790270) (lf 8191264187117543702566) (lf 1695919)) (node (lf 16174686383) (lf 9150639001836842729524) (lf 16174686383) (lf 16174686383)) (node (lf 16644833480) (lf 9150666047623862812768) (lf 16644833480) (lf 16644833480)) (node (lf 3178801) (lf 828750302298767380) (lf 3178801) (lf 3178801))) (node (node (lf 153933775536136) (lf 1053928081825726492) (lf 122058139484240) (lf 153933775536136)) (node (lf 35738356244535) (lf 1053967664244621366) (lf 35738356244535) (lf 35738356244535)) (node (lf 125909249589412) (lf 675614716265152520) (lf 125909249589412) (lf 125909249589412)) (node (lf 3211615) (lf 6493992586751244533782) (lf 3211615) (lf 3211615))) (node (node (lf 53330676293661) (lf 11543167020) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571875973) (lf 1144030862041055296) (lf 125907571875973) (lf 125907571875973)) (node (lf 1657386792661942320) (lf 882780300735184904) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 810733704162213916) (lf 909828290133966874) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 4899020805) (lf 1144016568389681163) (lf 7453277329477995986980) (lf 4899020805)) (node (lf 24741897609229) (lf 1026919677798383668) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 125358553464916) (lf 6375989319) (lf 6375989319)) (node (lf 3260685) (lf 7453277316283856453644) (lf 3260685) (lf 3260685))) (node (node (lf 10805715081) (lf 1117021359777448042) (lf 855777394668585002) (lf 10805715081)) (node (lf 12550824083) (lf 524342) (lf 12550824083) (lf 12550824083)) (node (lf 53332690034767) (lf 909809595953266710) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391803) (lf 828755799856988180) (lf 3391803) (lf 3391803))) (node (node (lf 8043492070650799079562) (lf 9150503880653881835548) (lf 909831583702794302) (lf 8043492070650799079562)) (node (lf 139650796044462) (lf 109963645616186) (lf 139650796044462) (lf 139650796044462)) (node (lf 66528037642341) (lf 7305631303900850290696) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539301) (lf 101165136936982) (lf 3539301) (lf 3539301))) (node (node (lf 11476967587) (lf 1008900880973955116) (lf 11476967587) (lf 11476967587)) (node (lf 927851487757353094) (lf 1053967664244621376) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023651) (lf 6051198665889813790732) (lf 2023651) (lf 2023651)) (node (lf 810742494416699403) (lf 84669375315994) (lf 810742494416699403) (lf 810742494416699403))))) (node (node (node (node (lf 1204357) (lf 98960341893131) (lf 792721502327144480) (lf 1204357)) (node (lf 12148121765) (lf 9150539918246993887276) (lf 12148121765) (lf 12148121765)) (node (lf 110514207752328) (lf 125357748158536) (lf 110514207752328) (lf 110514207752328)) (node (lf 2039929) (lf 5903651734897633214476) (lf 2039929) (lf 2039929))) (node (node (lf 81000833945388945089052676) (lf 139647305891904) (lf 828755801064947750) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 8855355988668131672116) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461164236816) (lf 131956025983066) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3326235) (lf 909804095912099852) (lf 3326235) (lf 3326235))) (node (node (lf 3557007381) (lf 7822230220953321111580) (lf 891809488611885104) (lf 3557007381)) (node (lf 11437512784544503578662) (lf 1053954470104891446) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332689952801) (lf 5903588682303826657288) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162439) (lf 7453367392674450538516) (lf 3162439) (lf 3162439))) (node (node (lf 10805813397) (lf 8412724189696705167388) (lf 8781560015069509140550) (lf 10805813397)) (node (lf 13624729795) (lf 139650460008506) (lf 13624729795) (lf 13624729795)) (node (lf 7584211051) (lf 8781397851398063046664) (lf 7584211051) (lf 7584211051)) (node (lf 3359091) (lf 6493974574551758274586) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483101701) (lf 1144013270727770164) (lf 882793493264105504) (lf 2483101701)) (node (lf 12416589989) (lf 9150611975841031946284) (lf 12416589989) (lf 12416589989)) (node (lf 129207314800843) (lf 9371972920119112007752) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203773386943) (lf 828750301761896460) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1187975) (lf 1053958870366240852) (lf 7305766428382346068006) (lf 1187975)) (node (lf 16040583343) (lf 139650057355316) (lf 16040583343) (lf 16040583343)) (node (lf 14295916741) (lf 139654620758136) (lf 14295916741) (lf 14295916741)) (node (lf 3227943) (lf 6272586620770541846548) (lf 3227943) (lf 3227943))) (node (node (lf 3691241495) (lf 1053928081825644572) (lf 107764488208452) (lf 3691241495)) (node (lf 105015911276699) (lf 17046683702) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772442787) (lf 7305577260705321746440) (lf 15772442787) (lf 15772442787)) (node (lf 3375445) (lf 8191048005539336503318) (lf 3375445) (lf 3375445))) (node (node (lf 10805829783) (lf 7527082324569524437036) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115943860034904068) (lf 1080973869248479296) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1144046262788374702) (lf 1071957875511640072) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3441021) (lf 6494019610548032061466) (lf 3441021) (lf 3441021)))) (node (node (node (lf 13221666949) (lf 102258876825611) (lf 7453232293481722200100) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 1116991671687888948) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 112713499443340) (lf 9150566957436944203852) (lf 112713499443340) (lf 112713499443340)) (node (lf 3482023) (lf 7453232280287582666764) (lf 3482023) (lf 3482023))) (node (node (lf 2214731789) (lf 1117012563684425818) (lf 1071947978161913894) (lf 2214731789)) (node (lf 16174686353) (lf 102258876825654) (lf 16174686353) (lf 16174686353)) (node (lf 1558297154224275482) (lf 9371999957110039068772) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309873) (lf 7453205263087864905748) (lf 3309873) (lf 3309873))) (node (node (lf 85231410240267290920763402) (lf 109961632350236) (lf 130854232637544) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 1117021358502264886) (lf 69823350956087) (lf 69823350956087)) (node (lf 7449944135) (lf 7231817306008113594376) (lf 7449944135) (lf 7449944135)) (node (lf 3342687) (lf 7453232285785140805654) (lf 3342687) (lf 3342687))) (node (node (lf 123705863938193) (lf 1053936877918666796) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182341) (lf 15704342592) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175186096) (lf 891787499989942280) (lf 16175186096) (lf 16175186096)) (node (lf 900805696709787676) (lf 7453340374375221149722) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 13490004101) (lf 112155286831111) (lf 909828290805055524) (lf 13490004101)) (node (lf 1351104630041640972) (lf 1144013269854847028) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 8855419056655101018196) (lf 16040714443) (lf 16040714443)) (node (lf 3211535) (lf 891813890684928012) (lf 3211535) (lf 3211535))) (node (node (lf 1204243) (lf 1144046255204073483) (lf 891806191687614506) (lf 1204243)) (node (lf 1387172460461703188) (lf 128649974513718) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 105785658228184424664121374) (lf 909815093511405600) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211583) (lf 7010555462912068419604) (lf 3211583) (lf 3211583))) (node (node (lf 1286173) (lf 8412670146501176623132) (lf 104460584615998) (lf 1286173)) (node (lf 1144019321196232862) (lf 9371846811632964010042) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1925227) (lf 6125057697579801018376) (lf 1925227) (lf 1925227)) (node (lf 3211625) (lf 855766399552307222) (lf 3211625) (lf 3211625))) (node (node (lf 12013854883) (lf 1144008871808335916) (lf 12013854883) (lf 12013854883)) (node (lf 113263053914246) (lf 1117024657037197376) (lf 113263053914246) (lf 113263053914246)) (node (lf 1859763) (lf 828743704692031500) (lf 1859763) (lf 1859763)) (node (lf 837764098019508268) (lf 7305649331493499338784) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 1335431) (lf 918833289358835764) (lf 891813892027105312) (lf 1335431)) (node (lf 15369412773) (lf 125355869110316) (lf 15369412773) (lf 15369412773)) (node (lf 58829979623499) (lf 139651399532616) (lf 58829979623499) (lf 58829979623499)) (node (lf 206716307144808) (lf 828747003226963980) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 112710479126669) (lf 1117002667811340360) (lf 828759099599880230) (lf 112710479126669)) (node (lf 7449468971) (lf 8265096207105371308084) (lf 7449468971) (lf 7449468971)) (node (lf 14698586323) (lf 128657893703776) (lf 14698586323) (lf 14698586323)) (node (lf 3473693) (lf 8781650055176219508748) (lf 3473693) (lf 3473693))) (node (node (lf 46732801187861) (lf 8633886960198017777692) (lf 909823888732012592) (lf 46732801187861)) (node (lf 16644513972) (lf 981901273039798326) (lf 16644513972) (lf 16644513972)) (node (lf 15101321377) (lf 6493884492663606050824) (lf 15101321377) (lf 15101321377)) (node (lf 3162443) (lf 891794097059708948) (lf 3162443) (lf 3162443))) (node (node (lf 1302559) (lf 9371954881531346681884) (lf 999907975907491910) (lf 1302559)) (node (lf 15235375299) (lf 9150611983537613340730) (lf 15235375299) (lf 15235375299)) (node (lf 7584211023) (lf 765686710423339016) (lf 7584211023) (lf 7584211023)) (node (lf 3252619) (lf 7305631313796454940698) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 9328656438) (lf 891800694129475616) (lf 4630618117)) (node (lf 828759099600830600) (lf 9150666019036560490540) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8634058124478226456714) (lf 9150666034429723279432) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 140203706269886) (lf 7453205258689818394636) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1302667) (lf 15301959780) (lf 8781505954281794551846) (lf 1302667)) (node (lf 35737416605713) (lf 8412724202890844700724) (lf 35737416605713) (lf 35737416605713)) (node (lf 117112082825364) (lf 9150612001129799385178) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195179) (lf 7305604288900155785236) (lf 3195179) (lf 3195179))) (node (node (lf 10134634630) (lf 7379535384781250838556) (lf 909835988728627270) (lf 10134634630)) (node (lf 1532085) (lf 1080983764853276726) (lf 1532085) (lf 1532085)) (node (lf 13134604255219359170628) (lf 666607518621007880) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3490133) (lf 828750302432985110) (lf 3490133) (lf 3490133))) (node (node (lf 12819095707) (lf 8264952087519248678956) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 1053954470104891456) (lf 117111747289283) (lf 117111747289283)) (node (lf 1144045712696787118) (lf 855758701360300040) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3359103) (lf 765696604417376282) (lf 3359103) (lf 3359103)))) (node (node (node (lf 188423) (lf 12482723851) (lf 7010528450110397169700) (lf 188423)) (node (lf 6862972516324592599178) (lf 102266661453876) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 9150611993433217990732) (lf 1695823) (lf 1695823)) (node (lf 3178761) (lf 7010528436916257636364) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 1080987065200279648) (lf 7453277332776530870314) (lf 3288473609)) (node (lf 3959857203) (lf 12482723894) (lf 3959857203) (lf 3959857203)) (node (lf 122610245066907) (lf 9150666053121420951658) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473717) (lf 6493992585651732906004) (lf 3473717) (lf 3473717))) (node (node (lf 120407194837147) (lf 8633977032190565351452) (lf 8191237178713918963774) (lf 120407194837147)) (node (lf 69823216705591) (lf 918836583665762362) (lf 69823216705591) (lf 69823216705591)) (node (lf 7449665575) (lf 693629116385280008) (lf 7449665575) (lf 7449665575)) (node (lf 3490145) (lf 7453277321781414592534) (lf 3490145) (lf 3490145))) (node (node (lf 1008894837821505680) (lf 7379535393577343860780) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670170696942895236) (lf 1008926169741606976) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 958547) (lf 909801898499457032) (lf 958547) (lf 958547)) (node (lf 10470121500) (lf 882790194729222170) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 106507) (lf 524299) (lf 8191210142822503530532) (lf 106507)) (node (lf 97318390292621) (lf 8043681235024925491252) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523156041) (lf 8634103163766457532500) (lf 44535523156041) (lf 44535523156041)) (node (lf 3326223) (lf 101164465848332) (lf 3326223) (lf 3326223))) (node (node (lf 10134659219) (lf 774704902110019612) (lf 909820590197129258) (lf 10134659219)) (node (lf 101716973740197) (lf 954873077803057206) (lf 101716973740197) (lf 101716973740197)) (node (lf 123710025195679) (lf 909818392046288934) (lf 123710025195679) (lf 123710025195679)) (node (lf 3350935) (lf 855785094202769428) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 9371900838335818137628) (lf 1071961172301643838) (lf 18143888187405)) (node (lf 1441187619047604256) (lf 9150503897146556252218) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1630363545428901930) (lf 7453223270889304653832) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359083) (lf 882787997316579350) (lf 3359083) (lf 3359083))) (node (node (lf 8338730055520019054755) (lf 8412616112101741101100) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 8043699260418551283784) (lf 40136939708425) (lf 40136939708425)) (node (lf 958565) (lf 7453151215494289850380) (lf 958565) (lf 958565)) (node (lf 11543863340) (lf 828753601639006240) (lf 11543863340) (lf 11543863340)))))))
set_option maxRecDepth 524288 in
private def p34422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cb6275932b8be218f25a1d32b09ce2bc45a1835515c20cf42fb8590a6534ca4855532b89ce2cf2994c3131ed11c9637f8724a64f1eb4346532580fe0364138803d01294c8e3cf87af0d621b44990c20b0ac60b12325c0110c961aea98fc02b07c14c760db813aa63706dc068529fa53e095a8e5c08b2395491605985c724894ace27b80b325661d4a93dc0e708ca02ca33dc67b016524f693d8098924f249c1ab893ca633079c1135317859e034298ac5c709214c4e1899248a6231e54386870b07014c3e0bb81d8a61b09a4161530b85364922983c7190e431ebc390443f811a10fa38dc0ed01a10b5616a80d08cf303cc0ed4675816619d433c87ad0f3e197c38d930707d9110e0468442a61301a415380d0a60706ac0409302a60f001c039530586f22512981c0fb06264982980c0ed08b94be697c8442a5ff00cc04c52fda5321b0297dc72b09214be601080d0a5ef03b42ed467f8cfe02ca97ac0b30cea1eb432f8072a5e7145c8ee52f1a5321cba977c26b05854bb619291cc93ef19d405949dd93ba27dc1af89caa48b491416447998f6a1e642f652eb8d761d543428138a5d30c8c1b052e7a5321b4a45ec51711794b961bc82c8a5c7145c24a46fb8f161bea92ac0110166495432252e18eaa1b1296fc0ff25b54b7615585bea5b7019c0e2813c8e271e7c38952d981fe4a8a38ec6ff0e394b5e3aa8694a4f749ec05952d58cee02ca92bc3230166495c0ab51dd816612548ee8674a5a70aac2e952d1a5720e02967d2990cd909461918250a59b06fc1548372a597020c12847458bfa1d12964c35506f54b1e05984ef03a54b163e186ef8f6a1bba961c78b0d854b0639a86ff0ce54afe04a92bd8d8a1d5433852bb810e03b41449288a5731e8c38246518ca21cd295bd2b51546046448f52b5822e046c4bc464b8eaa192a30dc61b0f6718943d087b50f654ace3c5867aa52b180c94a47458c0e186a39dc7b50e891bb639d86ec8f471e943d1467d8cfa02ca39cc7b50e714ac6301814305ed47fe16f82f68d7b1af48ff82c2a55f07ac943d287249148e61bd92390dd94ab616f82f58c060bd2955c1bf06ed47162b291c4a5530b941af8328a54f03ac92f52a581d249da917c0b9017e48ba951c067038604ea950c0ef03b14a5616f9294a53f02cc92a86bea53b1eb435e46d781661b5c924529b8f3e1ada94cc79f0cc54a5e28a81d2a4c3017c059926102711b3e36782c8a52b0bd40fc8328a5271f0437652658d7e49941625291809247ea335c7af0cd5491e92382c4a39b17b431291cd0f2d4a3e3df862ea51b46f43b2528ba3ea1502944c05101494a1e12992858d6a4a0e3d786be8daf1b5c35b5281874e47da93fc1a102f649f6059809724f719d43d68668a4f3036413882c4a4ef021c02380a48ca302cc328867ea4eb19e405952738f3e1c6a938c1c324df019c0a0526d832a0762935c0d1004604f2934c0950586499e33592658f5e1b42931c79f0d01498634086d78f3e19e2326c64d0dad497e0438195245d49463c586928d674944359525d8f5a1aca92dc7af0d1d496623a85128e2f1eb438b4649816619e4324871b07d9495e34792558f5e19da0b8c08902e1494e07f813aa4a31eb432f524b8116492a8f6c08d23d9493e293924d8af6197632e877e8f031f0c3da8780a4970abc131524983d6089a923c0b3248b1b3c3d68674a45f013c0524791897a04ba375c5cd0caf195c3c843718f7e18b20bac08902e90dbe1b880cb06dd196e32d86ea83f348bc37641f783ee07e42fd5243a47a1462920c09f08b948fe304856d0c3147560a981828ca7194c3d991d48db71ed436d47bf8f7e197632e87b18f62189291ed2250eb148ee8f8802ea473197438046598ebe1964384837ca46f183c317523583a20df239dc65d0e020df2372c7c10dc9195639d86550f6f1edc3125233839e0df236ec6dd06fa195438252318f7e48be3e086d8a45b0bdc8f9c62523e61b72915c1cf24530df4913c703244b194c3d986248c3b17f430e479b8f3617b2911c69d24431e9439d47438e861f0434c521f8c2618ea344c6590d1148763e08742a437135c2f687470f4a1e6a90cd2130bf5485e34e92158f4a1b72909c029005614e2908c1fd05620982907c2af04bd48361568260a4170f4422a520988621152903c60f06ae0c5a902c01700560f6a140c1ef0502097a901c307020604a28ecc39723b148060468473072e110a8ffc7ad0d9d47f605c80bd0a150fbe03583eea3f70194077807a8d071e2c34151f98186032401751f78bfe15148fac6250ed247ce3d287b6a3e307c40f985faa3df01ac23983eea3db11d422151eb81de47a60db81d8a3cf174c2ed82ab23cb11f406851e38376142a8f0c0ef0e9b019420a807a83c71eb43a641dd83c602e40ee51df81e60b628eec7ad0e55476e15585bca3b30234239843a8a1b087c2a845098a1a033428451d78c4a0dec3d987b50e0547562fe8624a3a7107c8e8c4d5239f18943a191cd8f821ec28e5c2b104c547260fa825ea38f107c2bf51c58bfa186c2a087a10ecf1ed43b351c384e6470631286cb0f261ee28dfc41f09b546f63e087bea377043c0b751b98bfa182c30e51b78942128c01751b5858217428bec2e5069e0c9a85dd17d22d2157c85d51b383ea0ab411451b1858209ca30cc5fd0c31) (ReplayFast.packedGroup 6 0x3b5a93bc0830646095c36287550ce21aec0018094a11f0a5c94346a782ee38fc0be8ed701fe04a4179830d1ff200f410444ef89de3f3c0f58083052e08ec7d3826b24f6094a277c1eb0106018414b81ab0646095c35f86c50f5e1d5433b86a70d2a49dc35d815b01ee423c14b80672042038c1bc81d3027602cc0e284ef2295423e35f87af0d4e19dc0418061052e019c93d813b04d608ec0e28ff9211e038c1bc92c6a4ef03a40bb927704d249ea943c0e306f20b0a93dc6bf0f5e1b4493d80e701c6410a93dc29705860b141bc904724bf1724821524984a61b143aa8671261e0252867c26d04d639325a1c067036e050235dc08303560c8c35d81568d270a5c84d8fb106461a4c802837901c60c8c14b90ab010608ec82b81e904d61af412b46938106019c0db813b01fe3ba43498e5701b209b401d817d0d6f4afc12a4693833247aa1b2c3650d2642e488690ed0d6e3f5a4e5c26b047641f235bc08122521adc073916e8d6f07ac14a823b20fa45cc13582530d7e1ebc8b786d10b920b12349c6931f8e428486f8f5f0d0302040d5832301f6018415081eb06261a0412b4693852e1a4c35b9249052e020c0f589cb1e6a384c19182570d821afc3cf87af0d621b447b4826d01b207ac11d8f51007a0b1410585631f15272e18981eb0106018414b89cb1c4e09b494349cb862607ac0418061052e0c8c5a146b7852e426c7d88f571cae020c0d5832300be03ec13682550d7e1b143d787550cee1a540ab817702f6401407781d90376272c8674693852e1a4c35b92499f7a3d6c0d5831321ca03ec03092eb00c208ec98c90628d6f0a5c92f8f35062607ac041806124921adc3cf86c104a609ac7d3823b1f9d497e0f5808300c20a5c19182570d821afc362879f0f5e1d5435b86d10d2a497c07393131f0d497e19181ab00c20a5c92493290626497c11d8f451ea20de4977525fa65a03a493b82691f160b142e48f868d273ec434986fd81ce4332349cf5701f606ac84d832301060a5c37e817702ae1a4c3c586c304ae07a482b8ad7847642aa37ec0e9052e49dc56b82690d7e1ebc36882c521a216862e490cc86cb0d942d090b9221a3f5c8768dbd1ee6018414a808103d606a40a3814520563c3c075819524be0fac134917104a61afc3d786770df349ec8b7468581021be22d0c3650b42428484d8d8f1f623d5c0418323035603ec37e81570d0a05dc041829701d62b5c944929787d6433a944c6bf0f5e19dc96b4ad78106021c12b825503d209a494490568dfb0c8c041829715ad1a160a3900489e7498409c84f30d0a1bf41b34ad78d261e2c3618255028e05141349005254e3ba22d0c365010e01841508ad726520c4c79a8f5f1a9a3d6c04081ab01be0c8c0f582570d821afc362879f0f5e1d5435886770d4e1b4437b86950166117c95784d125d23e249988f4506f24b941b182c30b821684313826904d63e347a885bd00a202ec06580a50a1e05dc94b5331835603ac0dd81d9265b02040bb819502ae03e475552e9a4f63e1a957c08102ba056c07b800301f205dc755804f02520bcc1868f5104d6082256bc2a100c22b5c6ad8fbd1e6a020c0f5814724923e8435b81450f3e3b0436092a704d2094a56bc2a100c2020495780871eb636740a3900d01d643940a28ef1032a013c0538455061612f409943eb8376147c0ed436595ae0d941f590a12136363c7d88e57052e020c19180df035600cc13682550d7e1b143d787550cee19c404a817702f6401496b847f219d4b5e02e8297139749ec86643eb86264b5c79a436595ae272c56b8365010206ac1f590a12136363c7ab8e57052e0c8c02e80fb04da0954340c6810d8111fe28f81dc87d706ac0408061054211fc6d190df1ebe39bc19181eb01f6035401982570d821afc3cf87af0c8e19dc00880b307060fac22f911507ef01ac1fb447f85420184040847f255f0c8c0f58b4384ae1b043cf86b7249111fe2688f5b1b3a051c806847f168643f2942c46521f52d0e06f82a121f61194981447f8376147c23f850a8d031e7c340813895af42e48868fd721da36f47b98e8500c20a5404081eb01be06a4019826d04a61b0435f879f0f5e198c33b86d100e602cc162848322dd0d96998836513973ec47e38e271f7a0184150807f04da4aba1b2d331010206ac97481ab01020a841b290df1ebe0c8c0f580fb0df3057435dd2c304ad1a3e28f868d8376144223fc47908fa43d42af910086cb0a840d58081168611fc34686f9250a03ec0a3900d0376147c0ee81e102ee02f40ac85110d1e189c3d786f706c91a366ce8d23064609b456b8341139511fe1508061035602041bc928501f61aec6ce8e63201a037c019851f03ba05dc0ac90fb0d221a3c346879f0f5e1eb433186770cd201cc059847f012d1aee15080610356020419186baa50b0a8403080811eb6384c191924904da4a1412a4b4396864cb459e85910bde18f2999c5a70c7d4cc69988fb106263cd2998c08103564b5c974d0a121363d5c72b8297064603ec136815d04aa4b0e9618692a5af06ac040806105420c4c7af8d4d1eb6384c06f832303d600cc13682570d821afc3cf87af0cc619dc368807301660b142418f868dfb1d5437e46f9854201840d592e90df2492235dd24902ba4b5c35d532f854206ac191924906ce1be635b879f0df1)) (q (ReplayFast.packedGroup 6 0x8ec84881e100f614541fc908d0b92125c396928304ae15641909093056e0db2934d14d0b924522908d0910b924232907cf250b923c82906d21d09a91686190836c84ab095480280b30b42363c0a48ee925b2051c7ab465b8cb617b2905c40d21a1480e0278133025202b4014920b044533fe91286e68b4309542d04ad7807a07a44fbc095257a094a2d0c5a120091bf60bb92a48da3020c13581e90ced168607190ab052608ec82b90d104d607a412992830da21684162425581661bf472b81b9069a33fc82b82551dd22b5c4fb8d8e84ab42ac1a68e5719fe415c06c826d03720a4c96c823b1eae363c0d48033240602ec86690d106da0c84206825525fa01ca901c03300be03641368293010607640bb80950cda19a433892990ec2193403982c50906433267fc0d904da072467f808303d247fe9148676a3df1c2c1be51e1872a0e4c2fd51c9835a1d8237ec6fd1b1e02cc0dc91c902823ba28e4c1b913ef05149378f568dfb1bf4855493d84121f0635886c08dfb0a4c11d905721a209ac0f485a104a64a0c36886fd05891ef60be87ac8f4b036401e82710f491eee394879c8f730fe41fa47b5844e1ae434181388f5f147c94290fc8f5b03e435d44f3836613ca33bc2930ced1e9603f92688f3f01fc49e479b81ae49fa35dc29d0d751e4e030932e84a3020c128478d88ca4b8a3c5c2a126051e2603f92fe80e7017403945438bfe150a0abc08102ad089e0308226813301fc04c42538106094a0acc08102b10576040815c812b01fc04a4425810a10921f6c06307d9056e040815a8273017c09c4423810a108a04bc07f012d026e03f809a85f3180c17c42f78c060bda17dc60305f512d630084b48967180425944b18c0212c212bc08304ad187e2fe861e895f18042574255810609522a2c5ff0a8914fe2ff853e8a8317fc2a047858f4a1e6a3b8c7a50ee11ba63d286e88ed31e943b446c78f6a1b1a34dc7b50d35191e3cf86468ef31e7c3bc46b18f3e1ac23b0c7ad13ed190e3d686428e3f1eb43c4470d8f5a1c7a385c70d0e151bd638686f48dc71c3437146cd8e1a1b32351c70d0d451a2e386868a8ebf1d843af474b8ec21d2a39fc7610e7d1ca63b087288d431d84350477f8f261e123b9c7930ee51c9e3c987268ed71e4c3b5464f8f82193a3bec7c10efd1bfe37f877c8eaf1bfc3ab47358dfe1cd238ac6ff0e291d563aa878c8ef71d543bd47538f161d4a354c78b0d5119163d786448e231ebc38846af8f5e1aba312c7bd0c491e763dd86248f2f1ee431245ed8f3a17b2327c7970bd9004632780108c8f191c00846458c8a0042321c64300210d8619181ab053a0d828ddc06126151bde0d086f6a367180c8ff510d83724a824e5c08b24211be6045920c8d97022c90746c580aa480a140c08b050110ee046843a815b021c05640a9810e02a221ec08d087911060468440845301a411442678116099a12fc08b04bd0986045826084c7022c13146bf81164722132c08b04c901ee032807a814f021c05340a5810e0292055c087015504f6033813c8d7b02248dd416f811205ba0b6c08902d905ce044817287e701ac1f943f580d60fd235bc39723dd1a4e02691e086cb01a48d94141832a4b5a059c365016642e45a1902b028236f40a4859f1e1d19de35e8252828344345a1902b1fae068487681eb01020a54030926f038a45c437c86770f5e1afc12989cb225104fe30891cc81670d940a080b3027e3f1c85090df1cde02040d582a1064607ac12b86c50eaa1a543498be9257d04fe14b8b43027e3ec47138fbd1f4201fc13681eb24ed04fe35b813f0d96367209fc29700ce07ac944813e8d6f020414b909b1b1e401472b832301be05ec019826d0d6d4b1e0db925380ce494a059c36501663f1c85090df010206ac19182a103d6095c36287550d2a04ec95fd0130dee167c77c46f7810203e40bc81568277019c0db813b01ee4b1a059c14106ca02cc6ce8b430d9740340a4859f1de1198e29a802e8b3f03fc277c067027d0fc63c986ca816705041b292bf00ce4bac0598d5b1f4205249748ec08167019c05992e909dd02ce14b808303d60c8c12b86bf0f5e19dc360879f0cc6191c0d5806101f21aec0bc8d7101be00d4059801100e6117c1c183e707f20fc481d44ef852e020c0f5832304ae1afc3d786f70da219dc0d5806100ce34e476b80df06f202cc972836308be17042cf86271e4e16f405d80cb09de04ea975c0671b1e40140a48ee925d303fc09f52d781d60762963c0eb261e1aea95fcb4306c913be07b80170646020c14b808704ae1aec35f81770f5e0294368930c82830d942778fc7028242825f4c06726391a4e04080f701fe055c0be8ef88283437c150808103d60c8c12b86bf0f5e19dc0d5869320260184033911b01ca02cc232911d038a0502349c067036e47ac09d817701ee1aea277c3650d2613bc5a1900d06f2019c0a081c521fa43fc80690fb0bb614842e4851717d11a9e36093230d7d13be14b808303d62d0c27786a71c4e3e84136927784a61afc3d786d1211d1a9e0f582970d4e39e481080d904da05ec93b52af84da39e2944c0f701fe1aec943d28702f605e46ff52879c7e05f476b46a783d61a9c136826b24f708ec72646a7852e020c19182570d7e1ebc36886c10f3e1ac48478e3f01b249dc0be86a70092) (q (ReplayFast.packedGroup 6 0x1e64681cd5b02923b0496c81471e691e663698553016614b43cc8017009e4a8c0a481471d55120e149808304d600dc12992650d824a0c94c92d5090601ca3cccd0325b21e640a38f8a8f334b640d080e303d601841498083010e051c7c3840d0b92499413480a9088a1ccc22f846308ce11947c08f8d0f323e22681c149028e49c475546d3893a02cc1c48d5b1f4206e40a08ec124de051479a455384aa3ec224ec0b3093a428488d808700ca03a43698fc70102437c14d8061008e01ec1fc911f1a06404c0d080e51a2209a405484450ec2154c39581c7091e145c88e46d388ca1b4c0e3911c9a230a6c0f5806104a64a0c2a992d5038e119488e4d0381d2447c03280870372154a369c45f08ce034415b91208aa715642ad9121261e445224ec0b31a22426c87d80e71f7a020414a8061008e03a4032808700f608ec1fc90ff20c617243698269014a02a4222849d201a068439992850aa6071c87e47338ec24bea2a9c45f08ce034415b9100893b05dc0f385c901ce3ef4040829500c2340c0dc81e1254e14549378ef1092e3d6c07c80410e5e1cb439981a90c8e4a6c92d864d02ae089c0ac82c905ca18442a9849d22fa17b637a85ec8da7079c14a82c50da61ac42ad90f5082243cc022853d0415344689f8fb11fce07ac073823b1fd63e9c2e48d10a27f01b42965091856e16f26f0c04700f60e2407181a104aa07ac03082930106378433e92e104a609a40548455082242426f0c04700f645242318413227d14b61c48255016614b405d80b901d2376c07181a103d6018414980831bc2424e33e92e12639378623284671bba378432dc63706e914b605982550712196c29680e30342376c027808703d6018414980831d333a6433e92e104a609a40cd80a4a11b376c74cc45f08ca118c2338ddd1ba237843ccc1c700d6424a296d2d9009e038c0d081eb052601ec11d879902ee4694961832107f2021c07181eb00c20a4c041852d0cfa1d84970872b04a609a413580a9211a484474c452da41e0194071852d08c6119c8d38413210d469e0f5826b24ca469c1b7520f88ca11bc2099190a34f14b42e491ab0c6e469a8d2c1eb0526000c07d8f511f1609ac35382529d3311142484d1184d64992296c52d038e46823ccd30325491bde05c80bb06d9196e0f582930cb6094c13586f70f31343e8d2836c8def08ec37b465b8cb61e6669c814324e2353232dc34d0476196c37bcee3028649c47a8465b85261b0494d81eb044e184436192510d62038c0d08061010609ac36892650396483c07c81430dee01040ac83250d4e082c32383191a22149424e865a8cef47cc17a447f871e0fda1c4c25503d6020c059834d0712037c3cc93130f320e2412a80b3249202ec95781b901be07ac1498083069a4b6495086690cbe11fc13680330f1219dc932807309120df4687922688ff06e40f580611d2e384c0d480fb0b42020c12b86c32506494496a815708ca05dc23f8e98a55f06e40f5829325424abc6ff814524de384a957c65f0cd2037c13680330f120254932807302fa122479052a183d64a7498e524984aa07ac1c480b3037249243cc92a11cf1492606f8293010609b40199248a54306e40f081d906860d1c1b7836d063e0adc309851f0c711e661c480df04aa02cc95093311dae408497780bb0172410c96c8f4501f606a40f580610526020c957826904d63fe4186920302ee1e6498ec5a104ad1e66361928324a24b540ab846508ce0c84822879920914abe0f580610526020c12992652506171c96a92af06e94bbe95080b304aa0e249988ed70336013c06f81eb0526029498e82691ff2094c01b92eea66305149388f44a587055c9618256a6470c840ab531d861a0a3490152d7a086119c957c465209218dc8225269a3e2088a92fd29900e547fe0d492d508ca147c7914cf7871e0fba674c64f0db10e2612a81eb010602cc1a6838919d233dc71f826d01b247fa674d31d03d6020c1a692691a4633a495747998c6e0dca1c4c255071235c43cc80e720851e6681081eb04763fe4823826b24be49921c4c2550712039c3cc8ddaa34b0adc31c47998f3202ca848d32322991e6607581b900ca039c043852da346156c2ac9191261e46921c4c0eb016606e412a834d212233a40a08d3901f20e246bf80510a5a09a4054844501d606e40f08ddb0f3249bc6a647998a2a018414980830352147c6ee84650ec21cac96b84928a5b07ac93292d71bb50e260f580610526020c13586d10082094c35386c10d624a6c323820b0412089c29682dd0c220df438187670f320e2429f5091816609549749090a65f453420993238ab644fa848c24101d6011c03d81b903d60a4c886909103c206541299265241e1b0490880410d62082417984c7063d4c7606c80e71d2d4c66067836ca62733dc71f92af84da47fa934c1b9262608ec95781eb24d24992989c0ef03b205dc867c1eb219e4994149921115ae3a6c2e48e96a61f0adc986c47b01a14c2e0cd92a4a6070d14074804f014e01ec09992ff878a115297ec1b902814996149926504a54bbe3539046a5434a8405952eb8e56123a974c05101d60a34972c19901494b8e31b8510a5af17246ef52bf8c6e0adc1ba52a181d606e493fc19903b149de8fa8542a1270adc0685091808e03ac13480a9088a09ac0dc81eb0526) (ReplayFast.packedGroup 6 0x41de14d8e79204241dc7eec17b09393d5e846823901e20a6c11e920b250e456a682c2a905b11f0605980f3061a0a6c0f580611a0a1f046ad8ddb1eae07640bb81951a4612746bf82371b5d1f06186829b016608e494891731f4e3fac9858e27007a09bc3e0853d0ab63f742088fe2a2e702cc11e8239061a0a6c82b8177032a456e73c849d20ed41be14d906ea0af4a4411e823901e64c2c82b8d032171415e14d81eb0646095c36091eb2536415a85cc29b1d0a41f48b9803d04de1f0429e855b22b610448b24d0581660c3485c8daf01660c3485c8fcf016608e4032830d217203cc14d81eb05724cbc0bb92972606393415481b906ea0d248ef85d30b5a169c0688d05111d4a5e059830d21724a5a997c0f3252e340c981529781e6482e023932f00f542e685c90cd847a356a85ccad701e607ac030823d1eae07640f081770f5a0aa49388d4d0352147c6ee846521253d5e0cf81b9037636f499c8ddc9dd33a1424e907c9c9b1aec72680f9093a37fa56bcddb047a4522186c30d1b1e2b5c8028149028e3ba42cf8f569b470e6c1cc85fa95af0c346c78ad71b4642aa72bc083053a4a7c33f800f0e3a0fb26d1d0cd061a363c0598fb100ba4cdc77493351cae03cc85c81b903b205dc6d1803304de02543369299241601ca85cd3351cae03cc85c8da303560a740f4849d253e05dc2329296a673119494f5337828a2d0c7ab525781060a7492b529f81060a74191929ea66b0a2c9535329a65244a22d0c1770b4104ee0f5813aa66339e406d9148a4db06e4936530b85164c2a990c34306d94c6e0728ddaa62740840729148a0df07ac19182570d824a6c963906ea60744a40f5913ea5fb08f43d6cdbd0f5a34e297dcd3902f235c2977c5ad0c714b8e24d84d48d671acc11352c38bde188a957c41300f54a1611e90e4a4f711943b05249a3e60be2682cd0523ad4846154920f83720db2901c067038603428f2c40d1f15469e5a18f34a34b4b3c04b513fa27e39e2726ce4d0f7a3b8a8a5ce130f7a3aaa89fc7bd1e0944862d88638a23f353496c91151a720c8407c92c2a23b05ec24e82371afd446e2978548a22b070c883c2a906d944062d3858ea1ff06840d48f44a1270a6c0f5808300c2424a86fc1ad2295433e0f590a1835203ec2d0c5a12585423611e8fcea0df08f482bd3292375404e033931a9ebf06ac0d0902a9df3032c0ec4e6f8a4a150a6f0c1c706d9368e11b90569a0706e40ec4ad781c24332186c30d21550f9e0e383e68f8307a412987c104151b4e1c283ec8da316a4068430d847a02ce1869107061a02cc8724483a3c20f7a240c47907ed0f9e15b91e4871311e41fa42558a5e1642059c30d1f9e09540f58295016609b412992e10ce203640418061061a0e240d0817b0cfa026c8a4848124c902ce1868fcf061a39e41c4830d01660f9c6d78149028e120c782464788f20fba241d2d91ed10f9e0748de1061b02cc241830d2142437c1f390130c8e340c6d146479cde428414d8fc7202605ec06b849d047641ba24ec26f15ad0f9e86f8fc7010239bc24e8da301aa00cc3688ef925b23d7c0d480fb032e06e40f5829b00c207740ec851f017602f488d911d2542119432f927500e6191c1fc83e707060fbc88a46d1837205149378f5e893b437c14d8e6f04764434837817704de2b5c06d911a861b120c0598255052a12741868fbd1c4e07ac3688ec125b23cd436981471ab51b4e0718fbd03d60a54713826d04a608ec7d3803d0d4e3faa368c0e302fe00ec369430d861a1b440a481471de24b647ad49f785be0c9a368c29503d61b4401989f68da305246ff92d9028e384a186c0e3061a398c6ce817b04761b4401e906299f7113404b46d1852a08ec87f906303ce09c404a866d0ce21ac43269320861b068404080e3052a01840f590cf061a1b44880430da19e00c40f581a10102038c0e4829500c2050c67d8d231a7209b40bd8ad7007e094c6bf8dc925060c3425e92d5025e008c07a908c99f707ac0d0808101c60a5403086d18da209b40bd803f04a64a0c96a80e304da07ac14a825325c219c404d8ad724ca120422787270f2e08ec67d50cf83d60a544fb8d23052a07ac4fb86d1a4f6038c10086d10396433a880cd231a9a00ec96c8d3893ef038c0bd86d384da27da24ec255052a120c059849d1f7a389c7d081eb04da036412986c125c24a6433886d31ab600cc039878924ca12247f346d3847644347d3817715ad127612a829500c2120c05983891cc6403406c81b9093a367436980810352398c01990fb22021e663b0865f0f3201ca880c1b908be1ebc233846522024b8c87e46d3a4de3d6a24ec0d9052a08ec886906302ee079c138803d012a19b433886b10c9a082c162856321fd09567d882552135120e059849d0906368c3698d03202543d617a86db1a231c0c1bd4d038292051c77c92d91ebd1b4e2a992fd1ebe051477c4483893a02cc2418d9d0da63bc497e900d25b2051c7ad4799881a43fa369c6d302924032369c553028a3d6a2a9c1b924dd120e36980eb093a02cc3cc84831a0514b694987b089071b4c07587990aa602cc29681a101a607ac0308d1125b2051c7c384831ea2447c13490f4a23f07ac93285c91f1543d6186819b240543ce01683dc9a2302e40a4814724de3aaa3ccc3891f411b4e24e80b30da6)))) (q (q (ReplayFast.packedGroup 6 0x1bca6b8c11f030d356e1a6837c8d334a4c34c4d4d8d46189269cc52f0a95348e30187b105be4a4c1964cef8b4e174a56bc2df06591f060f782608f7b18143dcc7b30c391ed60e781848f5f149c2c047ad8936136a3ccc08508da1d8238dc08701d6034237dc43f08860e4422e46d78df606a436b46fb8df63ccc0d88fd88df706bc0d581b31e6d1b5e0d681ab1ee91b0633587188d0b00e406f8663881601ca2a9c0d9089600fc04c40a7808e029a279c10d05ce05b2186c101036a062c0b6413b81b600fc226809881fb05b40b8810f09c502ce13581e924c902be05980af21364a146ce80fd201a05240a38ef10b3e3d6a07ed0e501fa04ec9638f5a82773ef407e80f3035203ec186813b21da06e424ec19703b104ee150813a861b079c11b906282770c4c3da40fda50a367477881451eb63ef407981b703c2147c87e81ad21f603848f487af1de200d404080610686445487682a10f3102be059830d01fa02bc06e80e101aa410c74b813b1f0e051499a8f2082773f9c14d8553027645ba057c0af01fa02cc98984f3047a4c6a057c49d015e3f3a2d0c1b903c102be24e80fd015e034c7ab9330893b02cc86680af258e02cc07e830d015e06dc938849c815f03f405980af01ca2b5a057c0b30df6168407e80d3061a02cc36b80af01a608f46a68ddb01f6036c691926d0d81168605986fb01fa0c3405985a11b5e034c90593308b4302bc331868501f216840dc823d0d830a6c0f58dbd06460c4c12b86c124c604e22d0c66301f202bc069829b03d612740ec82a90b411bee27990208daf1b5c0dc81d9032a4cc236bcdaf0472415c948819520de42e2342c23d1a99198e11e8d3889e708f46b8449d81a607ac0ec817725f903f63d6849d01fa3e840a48ec1028e167c79a40fd893a1eb418680fd01650d9e01b807286c714dc331436189a2142a07ec29b03d6018404180fd05520d8405c819f0386071c1b181471f0e3a647c4867d0ec24b84395825304d20b642e08f8b081a1e321b1c08320861ef48109275253208dc7fc9047006e1034039436181fa1b5c1b09253055243fc1b181471d32424a1b1c2a90f7a424a1b0c6d725be03f414d81eb21fe3c141548361028e196c6ad436188be43fc1548f4525ae03ec1b9851306421c6a07ec6d70b3e03f20adc15b08ca11bc8c8415ba342118c8c940fd8dae03f40668f5f053607ac030836306464a7c12b86c12532056c0a38f8708c63e041b0803907ee0e3c7bd43618f7201ca0adc1eb05360c8c12b86c124c63d1407d8313027103f69298f5f053607ac030808306c60c8c94f80fd1d3203ec0a383130d0a13cc82240fd83d60a6c1b1832304ae1b0c9288f5f00c24a7c276836106ce051c0e58cef0d76056c07e91d086cf07ac14d832304ae1b0c37d845f1e8a03ec189868506ce1344313851286c740ac0a38f7286c30a6c0f5806106464a7c12b845f0d86494437d836106c60c4c3138f450a2613440ae815b09d203dc0bb817b093e04ac0278e128e37134434246d780c207ac14d86d724e21b5c7af87c1253e1c6c0e28d7f02921ef6821846520891c6e22f86d700ce1c6c0a487bd208638fc233808701da412415580d08e37117c36b80671e4235fc2338f2725b60aac011871b251135fe7268f208f833c3c0a4902a8daf1b5c7a281491d551b5e0a281471dad12763d6830d01661f047f38d7f1d820a6c36b8fd70372127236bc29b0dae127624e8fce8daf06ec7f484650dae06dc79a46d78536018404181af06261b5a24ec0f303b205dc0ca82371c4e12747d34d7f828a469a3e0c0b3061a1eb43e0829b03d635fc0dc8ddd1dd2494c7b44ee981e606e40ec8177055242826eec7c103720aa414d80f303b205dc0ca92d9219e3ba26bfc0f31bba3c8c0cf81b7037635fc8944f2383b205dc89481eb0d7603dc07d813d1ed1377614d81eb00c2020c6ee819f036e06ec6bf916f22e2119433e92e104a609a49538e85046e09bc83e4d7f853607ac0308323253e095c360929b1afe3a626eec0f3053607640bb81951bba0a6c0f586bb01f64b1c774ce13093a08dc7a84d5b9f0e119c7c647c181e60a6c3e08d5b055206e40f083751dd239e401992a10cbe01cc8a4840d22993ba677482a9010e480c22f850121be3c1615490929dd33ba47b44d5b8f8207ac8948d5b227d3ba60a28f048f8303cc3e081b903c20aa414d85531dd23e1c75580352542197c8f280729dd306e40d481451e42147c8498e4d88ca3c8a3e0c29b03d601846ad87c11e1e3a140be8ddd846e3ba23e0c0f30646095c94187c1229647a40bb82371c991f0604181450f823c840bb91ff03b9356e0798d5b1bba3c3c0a28f731eaf06648f44ddd853607ac030832303564a7c12b845f0d821b0c94d92511afe37740db81bb1d333e1c2328f889bbb021c0ec80d100ce4cb26bfc3132375356e07980cb24fd1f0607d81450d763c3a3d6c30d053607ac05987c11eae356c6b887ad1ab636bc6ed8ddd1b7a0a6c6bf80ed1fb935fe14d8d7f03423a647eed11d1a453a6614d81eb00c2020c0438e989aff013c02a8d231fba35fa6eec1a103d6018494f84651bba41dc96f8d4ca0ef07ac14d832304ae1b0c37d80fb06261aec0e583608f5b35c40d08d3925f6050c88f87ac9eaf02cc11e8fcf01660c3411e823920ee02cc186930b1ead) (ReplayFast.packedGroup 6 0x51c76a47418e821b8c17d53db80ca4fdc9ed93f91b614f6e9fb840327b54fde032806b1b5a4fdc8a043e9852a09c41f4879ea7f712f49e453f9880a45429fbc40d22894fd62069184a7e740cc2019036a7e31b6c9a853ef9a6e3c742068f1e9b970ff46e553ed80ca37923cdc0810f354fae8f99350a7d30ffc8c653e780d6466a80ec4051e553d967b281472039438e871826d22093e7e9f38f9f02fa38f29f3c17f02f238929f2c4310b154f8e30387b88f671ecc30f53e186860dca9efc38b084534ae68a8d2b1a2605ec6944d159a2a345c0be8d529a2b05fc0bc8d14a7bb1b748d953db80d601946d684011b694f66035806700ca35442008d4aa7af3e140a3903ea7ab01ac0328d75080235ba9e9c2dd26f54f2e033806527954f4620184011bcd4f3e08d84b4a1eb0b7487a53cd9f12411a973d2e705894f2e9e293cb1a66019c0328d49828635229e5c067278a01946b453c9803a004c9e3c12b068e04ba9e2d3c5028e052475353c59d9e051479f53c39a9e4f060a18d3aa77f051c81253bd818a02dc0f053bb9b663db40a28f08a7730d5c91b93b786f64ed638587caa767051c0a48eac8eb748543ad53b1a68246ca9d7c5f50bf207fa9d6c48f24bf497c39753ab808e03a403d53a988f60fba88ec0cd017a078234ac45309bf0e4421d400d89be05d2001c32304da1a540ab8003001a447234ac69524a24b843378251000a02529d3c34301494e96269815ca23b0a4c88e53a380be06c433e53a1873e17ea9cfc057097a0f8209cc1af02714e7623b8583073e10f23a4c77f0e914e6e37d8458a7331df436c5397a72e045c08d8976a72f247408c8aa0a4d7019c93553958f421d9c29f521b85ca054c90d47438e860612911c09324454e4e293853ea68b178c2f293448f0306e487245e189e217842f385e30af61e0431545e189e217849c553918bce12b42a1502b8a5e0954815858aa71f10c422d538d8e521db27c6c54b0a9201647c64fd98a4e3f642bd538b89e213529c4c597270f14ac2bd5385877a0f3c01752238312488c259531f802e4c7a9c1c35706f94e0602980aca6ff180c835537d8a4e15047c4cf890edd4d86046808b26c14dee308852b23994de63029377869a18ea9bac60105ca0d7c94f4e5d84e239729b9c4890b954dc630885250bfe47329b7c08d0112139a9b6c29b0ec14dae3098622a487122c92153698c064d9e91e851aa6cb17d42a5536386be41229b0c5ef0b214d7e30e92a10f413ae67678eb902f637da9aec5fd0f714d6e2e685950c754d662a093578ed61b7a9aac21b051d4d4e16e811705ed4d4616e82f68d9f1e643675255a42a4ab220ecec702f637ba20dc41b083a49527fccff90c4939ae137826b1cd541ae8f992ac9c933924136906aa69f02340438458a69b149c2a0534b811a022427e84e69d6f022c75b934b02f605f4765534b9d6e021c0458df302f238ca782c5fd0f3a1edc39f8f04a693107c2bd533f893612c2876c08d01124cfa411d0ed0232045c41150ed8f9e046c3ed509b849a107c8768f5b0626426a9a3c527049a107c2c0534589624d0e17b93418dc61d0299fc49f09d14cf63cb86570b951bce3bf86f28dd71bac3cb533b8f2e1dac29f4eb7810e022c0448e1d1f2a05fc75b5339a67221541aa883ea6730d3c99bc35f112d4cd632e857ca6631e5c32b85cea5f702340459100a5e3021c0448e39a5f64bc4768817d1c714bee97d8f9aa65f473c26b532d85be48b298dc34f24514c4e01180bf02794c2e0bf81791c51195632a84aea607169c2eb52fd8bfa186a97dcebb02fe3882978c17902f637e296bc4f110c54b1e02980a8a543180c912529f849a1ec49498326a52f07ec0fe85faa513020c149867ca50b02142358760a4db03640718d16a4cb03b413f80a8a4c71834316520b81e6480e0dc80d0a3ff03cc8f5c1bb01a147a623d83f4a3cb0a9413d91a783de097a8d0c04b00f5464e2b4856d0aca30ca8b9c5270a8545c61b28242a2df11242238dfaa2b717f43d991b8a2970b048eb513f9c2646e218dc0eb1c010c5618a85e50635447e13592ca816715e4059511d84da025495e92caa22b49443378096a1ff06a407d8156a11b00f484650fda5e2124287dc5790b49439604582af01a1437e0868174a19f191433050cd80b200ba85cc1e904de4b2a850c29303d209ac129508d889209c404c907da4ce0b1283bc1bd20df041c09e5063837e0ce43a5c2af06d917863a587c90e921dfc2cc857b0bc218aa82bc0ed01511c1690a8704a09309342cc90f0a08f14942a04133820205b2096c133002e04b2822c3c70a91410e1aa86250dea0caa815c2b105013fe635181869fd318043cb4fe78c023f7632a84b09fb314fc3b487829f9f195425a43e38c061e5a1ecc3d900360f8a7c6c39107b53e2e16e8f898dc60bd23ddc7bb08a13e1e24f84be9ef70d541954f758f621df42bf4f7385ba0d5c18c4f698f2e1dfc2c04f5f842600ba7abc3d10a9d3d46378921523653cde297858a9e6b10c42714f278a6600ba791c747244212c2787c6070c393c163d184b10bc61872774c1d10a393b5e2f0853e9d5714cc298802e85ab127c27142cd859a0b5274cc5af0b5a3a5e6ee85209c9b16bc0684e13a5720df26eec1d703aa03426dec0f303b136be0e4852084eb0b0413a4d7f87e2)) (q (ReplayFast.packedGroup 6 0x5444e14abf8f6a06146d78abea49305443da4f8b9f16189258bc2b90bb528265048b17040a0b74924544788ee034254ac093288d1eee30087ba938713941ce94e28f77270c5638a950756024c3dd543593862a540499434a9e31654a77c2b90ba953b61ab9228a9d7294430fc5650c3d529e1ab94a6a9d31e748f982f70e7e17ac25954e785720dfaa72c5950ba54fc61cf85388c3b047c30e837b168e4fc438154e3887a4d1623b85d28c3b047c9a2861ca9c3522c21e54dfa94a10f230ec1cf0c395376253816b09c9536e6a68182a9b333741ab8b52a9af180c9a287b8a9ab2b2ca2b8acea9a711dc2df51efa3de1f2a63dcb1f06ae31eaa68c595249d533e293928aa99b01ec121427d84fa175a7bac6031ee9532e0e69366a5570234955802ea99307344a654c7819a0dd2a62c01b25570e4495554c38ae247daa60c01b072252f2a5fc60726bd52f625f94bb820204a2a5cc1d90a4152de2fe85ff15954b461e292d1020212fa1f4c0d907d152d61a7913ea967004c450489f8026227a439c01310e54b461e292aa8d371a6c25f811328c94aae09484be81930abc95540218042032230ed2d10c3952c6015801b025d03260648442a95f047c99654ad83f227da996c603265952961cf94a4a90b07f4a424a9f953a2a7c5514ce985ba33a49a854aba46218b2a54c5eb09614ae61a692b90c39529e36e9350a94b0e442a44a9f953e2aa2919ccb10c3a1eac38592331309528e1e3946aa94335340c4549f8e7e12ca9c5c5250ac64cea8e7d1cf27152a7e55285e1153d527624d852505ba04faa4dc59d190d526690a82faa717126c9c55497823e5242a4ac61325dd524e16985d8a923073ca47d3510e0a0e02a46c1cf26cd522e23b85d6a913032c0f04ad795ae07e4956548786aa2e4a782c11f1e094ae695c9232a90b07bc2a5548385ca1e12a40c3c908b951fe90a82f6a8fb17f43008aa6a8f716749315479836a0342a3bc5950ba951d61aa9294a8e748943d08744a8e33534a32481d80262072a37c60128db47cc17d546b84361542a34c21b0a95519e3a084b4a8cb073c0c154638c2618f2a30c1010261517e0e78bf6a8bb06d40ef545b85a6176aa2cd2c50c59515e2ff9452a8ab12c42f582f6a8a7149c7b44ff98c02047c7fc5451839e50d2a27c1cf24794f362b193cca75b03849d64003852e000aa26c5fd1a99495e0d59256a7ff15943284e6b8c1a4ffa724ce6b1c9150ae2fb942aa80b00f4a024dcb880a372a2f0c5990bc14e960d693a499f7036c67d520b8552482a128c29d04a11e36072878ca7f711849fd53db83824f6aa03c03b280d49b606f926ca897158c823544986ae48da95fc1c7257d1e2606a8788801b07040064281855e0a024e5c58513951afe15686bea88f470413b544584c20ac415285d8a88710fc21e849f072212faa20c16309cd50f6a1e80a9015a02f4a17843ea87f02040418ad6a87b006c0278f87088150ee23e82b101a150e62958f68a86f11e423f451989161462a1acd4d030950ce1028276a8630eac3dd542f82c6506aa16c6cd0c061892a15c33d0682272a972c0eb25c950a623b82b10b0e16e2a13c055026150961d59172a847100c9fa54218b3a165c61e541f9506302c08f895c821f464c61a400d821e0032a0ec1e70542089a053c0e9014d506e24f84e4a833070409953fb870e111c21146f983ea1be20a0c1b702814fb602284070a7a0eca9edc47509c2143a9ecc535085e162a9eac1c306e916de0f682288b6b16d406785b69dc33bd469982391dc1477614b80e70b9247729dec0530149194630485250ca14e5616e91cc8ca34e5430c401380ce0194009865127b2353a9b6c66d0d62082a328d3fb0026019c20184051f1d004e328814500264fb202dc49b095d004e00993fb0ca2051402d527f89ca110a02dc06900ca379400fc55b1b21004e328814300264fec00f93fb0802100c032927f1a4d007e20193d48027004c9fd84032779004e32893fb27b6004c20184c3003e4f52009c03b0025007e06280b703b20d1c18f401387f2100c010801307b64ef422280db00fe100423180c7018a02dc034806500b6007c9ea8d950a3e4f440d881d902ee0d241a1809704be19a49b68d9ea77b4ef49ea523da47a1472a0bc4e102dd0a061988280a82b4b2c9709288a8270e0428e940d8ebe1c229fdc651281a4feaa08c2c107014fd69fa84090816466aa07c2370a9550360358067281a10340a28f82a81b01ac033940b828a3e1293fc0c5016e49faa04c1431a954fee032806b00ce352c32893fb028635baa03c17f01ae025a9fdd3bd00ca01ac0338d4b0a3e37540d893fb118e15b46eb53fb80ca01ac6e9851f1baa11940348d8d07f2031c06280b700b60084009801f09864fb41ed844503b205dc0cc83430692348412f807f0076036c04b8d9b26da19a280ec5f5097d35b66b68d7307f635ba328d01d0ca24fb6035806527da371c6e984071bad4fb603293ed1b96373a9f6c3fd07f64fb29f3c4071ba5372e2008dcaa03b4fec2058409203a4f9aa02c27101314fee80e865100d64fd69fa9182a03b101420183ff231a19469fd8651280a40740328d3a8ca350140328403080234fa249c65109255016035806527f64fbaa01c1e7044d5006126917ca7ff16742b053fd8b3a4fe61ab9262a7ef) (q (ReplayFast.packedGroup 6 0xe7c19785fa8c3b02441a088b5105e180430e87b917e91876048882f14a61804782861d16ae5274660461d8122264441788210682294c30e844307220d0c00d845d25ee029230ec47725de522c31f860505720d0c1a692330c3a2662782ccd51e0a4c5a529cac7159e25ac529530189363262417c091132220849a2841926021654417530188860e44010808d0c7e0da41b580d12602175a8e7c601244928868fa939293230244a33809127d6288420c946d068618044cc91cf132151b61a189aaa8cf0d0445a5431823612c29f5ca2101220d043dd88b508320d0ca798601132e269c8e7898ea70f18249af4ce98936195251cc11b29ad288604887bb270e02441a08ab1023e28e408f88b527d633a451053eb97de331c5a781cf294d28e63008cd7147228f245ac8b50a414f4e0498188916b4d1422188b50df54e1e30084190f621df42e993438b2a4e1a8e2c205299d3d7e07580a49043024441049d7a5a6534a45ac01b25c920869a2843e8f7752949a284428f4f0fc43bf827929e215ea3b9c2dd0c0619da2b0d343096910b630094e881230244a7787bb085a15844b885af085202343d388b50ee51e9e4b8859508321e9a3ddc16906d64cac27247a78c061eea216c56129de02444b885af0b2a5374214842d011a10644108aa30a5615ec3c187a30f4e2a847af8f268f4f208430f8aa70f4e518a2b0d4ef068615844eb8ab1130a47147828cb0a49b08dc2ed51c5823e518c19984e50bea152c2a482010742519a2b0c09129de0d0ca2d856113ae247c48589a1126e08142928ca70dbe1dac1f88543074251b24ebc9710b2a1064417c6010f7714ac9264561a9de0244a2d856108321eec417811f13ae33a6102946e93af047c30093eb13ad2f263088ce8950b08144eac5250c124712417c11f1e0a2fbc5a78cd526a2518c36d834d0e062f241be47bb8c0225c42ca882f28c60cbc19984e509321eec92793d315e91eee08f8601249e1eeca1889d50db214ac327c2dd0c22193a417c601249e20ba4b8c63f0c7217c419984e4905f047c3008f0527d62d4a2b0c343085202344b88ac7105e294c2b0946306d21e9e1b58773aa0a03422b0c5250c222b3c9ff856507420ea430c8a850f4e1dcc22e92a50ba6105c2ca83e50ac125c6300841929d6185c30986390b2a25c2a82c2d70bb525c69278970a9d7106430092250f4253ac6d78acaa9d746e4a755503a44a1e8430f4f278aa2152c1ea8f26aa034d5c17d54e78b2a189438593670c52539c2ec52d3a5a6176aa7fc1d1247953f607985daa9f7148ca7bc2010a9553be04894d188524b762e992dd0bb53d7e1108f5e8cab180432a546d8bb6117415c808f04f14c5e1a189a0a2b70b5c0684d71962e0e02622c2d70bb12f260e481cf0a42331a4bcc20512f1282690a922129520be24bcc11f05f6519c37083a10d4211744bbc08f03111eee30086250d461edc90a811f05f60bdc2f48f69049609bc1358d7123ae05441a6833c8d9b0b5c98b4091a8b61064366834329ea02443dd890312f224bc4bb8917040a14ac65386df0ed61dfc2a0857b0aca16544be89098c2618e23ddd45b0d9a53d404887bb1212284c6228b2318fe08140498ca70dbe0fc46254909883224245e489e915da081416e946d0dbe0bd2484c603083228248ad8908a8db149c3bf946ca2b7180c92787b70b2a485431c8613164e4e8450b4909883224246414b218b2a4932504c6031412493c2ca863f069a53bc8eb4a09a2b62c823ddc6cd29ea024420c8aa31542292c2ff896b0f762a9a4b5c6110c3717fc2b2861a8123516c366834301222824a68896b121624dc4d083ab040a149416e8f890a85534620c834329a253cc300890913495346a798935284b18449af4a098c020d0c20c891f1b5e2472048c6cd28b60244a128a08a71b11449c68542a84b516c366809108325092a36d4e50af5514e90a82f8a8634d444ea5425823e180431286e326a253dca7c8b2e81232ac4190841901221804a7989719596242629587970c261dfc31c85950af51eee30994d10c71024630092250f421eec04891b914a11eee30f8a928d9b0d0c3dd86cd12fe245c301897112f11b36a7a945b0f7624245098c4501262a8c63f82050c0618943668c4b962e09e2484d4f50f76516c484493d80a202b2484c419127a180c484860312e310644e1493d954217fc6d749098c4a1b346258a19190a024c102924f29e209e23ddc3430f762614a7a89088f7318243dc4909a8b60d0c3dd89090c021e5c3bf841912e224f455f89a692e31e5c3bf8419157e25c2484c601083236bc48453a1840a329e16e82f4927b0eac300879d0f6e514c394876908a209bca1247bba9ea516c49e87bb1413047c3008419144228240498ca70c0250c2504ca0918b93fe61ce93a094730814a3647bb883253d43dd493da9ea24f24e1c7970efe2afa49ec93d28b628e408f94fb0126270c7fc54fb8c021e5c3bf8419157e189437194fa947318043cb877f083253cc55f8a38a9ef1804a7b54fb98c253e610282faa9ef36bc4ea493d927a53d6a5294e2957f14ac2d1857a812318040489452927b516c55f4091875618043ce87b7249e1ca43b4829f08a25094049809103d224f485c4abf957e1064a79c6011b5f53949274abf8c0229bc54989c1012618943518abf1387) (ReplayFast.packedGroup 6 0x10a422a4cd180262262666c48b091a29e2665c43f198311d423b890898cb14ac2cb857c98b311d42884bbf891a29f2565cab709e22aaa3d9c5fd0f652b1e27885a3083e46a2562c47d23c51ca6394844e95870b745484ac185da0bbc0174a858a6607fa538c2a504c128f623e863a9477033c2854a2f8f6248748df49f387a226ae1c8843c93430bb429985fa8bc3107c2f049858f7e18aa49bd3b70c59247e9fc8357276d242ea4c86c88f4f1c0c1c0469b839e27040c444518b2a1732199d2270701061e13882fa823b0e442204091809e0292010c0910042024408e849f09ca05a4a178aca823b02441a0849f030e13940a8942f023a1064a7a833314e2247c5608ac7039e17fca1a43338c06127c272815108a226ac4d0890b040a1dcc49b4187823a2ac40c38091093e1394a17811d0f4e261424f84e50666518c1a081510d3626ae301879d0d42045c0e681828d372f9c6668cc7145e08145a383570cbb329c87a86d9057246f4a3b93f8830f2b14048849f09ca0544a17811d030e2b3c538891f158253d4563861f27fe1e841d0869a830f0244a17811d158a26aca7a8341093e13940a8818719aa318c4d48bf5199628ec5ab82050cba149416e869f0d39061e4f9818713422a144854187893e13940a881870226510c25f847725de0e8431f860525722b0a4f9ccc7150a28ba4d5c34101220474a17849f09ca05445628603083211444d58c6313522fd498b8a3a830f2704a328187177e024c4f949c18c0635324d5c4190122047424f942f09ca0544562860308a22704a5f89aa9383127c2728151138252fc632944d0cba28f2228cc59133211445174c65a97e3192562c091285e127c2728ac5099d316e1028567194e4d5c8234ac3a7fe2fba55fc3d10a91047608e8021012126fe2788c92804300841a19345088600b4015801b073a4aaa08ec11d0122127c2728abf0c2626fa55fc091093e1394a68942f2982538a548c603245928862ff8a209043045c0e594a68f4f127c1e88551104252f208ec7a7023a2ad245ac2050ee5047645a811c94a7013c07680a48f7713c4651411d8f4e04743dd8caa942714cc2a447a78f4e04742fe84190f7636bc55749c3819e531a3d3c7a7083217f46d747b5a54a11723d3c11d08321ed43d3497188ba4a9420b47b58bfa1e5c3bf93430bfa33423d3c7bb297e32b23d1c0cd15211a7e90a876905f233042a1421580ae0f7208ec11d042a53d232ec0930f69085610a811d0122127c2728151285e10641e884bf0226197453a8923068214ac3d38ac328ca1a7c3bf8abf0af61e8c56a465d8122085408e83410c0650bc20c89710cba14ac3d8877d157e15ec3d189ae92e30f4424f84bf0c06044c272852b138625c44df85950bde2be42bd8f5705ba1e0c10094529387270c5fc465d87a2127c25f87a70c06044c2728151083251c4301865d0a5615ec50987a38b2a25c22f2c5330426152a10ac11d012208542f2942f093e139456285fd0f6e1e8c529923f1289294e2fe879d0d420f4424f84bf022613940a88187011e11722f2c091093e0f4425f81130bfa294c9af87b70bca51fa529c09107a2127c25f8113285e139456285fd02a20d043d387b70f3a1e8c3508a5328ca48fc48a4a53a47e2a024dfc3330c791e9e29092a708b90856a7a811c830b14cc10a854a823b0244a178341093e13940b489bf030a180c9f187a7023a243410287b7242a329c49c411d97b61064a17849f09ca05a4565844502a20c8408e8a33040a180c24f87b7242a1da4919411d8c061edc3ce924f28ae1da4350829f0f6a5194089811d097e0e84a27917301b6081485c92bd01311e9e9f18527012250bc1a0849f29ba13940b489bf030a180c20c8f0514a625bc4ce8951121a08143db87970ed21e9c8b9844d29fd294e048849f285e537427281691e0a4f8c2938341137e061420c8a5317822fac4fa8093040a4e341d0943d097e077409481cd27d5294e048849f285e537427281691e0a4f8c2938341137e061420c8a531466316c1028093271a0e84a1e84bf03ba04a40e593eb904238ba529c49f09ca054452953e3937e32aa0c2c151083227140c28acba37214820c2c923159629d4a5b8ac30f6e1e74a6a81cf0ed21a840c18185022609bc25f83a122e54c5e0499450a5a354048b95233a2e6330417d51b9a9fa07624dfd387137d33463de8638938317f49f18bdc88a31e7404986a10e5211424dfc091285e26fc48e896b122126fe1a08091285e127c272816929ba26fc4e08a6a958b0f1496884bf009e11724e0c5fd093e13940b4942f08321edc3d189c1155e493c2ca8971158a175c6de8520958b3c3c56249c18bfa1e7435087b70ed21e8c24f84e502a210640e79465022612fc1d083c52372294492793930b2a539c2b98971151526fe2fe815108323c143db879d0f461a8439489bf19a21ed430f89c099a329a466889b29e0b2a44a62843c952302f4a5c49bf937e2a44668c09308a311440c38cc18742044c25f49c19526024c4e04a538c061e74350811728c9284e55f8cd09323073c9c14821893e187602c8055097d024604887bb0c3a20845518c7f0682284c1028773164520be90a8ca6904302443dd8821105e22d620c86031b5d20be30e8c6e90432a6c30ec0910f762644048861d0c26518ca4a8443073a))))) (q (q (q (ReplayFast.packedGroup 6 0x569e70986189c9b16b472655a58852138aad1c2ab23fd568627e8520a8ff51fcab8559f89e248daa69c0bb017a16ea318c3470c62534c1e884cca9a74b4c2e9854908aa14bca69557d810e023422d555181120234274553f8d6e1152a9bc089010e02d405f9536a9670b7c1aa86dca5f317c42f98110a0bb0f546d74f758b561762318c3490c61351e07480a8998b14c41e1854880070364001489f8aa2152c29883da90b705240a18d468c6318c42ed481d87ae36ba318c4cd103a088410986310a9217d429884bf02421ee444f88cb005d18c640e8547099a0f0c11c8237198a0b5c110822b042608041a18631059e0ae425e80a906de567c30a81c903aa49bc25b851f0bf6174caa882db0b2a4be442d905d156a0bd436c91bd2afa54fc7ba505d9e1e1e843d586db0e160bd41c08a6a998b207410982210c620b3c2668cc50a9217d429884bf024247e44394cc5903a08dc11c82210c620b3c16b84cd097a02a4acf911d10e716fc2e9485b8f72331240ec2cf05ae13342a8854b07ae14cc114831f00f60912318c2cf05ae13341a1852f0a92152c1eb92c70402084c82e956f093e10dcad0881d10e6004ca59863110b55686876958301a212f4a98816103760672acfc19d20ee3522acec0bf0a21566e24f84a302e9566605d9488ab2f015c0975573aae62fe2acac1b9033955fe299854aa9570d54a5592aca78b16acac685d69ad309341394d49a78a35a46a48d329eeb2fd453a8b6917822f8c126841f1ee955f64e2937f13c54e669cc857ca8eb0f4422e50d984d60dea318c355295a51d4956824b02a21b642c684e5237a16542768630a0bb55bcabf957d03de560272ed0d91cba417289cd125227218a489e4e499c92436c72f827120bd560e046958293930d5c1aa89c8ab270d3c52c55918bfa0ccaa98c1612a61563e1528262ab1b0a94155858cab1709341935075a20639cc1389074ab1301642a44cfb807e33eaac3c1ef04c956160df8174aa473264a918cb0ab070e440175581819e097aabfc52f0b1a16442d4957da94a10eaabdc46b02b52b3e56789c4aaf30e7421d55778f76326236ec6dd05e9544e05c9512a8fb180ca3e555faabe2902abac60f1ee555ce5d4834f16b555c61aa837caadf14bc79b859103de55623c9c3130f2555b69d485d8aad7129c0b095512ad348b4274555189c6139421e816123f15506a858c9882bf057c2725329aa825542662cb5b19c231a4662841f2651559e1aa8b6eaacb0b7c94f5563821617eaab0c0bb01720dca567ca63049a2b3aaafcce1049a2ea2aaed19f27a246b2aadc401081a36b2aacc5910b56097aaabc2e905d600ba3dcc5fd0f71555605d80bd0b7d554e15a8228aaa32da41af8af88c5f0d5431792c50655553e2d18ba2aa9b5214133554b86aa5164195554986aa0d5c56f553f8c1a4fe4a9f862c97070d545c1554786aa0c9aaa2c6150bf5550e5b0835f15d955061ab953f86aa2b9aa9ec15f09d154ee08181050bf5546e303951aa95b4ab41aa94acaa730b7c16e8ae2aa6f07840ce55358a5e51a2a99c35528f554c625384e4aa5f291452dc35f14b52a5e54b8487150d54b602880a88df7129421e442788b21bec21391ecaa5702ec05c8374892711842495529871e0fcaa93c5270af54be623b92f8aa4b091c8d08240aa47107c628552185520dd2a8fc49b17a154762ff91f2aa37183c59a5519a76a18b2a8bc3572a2b47bc9fc5513817a144aa88c3570f7f1efca3d550f8b320dc2a86c6131931283624d8a0caa17126c63951bf8ac6165c3be47498e9246fa33bc5ff0ced13662bd874909b154262e49246a2e70efc25f44d78bd6135a7c4cf8922e5150e2ff82050f6e1da490a82fb05ea044c2f48543097d541e3058b2aaa03084410e802ea9fb050c25854f58d8e1c0aa79c773164d533e960848e8efb17fc91287b1299e1e3c3be85cd04d6242aa0ac293282953be07385c70532491a906d3a11449300e0e892288ecb0eac1d48c028ea748343b2467b8cf61d4c27a54eb8bfe452aa74d46328ee142a97cc08d25f1539e16e811b05ed20be102882ea8a30814a2854e383a253b2a6bc48b247952a608d87b715224884a5454d5a44a1c0ca0845438742150aa63c4f1192d5316a5f87c2a983183c52654bf8bfe4892a5ec4f117a1242e293857c84ef08144858276a9732c0ca298c08a94f51fc1be541385ba4df6102937c9ab748949b387031ab54c460e894128ba34c442e8468b8d161d8aa4ec2c1236a4e341bd44518582452c912834d0f1e114490f54998562487aa45d23528ff1c1417b5477a43e11f4a31547388ea142aa38c4771ff2110aa37c7490af54c36035930ca8db00b42544677840a19daa33c567208d356e2768d5b28c55196578945382362b0aa28c2dd279947162ff91c4a89f0c749b5544d8bb608e420b543d9b460fdaa1ac5ff299d50be9f18622889f122422753eb823615829f1d24d0a95316662c84e8a71b195c383535f8b2a13b44845357821613ba551c5fd28e52a7e5468a9d1546107c54f46eb85821baa998c2c126614d1600c8029025d4d0e276834d28c54c5e2cc93f8a57317cc31152ab8b2e48fe16085cca46702f4288522d88ea10f2913c5ad0ba529c60f78a70a3c713b431e51a983a20e0285cc019005a0f6a782c04d048536be11085509a9b) (ReplayFast.packedGroup 6 0x176a2f0c0bf016a02340438023002a022c04485e126d601ec11e823b063a131c2628415051e57a4af58457033a208c40388a9117e22b443d88a710861f6440f85c92921201e0438089033a02347718f170a7a201c6ff48bf810e45bc454c08d010e115c04588a88ea3023404485f109d1178604680890ea217c42f084e92c9917863a8808d0be202242759361016a00542f084c700f517869a785b50bc11d4631180c3018202fc05a8087004600540458089047a08ec18e8235051e01ec2de84c7098a1054af495eb033a208c046808708ae022c7ce875122de22a67728ef31c02521c78c45e18bc21d4645485631159178604685e111f2237c4768ac711a917862b188eb11b623942f088d088b716fc2d190f082af116c0ab874f8ab603040128229018602fc04580891b0635543a785bf1b4a17dc1ba8d89067a0c8c42c883b06ae21c23a7c0c1004a08a43a741578182009411481570ab61d3e2ab8d9682af156c01180bf018200941148157027a350a0abc0c1004a08a4313874f1b2618dc0458d83011235546c48323053a06a407d808d1b1e11a40438d1b00c602fc05a807d0ea20fe4ae5871924e6496c93a815701ae05dc0ec8d628ea3226c2b388be8e9f02246aa81a9011a363c1c58469004e005426984f90ea21d3c939872107da108c1fc83fd088a0f746c54da5811a022c2c84d99898a0f826bcc0c32b3934960438d791a3e039c6924d7981b2036c6d2480b901623b4126886a9a3b34746bc82711b31593606180bf0a251e461918dba88b702fc05a802700460054465964d08b60c7409e8d4b0f2235bc0f0934f2c9e0f723c8c023002a050c3c88d3688b7021c690808d1ba2371c225845b1145593e0138015269e585c20b564da6d6188c06180c1004a4d842df82291bb337642ac8d8c84fb169c13e8898ac9700b401582f0a03b0f4480e8f569d4313a475084e289f710a427d84e2ac93022c0468254aa330d54a8c9570ac8f0b8c08a82f6ac8b09fc952563fac7e2a9ab21c0ef23412efe5df8ab2ac83046448c563f87562a62b1ec5e905e958eeaf28454ac7308a411f533b8a4a4ceab1bc02707ed58d622493acab4f182cad3563392fa046c49156318b5e1752b17d5a30ba54916073924489b3107c26c432d849a0cb2b16c60f06be0dc2b15ccc129bd58a68588f6f062644bab13c41307dd58961a791d6873b0e7426e8442ac4754ec017562189ba142ab0fc2b9048147d62ff91f4ac3b13a4a0c84e2a6ef16549bb50f3803243cab0dc04f0159568e23e95a2ac330c7c120561787c213041ee561380ba017c0318d4a9a8f145c0e947a586f20a5c3d24047808e351a3a9c49b0a4e0eac29f841f0ea5583e1af82e5064d387eb09960f1c3d14a6138800f000e1ad433586af280a082c29483a326755856080810509c9584e0bf8e1e9c3705fc0bc8e1aac23449c2ad90a49f87020c0408fc2a90f09bc2258a04a76b035403952398b6a16e423e863ca3570ac41335197a2fa0d3c91c5195874e14fa869d3b5270543465ec948719693e767ce90d1232a157c8d54f9d9f3a431c2ab90d29f3b156c2ac91969c47388c0be81791c75388e711817f1f393b5676a8dfc9d6b3ad46f84ebd9d7a05ec7694ed59daa05ec75f4eb59d6a05ec7644e1f9c6e05e470f560f82fa3e62762cedb1c0a05ec7624fa582fe05f47d248078fca201c1378eb6a6db00f4138936d28091b560e986a90da958360148128ac17009c1ee5609aa7604a2b03c0fb02b1581694b825e81fb06fc19c80fcac073cac2018f1e9d5f051c757560189a205baaffd2970d9557f60d28f32abf70a843b0535da6ba182c58055f982da57d600b95f49d4b0b941944ea1838205b2698c1c524dd216e752885b1a6134a675081471a5157de04180811c39491614c9244abeb00ac1ee55f3805a00ac17891e0abe3050c6fb50b5a1520c4c893474d809a1d3283dc7150ce5414e829855b20f614f48ac5053a0a614f485a55ef81de06dc0f055ed92ca256c2788958abd7012409755e981de0782af3d26f09de02e400b807aabcb11cc1cb83f6abc707440e68948933f267c5f681cd12a5267e0e881cb133d0e7e1cf84e909ca1534af0c3912459577e21884e8abbb13f427252e781be4b9c03955db88c21242961c31d043e4b0c2a5439f8bea1394274839f2459576623a843aabaf13d40ac925b0e9d575607781daa51b51ec946944a8407080c95655d380b2560aae8c55f0ab24512ae7c1b502d94c560739314a5eb017497a55cd81160ab406855cb88d20e2c1f655c984c6097c0fe858a9d4b05240a38ea4a84b14bc2c648b184023e2a44cc5a70b19209644c88c7104a50944224899904a004c44c84c51162046c5618844a3c70d348f155c781be01caae2c20104893d260a281491e914efe1a795be9b673db49df8db2ab8710642c555c18b0e10f2adfc2df065156f61e58548ab77047c54855b982860df2adbc145028635d2867d0cf00e555ee172834f062d192e0f3864b283952de276957aa80b0364a0253958c0652da72bc60327290fa603183e88837021420d46a78356395a1c0c2950d4d061e91287b70e0648540c383809f9f18047e755b582323f72ad9c057240a04aaad8c6130c720adca3155af809201eaad6c5490bca4e12ad5c5030a4143fe92d90feab53475490bd2172365)) (q (ReplayFast.packedGroup 6 0x72c43d48bf811a021c04580890126398c70e841f02a621a245bc33f010e022c3f088a51006024c3c88e33039622123a7d649269e23ac3298023002a04ac476833f068a1d3c3f088030f223ada3a7c65311d64d3c00a8023025623b419f80bf011a022c3a787d30fb21f9c3e6841f049a3bc48068143027a3d6a3a7c33f0ca6021c0448eb711ca1d3c45b88ab10d2202408c809302a637aa3a7c33f0e9e22fa476c82b0f9e207c418841f11cb02340438089250e23947d0817f1c4d23ae9c3815691cf055c2b288ea91cb02340438089250e3b0246fc3d12af9236e0ab88d58ad220ca468c157119e159447348c38ad22352329c6531186233e2b48156917f107c50246538392055c32985db05725644423c5651115194e9a780bf016a07641a483432c9222fc42381c902ae17f43298703114635c44428859111e1fec40c841f049a41aca7d8f688ca7194c0ab48bf817e02d4456c34703b1211e456934b26de13b40e488cf108e2204458d0d3289122b605f80b503c1226e8768023002a4f1a430c41f28de135242ac3ab1f9d1f46137826d1dbd055e0ab80c32c6d17862ff924e842f18048a541578fa20cfc06080bf004a08a41b6815710da216418e936b10e220ecb0841578fa2055c03688cb018202fc19f836d004a08a4061808d0116022418e936b048a20fc10b88610c464d843a885130b7e3e742f090bb09a61e44401483f90aa4cdc41f485590760d3c42a4837806615d49da86ff0ccd20a612691968fff406c0a38f628fdb051477f47d182ae232c3e887ed068602fc011813d016a0054044812903b201b445f814502923cc23f6c881017e008c09e87d1018202d400a808906da20a409481d91136208c45687ed1076051479947ed802a008c094883710e21ffc3f6489b811a021c03e8089116237ac7608ebb1d7e3ac406a8033053a0694202846925e920a606080bf06da22040118087002a022444d819d022604bc4568828917f34a4758483b86aa0d5c41d48619faa156c7d747d1818202fc0438023002a02243e8889b033a0d0c089812f06da22b44408829919e218442388290c1e46cc44e86d9028e1b947b948ad8fea518a44ec2df28fd226e0138015017e02d40f084c3098e4d3c1ed889b0fb710149fa47d1817e02d40ec80c3018202fc05a87d1104649ac87684c50fea02340a281491e923d147a184d311391f4600a80230252021c04487d10d86220406080250396156c1148ec88fa3005401181290f9e1f5445687d3011602243e882dd05ee1b6437086e50e7e22fc1a68357067a1fb42fc94632aa21fd43f0933f0fb522fe30883170632156c9fb48ad8642030405f8023027a0db4456489d880a2272456c8b1064622b2458c08b1d96051c75148ad9da2051c75448a99d9a38d40be8f96883b107475948a79c5e3e440be8ec68fff02fc05a808b011205dc0e5811703b23ac476583231da11fd606180bf21da130c2854333839e0cca3c8c863049a234a3a7c24d10c6107c42e45e18bc215642ab90988bc343e42ad909c88b705f4718415788b6055c06080870116009411485e10e9e229c42187ff046e22a445688b104de1fd43fb87910ff522c66be855b1aed22b66cd855b1b05229e0ab80b501821d3c22d8343067e17840128229017e008c00a87ff046e04a40ec80870116022445488ad0ab6366c6be88a71a6d22b6043808b0112360c6bb8d2d114f09bc68a87cc8fff055c22d85e1018200941148d870ab636b23a7c15708b61784b2480c3018202fca3482d30bde16e41a0836d0c761d3a2f0c0c1004a08a411c823d0bc24b0c19f885110da210c3ff88928bc30ae42a585f70bde178431180c1017e0db4012822910a2224c43687ff869e58422f0c0c1017e022c044833d069a0dd49b58893106a180c8eb445b82ae116c2f0884306820cfc1a680c1017e0dd43ff80c1004a08a4043808b10a220d4406861105ba5864100823b194e1b6437283170ab6438c73b46c39f3e3b522f0c1570bc2116c4218321018200941149649017e008c09e8d25010e229c36188a99a42156c68d48a79b42156c6c246c3ac26030c060808d00fa022c04486c30aae156c6c18d8f1aaa350c6cb826d052611a40d485b90b82491a361d613011a022c0448dd11b3635646c68d4b053607ac13681a901f6202496594150d861084928815c90e7180c8a548119a3a204468c826b1a3d2046136826f1af5116e0ab845b1022055c44988510182022c01280890452229c3c8886d067e0cf441a85f71162152a3c8c791069e156c6c4481182ae21cc90f96490186030440848a799ce156c672487382ae116c3a7c0c102ae592406185bf004a08a43a78dd88f23022c0448d9b0f223562408c5db0b71116e465845b0fff21cc9b5445b88b6229c40883550ffe22a4043808b1c9122a61aa823b045e58423ffc5e10ffd204642a88a90bc22042454c34f2c9223cc043808b049a45f472f90db0de209c490a905f194e087c41b48a7914e2182439c0b5002a21ca22dc8a708b62162453c08b01120cf42f985f70c46225e11d854a88b720fc2f09649111e1fec12680b5002a116c439c23b00f610542a8445b911e030c060808b26d6225c1af845a8bc3021c045935482af055c2f088ca9087030405f836c8bc3178406180c110864dac311936110e5210e2f08807847a) (q (ReplayFast.packedGroup 6 0x1fa4790844b1c011fa622684471bfd1f9e070925f0fc51f9628092ee8263015c09847e3888e576a3efc39107bd0a7e14f90fa8fb3046c08c89248faf388c76947c989363c8c26a46bb86aa0d5c5714695821a05b2340cb29171a0d3c5e7462b972e2cdc1a78bdc85fb072ca8b401f803e174c2ca84ed05fa130c340860d0c561f0c8e78c068d0333bc60f42fd85fa446c00f85d30b2a13b46778681185e30dc2ff936703a22ee2340c60d0c561f0c3e4875f0d02146ca5f81d117691a06a5f8c2a85fb174c2d492d30bb6334434082fd0382456a17ec5d30d020e8400f859509da0bf426187e319de307c603860d0c561f0c39c805b18250bf66778509051633442e985a925a6176c34091ff003e13b467787d908624e7426e87df097a1a5405c81c51a9212f415c8cef0c4217ec17e823705a634e4963819d0fae1aec9dc8b07139a150c52347d79772267c4b28b0d15161e2e08b948e8d772ecc5338945039a4da2145c5110bb5007e2ed828b003e14460788285809a01ea00fccd10ba616a496985db07120a14145868123fe14443c58405080235cc00f84bd2781007e1c482850a221e2c20284010bb64b4c14587d7003d14462888389050a1aec20284011a9d1aee2888389050a1aec2018d508a23174c14586810b524b4c6688cef038a1444068478b99a2174c2ed8389050a0a2c34086bb08061e2c6e182d707cd1e2e1c482850d76100c6da8cd10ba616a496985db07120a14145868123fe1aec2018d7501ca118c16b823123ce36540e0878b1abd1aee66885d30b524b4c2ed828b0d0247fc6f2904b2a0a479c0e281471f1d1446a8987e30a210a2e1c482850516372c249918d07fe3792249c40307f6373a145c5db07120a1411e828b22a20fec89d428b87fa100489b4285850a33442e985a925a6176c1458dd727ea1a04249915a8d2b130c2884681802a009cb2487f507bd124e142828b1bae07140dd93d685170a142ed823d22890a162ed828501e201ec11e804d2266101c8a0428599a2174c2d492d30bb6055c8ff8cef0b820a146e98d6f080e03946e386bb0a12145426195130a261f5c1f3819f038a07046c68dbb2c26352c6ac82a101020a2c6d68577046e1a0469c8d9b07b2161c22c428b85161a5402980a91ba2111424946bb99de176c2e992d30b5233448ff8d6f0fc61aec6c687d7097a144469b81c528111f8e2ed8cd109fe1f8a3efc431273a1f7a35dccef0bb6174c96985a919a247fc6b786bb03821f8e16b91e68d7715dc6ac87d908624e742c38d9b03d61f7c25e85111a6e071c07c81790d7636ea3efcf8d07b11f6627484b709910a1666885d30b524b4c2ed815723fe103481e93f5050a12f43f1428599a2174c2d492d30bb6055c8ff903d0fb20f643f283df072a0e4422c802d0b220a143ef47e580ae1f8e0a48f1c8fbf0f641ef839507221164aac80ed274d1f662ed8d39046e45023ebc22b1a7208a400c802d07bd1f566f1840523311f4e29593488f9b17f48eb47918e164b223a7c2e5069e4a7a394d64911a5194e245851c8c0f02340458089067a17e4274415782ae23ac30388d50e52181c0ab86531136230a329c791068a1f3419096490c0e194c3a781568f9b1ca43e6833f10c60d1c3e987d510b11f3639488eb0ca6055c415881521da0d0c3e647298fae1ca43038157067e15a443547298e521f5e30388eb11b51f3e16091968e531ca419087910ca60d140ab86072c921d3e2b4874e8e53181c4758729119e20cc1a387e88e53044c1908791004600540bb8153025204ac46f84d12c92055c3e78729068a1fea3e7c5fd0396536a3c8c60711a11d3e0438089033a1fa44058eb68c0f181c1a3860711d6055c2fe83490fe20d0c40a88190e9e20c412687b1252645f4409474f8e9e055a303c65311d6055c30390ed0f221f363e788230f9a20623a7d6490e9d1f3644d861703960c7c76747918ca6181c44d8157067e1e443e687de8fab055c329833f0f9b226c8768617018202fc1b692f110761f543e688708fab226c06080bf06da4bc48768617107e1f369a584ca8f231f5475b833f10b21f8cb248345111e09343fd4729911e221443d882d10b1181e9a787290fae181c3c88345067e055c2fe87970efe1fec447888510f6222c9a388588f23194c9a787290fae181c19f81570bfa023404483450f9a1e4450288091006211c3fb47918f22022c04488a510ba22ac0a981cb1f291e46043808901261e443ec88690396054c70b4791810e022c3c881cb1c651f66049808d010e107c0e58e3e8f9b1f843e987e50fb21f9c3e68527083e09347b4484782a6072c20f8fa0905b093445f47e3908e055a303c33f02ae17f4046808b2202163c47385950c0e0dc40ab856510ce0d5444547d78e5223ac0ab874f8aca20b2394d34f11d6194c01180152c921ca409488ec8e531d3cb24934f0ca60234045833f068a22dc47287d30fb21f9c3e6824d083e403439487e303a21f52394c08b011a0d143e696490fce0cfc3e9824d02ae17f405a8015098201ec3eb8d9d0f3a1034205872891cb0cfc329808d0112239450288090fee107c0a98fa103961fea472c33f0ca6023404388e51156024c4798869083e38fc0e5885891e7194c043808902a6093470b81cb111d22ae42e824d1155239619f808b011222fc42e81531f2a) (ReplayFast.packedGroup 6 0x4a7432690a125960b1416183530b361d8214fc1ed0e3e192468981f5056a381c14880cf018201a400e8dff053e1a146fd8059005e0e3c2ab8dfc83eb3804034871f057206f4702815701a213e46fe855703ea08a2162c29305891f9e01c84090fcd1c7e38f8df49077100c43d471f8e3e38123ccc8e51bd91c7e6bd8157037a15642ad8e071bfa0aac986471d805e196e1c783971bf637fc20387e28c9321ac7008925003a06f442c8e050c92156c6fe46499c0a37dc2ac823b1c0e240c6f74399873212fa0face0708ee37fc23e8e03111e0e2c042806316ca117c0fa8df3052620cc32444f99bea17245cb847b08e6381c6ff822903da07d46f780b31be50ddea1b8d7d1bf6579401c8dff1c0a27946fa85c90fcd0b26297854e853f06f403495cd1be61994326865f0e3e01740ab80d126120ad41598df51c0e37e45cb85c508da1e64164835b053d05760d39284803b23cc6fe883b11e637f447e8d291bd200746f681472be208d4689401d86ee033c05d815d1c0600746f581bd07d6147c0b0850a86ef00a4114415d82ba37c46948de9036223cc6fe89e51bea37dc5cb8235045a0ddc6898def006e360a1bbc2351c0a101468943238b0e46aa0aec8f3111637f200ec15d1b26381c6948de9003a008c0de82ab1a8634746c98e071a5237a40d4808111e637f402f8d2108be11dc33f8dff1c021c74191415d9b26381c6948de9035202044798dfd00be34846fa8b970cb619fc38e815d08ee37fc70083238716223c1f6415d9bea2e5c6948de903523484040805f0cb619fc3ab92d52506362c6f88323062637e40ae8d931c0e06f495f8e0306ee37cc1ba8d8b1be207ac6948de90352348401581bd0c4e13e426884d31bfe110c2bb931c86ef34a46f481bd1b26381c6fa815d0646362c6f883131bf24afc7018023003a03445cb81a91a42020402f865b0cfe1d5c96a925b01ee00ac1bb862709f213442698dff0b0e110a1bbc1bd2aaa0ddc2c383211a49196e6948de91b1637c419183131bf237d40ae8d931c0e23cc6fe81bd08de196c701432391e637f441d8df5172e36120aecb971b26381c6c58df11a5237a40d488f31bfa348407b802b037a033c15b82b11bf237cc18983231ae236140ae846f08d213447018dff088616cc2894d9391e637f46c5855f1be10a9e15382289b1723cc6fe8d8b107e381a6c5c0292aa5362631b95129b0b34a46f48081035203dc6909260924b24946f848f3805623cc1fb4d839a420d946f9808325e923ce01480cf08f608a44794005ab8e00141134d7d881a38126bdc9e51be135c6348929b03d63566189822691d723ac7024d4b8c6617ea6a1cb651c0134a60de926e9a4300a414882291a4134969d28dfe8df30d0437c833c9a4337c4150829b1bf237cc1988df1037a0a44150836d1bf1347e31c85ef0b15236e0d388da9a3b234c0688d1b9a2633960798ae292070a544818ded01c611ec0d1806108260fbc35b838907060e3c6ff8e031bf64a148b7870f27da38124eecdf3010609ac92341bd93ba344c0de83f91a3634746fe49dd837a380468d8dfd019a10244ee41bd9c0206f42328e031a3e33946894d1f9c0206f42308dff1a3637f420986b69a3b033405c83ef1857006c03d41bd9c0206f45b2c0e101ca2d920decd1b1bfa06f468984131a3637f406683f4837b346c6fe819f019a06f468f83ef0d6e0e3c6ff8dfb010a34720dec1bd1be20a846158df89a3f346c6fe819f081e37ec01c88b7a5ea021445b4d1d80724bd2369c3fb0da5346e0de88fc9a330c4ca0e4d15805613ba615c1b9038630aa673d29704cd33960e281bb185737a4571c1471bd906f60cf81bd1bda240c0da81bb0372344c6f58e031bf202046fb8231045a38146fa8def01be0a5c01b8e01158f103457141bd958e067c0a38de91bee070c0de81c5046237e46f58e031c0a37d40408c2b1c020174206846523b930ae0a38de9038a380c28b8e00972f038c06f8b659bda240c68942c985320b22579c47f1bf92b9620680e115c7119497a4ac7924a344a4f2c2311bed0b262e282c893bb11fc6fd48eb80d6055c06882b311d637c24edc0e125e9272623d83f6937303cc809499f88c20e1c212496588f616e2481c903124b08d46fb490391e623f46fe841323f6006c9d448fd911637c247cc5c90fc523ce70388ed9c0a15646f848eb82ae156c2ac8dfd261e381a473c13d0212558a472c14710b1236e23292f291ab37dc1168dee91a7019407880d091a3069414b8760919f020c14e92749187118c45fc4611bfa22deaf28dfe91574784866488f88023812445c55b1c0920ce0d881ad106637a2442c03710f70384039486b9bea08f46fb486981ce172424a4867856211dc2c3843d005a218e133834104c10b1613582c4873b11d41ce485d9be6418c6f54281850237ca42cc13d1bd1211e1168df6907f155c702483b88c63802419d0771bd51b568478379034a1b52418ce1f1d7120ae415882d27fe55ca416cb5517e60d3c5d0482ba6524ffc40cc81915ea0d7c5b3481986ae0d54572481593ba27244ed834f13c9204e2db824890174ca4ab9480995e60d7c5b24803900609bc1358e0e9007382c1368f4e8ff71fec481811b11f91fee08b811913711fde71c87f71c3e3b3a3fbc3791c3e3bd23facf651b551fc68b78f188fd3)))) (q (q (ReplayFast.packedGroup 6 0x1a9e03186a69bf7119ca774df981b242326fbc0172ad50e661c783989027204c1234df58bfa180c55e442389c2108a6f9c055247519f602f81af0cf937c615885870f8137be06c907d012937b62f785f710f5253e0e681d1129d0c5e37483168c37182430d4deb8a0a4bba6f4c1d11ab537660a884e89b5f054c9974dab839655c26d0c59d2a2d367630095b48d2f17fc34b4d97a97e1c0a6cac2b5048d364e0768426814302842134d8b8bfe48a20c1c11f0305361600f92dc99bf0f641ef805308b11ffe10293cc8c8b43a4740826d221514a62ce85a319bd0b8e671859719c108263ff8da8822b079c0308271007a01fc35a85290cd61abc322932504120b8c08a8a909b0710c40b84d7d8126470413c4d7b8bfe18046054d718a5e41143184d438b22162c15885bc9a5358bc2ed49e5897a2b1a401c9e510063832692d64b1b450976112961e83ff09740ff4d2180ae12f4902812e9a3b3ffc7aa81471b0d346e15982289a270d3c601469982a6072c1a791d50d323a923a4c41f0e9215ea687c117158533ae231849099cb00fc1d8907b012d319630187970c4a1dac371963d0a81311e15685f52bbd30fe30194a8977f06741a1959a97730d8c2c84b97882a0f623b2c765181a0e9c6234b65856e071c31b93e0928f045c08d894695e7192429c9213003204a239dc3c70aa1135e3e186ef0e76135c194465b88ea196a571c16d02e607042714ac780ae52c41ef49e5811e200c7a682711eb12776047826d1cb925ee6d183ee924b0064014812a920702ec77c48fd805200b485c8f2707bd23ce54188ed94f20eac53d48eb80ae120a472cd0f0c79235614e82a11ff9230e7fa8e3104de3ff245fc34f06be2ee245bc2a113b5077e05a80bf03bd1bce1268c64864f15f43798326911f04040b7488b820206d40b7487b9b460fca435d54915dd21765df8aac81eb03d42b6856b0ace336242cc4890ba1211e016825f04ca0ac49ec483f8a6e0ab206bc03f01ae05ec88a81589077169c31d4833869e1e660e595a68eab0b3cb184725ab5a179475593851b5d1c7e653923127f11b462d586d08e3b0f4c25f4697839648a233ac5e31fb9196e1c884428c9300ac00d81288b4b169408c811b124116964bd81171549166e2cd8975022e2a722cdc1190236246a2bcc08d00d20ad4a2344f9811a11d48f541bd837a39c4728826b1ccd11e67b58f07028a36c2239c1b52ba9108e0e09472873f07040ba437799d6528218dc11f276212d2162cd39073d0b0e126960e855b10c42c8428188ca06cc3b04257856e480a113c12d1a9107d602492ae800f119406d844909a6056434b92510e4a19bc2118007012d06f60de90e104de41ca0dec27104da419a09bc1bf2b29043e072927a81eb043c2b28563187d00762da85bd08ee1642005c453258d00166948de90c92344c57181f501e637d400282931be60a541b28df0800b07d4002800b11860c6a005c649001603d40fa400b9a5237a40fa86491a350016002800b1be200740fa8d291bd2192468981471bda03cc6fa8df7045a37bc18d80d300ba38141b285c913b901be1a181dc803b19246898d291bd2051c6f681b11c064afc00e82ad1c0d00760fa831b1a5237a40d88e030c920ddc689400b803a37bc0f3806f0cbe4974113800503ea034c3248d1300ba04dc005876080df00746f786491a2600dc6948de903ea02f40a38ded06360d4c41d8af31bf500760fa8d291bd2192468981471bda0c6c00e865f06a637ec39580f31bea034c4458e051bfa15642e4865b081e4ea4703401d800a192468981f501a6017492e800b0ec204dc8dd82808017020c040885c800b34a46f481f50c92344c0028ce51be900160fa80d30c92344c02e8d291bd237e40d7800b24ea4a6c3b0865f017a0b146fd801d1be20c4c0028e0100de20ec579401d8c92344c00e803711a900766948de91bf206bc3248d1300ba07d4069800b0ec2197c00e81bd11ca37b412b831a801737e46948de903ea02dc00e8083010a002c6f98dff058637bc0f795d31bf60b1432f925d1ab2211c6f842c583ea1924689801d037a0d4c18d879885870ae432482010486020c1b28df284af192468981f501a635f403941f5858637f40fa825708f220cc7014257858637f40fa8d291bd206bc6fc81bd11d507d670082c5058637f438f81f51be20a543248d13172e095c6fd8039081222da12bc2571be6022c16282c31bfa01ac38f81f51be20a543248d13172e01740de838f09f249d40428dff08e603441588e0703ea23b227cc4f905860fcc6fe42579c020b141618dfd0e3e07d46f882950c92344c5cb805d037a020c0f5928924ea4b843aa929906a637ec1c784f90d6e4ea41f78dff1c0e033c2bc85c7248a095c2d28355212637e227cc6491a26380494c83531bf60b0c2078dfc86a700e4204887a858b380416188be826f00740de813710b10b0e0fa88fc853f017433a41f583ea0ad4703829f055b20fc6fe429f858a07d415a8e070e3e38041598df9055a37cc1488b970c92344c702840d058637bc35b829e858b07d415a8e070e3e38042e38467055a37cc04182b31bf20a440608069172e192468983f9058637bc0f6883f1bfa381416283771c050b163248d1300ba00740d98ac70ec200c4395871c8587020c02e803704d607a4039865f0cca) (ReplayFast.packedGroup 6 0x3a924efcb7516ba277c52e811b0c4a1b8c9a88ad893bf0d1422889de96432a0ca298b068efb149c3be929f239a16549bc48c780a64b923d9c9cd0e970d24495413f827e301a2b7c3f10ed646c42a0824b0a46163209fc74b027e309c614856f2a0e4bf209fcd7b0e962dbc24d852516020b9409f474b986a464c3d94325864a43ec6bd88c717fe2dac5fd874b1802126c57e82e526f51d2e30985a7107624240e3874b0f0928be15795c9224257fa463cc07064a43ec6bd88c722b6304a463cc23093633bc618852b118e3be448448c7883e2c823c2d101118e2262192c32517f915563088784864b304c5b78d7b231e46441929503181d0c966bd849b21c6159461d8527083e3da42f08a2f064a15548e65199883e3f628c8ccef21f5463e5b790fb1af6302c61a8bb50936463c618841f145e182429592ed2871463e98182b92c4a2c1a8c4c41f0756126c02d873d0e6e1dfc90e952726be135253ccafd28a629e28c1c02928d944862f8957909ba44828b7c6eb26be47428adc3ab19d144562d88908a1f72ff460b8c070756427460d50f98692255a874c3ab21393f868c7918909a63f82871c3ab2675027604e8458a1c302b49c0804f097d0ab6ac680ed05b103f621882ad01fa139a128c17d04a1436e27e85f50bde138c2c18f3ea1b30d8c2fd50bf85de0b9c094436380260d8a79fc4fd0c713a6e91f94bf0f1d395e1b485b30c753346a08938d247d231e29a95d8917734c483b941a8cb3196428e48ad867205c2128c03d04de07a404a92bd04a12286223844d1d3521f61ff903c908b080469c40c581f603120acc4d108750316268815880271ee40628012908317e425f48258c061eda063c0a903390316463831d104902de10f8d3880d745fc85f855b22d901a61a790d922f9019e2928e5680cb0e8488d4013904a019400993c92795019606280b71159004e66880c5016e004c26081e080273344009887d0982231c03388bb03a23cfc03280691a3a2114189913e802721f406380c5016e01a4033806526d60dd400984c7117621140f081d11a3a08241898f3e8027031c062936b06ea21f49b5806b00d2004c42088a106ae584403480672c51434e1e5911aa19b18242b492fca17714942b1853ea13b17fc9c546bd893e1af284cc5fb06765812249c4931bca4fa48cd509385c645fa847cc31253e27fa846c58b0b220ac4b024e0d855e3832249d4230926375a5becb7d16d6122c5ba4b7d890e12345be507d9a6249c4a3141ed8a6607b42a54e1988921e22453d0271ede051c6da441d914e1072549ca9302fa05ec76c4a93800a05e47204921811251e2479c8f315420e9454948a7914e05fc0bc8e18923b24544908571123941ee0bd800295972b2c5565073a096050c7955071a0e239ec0738e68a0e3036406d9108a0d71044a944e4784d6391a833c38f082202f41f750659d2246442259182a0bf039c82f4e2780fe021471344dd89ba11d4abc505f81ca40420aec51702b941362ff8601190540ae2308449091e4b0404c5019a36e12fa80ac4a7094a00ba806cb5917ee0d3c5d34ffd8c76144a7a0c391078e509421e449588ce171c24a4f31819a10ea0d7c4bd025906a679881a9034606bc7cd4f319e6206840d58f409e6357f47984ff586ca16323f6c7ed1b5123e623b95c08d83039c20388f882771b4c360813a9fbb022ca1d4929810247220aec46101ca05749754337837e0cdc34a4219843224a44a14e4fa0ca393c13690709f4b13c460f4f9f80420b527a5c1a703623d2a7cbc0650092588a7c8c20526fd3dce02683e08fa31f440024f6599c6158c66e4f5b8c76568c31e452981060a4c93a42e38a520b8a7acc08300fe39827a7c0dd01aa38f27a6ce01260e572a7a4c5db08b203b47a14f45a3de51ea7a1c459277a11523a4c1530e913cce1a489889e4f02f406681d89e47159c29291949df313b48e94ef192820d3c49c4ee384024dfa76fc6db0a353b6e9a0933e9dab054c3764ed38de2488499f4ed1a6a207e475446ed869e1bb47544ecb869e522a75bc11b1d6d3b26a02926724f12ddeab38b769d8f3e9472281791c593b0600a960a8d5b489428dc7590e06074428d92348c87190c356820a8a37478c28d4ebf82a614b275dc1b911c93a8e043828e92ff0d5491447d98fb225fc08b8aa892a7008c094492782a6060e08f8182843324a4493420f841e086401749299d4624a44a94131a40a04c2494c35f12513ae61fc80729c27072c7094eb7a7624cfa759d6330232045c5534a4386ae0d545214eb1ab262992296c52d25513aa61a78ea49d470d541a7893a9d03045c6ce85eb152139c676d95b71e95399e73390150b8a4132733c5c90b864062728c695243205b244ec1cb1139392630685a32a31060e90b81829c6b0b740e7811f069e529a5f3ceff2036050c7b14999abea12fa14ec2a1053a425a4a7c94f17ce072c4cc4e33999e517c4d64e31aa720bda717c94503a2256a70fc36504520ad4a124e1da73a138a70bc1792ae10be69a082f8905b14bc2a58f8d2055206640c882c9c1f0d54adf4e0d8be617e46734e0b82124a8a703c10d02e538161af92369ab30a846ac44938802124a701c467262937de0148df6800706ac0014e0188d24f7a442c40d11091b4e23186d29bff00cc9da488b8316222a6fec07f2bed)) (q (ReplayFast.packedGroup 6 0x120431c4f69878215227add42504aa3d362d8843a9e0b27f427149019202153277cc5e5044200ba769c5310a662dda768c405080234ea765c5a909bd3aae4e485d29d5348b40104ea582ae15442a58e9987ae257274bd3a90ba53a06909953a9cf31b342ed4c45a702011c05580ad082e311400d89c893af174c4eb8f4892e357944b84e759bb23d0a726d41b08ea3772579caf32c1138d6ae4858e9be73e1cafc941a9bbb127cb0e4dd9817248ca6d7c49f0bf536569cf84169b271294253843d2b9e139a5bbc12716ed34a67b581471b6134466c985da99d301647824c3b8a26148261ad5e5082d2dde091802e8e0b4ab438292c885030a5c1404b5d839653b226bc35f2b3e13c40a984d6961b4d7460e4ae9982613c460a48bf91621bb4276815128351e4616087908f0b03d489747438e862ba43a188bf16b91d0e5bb834f2ace2c321bbc09306ed1ab62d387851075028605087430d5a305a09fc34f027d1ab65d7861309861ab460a4c298a0e518c0df941a8a17142c4724c2588323762611c32509fa3e7a3a1cc170c36307226dc74309b53086126890a945f0744a5a4785945e1e12607d2390c75302e1a781828f5f09343d74c0982221c740174a3b94760db25ffc2cb05a203425fdc0bb056a53325e4d20f0c7d2ee679385b8976f134c7a64447976e2ee422484471ce92ee689a844d1cf12ede73d9149089644da5d8c293212d05d6ac281750a0618f2562c63d158a18ea356c5ff0d592dceaf983dc96e30b7c765413791ca04dc31e4b21848a2c0c1204511848a14441204b0381e201ea56cd64b12f52b061558d94950f04644ab40a18142301a53cc0ed015528e619887848027004c80c49ff80263f72490c013124127f6009901493f3004c6f949e780263d6a107c013041d277e0098d288d9b004c36649cd80262ee227cc01309f123f600988fc92f3004c74b46d180261b42455c0131155257e00995d284af004c12b495d80263aaa4acc0131c99251600995a28e4b004c392493f8026560a495c0132aad249e0099500923b004c560490180264e123c0c0130f01206e00991fe8f67004c87247ad8026482a38dc0130e351d2e0098ddc8df7004c74c43e780260f9a2f6c01323cd034600980d0805f004c01745e9802646da2a0c5a704b617b2050c0a10a8217a2050c0a10e961ecc1a087ad0df627ec53e81cb12f11ece3a587ad0df629e41d581191f9d1eb6050877d8686255a3a5d44f0bd11bee2f4944f164117b63c286388bd317b42f486fb12c63a0454446fb947229f22f6c343014117a619f80a08a83513c533945315d10cce27e8f348143028419984c909fa15022b7c4fd2bba1bec27341f983f24e82199cd7b182e540c60e43298b4e4ccc31c85f10bde13948318898864b169c27e8f3f21b64ccc2f8889920c65772166c1cf1ab5060e0e5811727b905761608332827f093419340a1980e35ec266815d014215bc166813f176225646108a7f1c6a2c0a09fcd7b093604fc5da8a6715d2251408f82df0a4a18440a98ed306524d0c90d413f893635ec19285e902a6060c292813e8307054c5828a47039e060a2f4c9150e9624aa192c95d1506507c58381531da10b365b98b71127e297424d811f0a4a2f2456c413f85ca18442f68ea8814305742668613064a04fc3f2856f06961504009934f0a060b342eb85a7014239322b7d44f0999150630994631d7614820aec13f1af60d1c1a485410ade057424d85e91f22126c4e6874b85be4dc22f4ca4719de0b949bd8ab08adf2ed45418b0705be0d3c677908e8a832dcc5b88a5d09361ec4292864f15b10be624d811b05f250c2228c5f30bee0ba441d86cb11310cae13391ab055e18ea0aeca7f1f2227f209fc13f1af605746048b6d181a302c5d6944f14f60cac4aa834913f20b04102855515fd0cae0a987b125264efc57f415d827e35ec0ae936b0656513c2288c271d6e2a1a228cd7b289e11442a08bb114fe0b7cadd895916060d241a794e713fa1b6c1608d108a8315041a4856f1d6e299a2b7cce90a7a4dfc4da914b069e291a2a0c49b19d214f49bf891d0e96291a228cc231d6e2a0a195cb7109361e7439f831d286229720aec13f064a35ec4ef8541065605746118c27176229fc22889fc8aab0d3c87a4451840a1bac3cb91c50b2a15bc612415d82ba30cc50085cd150d057624d8555088a17a40ae84508bd3279c53385cd840a3192228c451136a514c3cb876b148e1ecc10290468aab2ed44ff8a8322de1bac16f87b108321654949921f069a423c2f489f6865735ec2a08349065629fca57895886570d246bd854106562edc543855512c10cae6bd85410692126c19585cd0e97054c3d88daf25262fea2e6d45312290cae2228d7b0e9605760a9849b0f2e1ec46d78657243a4a4c27687ad1212518c2ca834d267a1734adf832b0526299c40d815d245115560e589268a830d142a08c27176227f4581834f2295150624d8c0f0a822edc58482e5068e25840a98ea90de214942aa45418a82126c3d8929317fe150424d83470f624a4c1728901128a1bac8b7877d22fa165420c895f0bd3092c2c7454189361e5c3d8876b0cae4a4c61481531b5e13b448494630b2a0d342e68329065617a42a0826b139930a61a3892a981f30cc5da845113fd30061a7922a97ff054c6d78bfba686) (q (ReplayFast.packedGroup 6 0x36942f4507f929a406a685c8190aca202a5bdc3632a892c26284836f0f72202c5bd912f1a16457c83f853d1611143e1b790ed0a1d4a261fd9160a3eb10041fe915c977748ac8984b838196484c40946818d022de65c19542961f0dbc944453f90324a148fa85250a7e3c8c1d48b79161e0d3c5dd52d78b6a1ee4965c80b25830b8c8984db3888e21c662b896e90cb4794123450fa626030c05f81dd0a1e08246d9933910ca4b5c43852bfa6263522807c36f03ba25345a88819201e40c2957d2af10314af694288a698af2dfc58c8c570d322f02957d28523ed26fe89789bf22594a6e3a18819250a336a946c36f03ba4a22945c0cf1fb940be0ee902ea5131d0c1044cc985ce24ac4238cc8a50b159c40c527b8bfe4a2a71ac3ef27521adc0678e34a05f57b4717902ea4d755642c54c5d80563172933c5091b6626fc4535213819602e416c505785b258e2816c6bf047d403e80785c92059164e1fa95810b253dfe21c8ddc99b717fc3cb876b208d33262fb8c3d125515a62b49056937f26fc9094c8184be0072630c59d06e1317621c8ea098b314d491a91f90b7930f6217859098730b94193c24d0b460c9a618c5ff0c0232025cec415048d2e6662c84e496132c2466e49bf9732158c4df8cac9733158c64e4b7baaee32da5b5d4bf19552c567bf83fb1f092bf66188c39251a30f2057c425015d14b61d58c0516d614b457e4a0796f62c5462e8a0726ea31823f6c7ed1ec52d465a88a34968b2d145cc8cc7145a4d8c6644b51973a2d42669c3a70752280a500ca0118712e7666d8c81173a334a75fd34f06c52c264d28cbf173e3afc5a94b0596122c1457e4f17897a56ca693cd3f1bca349c6af8d2b1bbe001e07c80069d5f134c6ef4e71a096100c81f4da79ce2052475743ff9b4e499c1ff840922cd369e8ae8db9080645626a8d26b1aa1367e26f8d428fe31fa43f88f169b0336046d3826b1b3d49469288454a4f300ac1ef5275ab6e3542935cf8f08123dfa933cdbb07f636fa92fc6151155164e35b8592960b122c582523ba476361a92cc1451ecd494635b849297fb111c5fe524f93b64bd406a8e7aa48b49142ac855b228d491685485572165164e8f48592a47742a420190ac803b00742c652398562097a91ac58d0b1e02341b14fa58c6a18527b6c05707bd04ee136813a985b44b47b68313215d304e015801b02552ba605d80cb03b529c613d8a7092c3368c8fc897a8fb72ba46098fa5185d135e61684d712c100d601a80330009124e3ed8492a467377c6af84d31931486e201940b1e3d4396872921aa46302f403d522ba842306a90dcdb522a2100c8a25213a426328290cc38923d2242290bd2711a6218f2620cb87049a2842613cca3039a26225bac24d142d135e5ba8c411612135c6135213a98e32d2500cc41181a2c245ba93751401483e15585b8a417451c859855b22ad480e9468c8aa38b43948e2468b8d16053a2f3c6010f2e1dac1d4853f0bce19528ccc49f23320e442744e1781422a2a2eec5dd25f9383e7078e17236547fe15a863aa3df4ab457051eb85d60ba42a783c107aa00ba8f3cdcb0bf5478ea8f8bc49a2334442f651d789c2070492c5199893e55a4a0d501d8756466263ec201022640724f7c1cd13dd310e621848b18f9335e1e1892a979747b40104b6189de3522592c1250242257256ecb2515ba54cc59449e999a64ff466b46f393d22f2c3798b6090c713bc93780290196218a8eac9030e3530460508c10a3a7087c39d40c7a4de41dc2cf80b9036e031a8e6d26f1a6206dc29051c98a56193a8b9c1b50d993d5e1e885509da73d5c46f8ed320392f961c48520929b25340e594c917c91256073849491a30094468499781ca265a6e5c5f31b9522b60df88aca19f0aa48ef4df7805637da61bc0a1186d3da62988f689c4f0204713504d8bfa4132706c3351c19351e2509172830f180c0c348b7806e22da325c0610c9519d602e90ce8bbb177433a49dd835a575a1f4c03d07d10e060f3838091fb0ae44ee48d1803223f2071c0e311a1043e0d3810e8dab038c36a4007835a001a327c6030c9d265e0d38d46929b25340e88996a38b44ec8a283fb22a13aee0e593829c9b377421e80cd026639326e5c5f91b9657725e7c0cd1be5249e2fc84a30942249c1884b7987520e9c5bc4a158d9a17623a2ca151649182e2fc917305d22ddc38e892a8bc717f491287a10e8a4bf42f1860b1652367449d4b8d89fa56845c4cebb0c7928666458b8d179e500450c432d85ca0cb250acc87191e28541618b88a3830b6440950578aca336a144c28920ad46ee1e5850ca36f00ac21e43b580221c541da51ab839a14728c9c3cb28d546461e58550a31f0f1422e517da25644a48968fcd000e39ca8b7c5f50bee17bc088915b838a070c31e4f939b52406c0a48efe9d6b0c7c4094e1b8a0e0b520b2c2ef06d6059419e44eb894e141c0b384ea88b73ad470d845b1f2525c61e2897125fd44d612482470b6e0ad42ea4bc3879a0eec4954b8197860d3c5c044ff89fe1b32880c055005d438e04990e2a1f7047c2b04e1d8bde387287ac6ef0e1601a26e5c4fd066e18f23edc7db1b964f9c6e350e5aab636c42029140a1c70464002508faa623be280cd5f307b540560968004973b4dd45ce4e1d8bea13f470e8f3e9fbb02f416c44819392) (ReplayFast.packedGroup 6 0x439495291a12bce02e40888d8308b1030e0098b770986030a1ffc4b507fe30c2296d08d190210ac218852c87ff007425a83ff25860d1c26188ef98263db22c9d2c3068a0cfc261859307b10ffe25a83ff186115ce49282a687ff007425a833f06de0d141a384c30c560ffc2b9929100921484095807b020a5874a8945738d6e30f21ffc62b06de0ffa25ac33f06de12d42b992d690b30f5c66b45739a7215cc1a2833f07b221ac188859397363db22b9c86b097a0c4225ac33f06de0d1442c84b50f7216d4171880b1a1a458c2b98a1304ca43c450c955f074a164c8b6953f1782319ca888b188b270fec8bc44b590b20d1419f8c3710d60c4425a8e35005a164a435c345067e17dc1748c810176563447d8ff5048112d61b78113096a30f242cc33f06de0d144208127024621643dc80c30b6a202c2b9895d0a9d21664208123024e0d145908365246a304403d8ac08b770e4432d87a30885030e3dc80c1018616ea420c84106211d9649384be8493294c124452d8196240c61d44d798be269466c8a3717e2072c1608858886710cc1af835716bd10ce56d835515d5007619f836f068a0d1c00e8201061e084410f821d08664d3c26b82650eca14b443589e911de2fb437949e986de21ac2da89e891df14b43cb86f30ed60ea4a258a008ecb004c1d0862b0ec91e162da8bba8ecb0dbc0ee907f06de33d428cc7970ed639ba26bc433003a0c0c10e821f04220d141a3833f0a32135c241853f87be17bc42344d7840214fc6bd8b070f2e1dac904944b09ad14fe100852d0b260dbc61e452d8e86206434083a9255d146619f8345003a0844219821d043e0d1c972862b0f0a14640ee86230bde320405d80cb234249bc9334519886239d479a4433803a087c1088201067e0dbc1a2851904ca16d494d843307b22c143b28b51160e2d14508848d140e0e948ae4433867e0d1c1a2801d0402087c28c830f0422087494d852d1d820f74afa85e908660dbc4df452d8b6a1ee425f80130be2188c4774519868a007410f8347043a08441878201067e0dbc1df8b770a7e2c143d89225237a1d642c98c3d170e2c1c57f86230be217bc640851917da032c5cc81510a59164e71a85350b252dde97284be877f0f74afa893f0a6a30ca00ecb77269e007418885f723d60efc00e831116ee4d3c30585b50be60cfc3dc836f0c32188c2b943bf803a0c4417485f716ee4d3c1a28347067e33241df823f847e32042c6958d20590efe952804d08b900762648b77067e0dbc1a283471da6049c09181dd0b3e00741df8c7f04110efe952807b0f6a116405c80bd1bb20efc25d813324fd31fe3a1859f03ba4af200ecb2106ca0072621c80b0ae5007675f9235056a0072529ca5308b92dde2678c3116ee13221ffc3ff07ea0fcc06780bd005a415a5bbcb770b6a0cfc1b78c7f177631fc1a3833f06de3c5c642802d188532161a38f1718fe049c19f836f187a0a9c91883f498ff0cfc3154b77899e2ddc618d2b906212c162ff8b0518612dde264833f068e0d1426792c30c560dbc09381dd0b3e02b45bb89fb0412318e03d80f120e92dde5bb802d21e6310e1f98c3c96ef048c09385851b4a164c6408b770176033c7bf807b1b3e0ffa2c2c3630b0a022c91a4bcf823a57845e79442970f2c341ec8c3c8f0b0dbc3c24b7f970e2dfa620cc41082e4784b0b4c419b4647e4a1e46d78dae3d8c7e680fb22f92ed63dc836f259523ee6029553048108fe6088c0520ae0ad411f45e19016310c96085e119c123d631582088b7716ec47744a582c6129421c84e891df022c1b788ef101a21b447d88f5101641225c3cbc11632282ca008c6296eb45fc8b684051b892d3eaa78ba893d32d4491287c313d244c256ed11d0d1d28666448b75171527a62cb8bef13d22d3a508cb87190a31fc8248a108e8b2ed42d1949a8de731043cb92250c4a1dfc3e186f50de61d1450c931715b931662ac8557216d30f661e91f522b2101c8b34c3da2d64a248bb4c37843e0b225f6c7971f9e19543b59390973714d4423c84718792d365cd8bed069e2d32619cd43019e3202608c0bb017a16f22c2c5b506c616140608c58981b14d49354c0585560b62560cac10b7a3f744094a1994322ca2435c5ff180918ae435862a862f183c31683170f8921ae435835f2a922d8a5dacc8f0b2e322a3eac7d5081a4f446ea4b07986630dc583951117692bfe6bd8c0d18222eb4a888afe8f53370c8bb840322d5186640c86810e864a142f3457381ea424a25ac81910161a042b983a9096a1cf439f876b0f523b5c30c4c87a51e4bcc6414c438f72202c7504c41a406321a617cb9f19b22fc4a998cdc980b18046808c4118fd2bf617482a68ecb16d41ec8c0524562bf48b194350ac61d92602c5ff0f6e1da4a334b058c02310c68445198a1214643ed9175246e2c12153c249054e091229fc53f0e85146626b8c2f0fb614646024ea1973e2d4c66a82e51d414bce1d283a918bd4a3e1d383a918913a865cf929f146d10ce6a38c5d1d4210cca21437f8f72202c8268cb7244a546c94792c10e0613b42ca85d90a420ae40e4837f17b54b06a8d83709ecb1ee42da92c08ad315a47b252f1903227544054cf583ba33d24dfc509137d4bbe40c852524f6158c86852ed839a072c5f54cf58bfe253467a52eb819602e482b52e58bea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14b69d5845c87933c4c7bb814320610dfe51b837f29b22fc21dcc803028a20421bfccd922962fc211fc5ff29d907ce6d392751a7d030e8f485d280ef1b4450a401d803a0cfc1b78345068e01dc1bf84b5047e030c2ed83c90772174c96982d71e86023449583110b6e14b4315858481870dfc03b801d068a0d1c0f9828b018615ca29fc7df08b107ce00e8077096a08fc1bf833f06de0d1c6a381f309860a2c74b91350ae64aec31581dd17ce41dc69888bb1c72439481741f386fe007403b84b5047e0f4c6a38345068e4d3c30a8927125617ec18881f30a72174c2c18f48896b087c2a585f7062108fe25a834706fe01dc29f931f047e131c0ee84ef082a352211fc37f0a7e4c7c25a8077047e10542b98211043a0c0c30a8c40847f14fc826837f263e00741a2833f0ada3dcc2e9802d072230342ca823e8adb0d1c0ee837f00ee4afc2b982110ad915ce57e83108a7f12d41bf8415096a131403b8347098214fc0ee833f06de3e4a25ac37f003a0a2c25a83d92172087c15344b5803a0dfc145834700ee12d4afa8573098613bc0ee8d488ae70dfc00e84b51d820a2c87982a72bea15b6181925e896b087c40e84b48a7f0cfc3dc880a879b22ac188437f80ee00741a2833f06fe0f3431185f30622174c296944c8977176c22e82d7254a4aec0528019054d0f361a3833f06de0d1400e850d06fe0f3425d85db0ba614b420b82330a7e44ba296d5e5139211ec016839b24d64b7225dc2190d02046429643cd86fe13141e6437f803a143403b833f06fe188c2f885f3097e0c4426486190b260ffe11c85da86ff0cfc1a38345079a2c341bf845d254a49421bfcb0d06fe0dbc1ff91250ada321a1ffcb0d06fe0dbc8b08b0d0bc6321a1bfd2850d0220641d4837e879b01dc19f836f068e1d943dc8089010e02d405f880b0fd6076471c4077861e01dc2b983cd0bca0efa1e6c34700ee0c3c2b983cd00ee00742b983ff07420cfc1b7882b097610442ed82330b0b584489744bb80ee15cc1ff84bb061e0914153861503ed15ce03b8057061e00741a384b5097a23ba287d0f3054d12d62f2950500f60a9a1bfc80b0ca2206203bc30f003a0cfc2a884b50a1e01dc263837e8a7f0dbcb084077803a14fc02480768a7f0c3c1a384b50ae5143e1a384b5124a0c3c00e833f09920a9c2a8836f08264b4c114862b225e414c0ee894d2002156c81444b5861e007409384b50982130c30a9505164201ec15384b903ed12d6187801d0aa20d141a3833f0a1e14fc26284b48a7f00741879505068e049c091833f00f60a9c01684ef07e6124c946450f868e049c1a2801d061e54140528123060a0cfc28784c50c560dbc25c8b7b02ae44ba287cb2100f60d9428782a7246a273401685a90d6e1174249843b11764a3225ac7b906de202c67a8b091bba1064a7285e08187087c10e83d907be0e447a44077aa0a01ea00ec01d067e0dbc06184c725ae007403b80c3082a131c1a2833f016e12d400e853f068e01dc1e685848a7f007426080c380ee00741a283470186105429f83ff898a0d1c18783cd924a0efa061c0c309950efe20a82a6818701dc1d0801d067e0dbc1e5882b1eca0cfc1a3834500ee0e8400e83cb105607741b780c317ce4c4c9378bc30196484c18885b71739030e03b801d079a0c1409184bb077d01de00e833f06de0d141a3850d07fe131c26280c300ee0804187862b19ea14fc952823908ba403c379879717da0eac3b5944b189d14fe0ee8b8324de352203bc345003a1434061833f07fe131431185f30be20d1c263836f0622304c49282a7254a01dc22e812b0c5626fcb0a922d2c39030e1ff801d098a188c2f785f3068e131c1a281dd0a1a0cfc1b7853f00f2030c100830f04223204065926f25de2f9a061c0c30622249447d453f9582163435f886504890ffe1ff85b5067e2ed21ffc50d067e0ffc100830f0a7e413491287c30f2e1dac3dc8c2f289632ca25ac201061e4bc425a43ff8b0a0ffc00e850d067e130482681130a5a1ee465987bf196d164e8e6836f0fd90ffe19f836f07fe4b5a11fc7b91016489431287c30dea498c11f43ff87fe14fc265458590d60c4229fc841097e084410e92e487ff0ffc265452d8d02342c2ee880a8187030c2c686bf04810ffe1828127024612e41dfc6150bf614dc2c2423f8f7229043dc8ce117522fe4a008b5a8187563416c401d867e0dbc00e80c30e8608fc1ff87850b264b0c1a2833f09860f642968311043a0efa296c345068e0cfc2fc85f30bee0ba4296423f867e030c1a283ff047e0c3c108874306de1e1429f91a10c4602ec2f78c808a7f1d0c25ac36f0fda2e0c937423f81860cfc3a1836f0f0a0cfc061874306de0d141a3823f2bce12d418885f705d232044818be6896b4a944fd804918c508fe00e83ff0986030c1a28347067e12d418885f705d208fa25ac9250b3e4bac09984b5124a2c3c28f890309ca17d464044b58b3e304c3a1836f04124a9c793845d08762ff21ffcb0d01870cfc1a2834707fe0c3c10f821d018612d41ec83df00560e44315836f09de1fb49528458896b0cfc1a3801d0c560dbc61e848387121e8c1fa43bf890614fc1ec40c387fe087c00e833f0186130c2da87b906de310a061c01d07fe0c3c19f83450422087406195290606087c1a383bf25ca130c30a852d0b0a) (ReplayFast.packedGroup 6 0xb0c3aa82290bde485c18e833f10b2152c2a884cb0bde17dc2fa8e1d0f6a0444487828b03e6055c39284cc85171054145490f9712140c0ec80b513bd21662a585ef0bee17d42a8881d23220a2c26782431c3a0b5c3da811112ba3a9405f81d903e50abe185831d0f720abc2ee892b209a24ec42c833f121d241e48689a9237e269242cc33f0f720c7465985dd055e24ac3dc831d1276413448388592b420b0a495c31d055e132c157892a927727d44a88bc121c62f32495c2c3043e15441d087b9063a152c70e8c7326021952157c30b055d243e4158cb28bc307742f04699934a2fc45a98cbf0d322e7a42cc86d108f17fc40c857383962622157c2c3108e15cc157833f10b2235e7c384fd0982235a42cc2c30ae6211c157833f0f720c7442c88fb09820282483c1c9103115ce423857291df07cc450ccb31007158c6554573863a1ee42ee880319660c743dc85730ac62fc44778a3690070774450880318ce28fc4d68e3301263912450c1dd0bfe253467c42af908e0b0c157833f0ac90abe423831d055e130407a42af863a1ee465988470bba0abc42c45dd927a29e495280ab015a090c05d801904510abe2ff82c30f720c7419f88a1055e1ed421a89f512a22f045f18b6902a6024c71644358bba489440c834d0f1e0de49ad42af8be217bc15784bf098216441ee843509bd228648386410a6e4a5c24c91210b1616542ff88a115f22da43db86110a4a520a450c5ff27161bac99e88a11415241e2f885ef055e12fc26095f521e624fc12f85b30b15216618e87b917e20cfc43648478586087c69c8551067e211c2f9890710b1211e10f855107960f5c1e1833f1a720b0c18e85e50a9617d42f79217099e38744238111005e241e0608843181d23ee2ff86250f2e1bd43b58f2316fd15a65fb856917e123be2fe94d48f7f4b6c3df48d7979e0b5245fd1cb249618ea436c9a5039621b243ecc5f197e2e7c5a98cd5213628da436ccbf134a2e7c76a8b5290d70db46074865837218f2423c171036a070429045e18bc227d22eed14b0bba48a2401cbdb0c4a1c2c4018a2490670f0c61b464184be1b2c06580cf0b661902415c5fd103119067fe86408ddb26b45d386ed17ed206631292290e1650444f1834f13b120463f5886d10a2224c34c88d68bc325445e085e106ed20264fa89e313b2243434c8a2a900717f4a0847dfa13a28da376cb590d32330a157c01b0bde1bb43e68d1f0b1a0abc31f47cd803600642d985b104be10ec2c845358b1a163c29a843a8f7f4a8c31e47b582e206fc0e0863c855f1b2c157836d005a3cc20afc50702bd1eae6f086388f47216c7668d67028a3cf23ccd2270d991d963e88edc8ddb18ccaec858a8d5b0e941d489688c3f0d8c423802e8bc7178c6d24439805e10e44e644378eaa469a194c5a725f6049c09183630b160ca421b8507142909263da824885fb074417e4619a1da1862304c59d247d178e2fa95508acb03f42b2432785864bec19485070a0a0c9a2b2c4fd093e317427284c10aca0c34ad045659f0e37cc87983dd0196484c1148ce88667169c356863881fb13f486d833301fa4caa1beccef05850c9e366930285fb072c48342c38bc6007418e833f0586159410f8d390f72202c2a585230bca15441b78265068e275c9c0860905fa29044d7955f18d2024c72f42fd85fa0c9c49c8b5703963922193c61f05ca0df419389a88c3f27641be890c85fb2b9c4a08b4f05f918263dc880b13ea2fd457c8bf918722da22fec1d1039626722f1d45b0585159600e833f0aca0c74405861b10311596161945b0aca007418e8cb7068e178c00e831d0aca17f45a98697127117f62f1801d067e15942fe437d83960df4376870302a61bbc8e7960f143222fc64c45fd863a17f4304890d0eca2692304c1cb06fa2dac38145fd973e1a5c4a045658586516c1a385e3067e17f42b28b551276384c30f45658c121e642b2890f0c3e27543d090f50f5515962b288328f33269c0e5913e8c132e844a185650f3117f616185e30c1217f43e694f106e1178e00e831d17b6178c5f9896b15f5178e3d185e315e91e8e161833f0f4617f42e985952c591e8e2f18b668d772d3435d88088ecb14942ff860f244a18941b886e70e061bd4abd80690ec91e4607d89dc8f0b07446c547658ab249ea379d6031a7d19662ff933a8c330d8c6d745e1a5da25422b6cd6d27e6102443e437f83a21962161c01d063a1ee4659861906fe007418e833f0ada46ec1a285e10f720b8c40582c30de60b049db947a8adb0d1c2b646f393b2285c30786518c020dc22b6c01d063a186419f83450f72202c2f082c328f61f2c385865106f615ac160856c85871ee45fa8af90586166430794588ca32c2c75d89628c3302dc1bf456d921a16742b6459386ae0dc22b6c56d0b2627622b6c3570ad9164e0e58cd08ad32fd48df89f486ff007418e833f0ad20d142c98cd919c617fc1bf45939016186466e8593148118661bf85ff185e2e7c51b8bf10f221f2a2b4c609003a0c7486685691952178e2b28aa286ff202c1bf92250f6e189430686e70e061f0c3b486f506e251ec51f8bf716b22e9cabd80690ab2411a2b4c56925f90b0e3dc8bf515f227d41618b688bc31ee45208ba919c62fe45ad955f0f9d17760e5890c8b2753ac5fc45738bfe32aa2b6c1cb1e89)) (q (ReplayFast.packedGroup 6 0x474c0a9ced30999049ead885b8806b02d403d401da1ca0282009c347067e00d4009801c823b17fc93b40f78b4e1eac41d40b788ee18e2056d401172901c6246848912cd004ea2780f70996004c07b81dd0f72044c2678071068a31141034071815a1ee407b84cf23760d1403885688027513c00980ad01ee132c3dc803521da3e1c05b83a12332133c1008211043e087426d83bb005e176c0b3879881ef004c0568172802703dc009803526d61ee4089834517b6586c145880881ef03dca2787b9131231cc9808d9c81ef00d4009936b006a0d140ee87b917b628944c485fd18a2024c05b893d1c6d02de18882e910820efc26740719956211c6594013806a4dac3dc8013016e01c4089834519562f6c40482af10e101c63dc80b7002602b41a2807119661334622815280e32f6c639904d120e1e7403881cb02321a844bb40138026044c05b84c101421ee4261834517b6202434c8871074e03dc1008e6f0eda1a844c481cb27a503de3dc8013022602dc01a84c3015a0bac1a286990982028443883a710122f6cb0d8127023a1f9421f80f7252212f417f40f78986130407b80a0823b130405084c301ee4a4403d852105ae18cc2eb40f7822621c434c84c103d63c9c21f850f1b65004e26087b9068a00d42618bdb01ee24f400985f31c0e485c1288d490472468405d80b906da2f9c3fb8ef0802703dc10e8211016e00d426180ad05d60d141ff811d097e004c2f88251257d047601a83ff04221ee4afa8ec1079a13bc6a4811d0742561c10089030b6e174c7d2887d0bfe146207bc035062221042f982e901ed0bae1a284c3016e1ee405684c1014203d447d84d682470c4442085f305d20efc07bc3770a2102de1a280ad016e00d425a81130f724b0c5ed85450f3a1ec439f92930ade4c0425983a10a1902de10f92c3006a1ee425a854b103a048c465895c815b02dc01a80ad060e0ba41758303065102b618180b7015a372ca2784ca815b02dc17485f3006a0d1432083030bee1ee42c687cd015a4dac07b8c72860702dc17485f3006a0c9c8768303060a21041bb8bc30a210c9e01a936b016e0c143dc80b705d217dc2f985f9006a0d142288641064e0d8c100880286c742342c688410b62137a193c8331eb502de01a936b064e02dc43187b902261772194c12b00920a9a193c363068a1ee405b83270226586c09181270c32184c194856503ba081e2f08a251312081c6284327816e0d8c01a831126d63e1c24f8c5d043a0f7420a961703ba1ee419388bb11dd0d8e4318363016e00d408987b926d641346558c7310e21e7498083ab293d0d8e4318127024610dc30984b9098617ec1b180bf108653a221bc0b710c60d144088201086e1ee408988092c3622a426088a0915303d405084d7250221c2408ccef0f72218c0898811068a202405b961b1142048c0938363006a22a426082a7164203d41198365037922a601688a906ca130459048a9a46a3d342c848a185161782431c0350622087c10087b926d633bc401ccb31006218a21bc333086e042a431c7b919b632aa42cc34f06fd20669148819201921569438fa08faf285c624809312f919d669888e48c6b388c75e8004806b0d1c01a45dd9956314442a8c728adf2c9c6448a1728022e2a2a2c60118e5136e65588a123ed0e8e9d993c286ef08a468d91fe806b0d14185803485ff26240e5952320690abe6399301075626240e59222851721c40ee8989040f17f41bb41eb874e26240e58093097a38ea01ac33f0f720c7415785dd058600d40a984cb064a05cead084fd1e4e364c2b784e3236e573a0a9ccef00e203dc4be40719276072c0388cb118f2285c6248b8b2a16107c0a9809309b5042e2f7889881ef2624038c119000a20240498c56806b1ee418e8859055e17042ee807106fa077465585ff021641dc4318d3124e249bc27793131bfa032c066819f005200ac07b8bdb04520fdc2fe8c511312116c3618e3911aa05cc100823b046e34ac454803524da1edc3b48207074e0e8c973867503d62a52103c55b0a8905ce00b80290f7232ac0ee841d002657d420a8a251a56024c1038e451c822b94721410b8f720c7442c807119560abc2ee8173047607745ed85fd18a2042c4c4417386fa0b0c0b990ed0bb6489c36694431c3505ce3dc831d17b6262462885fd03ba0b0c0b984bf0be21ed4512841d0126391429e8e3a82e71ee418e8bdb131231442fe81dd099e1054085ca250126001468b81451c1101c642c807109de042c260899880e31ee418e8859055e0df416188d717b617740388211043a08ec26080a105fe07cc0ab8013090657d40b9828a85ff0b0c42c82af06fa235c3dc831d17b601c411d84c10142561c17f822d046e0844793944307ea124c76095f50fae22ac2ec86350ace21f23ebc23b05860c743dc80a12bea05cc28f86f32aba48cc0a2921b1f1d01c642c82af06fa0b0c18e87b900e10a2e3eb81cb0d8610045498fa284a3147c5c440718bba1d5426080a1018601c4128828b0faf159c4d2428b898202840e5828b097e17c43da86c307fa1f5a145c28b2bea05cc36184051a55094640381f280e3030c05082631e4e243ca2185f1097e1a4c28f8ec121e657d42ed87ad045205cc43e85670de655743d4923300e205147a98e151eba094479c48598616087c157854b0a66) (q (ReplayFast.packedGroup 6 0x14ac1628c1f0c062c043dc82dd183a174c2ca813f16de0d0c4ab95bb180e130c1668c148883306c2b789fb05821104580877d03961e2a220c56f13f613fc60c8b6f049a11022b7c56f06822dba2b7cb01069e060c87c44ff961a0b1460f84ff19de306a27fc65d182e13fc16086ee89ff197460b856f049609541628c1f0c2614bc69c911b0c46179458084ff12be503c11d9217194e54ec36d885b0f4d15be32e8c170ade1bbea9a89fa8adf13fc8d886c9242a329c58044ff8cba211460b444198360b043e842c5858a16542ce85d318350b1622082c50402197460b8d391832180c2b742c5858a2dbc30684ff126e0d5c58044ff84d613fa162c60d05be0d5438294ab0c5a1f0c3e586ef0e160b14aa392c912ae09ac1a489fa8e0b197460b85950b4630642979425049653dca56465d8a76028460f860d0cba2dbc5d788a9183621c410294ab29e21c12438c53b0142307c306865d16de2ebc4548c1b10e227ea454c3550c063182438c53b0142307c32e8b6f175e524c580859527f21f2c16290f88cbb14ec0508c1f175e21c45808357068227ec102865c90e314ec0508c1f175e306c2b1859d1d3613fe1a089fa89bb004c53e44418e3e2c0221dc2310bb500d600a8034858b1c2c37186f51c1d0a1e04694a5050e110421d80bd019a1412143c5db058a0a1c215887127b65294046908f05a61374009834a89bb0b14143842b10e24f6ca52808d29ba3be2253ce711ae90b162a5939d0ba50a1e253854b294a023414382c4894f52942fa852f245a1392162c4e5094e3be2143c4e109ba0b142e9939d050e37c404688710a920e4402c84ff038a22844ef8239046e23d2450c91d067913fe23a808d0d9910ae04685db0ba64b4c23b939d0a92152c26f805909fe1384215852089ff13fc272821313f921f68f285d490e333bca52843d245a11dc31f46758c2634c433a946284c70d0c131486d9d56105a431c013063d21861a19586908f0d0c0f7825f23ca3dd4ac3484183de004c1114833840a39ba415cad907dd19d60e186748a530364294481987f633aa073c0e7248e1ccc1348445008d20468c191f0901306e40dd94629007447460894890b791fde6d184808fbf147cae784e48fab10342008dba8fa32c048cb8b6e8f9b005c93c47ab8c2609423ccc0bb01720db4a7447918552487a376c6130dda21aa3b6ced91ae605147a347499c5e07340e58bb28e3b34ac2db84030d851bb60668503024d1a661fa83f3017a30aa1ccc39907e519061c491e90c7118664f881d11459182e0148017044517f62d2859d0fb1179e30195648bc3399c825904f0b8e405a2eec3cb05d61522093c127121116ee31a86c307f616de5498fa315264c2c761407192b601c44cd45b1a0e63e3a107c20f051d163629588608ae7179482e8f69005d15be295933480a301447af45698faa55722b2c26f21b915166f695290a9115063008603154914de74c82ea8a33072c4c145118c02180c54d450f8c02180c550450d927e1162282c6d10ba513eeaf1851c89b700143e882711dd90e66324839889af045c48644bb87522a3225ac3d90925126e24f8b9880ab015411144838b462ac2238c0cb019a16fa045c08b1d4510ae079892080ef07540eb819908b20234215807688a330d422a40a381465202227d2cf1bfd10fe24f843e816f13e405b443f8a0a569221bcd4d01a110d68b5855f21790ffe97b8f4283ff0bb40ff43cd875612ca1dfc49f1c3a479a1ddc013156d0df60098a4c86c7004c55941ff8a6e07fa1a3c2ab17f50ca60099268864f039446d40d78342035a18ec41f15610c462388790861f592c7fc430b927e3c12184c4770e950c1e06d902a860b4dcc22785952b850c0e29785911d96509217fc0150d990bae2fa8b25097d0ba608d8b848587192472642af896e5512145cc490126285a144c493082e028212dd18303ed092601280270a71087e066843c8217096c0858540843b16cc2d880d0842309340f5d29f26ee4cd20b9c0510511059e0b3897282e314ac3a44167893626020a9c5710bcd004e009831d26d60b0a009c33f002503062cb933480270d1c16183450182132c0608013024725c426740c1818205cc009934f02462e34ad085f11e4e176caee86cd02ce573a091c4bb0ba63d242d385ba81830d143dc8153055e1ee406081530516133a060c7b902a60abc0a98013098203042b2821c8183048c108801302e607ac060830f124e182c0b840c1816a03048d091c083d702e48d08b8282e3351c93781711811048e0b98123002612f412441538026474c10f815282e70d14184817303d6004c3dc84cb055e174c9a785a70b5a0ba45c695a10be2176c8b995dc85d34e6c26692a51e9216ec61a42afa09a2f6c2b9881883d707ac009830b12e2133c2e9837d055e13f4ad0941b036a46e2157c5ad1a8e110c7a441eb82e61ee40f5828b898232ac65985ff10562f6a0f5c013099e07ac07e821d89fa127c27d95a1120616e45e441eb899e120c0b980f501421ee45ed81eb0dda2024160830b1dfa08f437942079a0a18fa0f5c7b902e62f6c0098cb3022603d40f5823d242636f493781f283d7133c24180f5014207ac2f8886d0bfe10d20f5c113097e1c741d087df058207acaf391fb1ec2050c80b41eb84860d941608d812232100c89141738026) (ReplayFast.packedGroup 6 0x11343ab90a7212e0e44149843d0aee041c94192e125aa4e8c0d68f5520de3eb2083c26d0526018c12990a103ca41444af88690a5206b40d88fad020e3d52039c07f00c642b43a28073064e17846c380f10cfe427a039c495215a11943a285e11b0e03c484f82970526429484b80730e5e1cb4939866b0672572c8554339a15a034c05d85870eae501482881ef0f820c8c13483390f4e026a3abc445089a23e41c890a68bc301b40e480b90bc1125685988ab00fe018c85684650e8a034c14c84950e561d84494873983621ce233fc5c92161114e07680e9048d0d1e85690af08ca19fc1a390ab072e21c472980e901da361c84f8299052601cc85990970e5e23e494c84530ead21c685790ad08ca21c4339873500e622ae84f80f301e222a67ff88a91b0d21c6857867f068e42ac1cb80b510e2361c07880ef213e3ffc14c82932166425c47c8587088a4804a02940720a23b9cb0a81ef220121c6856846510e2427c0798fff11531c340a48ee690e31d14039872f10d34a646ff47a782f63eb2386c06d017221a21a3d0ad08ca02e4386872f0e5a4a64390866b0f4e427c07680f301e2394c7ff8449280e0d1a434d2531a391e9e3a290ad052e0a4c85290970f4e394c43490a71bfe419c6c34869a7f633ec26884d302ee22b47d647a781d203ac6c38fff0292347496c8ee68eaf0d4c853470d8e8a42b4069848f0892394c0768425213d19fe85690af08ca1d140048e5301d203b4075909f084a361c02e90ad08ca034c39589291a3a13d683b8fac80e71d1421290ac801342b485784650e8a034c03f80091eaa017c0d887610cfe1cac3ab848f088a112485591d909a213d2004d0ad215e11943a280d3017a02ec05a80091ffe03bc4dc8d87213e00cc03986670e6a109643490b0860f361c01990ad08ca1d14b1a400980fe42b485784650e8a02ec3d3870d021e017400080091b0e03c484f887121561124183842504d209c4136857720a21f0484b487180ba361c03c86b68f4f1d1485680d3017a1cac247844d0f4d216e02f8f548ddb3b9c37690aa8e8b42b405e87452162101c3d3c47f214d1d1685690a9080242c239ccfad20ee3d52376c17702f63eb408094168cab34740a492df1dcd0d1e1a38d1c8c23501c77345fd9ffe361c2f0cd1d02920d1e9298ee68637184c4848de10c75086630883570b3a24da0f0cd6924aa1b220c2c80903c1060e1a4801328b6086ca5181851a7251a42a88f570bde0e841ea83412a52178409686550c460d1c376836f0306306c2d290d11e1a3c4c2008f1083070dbc009812d0432060c18d856b0e850c6e78a8f0d0b8a48ac2028ef7047a34d20c1c56b150e2eb453d8b6d0e86060c4aa421986de04b410c85fd0c5645fa10cc36f1e5e3c4c2ce85970e8a0864558831b17491bb6376837701760b2ca6643478b6a0d1c37646559eae13322f0c21b29463d5c2644593a75e27f22a0c7b313fe3ff2060c52b018114463dc8bf516ae0d3c5d1443982d610e2270d3970c363aca26dc4db122a046453d44db950e045c4aa448389c2576221dc5f50bee04421f4c4bd2b2d0ee614a827100fe018c231924709120fa218ac31507722c547c743b987fa10047be43159f0a3e0c2038f7881571e9c21d885b0156004c32a82250a1e1e74912873f0dce1f0c26d856314aa29cc552920706ae48a42f594fd062902ae39c885b0f4e004c21d85e102ae08c411a822d044a02ac1dc8a7714b22aa453286110c0233fcabd43b9802610ec1168d390906216c30683b914aa29cc2a08592877308b411a823102ae1e9c2f0843b10b61ce405580131a7218342418a4d0a220dc4a888a5a8157179405585f705de2402055c2290176346c0098d390e760d941128341067a0d0c05590770aa21c9409683a102d6131c1dc8a9e8e73216c3d3801308761ce453a8ad515a251f4a888a5690b7004c39c8ab5098a178232acad30ac62b32287c5ff0a1d178639c823100261784544856b0bb62b422f0c2310026176c2f088a910b5178611682310f4e19542ed82350026179469c84c30b6a2ac41148d1b0176032c06781e107ea21c42f0856b14ce07445404655846208d41168655002622a442d88ab0baa0ad4114802d11a255b424948ab8026385c5338a83148e17542ca94c527f122a62b585631505216e56486f98ace0b1232ac22d0aa208b44688229056a08c42ea822d0f4e4d944688229056a033c68d80131a722ac4118823510b6152c29883ef10e219541a48341035e15ac9158743150e3c5232ac5f711a2346c11482b5017634e45588365044a22a437c834320ee06bc32a48a98ad62a2c4da8a5d0e864122438cad314aa29cc16285a306ae2dd232ac5f70742055c32a805312ba02940c981108cab216c1dcc6010caa48942f586e7077226c44e392071365216e552856b14f51e9e009831f045a1e9c309957f06ed1f46404932103b91e9e009843b155e158c5594765896e0f7a39cc0130e71136e5378a5127fa2b221dcc3b909b61d923c5c0192c191df60098ab48e73185c18f44a7894e1ce420284011ae51ce681e840d1add1c162e184908ddf1344284465da29a112473f425d840209722b7c2dd06ae522a27fc11b0a36137636d873928a90b1616284dc8883045c0e695a8858b2ebc162856f13f50b36126939923650b1627f8c190882)))) (q (q (ReplayFast.packedGroup 6 0xd1c38740e3a162000422280a904d2039c11c926501c6414484b83ab075a07a432140e7a162427c12085c901ce0a0c5d840e3847249948289097008a14f40f483b4818b0204858909f048217240738491052e0a4c39690a5212e496c0f7828326461b2a04dc101025204bc0bb81910956394c04bc44d19c9018e83b80091b0e167c698800109de005c03d84132152018c856846301ca42c41fc8029012a429c7d68ee701f205e40d090af0a2e03c4729809724e2429204bc08123ba495c84f9097054a09fcb22834304bd025620a804d164208e4a924073802604b201dc6671bfd002603681c902923b9c2cf8d1c800302e403980011ca603a42fe4001818a42bc0398fff215a145c232874501a601fc04a848f0e5a1cac398866b0d5200244cb8097000200f4019810f20a2361c11c909f0576026a004c03b1dce01cc7ff8009017205dc0bd8252812b42b42268095214d00ee85680c5215e01cc7ff851708ca1d14069803b02fe03c48538095299e025a04ac009215a02f4222844909be42aa039c0951dce03bc6c38073028a06947aa409580120314857888b1f5a06b4039809503e202e405d80bd0e36394c03f80ef1b0e00cc079909f215a031485784650e8a37fc9278661052e0a64149866b214a42cc84b8e0d066a097c2c382691c3242aa04ac0b9017602f438d8e5300fe03bc6c3803301e6427c85680c5215e11943a280d320a237fc92782710cc20a64149866b2166425c70c80990eae42aa004c0c500e617e426884e50172002472980e901d617f2004c073001205dc08680b902da0cec84b8083066e429414e80c5215e06cc04a8d8701de3ffc0bf80e31dcd025685680c5215e11943a2803313b5002685680c5215e01cc3a280d30206394c03f80091ffe03bc0798d87213e01740198107034a3d540e996071f5a0ce40d38095214a0a0433441d390d21a420d3c0ef1b0e01cc19b818b028a3b9a0d2c10917d1041e06290af035a1ce2004c1031ca642b406290af08ca01cc3a280d30a2e00248528e0b1eaa03c419390a681e31134a678cfa8013031485790ad0392040c7298073017200244cb8379213e03c468e81090279002606290af034e42b428b807f08ca1d1406986a50d56078c39a84f70f1a123c31386290b82112485994d32156161c14e80090ec2018c8544103a15a0314857846500e6034c07480ed01d6361c84f8fff00ba040c70590a506f20a5c4cb86a5125213d2081c0eb01d23472062c10703a6040c7ff8073017203a472980c502f605fc7d68ee70d2a038e02490be818b038c85390ad01d2394c22680f1213e074c03981031ffe06943a28cfb0cd219cc99387351c0642cc1738e0b066e36247aa80c51f590b9e078909f03a6040c7ff90a506f225220e9c0e3214e040c7ff8745215a05dc0e98fad020e03c4074909f1ca600fc2268cfb248219cc39a8e0321662d948528379052e21dc5d5879b08c60b1e20990a883a7041c0bb80e3214e01cc0818fff034a17dc2f98745215a034c05c80f101d2427c729803f089a33ec19c866f0ce219cc354864d0e6a380c8598b65214a0de414b81d3058e1214473885b0f3d038e03981031ffe06943a290ad01a610946c380f101d2013484f8e5300fe50dc20a90a900c6118c22782e7060e3b9c0ce803b0672025433480e30ec2429414c8b6521650b9e0818fff084a361c02680e91ca6113c20a80f100e61d142298e0b05ce3d52229d09f1ffe4c14852444f80e602e40bb817b02fe3eb477384f3097a51820d2c1a5034642947058f54884b01b4083c8a9020701cc2fb85f3017a02e40778d870206429c4738f55028a1a3c28f8ee7097a4dac2654103817202ec05e871b1ca603bc6c380b51036427c03985f70be617e44738f55028a147c77391fd0206041c134827104da414484b81f113f21b1412f84a510c1041e856844d020d0ce603985f70be617e405d826904da426484b42e780e60b9c07783271ffd0b9e03980b90176361c0a28ee70206015c25e812f05ce0db2193c1431dce0c1e009810307d1094e4478fac80e701cc85680d3060e42a403184630672394c12980f101de427c7ff8327214e113401f8425214a42c42e488190e5a1c84335844f248a13446c4442581de3ffc078909f00fe1d1485680d3052e069433f8732864f094c20a80f1213e1d1485690b10b92176c60d42538672394c85683072152118c03980bd017602d46c383271ffe206c84f82530672361c729874510d2111403983391ca642b422490ab089a429caf080b5017a02ec1938fff1036427c3a2872f084a122c3479303173a306a212d0ad060e42a4231874508490c9e0e48326889f034c05c9407012e380437643478e2e1b4a19cc07301d203ac19340e386f221d407143279ffe19546c34307860e114c7294307817a01cc8589437214e1d1485680d3089a0c1c84f80f301e2361c193833921665794a1e90ab0c661f8c2e091da8673119c38243279ffe1cb4335870d0c210c1e0399437214e42b485885c90712104c6c387e72bca42aa129c745215a034c8588dff0b9243f2039c073215a42bc28b8fff01de03cc12341078e8a113c3c44073a15e0d1c85484531ca601cc7ff80ef020e0c1c855410781de361c0198495215a11943a293ad01e6427c0778d8700fe018c85684650e8a034c05e80b9088a) (ReplayFast.packedGroup 6 0xe00185d28207176c098822b046e08342e992d30a3e07d43dc8223068607543a586fb220e11ec08142238bb604c4110807714e2516c009820d01e6174c96981f506963c9c4908257285622842a483bd198a1332106c5db0a3e04c49a7936f046e055c0468087011245548a8914d1fa6197426988a483eb07d42a486930a3e131c2ed80f325a6174c098807725d2503c9b58b4308e24b741ba80c303b211dc87281770686063c3a186d683eb04c42f7924d0c4504c603b81310bb603cc0fa8f2703b2202496e41f58262152c26385510d2637b41a187ab03e30dbc162862b0321078e0b4895883b714c42a7413190c6152c2a885330d260a9a03bc5db05a6078c07981310a5e5924009854920ba174c03b83c10a0a3d241a581b9036a076a0f1c52f02624114b2485210bb6004c169854920ba174c16b83c119de007c28283e71ae207047a4834b03b7161c45041318bb610ac79b85a90a5e152423f8d390b2209ec423823902e608ac8f282010b4e092c15c8013281e04c426384c1025a00040e98eb30ff61f6478787a10d8e09ca0e9cf0b0ab63c0a098c5a90a5e152423f90e50b4e34e442382010a5e152429d85c103a6185c261813109b6001478588371dc1074e69c852f0a920164b2484cd198a247415741b790fa50920b4c7b9119502760e981b70862178c623883f0b1e10e40b4809d0da106de0db833f004210a404692dd0a0e39e20e9c341036e10c4a2281fd03f6074c1ce81db1a96174a0edc1b7086253420e9c33f004106de22c834106860ffa0d6c6010c06292a0d3cabf07a2237c17541a59d6640520d0c119022e292a0cbd3ab2b5e06720c8c7a90faa459c2028dbe82f7013c0808191025105b62ed82390a9251341cd886c828317d42a384be825700b400d8222821f0b7c3ff4095a0ee34c404a410d8e96041e27e8f3f056e18f2081c80b0b09038e071800081d343548d7855f2335039e86b855b2339038eae8920a81af02fc0e0843b005d031620482c4814f1034162409b8b0e472a04cc0170682029204ad35709c9017613882990b8a37ba02bc049002604a201dc33f025900262e9801f26d6000e23e92dc800342b4000805700123ffc02e81d900ae000c01d93ab014e4a9426384c12946004c270812d1dcd00ee01d80091ffe06dc7aa80570006361c91d81451dce4a9c1a2812d00c71304162405d80ae00240ee8ffe80af000c00481991ffd00ee001803b08264eaa01dc00300123ffc02b8ee70282000c0048fff00ae3b9c9538269032a361c01d90a70072038402e80011eaa0fac85790b108ca06c40ec81b503723eb4852808100c6427c14b950880c709fc14e8ae480af00247ff80571b0d00ee00180091ffe000401d8ee700af05145a18f54807706540ec80cd08fd000e00190a7012a033423f8e5300123ffc04a81b51f5a06ec85790a9018a48ec0318f55013642ac00190a71b0e051477384bd00ae06e401d80bf0132033406d90b1248a065c8528fad025a04ac4928c13067e041493f83230aee1a9c84b40c580123ffc0018693214d026e2248bb6812b000c85380631eaa00247ff8001012a361c0a2849d1dcd025e1a181d880c700245a18ffe809703fc1f4403b8006429c0048fff0d26091a001c003080e42c2001ce53089a00fc1d08003009600ec031808d2156115c1c383b1002612ac0118015103e04bc08d8ee680c70ae46c3805d089a00fc06d80091ffe33f404c8353275a198433392990a2a19ac39a8cfb0f1212440bb82690b8219e4867819f214a233cae291c28077000c6c38e530e2a00ea025c0031b0e427c7298869089a19b4391872f0f125014701826904da4144859909703de37c41588261215615dc4cf40039ca6000c00a804b0092414477390b10a7a025c03182c6812f42c429e844d007e00247ff80012a4a026404d86b10e264fb404b83b68137113406d80091ffe19b43978cfb091e05dc0be851508e63eb2031c44d007e0e1407483b280070024858800100f6000c729823920a2018c7d6806d089a33f404d871327da0e14163409b8cda33ec0be92250d0e053a04cc46708ca42cc4a290ae80c742c40ab80091ffe00040da806308be119c5ff86cd180a42ca031c0091ffe06d4858853d089a00fc06d806301e233ec28a866d0cf21ac4389818b27da0edc7738097801e046c106406380123ffc0da8013000205dc0ed85150982123ca30872f1dce1c4c08c83b6800742c40098e53089a0e8406d80091ffe000484f82410b92000c7d681b500c61244396866b19f605dc0ed84c128c2176c2d28ee680c7118c2308465215242ac857839708ba120a001c5c902ae113406d80091ffe000403186c11c06125c24890ab2166145422f846504ae42bc85284f915d20ac40bb8003212d018e226803f01b61cbc39687130cd633ec04c817702fa09a41368ee7212e04b442084ab0a760eda004c0010012361c0318f5502863b9c0fa8095009242a485390ad070a0fec231801301ca42c404d8fad01f60314729817b089a03c467d809701ae040c28b86730f92427c39a86c0818b018c7aa81431dce00246c380490002025485390ad03ea42a41c283fb0026039404d8fad01f6020423181a300be038c08180c501ce1bf2081c0631eaa050c77380091b0e000404a90a7215a07d48548385216208e482893ed01d3)) (q (ReplayFast.packedGroup 6 0x108ca3195b1037e0db20f7c349058e064c042808101063ef41a481ef0d9607ec35f8fb10c26020404287f71fc6156c7f541ef86920b1c309801301020214041921f059a3ef47eb88bf2472272c41d81ef03320ab47d38fa11f8e0de43fc8817040a521444442cd8692064c163c613010a01fc0418e631c4e22fc1639463243e00344e5908c858f01fc04280831cc6418c71342bb91d2515c47842b790fe23341aa885e856717147f742af803a332a154ce591d3e157c74942a380260d0c15184c311650a8e413811b0546217a152c27529ea5042151cf51287d0a7e00a89528087010c166429d9c622ab2003c8311d9e408c8128e371f32001c810429987461db2149c86303ba409c613861b12990a463018a91244a54e438191a885070bd455642818c6e174a084d357021217ea13fc48d235509ee03095fa83430684497811b122109ce3d689e684ab439416242538a062194ad5424792b2034431d82a90bad0906155879080770c340c5803a84572024af4421d8c26142a109c2fd13de23fa06dc21301c2036c68b42139ae6035472042078bfe189408e86e32c7907d608d842c82f356fc0bc91b283d30a4c0f4911e83af330421e40f58ae203d4a3d41b78c42151487241b3a542146a0d5cedb26a106360fa8ea882ff0e4c3b24175803a05d2084c10909dd05f69b7830a82db09c434d41638c06356a09dc6011ab504367718d38820f06dc69c40fd8cae1c9c3b59195074e148c182405780ae1cea07ac5250b3a1f0c3e287c70ece1dc432b90bb1cd60fec2e540f18bba18c2075d42d040a0b0413c860323e60bec0bf94d48087081429382df049a4ab456b8f890dbe1b6402183f10efe4a4ca198d690afa16044fb80d902fa112c151846d035649f205bcc2126ee562a050cd51028a3cac2048f1a80ef54e49f54057878e05b200ec01d2b4101462b3856b134500769a584fd003a01440eb818b2bba139c2f88107016e0432028c4fd003a58540288b890be21f7a028c4fd00ee17c427195e5003a0144009961500ae0c7c09683e90982025e8e282c480ef007400984fd2c2a041c79f8f27025a0fa461183bf03aa16e2028c4c300e500863a084b2803b4d2c27e801d00425254a3187ad0bb5008600e832509fa004c02881b9012e3cfc03b85f109c60084af2836d05660c7cae88000812f01440dc8013003a4d2c2d682b712b21eb40778eb480ef06e400983250f7213f479f85f109c6577401090630dee48441b680cf063e07640c683490c8a2892028c01d0276176a00ec0510142007427e94630c7e18f42f895dd036a1ee4271857920ee50a4af28013012e01dc07a8b35063e58a203bc4fd0c7e18f42f884e308ee01dc14895dd036a4d2c10e87b90af241dc20c859528c6004c28a84d107f207640c6831f02ee058c838800101d639f48a79143225a30b42ad84630a222d4c0788fd881d7000403090710c4e14540758f6b1c223d8c232807f03664aca075c00100c241c428a81b101d63d648a090b5224e39dc882846501e22cc45a991dd1fb103ae0d8846f119219ea00ec0a109fa18f42f895dd20ee18fc27194292bca518c0098051012e034c0eb80ef01d60c7c00e83f9098213840028f071dde3bd46998ea71e123c0c03f8465052606c414f40a180a2025c27e8207017602f40eb80ef0426130c2639219024e028407e84b4840f06e49a584fd0456095c15b8477040e0db2115c1b91e7e17c4aee818f03b1025e079813b242206e404b4207a882076209dc0f309fa18f431f85f10556138c23b807680a313f4001805101e604ec1a092110c7e0aac1a48f2700ed04ee602820680a3000c27e805109ce138c0da85f10c7a23940838f3f20c6058c12a8bb880a313f402889090c7e3cfc2f895dd2bca004c18f822b027603bc49082b301c504ee27e80510c7e06e479f85f12bba08ac09d818d831a475209dc4fd00a218fc79f85f12bba418ca12822b027627cc7c3422b819e3c9c0b18bc8827713f4028890900260c7c31f8f3f0be2577483187b92bca133409d81631792033c7a0841682773c9c75981a51e823c1c7778ef51e0604ec780405180064d2c23b80510e9616e407e852f00ee03bc10984c3098e3e32111c9471225084e0098eb480ef4d2c27e892104ae4cacaee405188ee041c2d985f12bba01441a483412b9e00ac0c1843c80a311dc05d81070be2577427e95b10b6657942f785f3056a0adc06580032852165420c80511356510c03b816303b101de0a880130006072418f854d0f72080403b85850a5615ec80687830f0e1dfc90a870b042629d49568b68842750447f48a1680a3004c27e818f069653741098051118e153a109d34b09fa11741ea830b04262a1210acca7166906260c48349042906262628013156a13143db921513124d4c59a4187830e062210ac4c500261edc90a8a25098a2cd455a84c511964d4c9d089890bba32aa106c6030f3907d604e8bca83c757cc10a41d5a71e127c7c3817b2bbd04c61d282c48207101416240778f722ac4288929517450026ac4854a8007000c0818520800701dc2e985db08fa0aac2df80030ba6541428184c703c5000e00185d308fa176c09880770986002411b92dd113e140c17f40038bb6174c23e80770006140c0b486cc8263040c09895a12b5614849a780771a2104c6081852100ee) (q (ReplayFast.packedGroup 6 0x2ab2175c72509d603420edc3c303b509ee13d8cc505d60f2c8c88481289905ce0b980ed258e1542175c003099e000c17582fd0a96154425e95370ba614dc2d685db0d9a0adc8b742ff853207cc253840d0802502469b42fda49a4daa175c00304f607749b58cef00260d2c17584b7035e2684a22924d0bb608f490b82d70ba60bf40f9416582ca257217ec1571d4a05960b2895885d74dac926855084f717bcade8cc50a963a5c13d82c485cf080400994f3154d09ee2ed8239046e4392005c00b04f50b96005867c859b002c45b42bb8016192a159c00b1bf5085600587328023002c00841cd801649820e1c00b248d05165be8b8e827f333454b41298a021502091c3d1000651ac0d3812281d703ac65586030f6e485469c8201042903ae6598a2501d608144c4937f06862e52021c8ed074e12ea011c6130c4e051400981c304ee0fe4311823d059e0b5c90c804328c6242409f836d12b20d0c04480150046021c09481d90e3a1f82021c62704ee0fe40a281c32432184c00982b30a76188c677823d05ae0aec26181850926129c4f2865b039a0b347a185d3068616542b385250086286a166c3f90a7657d4963898106860e7c0ce42bb8c26189c0a2853b038609dc1fc8623047a0aec15484b4858f08dc31141c38c4e176c0a2413f8c4e051467782b7101202e4159827707f2004c0e3836b038624242ca85670a4a010c4de89d113c204fc089811703e6065c482413f8566004c4de89ed16e214845144043808604fc536941317c1010e0058a4f10922cf40218ae0827f0b0c5588a6105ca04fa161c20526b2329a0e6c1cd03962f7a15dc62705550ade0df81c128c50ace313945b02890ab6673918304cd0aae13b83f909910aa63f2934f0bb6094c3664153839626020a2c15300262aec13b814518ee0ea459f82a585ba4faa0a9c14518d6054c13b414584c6130c1528c9704ee15c464d861319222f4459582dd05560aa40a28ac5069a522a155c277091a326c30992171f1d0a962618c9b192e09dc2b882a504560aa613b8c9117a212340e8904a854b130c13b8c970ae232442468de48547543409d82a317c5084616f82108547000c65e8013157a37d427f818918f104ee0018013098a0a8c5368aad153a074409d42a38c06000c26282a318da37a45e342a3800607f4a32851b19210a0e65391ee84ef326c12b826f8f723262125d425049634e410091c284c7004c555425784ae098c5e880131556131c635861309fe3242131c257002652e453f4257898a0b1210cc48d262107f608d84dc83df09b413890608333397447e826f20d100e601c86628327102c16241818302442c2e491528303170c2e2910882db2ab4a9c8282819345542ad914281072a64491809313890206161812c80ff52940c6400b8f7221fc0c980830016004c3f7400b8106002c0c9808100fe072c08b81810d3a48549a987f28107004c413800b0396020c040807f022e060434e86a1242a1c249a982fb109605b48d440838192002c040807f0106072c08b82a504ee060434e921526a6213c001884c8327020404183450326348c41341938682217a064c013104d002e3ee88c90546002a04dc2c10431021608d856e80fb046c636400b8686002c03e8081010a01fc1b7887f013621bc41c83570191026e03e800b10fe0dbc040808500fe026c429834f01933f5c0c98e84813701f4005887f06de02141aa8d070102020c821400b8102002c276809b0192215c41e92a9258a3812064c00b09da026c0648b8f1072074445840c98102020c306862e813701f400593db11c621bc44a808100fe0dbc429834f1c4206640e88f9a801701fc041800b013603240c98e64819301f406488cd0102020c306885f2a9621fa064d5e5013601f406481fd010643ac2ab90ee819301f41b7409b801601f41a4807f0d7e026c06495e503260aa40f781fd1caa157c74141fd8c522254437834f10a507be3158e88820f5794071400b8692095c04d834904ae1afc03e8081020e098c43080bb2bca07bc005924b01020adc7ed400ba496563c35f80810016157c7d98fab1f5e171c31485d711ed002e13281fd24960204042807f010638947ea800b0c52153c15d41ef9fe63ed42af8fe4820f095c1a4808100fe16240838e2b1fe63fb42e982ad1f96171c460410784ae16241a4808100fe041c7148ff10ba6230415682b31f91041e12b8589069201f416382ab020e23642ff81ee858f0b1c2e988c0858f145c24582c7054a225443c84f127ca220a163c7fd101e4f942788800854b01fc04182a48557020403f80830555095e04080831f82095c7df42ab910e238c5c7880511ba3dec6bf827484af020c0408cf100fa07bc6fe80810106145c0cc8f9483df0204041888711c6410c5c7407d869201f404080830c2607bc66082c70556518c48482cd1f821bdc12b8f95117a3efa166c587117d0aae16381ef19820d24309808101060b34173921f1f720aac04180811f7237f4009883b0b0606641568f951f6e0de442b8d23102d0aae009830f0b2a02040418cf11bfa01f41758507245a066404f8f9501a215e415595e51f523edc7dd83790aba4cd444642eba8e2592c8f642e783de0d2416382cd0c6e020c0408fc50102020caf28fbb0aae3f0a166ccc10c2622fc2c3921f038e5884aff42c783de) (ReplayFast.packedGroup 6 0x32ac88d8173a6f632c208fc2e70a9503ae309816301d605cc0be954118e62cd4655864f0db21cdc258811f13120d24906417d8a4a14ac66a417381d6184caa081630bde152c2a482e7074212bc39b8b35239232c2075c0eb0c2633bc65941658c2631ca075c61318e617043098163166a32640758323131103ae309834901d62f6a0b1c6130ef904ee2f785f127ca18cc79a411184b60dda083c189099503a60838f3681b739740cc8e471cd1035e1fb82888187039c07440a98026406202bc47700ad01de51e863c80af004c1878442800f004c00384ed28b6185c001807726d633bc13d80c3017e141c0e080a9035a015c15193e30e4a058c8b78bc5022606ac3e4831d14d1030e001945b00ee09ec9138755015206b402b950502c622040684077800e000c03b8d791bb217b203bc077000e071c0e281c1017e179400184c500ae1c942848287002e00ac4fe953d025a035c97c942e80ef03346c2800680d70c7c035405ba23a404a003c5db059e1794a2d8617000614ec2e08229000e030c1fc805702e6044469c854b0aa2103c20a85d301b64e74a5b805b00ee11c44e1911d24de04ec8cd916b1bae432c7a582cd2115016e06185db05ae000ca31818500b504ee2ba87790e5e04ec6b7878d1ba504ee2ba86ff0cce20dc7a783671c9504462ed945b0186015c0b983f9000e185c29d85c1046e08e431185ef0a92103c6d69145106e39da061c5db0026516c0618111046e188c3a8813b013a15cca98834a8277176c08882370c4617bc2a480c3044217940be8111018602a4001833b066e1322088c0c30026000c69c84c91f3e3d5c19b40db8ad2467c6ea88371d25030e06d85db05ae000c264881d00f602a406185d3022208dc69c855108e212f493781d28223176c16b80030992207403d8623036e0b1206dc5db01b608dc31182390152030c0038003228606dc3ed40db8152000c69c911d25b9001e2ed82d70006001c06d911d030a01da06dc5db000e516c00182370c464dac2f885ef0a92044406d8057050e077488e884709c60c0c96e40db8bb6001c11b86230be20b5c00180db09ca063ca2e40db8bb608dc31185ef0006036c55f84c8822306e4a9040db8bb608dc9b5823928b6185c001853b0b8205cc06d836f0c56064206dc007000601ba003c0070bb6016c0549521037e02fc1b782cf27aa0f9416b85e501b6207466285e9123a00bc03d82c5022212f424940db800e016c1a740a9a8b6000c1a3405b8bb60b3c16b85e50026516c00184c500ae49c4054936b0c2652546778639046e503c11e94452c5616542a881ad07420f3c0b18bc501b6239442182b70e4a0bac09d916f00b6044c39e81ab0efe2ac43e98a6881b705941a18157035e07ca054c4c50bb6270ca90836f017e06fc39280770026176c11b862325f20d0c09640779a724b72003c5e50bb60b3c11482d70572516c00185c128c6001c11b940f047a34e42a885f50a6251141ba873b098a0f3c05482870ba64b7422f91f909c6518c238926f0b2a0fe41d080130a46185c29d80db087650ac08982e5159601dc148833881b71cec1fc83a128c6004c30b853b02a204041a2834301b60b96315833e81b70a640f980770ab615d428b877b01b63cec80088d505c90d161f2861703e615d43bb87750ef219ac38b872f06f20a642ad878d200a358c1a288c31c310de6a318617067e0de400288371a790de600987d90b364adc0d0835709b22f1408d8a6886eb516c2f285db000e08dc69c9445281e17dc2a8823d28c60f9416b8617000614ec2e084c9103a12f41e880a9050e0b540c8862b067a41dc0e9c2ff058906461f28190800f001c0e9419183221f6c19f40c787d22d82003c5db0c4617bc2a582390a9200241f282d728b6000c26284bd157e02a41438d4920ee031c8728749000d074e31185ef0bb6152c11c80090bca0b3c11482d70026516c1a7805701520a1c2e98375068604b41f28d4920ee000400381d3029203242ad8d2686eb176c31185ef0a9608e4a3185e5059e08a4a2d956f08e249bc45383538ab600021a7c00309910d1e13d84c8868b38f4ae58e3e867f3a1c6e0883722f50ceea2d836f050e55ba19cd4bd17b90cde66282d528360a1cb1592cd29c1039e07385590aae43220bed4dd02f90cd60e085ec864f1f9c6d44325869209ea191c11f03550c7e62c843485f300340ce42118ca65034a0841638422058c6364211802608440b18aac84231d546778013244e537c16e821109925414175808702ae226ca9b88a310461584792844b0009084616e8211040215441d093ea84230b7431382f50dc21cfc0b182f9279e31541d2827682c707440b181d10026356c3008a9a835b01fc13d8003002606b41088aad1bd22912183caf7168e13fc5914211987e004c0d68c6d1bd22bb2056ca910bd63f9a03fc7b9166a01fc05683a10aa2080413d801328fa1ee47c58ab480ff09ec009947d19de1ee40018c6d05ce2a9c50b8c89179a152c16e852b26f61e742fa85ef042255043508b8b068601fc04e84e912fa1f5c92440ad84f6004ca3e8cef0f720c3416e80ad21f626241a18a25060e32c2186c01306171ee455a40ad85ba43ec67787b90bde152c4c482010686329c36c9293144a32c40568bda860f14ac1088b94860b489c12342fd83820cf203bcc6d00ee))))) (q (q (q (ReplayFast.packedGroup 6 0xd244a4417b830203d45ec8aef002629ac0338bd502f62f4c263945b058a316c4f5417b81ea2f64577860f0c4e004c535817300ce2f542ff86250dc64e844f594930b2a06b44c2809d297905ce07a8bd901fa2bbc0338bd50a4a2ef40c081730ace0b140098a6b27421b7c3b58833075613145e2417380ce2f5400982c314d503f6a2d89ea81eb004c535806717aa03f4162857101ea17344f540f581fa0b1407a8bd300ce2f542ff879d0ebe0d2413f894881eb2bbc0c080fd058a004c535806717aa51444f5834116c603d400e84c302e6002207acbdd0c5603d207ec0fd177a013c0d88bc481fb019c5ea85ff02f60b142b883a714422f5c07e879682f7019c5ea801314d605ec5e283ab03e903f62b880fc82f713140c0406780ce2ef40098a6b0c0606040038bd903622f142618bd302f6578ca6b417b8302001c5ec834902f506c6577801328a629aa033c01314d6180c5778067178a47cca7340678302001c5ec84c5034e130c162894900ce2f4a0c0c7b917b505ee0098a6b0c0627ac26282c502f62f541a18b6305be1ec4086924325262f5c276958b069a518c315417b840a07120aec01d0011013e262804e820f0dbc048c62b00d5013e3dc8013009e00240488107098206c465141078982069c04881070c3632745ea8b91145e2cba083c013272a041a048c34309821ee44318c2703ba33cc0c440798f7232c2027c3c51f0e013c0cd918e809f01e430a83c5036613048c780131f0e013c0bd8af3093651ac9174079878a01e4a3581a701224a940ae4091a8ea01e68c7849f0366004c1e28f8702f613a4af2941b0a0e1304876828900f210dc3aa819b0f72004c0bd941b0a0e13b40279395087e43b457980910c662ffc43182931e660604a658cce83670f1400981d482bb0f140ae841683632ad44c48441172905b655a8117131105761e2963a827b494c09e84a3097d052e00c801b0a71026e2d38638810b1874194402383da387a004cbd100262aac10380850136074400482052966008c0e6408581360744004826f010a0d5c9c18701237a51ec0d840858136074428a820704d20024313826f029602142ce84c519a202862b582c4813709bc0ae809b09862ce204dc15d0142081c004826f098609bc65c8007013632ea0aec0a104de05740038c9282bb081c004815d18ee026c58f415d965609bc050800929ce1b648de93f90b3a06c2050c15d02da09bc10382050142131ca3382c4814302843b786e3255a0bec1a182e882db130c137415d840e002410282f3014205dc1a18b8f02da0b7c36c91bd0dca4a4c0db8b3880470b741ab86dc8013081c1378009098630fc635400984de326c309800903662ce2004c00901420d0c1378c9b0046001c64b82c10c2620a40d98b8e8013081c004802384de326c0118c92801309a41378c9b04ee0fe430980070e52325c160815d0cea325429782190556088412885e526d634e4004882d046e187ca9d87a2843309dc13784c30432324212bc603180502163018c9b010a452c61f8c7a810b274450780851451088630182210742095c64d81650f6e2c7c91093ce84af013413780070142184c12b936b07f208ec03d8d39017602e41a1886a8443180c05083430c4a1b8c14182010aa1081e0508349143507360ae8ae0838b0e9ca6141c1840a081a0dfc3a700c506de307835f1c0a4aa43168311063105761a180a082a71224162414f87520b12050c7b90141052e59d8007167d028605082c502ba131c0508277002626545f18abd10422d02050c26f0142054c5e840a184c6057426181b7002604b463581fd0d0e052c0a7813500da2cac16e85610742102c050415d802605741378007037e070448d8aad1572073c2ff8023193653b452741c1837e057413780070382008c309898f19722cec76f9352838326045958c9b104206fe578894b0026343c536415d992e2f440098aab02ba06fc4c08603039e070413b848d2479070630181cf02ca25fc57041bf82ba004c556898d0c06045c8f9829c82bb06fc0ae8d0f04c505760df8013149e2bc459c8b3f0c0605741a089d0837f24cc009891b1296264c0b289930026246c4a58603131a09dc24694fe836f045c08d89748363324c0038c96835b18ac1b841ab829e07f4343419988c60b320c8c1e70d660d9a0bec5ff0c4a1b8c91286e726a20d5caba8143245105ce75b8bc4827f04fc55641658c0654420b1c1b10399047e3798ed127dd045608a82bd2805019e9a9875b04fd01962ff91f300262ac495a8013156200849a883068043047c0b1811f01d6019c0b98613003a55040b2811b1a720804032802080cf184c075801d2a82181459a8067195505ce30987b900262ad430987b9166a184c3dc80eb003a5504009947d05ba05ca0b2c61302771ee463940118e6a0042075c0eb023f004c309947d0f7903ae009861328fa03ac0be813b023e05946588ca30c26165c2f78cab208a0b14246856b267905960b2811f032203ac0be813b02c6184c658861305ba46fc51295bb1e65047e0c880eb02fa058c30985ef033231b4646811f013a320c5c581ab1f22285a0d5c613002651f47998c01178906660b19453032105f60be81918c262cd20bec16305ba184c009947d0bde31cc62882a507420eac655817d095a15343db8201141105f662883a10756) (ReplayFast.packedGroup 6 0x742d385ef1132162c1b291d910c6038a07bc01d021603dc3f2816e86f30af410282cc86eb121c162435f86d603ac182416182c200221a7c7b9195505b63dc816c81071ee404141898f7206221a3c7b9184d06963dc81a485171ee414543458f722b3a19fc7b909ad0cee3dc963e86731ee4aa043378f723aca198c7b91e650b8e3dc82e2865f1ee43dd43258f7220d2191c7b910a10c7e3dc87ea863b1ee42ba43198f722382188c7b911890c1e3dc88b886071ee444842fb8f72224a175c7b919650ba63dc8b3485cf1ee45ca42e58f72328a168c7b917d50b3e3dc8b18859b1ee450542bd8f722a62157c7b918a10ab63dc8bc085571ee463342a98f7222ba152c7b912dd0a8e3dc89ac853b1ee448642918f7229d2143c7b914c50a0e3dc8a5684ff1ee455342778f722be2137c7b9142d098e3dc8a3e84b71ee451942598f7227d2128c7b9148108863dc880c84371ee45a542198f7231a2103c7b9175107b63dc8cb683ab1ee45ad41cd8f72278a0e2c7b915cd070e3dc8ad4836f1ee44ec41b38f7225420d8c7b9135d06b63dc8a2483471ee44e2419b8f72248a0c3c7b9131105fe3dc893882f71ee44be4175aa6200220b9c49f001105be12c85ab0a6903c619280f0823f3e1c00440fd89c6002205bd41b001102a62198b80813f0274109808a80d3072c08b818680b34894312937f0e061bd403440538c7a18ec27685950b19003608f800d00a6131c0b782c4801b047c2808503098e00d4006824111a5003600684c70712047a006c4c726d608ec9d58053001a0b142618059013a027c0548cd3016e448c84a8e9d01fa4db411a81e721a903f6029800d098e0b1426183a5089631bc8d1911b055d02de00684c300b2131c1628cd300a628141fe9065074a0abc1648c6e8153027c26382c500a64eac9b5823b013a01648c68567015215ac51140a9800e287a04fc4c300b2007400484c7058a014c9d5936b04760274506811f0a3e022c00684ed013e06dc0548a050b921004745844923021354157874705924c0c3b48f23146902a69b5823b27560b147479085230a03949b5823520fa431418a81a30771027e2038cd307f63a548459119089a4db40f382352195027604e809f080e0fec74a908b04e2446204fc1b701fa100474782712109027604e809f07fa444484182711d19027e891909504e23a7204ece91222e09c4844408b811640f482583fd206d022e0459039080240ca045c40707f640fa029c4c7001a130c04e808b0c26014c1a180a88117027400684c7002634842619205023e147c045819c813b047c26384c3001a481496d94370a3e027c1ca83d9013a225c9b5409f858a0f6c0268174813b05d4162400d80b2003405d809d013e4ef422c809f013a003408f8059003a184c009865b1cae0d2a04ec09d013f131c162845508ba1adc9d58492813b02740cd800d0176131c08f851f0e9a50dc162907d05fd027608f851f00260d0c00684c3098e00743098459084e0e442d9817b013a02da006c4c3098e4d3c08f851f0a02140c00e8613002603440b9809f24820d0c22c8427072205ec0ce80b721be003429785fa82f73db41f4852f2a7505ce00984c302e6131c9a7811f0a061404068907d0a3e0b140bd9251025a50dc17f417ba75601d429f845c82e7047c28f84c7058a130c00e8173286e4dac83e8175275608ec69c842682eb004c09682fe82e7047c26382c500b21174952816f8712124a08fc11f0c26242431e84c7058a004c0b7849308f604dc197897a82df05bc08f936b0476154208fc16f0c2624242ca84c70986016429081c917121a4c00382c500260d0c0968545023e16943fd856b19a2019a0b7d5b10c2618f426184c702e61f9490c82a907b20a2401a897902dd05ce309863d098e130c02c801d02e614848678693022233a4121817f065105ce30981730a420d0c5c441738c26131c32086130c7a0a240b7d10d0a4104de23d882a82530d0c09b40fda10209c4745408b803a184c15b8175068605ba02fcd5709a6372202cc05f00b208ec9b54059898e486402f828d00be007430984c31022131c162808b09260f6402c87cd0a19022e10d805f80be0b4402f808b0a0214841a48f268117131c16284c301160054013803507de4d3c1ed84928117090430980d104e656aa028c0510589017e00e861301fa0a3c02f81292b62130c045911506820ab2045c08b01fa184c147805f025218f40bd87812b5504a600e85030251017e07e801d098e06b407785210362117400e80fd098e06b40778521036251ac077852109da130c26382c5017a09a400e8613002614541a083490f6a05cc09685bb02ce184c3da80d3017202ec83e836d062a06a461e805f12e6002435684af0e6e487497181b308c206dc36a8297207217240e141b7a226100488741b3a2221b5481b41b180ea130c0d8889f172d06c60c18459084e10bc1ef41ad81fa45c4147418189260b120bdc0d10f6652620b9c613002620aa07ec4c3098e4eac00e86130222090a07ac4a90bf502de0ce839f09861f3204ec9090a02487c0e394250f660cc437b406781ea2f640b9806717aa004c5358aef05ba05ec5ee8cef17ae14940d686df0db21dac3bf92930c9e03f40c08613040a02dca338b63058a027402791e2835b2bbc0098a6b00ce2f549d0935313d6)) (q (ReplayFast.packedGroup 6 0x1fc1b582fc810b33bc0169445003a0d0c13d85db05720b5c010807f06be0cd419e402d8bca176c012801d06860b5c03f87f7005a0214119823d0c46022e1a3829303ba00042ad901e810b00a40098289010a0fac43180c6805b00646778343014a004c016818d08b1021601680191b3243ca03fc6390c7a0dac4ac4057925a24d48c4892e8083055c03c834f04420c94a09832280430074009800704f60c9418c82fb06460c1ca4b831e802f56bc25f84c88023358c6a08d651aa61e4c6b5400fa8b6021401086130026001c03f801719de022c45f8111003a1e642e08243099219d40c2824107f20c6c2d68057043a02040cf82b7013a120443680412c264c7c222809501b20384008800f01ca358c0f38d60801f003c10a84910e5a1c84057824f1a8a35940a18d2e812b0074010800700fe005c3cc86130992020404e848110da010498f83a1030a19d404a409d8042184c0098d252be6105a020c021003a01fc30980170222004c0038cef0116090c120831b0b5a087415b819f0992020402b83f90f32061433a88bf0b82120443684a9074201042fd82f1003207941f084450022025604e8299088a008430986752c26007403f80170222004c0038cef0116090c120831b0b5a087415b819f0992020402b83f90f32061445f85c1013e118c04a8491071a1cb4390852b015d027e22283f90b82027c8659055218e221423090fc813f11141fc85c1014602c4230809f210d028e10a849105361cbc87b906125322212008d6130021010601086130cea1204b098017003a132403f81110026001c677808b0486090418d886d0b5a087415b819f0102015c1fc8799030a22fc2e0814b0a720f840f284450146004606c80e1002235bc6cd8d8d01ca0a6c10a40118022377c2ad8d8e80230e2c07a8d631aaa35dc69680e501f20104008849081eb156c0f940e19b2237942ad8dd281b303646ed84691ba5036623184611ba1028e2e0801d0042001c03f801719de1e64009861301161324088824304820c6c040848110da052c1f084450a460e8402b83f9030a19d404e809501620a642318461210e431c04fcf8102b60644189828122c902760708298812b025404e84910e5e1de40f9811d0639027684a90590ab6422204ac3670cce1cd4248829881172044095860b05e214e407a40858042184c4038622802f01fc0108613003a005c56288091476239200bc0210c26188c0108613098a4864162807f000e0074009801728c653a48fe915b010a279414282fe810b0084262807f003a005ca7482b728c647f490c82c528b6124c045823d04764eac0cb8094802f008433a84c524321bdc00b8285000e004c4f281d2802f008467786f70c26131490c82c500fe0074042823d006a08ec9d5807b0032005c00d832b041e56140cb809e812b027410940858042131490c8007051102066778613000e004c74083e9296221b203fc013003a00843098085098a020403f8cef1bee036404a80a281b3005409795368103008404284c519de01fc06c80070026020407b8015004e021c0ab882307c23c94451800508963c6a07bc0950042184c051cdeb1cf102560108cef00fe036415b850709cd021601080a3010a487c88385d8810b008430980f7093e0554677807f01b20b5431b80a30b5e37ac876800709d239440bb80d1012a516c0429219003a004c366810a82ab07dc1bb410b858a090c02395e900ea2dcc04e8315187a022c30c89cf0626159c8518e5b0f4a416a07bc01d0991028e010801d014503663098013061e075a03fc5db004201fc9a786131bd6007436680a39852132203fd45b00fe00843098deb0026176c9b582c7269e39e41a5823102be028c2c9407f99de0084309945b117d00860108cef00f10086a2d810b00fe0d3c07b82df004219dc0db4021821603dc009807f272a516c00e85c100420964689825a80430b7c0099395069e14ac126816f0606036401081ea81b30d3c295817b001220bc0b78205049a0b7c36486f10f0650cc6b4832d2b16242c3d780d902aa0d74367417b840a0b7c24f869f0de21e0c1968c250f5d05be0fc940081ef004c03f939528b603da03fd45b00fd042ea2d8013050e0734085807f069d042e45a81c481ef0a0c14381a30e9e0a42059d0111fee402c82080b32075026e8308e4b04da41b2032c1a3158606da029c0130a1e01944a78cc71ab62fba00ec013001a0c2ca2d800d035a0034001834f040a014c67780790136007458b81e08137081496894f907421b7c22e83f1011e312a00ec053269e33bc00e809b00421f94129939b25ee091a04dc05319de003403c8003069e013c162811701360b742b3937c813700340e2834302fd014e006805280c7045c9964053855e003404d801d0012003403c841f00c60ce401080530c7213b426a87470ed21f94001834f0026042c3a9934d01ee09fa085c50302ae2852029c00d003a002403c80630042107c19c80530fca1114001834f002616542d786372a4e1e0c3b492211e460b14085815712f20cdc1e6817b28b6311414581a48217107c001834f2a4e1e0c3b4844527264d3480e833b01ef0814a2d826e80c70074004800d00060d3c2e985950b4e01e420f95270f061da479180628137111404d80f70bde09f204dc5a7088a0074085809b0c7628e4199410b888a) (q (ReplayFast.packedGroup 6 0x5f60b281b682df05f41728133098205ba0bec34105ce019c088835500ce1e141a7416f82fa043c31580130616059c031834f055e00441a781c102dd05f6009830b069e05f41a08063034a00440e0417d821e0d04033834f04a205f40db417f82fe019a088c10f03d9018e186816b0222043c1a0834f00c6019a088c013021e07140888250838b044412c830b02d60a7441081b682230c2c1a782050266013c0888c6480c7061c031820702fa07120bcc6250dea1edc90a8179245105fe009810f03960a8c0bf819a83970d3c2ff816d8396189438586a3282201a4559416780ce061c34b834e821f059c1a7800f02da0c3417382eb021e06b20b6c01306860ba4185816d1585075e301830a82e300840f6409584c60aac04982a2805f00bc04a81ae821b05cc086415d85c6498a09fc1cb282104ee0508608813b027422c40598c060162099c30d187e04ea086c133035d0306571809e80834e7404f40218042075c020830d25421c0c996813f00ce0744a08816e8043003c17580c100420b9402080130692043415e8063054904361a4807902ba107c00980410b2e4e243bf83e30f2e066c2ef81708183008403c804100260434556825b049a180c060410d835a04340ae80790082093430183e32542348c2f3862507e21dfc38186e30b2e471c2bf82a9055a10841a882752822080c3cd410d80260a440208321068a068c3e782828043004c18580210082018c1984021861a0104010825b05a20b04086834f040a155410d40218042043608680408043010416f8013069e158c3ff8021213a43a400884c104dd0106020818706860b9a0ebc00f05d5010618681671a1e06dc020827682cf075c009816683af0d2409f407786c201dc37741b38972062c07380fc8363036492c8f028217042c08180e11b61042e0858db4835f027c9168008834b0bcc16783790ee505fe0d8817f02ca06ca0ccd01b1b5208240a492531dfd06467f791ad09a6468a0c6cd3b1e56040c78e413382022b8c10f81328313376c2698de2830b02c42e5417b8616019c1758873035905ae174834f02de0c34102816b194d0236046809e82df0d240d640e781ce45220b5d51d069d059e1748ac30615058e78581631e0254a478180e11e0d058e06b8f0682bf2acc0a982bc82b7379c7578d5e8297052c81e904b020635ca0a5c14b01b203846ba414b9ade029c81f413f802605b2083c1c3022e06c2059ce7b221209c483c406b87960a1405e823b1a7227cc11a80ef017600d41eb8b0327560f441e185e52a9a225c059802f051e17bc67b85b9024206740b0810709860c6c09f86f7037a2054035410780f23e7420f82ae81670f2c14280bb047634e405e85b919ee225c2f783d716064eacaa6828f046a02cc0de81ad01760c6c08341279ed6050c81140b3879602cc26180a105d502ce1e5828501760f5c58193ab0026049c2a385330a5e02cc133828f0695039e8a784d31fa102ce1e58285017a049c29789f3017616e41eb8547096e268467b80ef01a62c0c1e8852f27560d04130822901ce03840168a050426054c059413f86860f2c14280ef017a02ec1eb8b03275612dc009952907a212f40ce83490c4641dcb0286f7112e08d411d852f0b72021c073813f028a038430182df005a1edc40a921520524ac47b8412fa8c651dc04380cb06c1049e25b946900260f0c1eb81570bf624741a541239b82040c8b4406583460cfc032411d8df22cba088c6f9069d042e06c915081f306ec1b040f7865e07b207ac3f9076503c61fc831c81d70fe41f640e587f60b12070c4010589036620182c481af101c16240c787fa0b12058c48d058902be2b882c4814b1344289400989ca0022051c4e70011027e2748008813b10c4004409b8a0e002204ac16b0011016eacc805a811711bc0b14087801e303a042c00702450206006822a80bb00f402e407f801a061202bc00f024d015600380f080a756643e84041841a1a84034402d813600b4730826b1cd900b60f78564804f56bc25f4021857a17341664011874e0b12007c011001d00762b682c48023516c00980110c260074075827b272a06240088613003a133a008c01d19de0d0c009802d0bf217dc0aa85db05ae004411e82390c46152c020807f0116104c1c44011803a0d0c91385db00420b5c01682ef0022021c53c93bd014a15cc00d80d68043077c13940118bb60b5c15c802d0bf2055417782ed19de0d0c00980110c4609140138d4922b60c140108040804f004c02a827b284d0046431802d00260bbc1a187bf002206bc01382c52a520bfa013c013003a33bc1a18011035e00b417787bf0bb608dc2fb940f05ae174c91385f902aa0b6c1fc84c5081e143c01386370102256419a819f0a0e00249cd80530532015c22d841d1a561b0c0cc8e38810302fc30394e8804f01fc0ab81f2802300b417787bf0bb608dc2fb940f05ae489c67782ed288a17e40aa82db06860a24008963700fd00461448cef003a174c2e08637071213141fb95e50102009c22b8959066a141c02980850512579422b8627002202542db86350fce2152042c94d012a10740428634812b0024009850f00af059c9bd8056810b14f40f9402d810a33bc01694450026489c2ed8095002a009c043808d0082092431185fb0fee116411e8289096e0f8204ac2d70d9a) (ReplayFast.packedGroup 6 0x174945920f0ab23cb202ec02f04623bac165855b0ab23c744b28f2c80b7041c497404b86ae293201fc68b0a3900ee079805a8067290ca974031820e245a017c0311b6200cc01d86b7005d00ee001804b204600fc018847900ba130c28f803b01ce028a02ec04b204600cc01f803108f213240ee911d097206cc0c580f9013d00fe01f804b8066004c0188db1029234a4783804b01fe025c96d86b720ee494c07380cd016e52c41f740338006004c01884c70066017488e8b4308f21314a5883f680bb00c46d8813b204500ce00980311b62105c0199023029234a40258f068067000c8a091510aae454c2ad8001056a131c262805d02ae4dac88e8803000e176c01989b91ed5017600980311b620774096902302923c1a01fcb43204500ce0018177006213140098db1026a051c23c9023032a52c46ca8e7b088a035401991a5011900c60018031007e049c783805d098a01cc9b5834306de18ac895405d8006004c018803f024e3c1c02490232b5e4eac58180bb017239ec884805d001a130caf59345025a04047e8834906860dcc12f912b20f6439a02ec031007e049c78384c9097a44dcad780bd22a2031c1fa9140807f000c009803f1e0e00c4811805d2bce131c03e807b83a2019a02ec003098a579a01fc00301fe57ac2629253017256ba018c00301de00c4263807b050a006c89b803f07e6450201fc0c722a100c600180ef0102077488e95992bd257bc0bb8921037606e47b58fd1229e44ac01893ab0d26104c89b9141070a11bc075862b0e320c8487f403181de39ec02e8031007e00f403d913720f21044117915106a6450202ec0031cf657a40dc912b03ba05dc040808b000208bc119915120f24424059805d052e37bc8a985c11005022eaf78f6b2bd206e4895831305424474077959912423f4407d81bb229e1a4c89b814120f208e48d090710826022c8a0414186260aec1c183852c4e450209dc06d029234a42cf8f068223044455b80670276043c5598003001a2ab430980b11dd20dfc3ae834d0cae18ec2ca80a1000600340c28aac827704440078ab68223000c2618111021e000c5568067039e04ec003813f955e08fc526413b80ce2ab4559885d0a3a1d643ae94bf0cae2abc1e8946b027626ea088c1110267130c0014111821e2ab4547837509f61d8c385806713222932087c4c5000504362638002820f2c740018bc500262a6c410935318ea1b6c309800d0a3631b207bcbc518e22c740b28a9a812b54a40c98f18812718d436180c71d8e3b12047d36b0005010e02188f280fb01f4556408d81aa3ae2044c4f113050216014860b054d020e502837502a628c203cc079014e035c0708dc680f301e46e780e51bad017e041808500be02240c981891ab902268c384d31fbd017e05380d700bd021604280a701ae3732042cde30326462a041c15b1fc203140c84079818a03648c24065a27a454c072914680c754a412a402f821600bc8a24059823606aa027d529009e449202ac5c10b0a5794207841322524494193912a809f0314895402f814e4502010c8e500ee4c641b040038026000c017953500c5000e033802f06820b9c0108627009e0c2c30192250f86018c001835502b9013e0318133005e464c267402180c600bc009804f03060082027c02f06160d04103804f020e4cb2027c349005f004c03380630266013c02c802f0006130402a815f0c0601940a9808f04c501960278063005e000c042813309820154032815e80ab02140278063005e000c02a82bd00cb0aac0b282ce80ab0194042804f00c600bc001805900aa0254049817d010501960428063005e000c02c829d0546066c160860300ca4cc202ac08500c600bc0018055034605f41314055809e018c0178003026601540b9805921c233b40b6402f80aa013c02c84cf026605cc03c80632b7a434c8c885330a62050430e802f0219016603180591a72015402c813300c605cc03c808902c214dc2a5408980aa013c02c813300c605cc0ed81ae80b304cc0318cc5026601540b9804f004201641a1808902c205d404f84750d1e0674023952d01725584431862b03310226099806300aa05cc03c8ef880b304cc02a817300b201e6044808c80b304cc0908ef900c501560d6805900f2075c18586250d46055c099806300aa01a40c34079810a01e41854085809e05c203cc2eb02ca0ba2032c0630b2a1664125807880b3013c0d680590616180c3cb865705d6008403181330dd618248da82e30432434c0a9405980b2013c0108063000603dc1a1830b05ca061c301948c809f01641a18085009e0192042c063010a04ca027c059021e013c55986030686023e0b682a2809f195c031813307a2013c047820105924aac03c404f8266013c050410f821e0f8c559410f8e0e0d0c3cb8603027e066a047c2c100c604cc1f88279011e51d202cc10f00b209440e681a30222008202cc10f05ce059c0e1805903a9059e010830d05ce044616f806302662a4463e937e821f0b9c031813306aa05a4185817b0c0605e402a818680c705ac033811102ce0d641ad816f069e17fc31286e302fe018c087813306220abc0d6818700260c2c1029647038235f417a83af037e0afc2f582e101ee106c8e8417f82fe516c0d6834f026605cc2a1830c82ff019c088816f02d605fc13180130346)))) (q (q (ReplayFast.packedGroup 6 0x26ea005c00d00ee00ea004c0672bc61462000c01f001649bc066801909de00ac1fb8029019608a405c8b4324e2167c698935720ee04340078055000218ac0648343013220c400480891315007e00c80070016004caf3926f09de021406582d31025006e02f80a28033002c277802b005249bc06680cb00a608a42de83f701c5002e033800b011e001c00c801300362adc59b8ca5196a013c087945318e9006e00580070026006c5998ab3003e16542d18caf004603a200fc2dd06ae247c38f825d062d006e00d804f0016023c003801919422cb42ce80a106ae44bc07391568037002c0038019021e006c00f8c6d19422cb40fe87c327f9007e005810f000e007c58e8c7103a2368200fcc3f0037004c005810f0c1a001c559837d153616741ab86508017019c00d80130032002c00f8aad00fa2b0a00fc01f0036004c005850f29c5006e0098a4d001630fc58e400b821e007c31380190026019488e80dd07ea002c4f29291012d002e017810f223a0fd43138add0362002c40180790d26006c89c4079a7761fb43148db68017043c1fa800b0bb617c416b84bf07420a1408580de80cb043c0328699005e02748a280d700f1027608780e101ca3dbc813913b028612f40b140799ece44cc80f84bd02863c0a032c013021e35244f287f5005e035c453401f811e007a031c00f10ba018c0588c9d165a14941618a1d06820d245c78c0b1305018e0078b33195214941618a2306920d044c381170155018605d886a80b321ac010809c809f02c4017401f80ce006400f8ca503a20eec59b8cad0a4a1be41619027144e0d240ee401f8026023c55b80670032043c009808f166e31d465282dd02360744a4580590c560d0c03681dd044d006600f810d001a006434c83f51386013c6d44019803e01840098133003204b400682270fda54ac68140618266004c00c8061034200343ec801f021a01e4000806500c6156c7b74065803200340328f6680f34eac0098365045e08cc06d828f0ff50196893952b1a06050c80f40638abe050ca8a806680c3004c0998019025a04340b1401f802604cc00c812d021a00340b187d903420d5c11181191789006600c8063021a006400f8097021a2f9200fc019005e147c086800b00f217c435b80d5031e017a00cc01f0032043434c800d050a00bca95912701c244ba00fc00d068618aa00cc3430031006e07280d722890066086800d06de0064581801b07e600bc31580a8803300341b7810d275604cc009802f003256bcaf59291268a52c41f980bb017202f408081050a4208a405281a90692117400081af04be018488d801f0c16304406d8065102a0acc8814019821a4eac22e8018815344940729126803304349d580f12c8604349d580f1039247ec28f8019069200bc006836f021a4eac0998013015244947398eff20ea11344db811b140502a6009802f001a0dbc08693ab00da04cc34088150152036c0a98131088e097c13282b10b1201649e2913915a503c6006836f0a4206745f391d7088e02a2031c10d00c503be07b8c7481d71be40a7865881cf270c84840dfa2660a146d640ddaa56168206ac6b7071203f2069c0cd2c0102ce47280cd00ad00ce0198eb114ed01c60388375016225b2054c0a908662c6a055c06716662e4c5b88ca0812b2b1c18088ea800704bc001408d9bd2000a006c00d0005022e1208002800f001c0014087856e000a040c081000501fe03f800280e70c6c001405780ae000a02ed2190005014e83e8002803f007c0014047a8ee000a022ccc1000500eea3180028073188400140378c26000a005c62300050016795803b1e3a00142098038800b00ec78e80371a7600140c9808a800b002c77d8d3b00763c74029840f1e321a1432f929d000a0174775400580163bec69d86850cc219ac01d8f1d2bca3c8400982250ab2090c79689c9025609a42a9828d000900ee0058efb07ca00ec039818c807700bc11a8086806f00bc01b82351e563bac01d855b1e3900ee01b8039005e08d4775823b1dca079c79595e520d63c8478c853d070e011401d86b50e221abc07a820b088a1fa413480468077000c01b802f046a3bac11d8ee503ce3cac006800b0ab23cb44e4847b1a2a3ab46ac8f110bb6424201cc02f046a3bac79585591e5a156c8f48f1c806f000c69d84c71e5602540c6400b800600bc00584c3047a34ec7958053098e06340c986b71e320e3c66f400b800600bc1188eeb1e5600dc32f85591e5a00ec11e803924de13bc6989271033e00a47948f11001611ac310805302123c842c193f0807300bc1188eeb046e3b9401b865f24ba079c11e8ead1ab23c4414c80f30b4100de01d802f047a34ec11b8ee5006e3cac75c8039031a022e78c8cf7019a44749378298807700bc795815704623bac11b8ee5047a34ec06980dd1db200ec88e95990b4224847568f111d860c4c68c80fb0d721a0c09c40739e563c7469d8073010f156c775407381be00bc1168ee5006e3ae432f929d00bb00bc1168ee51e5602ac1b2932d03d23bca029c003000e00bc795862100ba3c740c684c70ab6155c7758f2d004616d415a907d010e014c14c405d9a763cac04a8003000e017477d853b1e5634ec20784c722363c6434286650ef603c42e28f2d0b6a11ec83e85b92b320a6202ecf2b005e08c411b8eeb1a72) (ReplayFast.packedGroup 6 0x2c1fa801100060c840708e3d1fee404482f803d04e2172402f900307020a540f48ec91bf2156480584452076219c820401d802e043c027800b07ea004c008904b207e039481c828500be02ec80485db0abe413c2de85b900ce34e4031401b8ab6401a005c10f002e002c05e8285004d005e08780030686005c0098398802f005401f801180060d0c09981dc8017000c099806f002a00440b985f10266002c377810f094612dc2fc803b0d6e25ec069801a802b0d0c001401180060d0c00b85f1021e004402f80cb019a002c02a85db0b7a04cc2fc897b002a01c40614017802203342f8810f096e002c0b984a1002a056409985f912f64eac25c801309320444049860302a24cbc01781170fe1005608793ab096e1172008c10f275612e45df86bd096e04f42fa804f0a9a0154009813308ba176c1cc809300a20042005c5f10972043c09984b70bea003c90b8017002a4eac027854d003a2efc00586bd008a024c0288455002100762fa85f1002e005425b810f009e15349d59217001e12e409980030686021c049805108ba004603885b0801717c402f804f002204cc0b9800300160d841b4805701a207fc03a85e8802f043c02e4015821e12dc0c040118be212e40878133094612dc2fc8025002a02d405f80352a6e25840ec801c800701ac006801703ba00dc00980230022043c415800f0042052c0278d3900ca000a010c06b001a002400bc0170022043c035800f001a0d240d38067008200840a2804706ea02c4627404780922c4c0a98b488083019c008806b001e0d240d38017021e003401b8041171e54e4023804913a62d241608153009a0d3431d85950b9e1e3c3ca86db0e164ac4a08404d81425272024ca1d19420b044148555108a327a023c00d18990106033806b002e00b6301808c804300440358013001e00dc90b8023021e20ac7c18f8f018e040c7be80651a9d005e03580130022043c007800d10ba005c1a481a700ce003c009800d155a07440108a55149208444d840218026297c009800d0041005e009811112310046087806b002600340088aad00f6004c0088a5f00ce01ac009800d001e004442e801700be013c9d58081005a294452a85ff015e17447229009022a3fea016c06b00260034007801110ba008642c8aac802f01ac0108037242e005c03f8181097a074a011c0cf019a0db4023402180ba01aa00bc06b002600dc05e882b030212f40358037002602f4415800d242e074c01681dc8023043c0358013006e01740088017004200b40018181069201b404080552756013c01a805f0046010408984b902420494ad790d90dee0b6c17881fb05ee1b84344804900560534189811c8093003c006918d037a020a020c06b006e12fc17c8128805b01ac007802100a60174009803703c657cc25b83dd02aa33a4026808b0692477c0e9402180d6003c006803700420d2425b83d3005a0ca40aa824301160b6490980ed00b1005e035810f00ba003400b8021005a077401fc009029500b6035800f001a00dc9d58285017602e402c402180d601742968180802f01ac087805d001a004c01b802d097a12e414f86490f16000c0c08f97002e012405d80b9297601cc0108583013d00b6035810f002600dc0168173023e0554af995f507ba43cc0608ce905e2022c2fd939d00e500b6087806b001a0774008805300ba00dc01080b9010e00b414281d2805b003c00681dd03024eac31a807100a24632008c06b021e0174007800d006e0e840c080812756117400880210172021c0cb95af012601c402880092095004603583a1021e01740c093ab08ba0034009803702e6047c00b8049017602e403988e500225064020960880230e840358037001a043c02e818102e6005c05d811f02264eac22e804f00aa01b41a49605002200fc0de80c7005900fe006800f145a1864041803e802300445028205037a035c727400380d601740c0800f001a00dc059800302e6026c0308016800701ac01b80b3001a00840e38002803b002400e406b86de01ac28a80850c564474346810f07ea022404784f1016e06d4af481f0811f02448b4917b0d26031c8af408980d6004c315806704ae2ada042c10f00d6145404286ef1bb205cc0448285002d022601c808503e2004c6928646810b00e41b780850bf212dc25c93570c5621ec01583c8810b00e400980851a4a0fca042c06b06de022425f8085029618ac04785170123048c8bd408fa2ce45dc0818dbe810b0dbc02a808505090226035851506de12f401d8055002e021602f80bb017a176c2de809080d701ac09986ba80d7043c0098133165a2ab40358007193a149437c82c328b62872035c013155a2e3c6508ca5165a019c035953280f316542e980790b3a2cca03cc06700f2004c1ab859d0b2a2acc00385d505720dec6cb8aae80f3019c03bc825242a01dcaba82dd0c060d5c958922880ef180c67f406b85ba1f0c3e287cb0db61ba438582f72b7255d2017c02f1899000604a800080cb01ac000405f846a000201cc0390001015611e8000809f08ec000403b882e0602017c4f118a50016002802f01c2029c69b402f9a7e036478f402b8056035c0639166805745740709158805300a401580d7018a370a015cdbf032645da014d15d1b72029c8b04023a182430c07090c4803f514c5964019a296)) (q (ReplayFast.packedGroup 4 0x140e487d92a2e0682000c0030012003c003801500364d3c2e985db06864b4c01c805500660dbc01495f3026e337c184800080370d0c0018009000e0054008800f06de0f64019803922c2174c09b802a8033516c00440178012003c55b80030012001c2878067149a2d7448c401580160024007810d156e00360338aad03a204fa000c003007614843e6800125b6074a005c0070013004c001800b001a046c00480ee801b29340048ab7001a0d5c033400d8006002c55980671536180408c891906920062005c0030026002c54d86010026002c004800d1562005455b94c12a1e2aca00acab70096019a006c00d00120054009800b069254d4001850f244a297c55b806712321c0c6d5401586820032008c003008500360098067001629340018011001a002c1ab8a9b042e26ea008c00b00122ada006c3630017019c0058ac3265a00341a18ade801b27044988069139d002e1a4800b15860d0456f889d1261002e5618b3700130024005800d000602b45e2400d80060034016801f18d9002e03380030026003454d8601011a2ab2004c00300160034009807d00ce000c00980091535002e001811b178a0034009802d00f90026300808c800704cc00b8055002a002400b810f00160fd4008801d000640f402f801a8007005c087804f2756) (q (ReplayFast.packedGroup 2 0x341d08004801b00242ed805508a1001e58883ab000b07d4000c0170686000c004800f000a2964003806700022ab40e8850f26362992002c0010012001c0064001800600240038015000200c400280112c82000c7e78030800b000c000812d00320024007801500ce174c2ed8f490b2a473402a86b703a6) (ReplayFast.packedGroup 1 0x4c0008c3f000600240008005001e2f1403b8c74800b00140058b2e800b00240008603000a000c0078b2900f2183402d837106862de2002c0eb000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34422 : (runProg 6 (evenMask 217) (s34422,get4 s34422 0) p34422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h51 h54 h61 h64 h76 h84 h91 h94 h96 h104 h107 h108 h110 h115 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have good : Claims4 f s34422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4223,Z7414,(R u1 Z3 1)⟩,⟨Z864,Z5255,Z864,Z864⟩,⟨Z1824,Z5659,Z1824,Z1824⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6896 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4436 u43 43) u96 96) u107 107),Z7539,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u94 Z1107 94),Z5356,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2033,Z5776,Z2033,Z2033⟩,⟨Z3425,(R Z7000 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z418 65),Z4925,Z7677,(R u65 Z418 65)⟩,⟨Z1317,(R (R (R Z5445 u43 43) u91 91) u107 107),Z1317,Z1317⟩,⟨Z2435,Z6457,Z2435,Z2435⟩,⟨Z3614,(R Z7129 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z5021 u43 43) u107 107),Z7797,(R Z673 u30 30)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5541,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6804 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3803,Z7272,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4274,(R Z7447 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z906 84),(R (R Z5281 u43 43) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1885,Z5680,Z1885,Z1885⟩,⟨(R u108 Z3107 108),Z6923,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z289,Z4510,Z7582,Z289⟩,⟨(R u7 Z1146 7),Z5376,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R (R Z5799 u43 43) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3456,Z7037,Z3456,Z3456⟩⟩,⟨⟨Z473,Z4949,Z7722,Z473⟩,⟨Z1447,(R Z5467 u91 91),Z1447,Z1447⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6724,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3663,(R Z7158 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z707 7),Z5043,(R Z7834 u104 104),(R u7 Z707 7)⟩,⟨Z1712,Z5576,Z1712,Z1712⟩,⟨Z2833,Z6832,Z2833,Z2833⟩,⟨Z3859,Z7301,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4322 u91 91),Z7473,(R u1 Z43 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5312,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1922,Z5706,Z1922,Z1922⟩,⟨(R Z3263 u125 125),(R Z6941 u104 104),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4611 u43 43) u107 107),Z7605,(R u71 Z325 71)⟩,⟨Z1197,Z5399,Z1197,Z1197⟩,⟨(R u108 Z2279 108),Z5833,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3521,Z7062,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4977,(R (R Z7749 u28 28) u104 104),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z5486 u91 91),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R Z2582 u54 54),Z6749,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3715,Z7193,Z3715,Z3715⟩⟩,⟨⟨(R u71 Z746 71),Z5202,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1744,(R Z5606 u96 96),Z1744,Z1744⟩,⟨Z2878,Z6853,Z2878,Z2878⟩,⟨Z3881,Z7340,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4388 u43 43) u107 107),Z7505,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1072,Z5332,Z1072,Z1072⟩,⟨(R u7 Z1981 7),Z5742,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3352,Z6975,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z341 7),Z4668,(R Z7641 u116 116),(R u7 Z341 7)⟩,⟨(R u57 Z1244 57),(R Z5423 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2336,Z5871,Z2336,Z2336⟩,⟨Z3569,(R Z7085 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z632,Z4999,(R Z7774 u116 116),Z632⟩,⟨Z1574,(R Z5511 u96 96),Z1574,Z1574⟩,⟨(R u51 Z2634 51),Z6779,(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3763,(R Z7246 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5227,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1763,(R Z5628 u96 96),Z1763,Z1763⟩,⟨(R u57 Z2939 57),Z6873,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4092,(R Z7375 u116 116),Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4240,(R Z7421 u116 116),(R u1 Z11 1)⟩,⟨(R Z885 u20 20),Z5264,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1831,Z5664,Z1831,Z1831⟩,⟨(R u57 (R u51 Z3020 51) 57),Z6902,(R u57 (R u51 Z3020 51) 57),(R u57 (R u51 Z3020 51) 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4447 u96 96),(R Z7547 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5361,Z1114,Z1114⟩,⟨Z2042,Z5784,Z2042,Z2042⟩,⟨Z3437,Z7008,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z427 65),Z4931,(R (R Z7692 u28 28) u104 104),(R u65 Z427 65)⟩,⟨(R u94 Z1325 94),(R Z5451 u91 91),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R Z2448 u107 107),(R Z6581 u104 104),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3618,(R Z7134 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5027 u43 43) u107 107),(R Z7806 u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨(R u1 Z1668 1),Z5548,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2764,Z6809,Z2764,Z2764⟩,⟨Z3818,Z7280,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4280 u43 43) u107 107),Z7454,(R u65 Z31 65)⟩,⟨(R (R Z969 u91 91) u115 115),Z5285,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨Z1899,Z5685,Z1899,Z1899⟩,⟨Z3231,(R Z6927 u104 104),Z3231,Z3231⟩⟩,⟨⟨Z296,Z4532,(R Z7590 u28 28),Z296⟩,⟨(R u71 Z1163 71),Z5381,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u107 107),(R (R Z5804 u43 43) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3472,Z7044,Z3472,Z3472⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4953 u91 91) u96 96),(R Z7735 u28 28),(R Z487 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5472 u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),Z6732,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3677,(R Z7164 u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u7 Z716 7),Z5052,Z7841,(R u7 Z716 7)⟩,⟨Z1726,Z5586,Z1726,Z1726⟩,⟨Z2854,(R Z6839 u28 28),Z2854,Z2854⟩,⟨Z3863,Z7320,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4337 u91 91),Z7478,(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5316 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1928,Z5715,Z1928,Z1928⟩,⟨Z3322,Z6950,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4615 u43 43) u107 107),(R Z7613 u104 104),(R u71 Z329 71)⟩,⟨(R Z1207 u20 20),Z5405,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),Z5842,(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,⟨Z3530,Z7069,Z3530,Z3530⟩⟩,⟨⟨(R u12 Z557 12),(R (R (R Z4982 u43 43) u96 96) u107 107),(R (R Z7754 u28 28) u104 104),(R u12 Z557 12)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5491 u91 91),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z6754 u28 28),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3738,Z7199,Z3738,Z3738⟩⟩,⟨⟨Z758,(R Z5208 u91 91),Z758,Z758⟩,⟨Z1751,(R Z5611 u96 96),Z1751,Z1751⟩,⟨Z2897,Z6857,Z2897,Z2897⟩,⟨Z3885,(R Z7348 u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4408,(R Z7512 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z5341 u96 96),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z5752,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3372,(R Z6982 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z361 71),Z4691,(R Z7651 u28 28),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),(R (R Z5431 u91 91) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6005,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3575,Z7101,Z3575,Z3575⟩⟩,⟨⟨Z641,Z5006,Z7779,Z641⟩,⟨Z1594,(R Z5519 u96 96),Z1594,Z1594⟩,⟨(R u51 Z2671 51),(R Z6783 u28 28),(R u51 Z2671 51),(R u51 Z2671 51)⟩,⟨Z3778,(R Z7251 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z817 1),(R Z5237 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u51 Z1771 51),(R Z5635 u96 96),(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u57 Z2946 57),Z6884,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4112,Z7385,Z4112,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4252,Z7437,(R u1 Z18 1)⟩,⟨(R u84 Z892 84),Z5271,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1848,Z5671,Z1848,Z1848⟩,⟨(R u57 (R u51 Z3033 51) 57),(R Z6907 u28 28),(R u57 (R u51 Z3033 51) 57),(R u57 (R u51 Z3033 51) 57)⟩⟩,⟨⟨Z265,(R Z4461 u96 96),(R Z7555 u116 116),Z265⟩,⟨Z1129,Z5366,Z1129,Z1129⟩,⟨Z2053,(R (R Z5789 u43 43) u107 107),Z2053,Z2053⟩,⟨Z3445,(R Z7017 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z436,(R Z4937 u91 91),(R Z7707 u104 104),Z436⟩,⟨(R Z1338 u122 122),(R (R (R Z5455 u43 43) u91 91) u107 107),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2452 u107 107),(R Z6665 u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3633,(R Z7140 u104 104),Z3633,Z3633⟩⟩,⟨⟨Z683,Z5032,(R Z7818 u104 104),Z683⟩,⟨(R u65 Z1692 65),(R (R Z5553 u43 43) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6813 u104 104),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3829,Z7293,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z35,Z4300,(R Z7459 u116 116),Z35⟩,⟨(R u84 Z1001 84),Z5295,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1905,Z5694,Z1905,Z1905⟩,⟨(R (R Z3235 u61 61) u64 64),Z6933,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4554 u43 43) u107 107),(R (R Z7595 u28 28) u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R (R Z5386 u43 43) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5812 u43 43) u107 107),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3491,Z7053,Z3491,Z3491⟩⟩,⟨⟨Z491,(R (R (R Z4957 u43 43) u91 91) u107 107),(R Z7740 u28 28),Z491⟩,⟨(R u94 Z1475 94),(R (R (R Z5477 u43 43) u91 91) u107 107),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u121 Z2541 121),Z6737,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3692,Z7173,Z3692,Z3692⟩⟩,⟨⟨(R u7 Z723 7),(R Z5193 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,(R Z5590 u96 96),Z1734,Z1734⟩,⟨Z2865,(R (R Z6843 u28 28) u104 104),Z2865,Z2865⟩,⟨Z3873,Z7326,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4364 u91 91),(R Z7491 u28 28),(R u65 Z67 65)⟩,⟨Z1044,(R Z5321 u91 91),Z1044,Z1044⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5723 u43 43) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3328,(R Z6957 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z333 71),Z4628,(R Z7621 u116 116),(R u71 Z333 71)⟩,⟨(R u84 Z1220 84),Z5415,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2295,Z5852,Z2295,Z2295⟩,⟨Z3546,Z7073,Z3546,Z3546⟩⟩,⟨⟨Z599,(R Z4989 u96 96),(R (R (R Z7761 u28 28) u104 104) u116 116),Z599⟩,⟨Z1555,(R Z5496 u91 91),Z1555,Z1555⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z6762 u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3753,Z7209,Z3753,Z3753⟩⟩,⟨⟨(R u12 Z777 12),(R Z5214 u91 91),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1755,(R (R (R Z5617 u43 43) u96 96) u107 107),Z1755,Z1755⟩,⟨(R (R Z2904 u54 54) u64 64),Z6863,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨(R Z4064 u91 91),(R (R Z7357 u28 28) u104 104),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4420,(R Z7517 u104 104),(R u12 Z159 12)⟩,⟨Z1088,(R Z5348 u96 96),Z1088,Z1088⟩,⟨(R u7 Z1997 7),(R (R Z5758 u43 43) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3378,(R Z6990 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z366 71),Z4719,Z7659,(R u71 Z366 71)⟩,⟨(R Z1282 u91 91),(R (R Z5435 u91 91) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2404,Z6245,Z2404,Z2404⟩,⟨Z3593,Z7112,Z3593,Z3593⟩⟩,⟨⟨Z649,Z5011,Z7784,Z649⟩,⟨(R (R Z1602 u91 91) u96 96),Z5524,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2678,Z6787,Z2678,Z2678⟩,⟨Z3787,Z7258,Z3787,Z3787⟩⟩,⟨⟨(R u65 Z845 65),(R Z5241 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1814 u115 115),(R Z5641 u96 96),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u121 Z2956 121),Z6888,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4192,(R Z7391 u104 104),Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4264 u96 96),Z7443,(R u65 Z22 65)⟩,⟨(R u84 Z902 84),Z5276,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,(R (R Z5676 u43 43) u107 107),Z1871,Z1871⟩,⟨(R (R Z3092 u44 44) u64 64),Z6918,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z270,(R (R Z4478 u43 43) u107 107),Z7571,Z270⟩,⟨(R u7 Z1139 7),Z5371,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R (R Z5794 u43 43) u107 107),Z2083,Z2083⟩,⟨Z3451,Z7024,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4943 u43 43) u107 107),(R Z7716 u116 116),(R u12 Z453 12)⟩,⟨(R Z1364 u28 28),(R Z5462 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6717,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3644,(R Z7147 u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u94 Z692 94),Z5038,(R Z7824 u104 104),(R u94 Z692 94)⟩,⟨(R u65 Z1700 65),Z5566,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2827,Z6818,Z2827,Z2827⟩,⟨Z3835,(R Z7297 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4315 u91 91),(R Z7466 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),Z5302,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1914,Z5702,Z1914,Z1914⟩,⟨(R (R Z3258 u125 125) u128 128),Z6937,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4584,Z7599,(R u71 Z320 71)⟩,⟨Z1182,Z5391,Z1182,Z1182⟩,⟨(R u108 Z2166 108),Z5817,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3503,(R Z7058 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z519 u43 43),(R Z4964 u91 91),(R Z7745 u28 28),(R Z519 u43 43)⟩,⟨Z1487,(R Z5481 u91 91),Z1487,Z1487⟩,⟨(R Z2556 u115 115),Z6742,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3708,(R Z7186 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z739 71),Z5198,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1739,(R Z5597 u96 96),Z1739,Z1739⟩,⟨(R Z2874 u115 115),Z6848,(R Z2874 u115 115),(R Z2874 u115 115)⟩,⟨Z3877,Z7334,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4372 u96 96),(R Z7496 u104 104),(R u65 Z71 65)⟩,⟨Z1053,(R Z5326 u91 91),Z1053,Z1053⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5734,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z3337,Z6968,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z337 7),Z4651,(R Z7633 u28 28),(R u7 Z337 7)⟩,⟨(R Z1232 u96 96),(R Z5419 u91 91),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5860,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3563,(R Z7077 u104 104),Z3563,Z3563⟩⟩,⟨⟨Z621,Z4994,Z7769,Z621⟩,⟨Z1562,(R Z5506 u91 91),Z1562,Z1562⟩,⟨(R u51 Z2620 51),Z6772,(R u51 Z2620 51),(R u51 Z2620 51)⟩,⟨Z3759,Z7227,Z3759,Z3759⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5220 u91 91),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1759,(R (R (R Z5622 u43 43) u96 96) u107 107),Z1759,Z1759⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6868,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,⟨Z4080,Z7367,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4427 u96 96),(R (R Z7526 u28 28) u104 104),(R u84 Z186 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5352,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z5766,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3385,(R Z6995 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z392 1),Z4728,Z7672,(R u1 Z392 1)⟩,⟨(R Z1312 u28 28),(R (R Z5441 u91 91) u96 96),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2427 u43 43),(R Z6341 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3609,Z7122,Z3609,Z3609⟩⟩,⟨⟨Z653,Z5017,(R Z7790 u104 104),Z653⟩,⟨Z1614,Z5532,Z1614,Z1614⟩,⟨Z2735,Z6794,Z2735,Z2735⟩,⟨Z3795,Z7265,Z3795,Z3795⟩⟩,⟨⟨(R u65 Z853 65),Z5248,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,(R Z5652 u96 96),Z1818,Z1818⟩,⟨(R u121 Z2963 121),Z6892,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4203 u96 96),Z7405,(R Z4203 u96 96),(R Z4203 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4224,Z7416,(R u1 Z5 1)⟩,⟨Z881,Z5258,Z881,Z881⟩,⟨Z1825,Z5660,Z1825,Z1825⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6898,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4439 u96 96),(R Z7541 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5357,Z1108,Z1108⟩,⟨Z2036,Z5777,Z2036,Z2036⟩,⟨Z3427,Z7002,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z421 65),Z4927,(R Z7688 u28 28),(R u65 Z421 65)⟩,⟨(R u94 Z1319 94),(R Z5446 u91 91),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2437,Z6469,Z2437,Z2437⟩,⟨Z3615,(R Z7130 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5022 u43 43) u107 107),(R Z7798 u104 104),(R (R Z675 u30 30) u46 46)⟩,⟨Z1659,(R (R Z5542 u43 43) u107 107),Z1659,Z1659⟩,⟨Z2757,Z6806,Z2757,Z2757⟩,⟨Z3805,(R Z7273 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4276,(R (R Z7448 u28 28) u104 104),(R u65 Z28 65)⟩,⟨Z915,(R (R Z5282 u43 43) u107 107),Z915,Z915⟩,⟨Z1893,Z5681,Z1893,Z1893⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6924,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z291,(R (R Z4520 u43 43) u107 107),(R Z7586 u116 116),Z291⟩,⟨(R u7 Z1149 7),Z5378,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),(R (R Z5800 u43 43) u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3458,Z7041,Z3458,Z3458⟩⟩,⟨⟨Z476,Z4950,(R (R Z7725 u104 104) u116 116),Z476⟩,⟨Z1461,(R Z5469 u91 91),Z1461,Z1461⟩,⟨Z2507,Z6725,Z2507,Z2507⟩,⟨Z3665,Z7160,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z710 7),Z5044,(R (R Z7835 u104 104) u116 116),(R u7 Z710 7)⟩,⟨Z1718,Z5582,Z1718,Z1718⟩,⟨(R u51 Z2836 51),Z6833,(R u51 Z2836 51),(R u51 Z2836 51)⟩,⟨Z3860,(R Z7302 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4328 u91 91),(R Z7474 u104 104),(R u1 Z44 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5313 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1923,Z5711,Z1923,Z1923⟩,⟨Z3317,Z6943,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4612 u43 43) u107 107),(R Z7607 u104 104),(R u71 Z326 71)⟩,⟨(R Z1203 u20 20),Z5401,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2280 108),Z5835,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3522,(R Z7063 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u12 Z547 12),Z4978,(R Z7751 u28 28),(R u12 Z547 12)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R Z5487 u91 91),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R Z2585 u54 54),Z6751,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3733,Z7195,Z3733,Z3733⟩⟩,⟨⟨(R u71 Z748 71),Z5204,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1746,(R Z5607 u96 96),Z1746,Z1746⟩,⟨Z2884,(R Z6854 u116 116),Z2884,Z2884⟩,⟨Z3882,(R Z7341 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4392,Z7506,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1073,Z5338,Z1073,Z1073⟩,⟨(R u7 Z1984 7),Z5748,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3353,Z6976,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),Z4671,(R Z7645 u28 28),(R u7 Z342 7)⟩,⟨(R u57 Z1245 57),(R Z5424 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5872,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3570,Z7089,Z3570,Z3570⟩⟩,⟨⟨Z635,Z5000,Z7775,Z635⟩,⟨Z1577,(R (R (R Z5512 u43 43) u96 96) u107 107),Z1577,Z1577⟩,⟨(R u51 Z2667 51),Z6780,(R u51 Z2667 51),(R u51 Z2667 51)⟩,⟨Z3764,(R Z7248 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5233,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1764,(R Z5630 u96 96),Z1764,Z1764⟩,⟨(R u57 Z2940 57),(R Z6875 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4096,Z7377,Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4244,Z7427,(R u1 Z13 1)⟩,⟨(R Z887 u20 20),Z5266,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1834,Z5666,Z1834,Z1834⟩,⟨(R u57 Z3022 57),Z6903,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4448 u96 96),(R Z7550 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 Z1116 94),Z5362,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2044,Z5785,Z2044,Z2044⟩,⟨Z3439,Z7009,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z428 65),Z4933,(R Z7696 u28 28),(R u65 Z428 65)⟩,⟨(R u94 Z1326 94),(R Z5452 u91 91),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2449 u107 107),Z6589,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3619,(R (R Z7135 u28 28) u116 116),Z3619,Z3619⟩⟩,⟨⟨Z679,(R (R Z5028 u43 43) u107 107),(R Z7809 u104 104),Z679⟩,⟨(R u1 Z1672 1),Z5549,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6810,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3823,(R Z7281 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4284,Z7455,(R u65 Z32 65)⟩,⟨(R u84 Z997 84),Z5290,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1900,Z5687,Z1900,Z1900⟩,⟨(R (R Z3232 u61 61) u64 64),Z6929,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z297,Z4540,(R Z7591 u28 28),Z297⟩,⟨(R u71 Z1165 71),(R (R Z5382 u43 43) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,(R (R Z5805 u43 43) u107 107),Z2136,Z2136⟩,⟨Z3475,Z7047,Z3475,Z3475⟩⟩,⟨⟨(R Z488 u76 76),(R Z4954 u91 91),(R (R Z7736 u28 28) u104 104),(R Z488 u76 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R (R Z5473 u43 43) u91 91) u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 (R u51 Z2518 51) 57),Z6733,(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩,⟨Z3689,(R (R Z7165 u104 104) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z719 7),Z5053,(R Z7842 u116 116),(R u7 Z719 7)⟩,⟨Z1729,(R Z5587 u96 96),Z1729,Z1729⟩,⟨Z2855,(R Z6840 u28 28),Z2855,Z2855⟩,⟨Z3864,Z7321,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4343 u91 91),(R (R Z7481 u104 104) u116 116),(R u65 Z64 65)⟩,⟨Z1023,(R Z5317 u91 91),Z1023,Z1023⟩,⟨Z1931,Z5716,Z1931,Z1931⟩,⟨Z3325,Z6952,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4616 u43 43) u107 107),(R Z7616 u116 116),(R u71 Z330 71)⟩,⟨(R u84 Z1209 84),Z5406,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z5848,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3531,Z7070,Z3531,Z3531⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),(R Z4983 u96 96),(R Z7756 u28 28),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5492 u91 91),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6757,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3739,(R Z7200 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5209 u91 91) u96 96),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1752,(R Z5614 u96 96),Z1752,Z1752⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6858 u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨Z3886,Z7350,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4412,Z7513,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R (R Z5343 u43 43) u96 96) u107 107),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R (R Z5753 u43 43) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3373,Z6983,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z362 71),Z4692,Z7653,(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),(R (R Z5432 u91 91) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2347 u125 125),Z6041,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3579,(R Z7102 u104 104),Z3579,Z3579⟩⟩,⟨⟨Z644,Z5008,(R Z7780 u116 116),Z644⟩,⟨Z1595,Z5521,Z1595,Z1595⟩,⟨(R u51 Z2672 51),Z6784,(R u51 Z2672 51),(R u51 Z2672 51)⟩,⟨Z3780,(R (R Z7252 u28 28) u104 104),Z3780,Z3780⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5238 u43 43) u96 96) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u51 Z1777 51),(R Z5636 u96 96),(R u51 Z1777 51),(R u51 Z1777 51)⟩,⟨(R u57 Z2947 57),Z6885,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4116,(R Z7386 u116 116),Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4256 u91 91),Z7438,(R u65 Z19 65)⟩,⟨(R u84 Z894 84),Z5273,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u108 Z1853 108),(R (R Z5672 u43 43) u107 107),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z3045 121),Z6911,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z267,(R Z4464 u96 96),Z7556,Z267⟩,⟨(R u7 Z1132 7),Z5367,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2054,(R (R Z5790 u43 43) u107 107),Z2054,Z2054⟩,⟨Z3446,Z7019,Z3446,Z3446⟩⟩,⟨⟨Z440,(R Z4939 u96 96),(R Z7710 u116 116),Z440⟩,⟨Z1358,(R Z5457 u91 91),Z1358,Z1358⟩,⟨(R Z2453 u107 107),Z6713,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3635,(R Z7143 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u94 Z686 94),Z5033,Z7820,(R u94 Z686 94)⟩,⟨(R u65 Z1694 65),(R (R Z5556 u43 43) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2771 u125 125),Z6815,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3830,Z7294,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4304,Z7461,(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),Z5296,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1908,Z5695,Z1908,Z1908⟩,⟨Z3254,Z6934,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4555 u43 43) u107 107),(R Z7596 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R (R Z5387 u43 43) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2161 u46 46),(R (R Z5814 u43 43) u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3498,Z7054,Z3498,Z3498⟩⟩,⟨⟨(R Z492 u76 76),(R Z4958 u91 91),(R Z7741 u28 28),(R Z492 u76 76)⟩,⟨(R u94 Z1476 94),(R (R (R Z5478 u43 43) u91 91) u107 107),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u121 Z2542 121),(R Z6738 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3694,Z7179,Z3694,Z3694⟩⟩,⟨⟨(R u7 Z725 7),(R Z5195 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,(R Z5591 u96 96),Z1735,Z1735⟩,⟨Z2866,(R Z6845 u28 28),Z2866,Z2866⟩,⟨Z3874,(R Z7327 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4367 u91 91),Z7492,(R u65 Z68 65)⟩,⟨Z1046,(R Z5323 u91 91),Z1046,Z1046⟩,⟨Z1957,(R (R Z5724 u43 43) u107 107),Z1957,Z1957⟩,⟨Z3331,(R Z6961 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z334,Z4636,Z7622,Z334⟩,⟨(R u84 Z1221 84),Z5416,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2310,Z5857,Z2310,Z2310⟩,⟨Z3547,Z7074,Z3547,Z3547⟩⟩,⟨⟨Z609,(R Z4990 u96 96),(R (R Z7762 u28 28) u104 104),Z609⟩,⟨Z1556,(R Z5497 u91 91),Z1556,Z1556⟩,⟨(R u51 Z2617 51),Z6764,(R u51 Z2617 51),(R u51 Z2617 51)⟩,⟨Z3754,(R Z7213 u116 116),Z3754,Z3754⟩⟩,⟨⟨Z782,(R Z5215 u91 91),Z782,Z782⟩,⟨Z1756,(R (R (R Z5618 u43 43) u96 96) u107 107),Z1756,Z1756⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z6864 u104 104),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩,⟨Z4068,(R (R Z7360 u28 28) u116 116),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4422 u96 96),(R Z7520 u116 116),(R Z164 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5349 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),(R (R Z5759 u43 43) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3380,(R Z6992 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z368 71),Z4720,Z7661,(R u71 Z368 71)⟩,⟨Z1288,(R (R Z5436 u91 91) u96 96),Z1288,Z1288⟩,⟨Z2415,(R Z6309 u28 28),Z2415,Z2415⟩,⟨Z3594,(R Z7113 u104 104),Z3594,Z3594⟩⟩,⟨⟨Z650,(R (R Z5012 u43 43) u107 107),(R Z7785 u116 116),Z650⟩,⟨(R Z1603 u96 96),Z5526,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2680,(R Z6788 u104 104),Z2680,Z2680⟩,⟨Z3789,Z7259,Z3789,Z3789⟩⟩,⟨⟨(R u65 Z847 65),(R Z5243 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z5642 u96 96),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u121 Z2957 121),Z6889,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4195 u91 91),Z7396,(R Z4195 u91 91),(R Z4195 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4265,(R Z7444 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z903 84),(R (R Z5277 u43 43) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1873,(R (R Z5677 u43 43) u107 107),Z1873,Z1873⟩,⟨(R (R Z3093 u28 28) u64 64),Z6919,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z271,(R (R Z4480 u43 43) u107 107),Z7572,Z271⟩,⟨(R u7 Z1141 7),(R (R Z5373 u43 43) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R (R Z5795 u43 43) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3452,(R Z7025 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u12 Z456 12),Z4944,(R Z7718 u104 104),(R u12 Z456 12)⟩,⟨(R Z1366 u28 28),(R Z5463 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6718,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3645,(R Z7150 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u94 Z695 94),Z5039,(R (R Z7825 u104 104) u116 116),(R u94 Z695 94)⟩,⟨(R u65 Z1701 65),Z5571,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2828,Z6822,Z2828,Z2828⟩,⟨Z3837,Z7298,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4316 u91 91),Z7468,(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),Z5308,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1919,Z5703,Z1919,Z1919⟩,⟨(R (R Z3259 u125 125) u128 128),Z6938,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4594 u43 43) u107 107),Z7602,(R u71 Z321 71)⟩,⟨Z1184,Z5394,Z1184,Z1184⟩,⟨Z2171,Z5820,Z2171,Z2171⟩,⟨Z3505,Z7059,Z3505,Z3505⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4965 u91 91),(R (R Z7746 u28 28) u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨Z1490,(R Z5482 u91 91),Z1490,Z1490⟩,⟨Z2560,(R Z6743 u104 104),Z2560,Z2560⟩,⟨Z3710,Z7189,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5199 u43 43) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1740,(R Z5598 u96 96),Z1740,Z1740⟩,⟨Z2875,Z6849,Z2875,Z2875⟩,⟨Z3878,Z7336,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z88,Z4374,(R Z7499 u116 116),Z88⟩,⟨Z1058,(R Z5327 u96 96),Z1058,Z1058⟩,⟨(R (R Z1975 u110 110) u118 118),Z5736,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3339,(R Z6969 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z338 7),Z4652,Z7634,(R u7 Z338 7)⟩,⟨Z1235,(R Z5420 u91 91),Z1235,Z1235⟩,⟨(R (R Z2320 u46 46) u61 61),Z5861,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3564,(R Z7080 u116 116),Z3564,Z3564⟩⟩,⟨⟨Z623,Z4995,Z7770,Z623⟩,⟨Z1563,(R Z5508 u91 91),Z1563,Z1563⟩,⟨(R u51 Z2623 51),Z6773,(R u51 Z2623 51),(R u51 Z2623 51)⟩,⟨Z3760,Z7232,Z3760,Z3760⟩⟩,⟨⟨(R Z806 u76 76),(R Z5221 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1760,(R (R (R Z5623 u43 43) u96 96) u107 107),Z1760,Z1760⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z6869 u104 104),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩,⟨Z4084,Z7369,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4428 u96 96),Z7532,(R Z189 u76 76)⟩,⟨Z1103,Z5353,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z5767,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3386,(R (R Z6996 u28 28) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u1 Z398 1),Z4732,(R Z7673 u104 104),(R u1 Z398 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5442 u91 91) u96 96),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2429,Z6377,Z2429,Z2429⟩,⟨Z3610,(R Z7123 u104 104),Z3610,Z3610⟩⟩,⟨⟨Z654,Z5018,(R Z7794 u116 116),Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5536,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6795,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3799,Z7266,Z3799,Z3799⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5249 u43 43) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z5653,Z1819,Z1819⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6893,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨(R Z4204 u96 96),(R Z7409 u116 116),(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4227,Z7417,(R u1 Z6 1)⟩,⟨Z882,(R (R Z5259 u43 43) u107 107),Z882,Z882⟩,⟨Z1828,Z5662,Z1828,Z1828⟩,⟨Z3018,(R Z6899 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4440 u96 96),(R Z7544 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u94 Z1110 94),Z5359,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2038,Z5778,Z2038,Z2038⟩,⟨Z3428,Z7003,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z422 65),Z4929,(R Z7690 u28 28),(R u65 Z422 65)⟩,⟨(R u94 Z1320 94),(R Z5447 u91 91),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2441,(R Z6545 u28 28),Z2441,Z2441⟩,⟨Z3616,(R Z7131 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5025 u43 43) u107 107),(R Z7801 u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1663 1),Z5543,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2758,Z6807,Z2758,Z2758⟩,⟨Z3806,(R Z7276 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4278 u43 43) u107 107),(R Z7450 u28 28),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5283 u43 43) u107 107),Z917,Z917⟩,⟨Z1894,Z5683,Z1894,Z1894⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6925,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z294,Z4524,(R Z7588 u28 28),Z294⟩,⟨(R u71 Z1158 71),Z5379,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),(R (R Z5801 u43 43) u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3469,Z7042,Z3469,Z3469⟩⟩,⟨⟨Z484,Z4951,(R Z7733 u28 28),Z484⟩,⟨Z1464,(R Z5470 u91 91),Z1464,Z1464⟩,⟨(R u57 (R u51 Z2509 51) 57),(R Z6726 u104 104),(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩,⟨Z3670,(R Z7161 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z713 7),Z5045,(R Z7836 u104 104),(R u7 Z713 7)⟩,⟨Z1723,Z5583,Z1723,Z1723⟩,⟨Z2849,(R Z6834 u104 104),Z2849,Z2849⟩,⟨Z3861,(R Z7305 u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4334 u43 43) u91 91) u107 107),Z7476,(R u1 Z45 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5314 u91 91) u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1924,Z5713,Z1924,Z1924⟩,⟨Z3319,(R Z6944 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4613 u43 43) u107 107),(R Z7610 u116 116),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),Z5402,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 Z2282 108),Z5837,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3524,(R Z7066 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u12 Z548 12),(R Z4979 u96 96),(R (R Z7752 u28 28) u116 116),(R u12 Z548 12)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5488 u91 91),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R Z2586 u54 54),Z6752,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3735,Z7196,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z749 71),Z5206,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1749,(R (R (R Z5608 u43 43) u96 96) u107 107),Z1749,Z1749⟩,⟨Z2885,Z6855,Z2885,Z2885⟩,⟨Z3883,Z7342,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4396,(R Z7507 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1074,Z5339,Z1074,Z1074⟩,⟨(R u7 Z1986 7),Z5749,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3357,Z6979,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z343 7),Z4680,(R Z7646 u28 28),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R Z5425 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5977,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3572,(R Z7090 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z637,Z5001,Z7776,Z637⟩,⟨Z1578,(R Z5514 u96 96),Z1578,Z1578⟩,⟨(R u51 Z2668 51),Z6781,(R u51 Z2668 51),(R u51 Z2668 51)⟩,⟨Z3775,(R Z7249 u28 28),Z3775,Z3775⟩⟩,⟨⟨Z811,Z5234,Z811,Z811⟩,⟨Z1765,(R Z5632 u96 96),Z1765,Z1765⟩,⟨(R u57 Z2941 57),(R (R Z6876 u104 104) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4100,Z7380,Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4248,Z7428,(R u1 Z15 1)⟩,⟨(R Z888 u20 20),(R (R Z5268 u43 43) u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1837,Z5669,Z1837,Z1837⟩,⟨(R u57 (R u51 Z3029 51) 57),Z6905,(R u57 (R u51 Z3029 51) 57),(R u57 (R u51 Z3029 51) 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4455 u96 96),(R Z7552 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 Z1119 94),Z5363,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2047,Z5786,Z2047,Z2047⟩,⟨Z3441,(R Z7011 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z430 65),Z4935,Z7699,(R u65 Z430 65)⟩,⟨Z1328,(R Z5453 u91 91),Z1328,Z1328⟩,⟨(R Z2450 u107 107),Z6597,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3620,Z7138,Z3620,Z3620⟩⟩,⟨⟨Z680,Z5029,(R (R Z7810 u104 104) u116 116),Z680⟩,⟨(R u1 Z1675 1),Z5550,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6811,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3824,Z7282,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4292,(R Z7456 u104 104),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),Z5292,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,Z5690,Z1902,Z1902⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6930 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z298,Z4544,(R (R Z7592 u28 28) u104 104),Z298⟩,⟨(R u71 Z1167 71),(R (R Z5383 u43 43) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,(R (R Z5806 u43 43) u107 107),Z2145,Z2145⟩,⟨Z3488,(R Z7048 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z489 u76 76),(R Z4955 u91 91),(R Z7738 u28 28),(R Z489 u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5474 u43 43) u91 91) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 (R u51 Z2521 51) 57),Z6735,(R u57 (R u51 Z2521 51) 57),(R u57 (R u51 Z2521 51) 57)⟩,⟨Z3690,(R Z7166 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u7 Z720 7),Z5054,(R (R Z7846 u104 104) u116 116),(R u7 Z720 7)⟩,⟨Z1730,(R Z5588 u96 96),Z1730,Z1730⟩,⟨Z2859,(R Z6841 u28 28),Z2859,Z2859⟩,⟨Z3866,(R Z7322 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4347 u91 91),(R Z7482 u104 104),(R u65 Z65 65)⟩,⟨Z1032,(R (R (R Z5318 u43 43) u91 91) u107 107),Z1032,Z1032⟩,⟨Z1937,(R (R Z5718 u43 43) u107 107),Z1937,Z1937⟩,⟨Z3326,Z6953,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4619 u43 43) u107 107),(R Z7618 u104 104),(R u71 Z331 71)⟩,⟨Z1212,Z5407,Z1212,Z1212⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),Z5849,(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,⟨Z3534,Z7071,Z3534,Z3534⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),(R Z4985 u96 96),(R (R Z7757 u28 28) u116 116),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨Z1553,(R Z5493 u91 91),Z1553,Z1553⟩,⟨(R (R Z2610 u116 116) u122 122),Z6758,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3750,Z7203,Z3750,Z3750⟩⟩,⟨⟨(R u12 Z771 12),(R Z5210 u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1753,(R Z5615 u96 96),Z1753,Z1753⟩,⟨(R (R Z2900 u54 54) u64 64),Z6860,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z4056,(R Z7353 u28 28),Z4056,Z4056⟩⟩⟩,⟨⟨⟨Z141,Z4416,Z7515,Z141⟩,⟨Z1079,(R Z5344 u96 96),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R (R Z5754 u43 43) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3375,Z6985,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z363 71),Z4712,Z7654,(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R (R Z5433 u91 91) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2401,(R Z6081 u104 104),Z2401,Z2401⟩,⟨Z3589,Z7107,Z3589,Z3589⟩⟩,⟨⟨Z646,Z5009,Z7781,Z646⟩,⟨(R (R Z1600 u91 91) u96 96),Z5522,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u51 Z2674 51),Z6785,(R u51 Z2674 51),(R u51 Z2674 51)⟩,⟨Z3782,(R Z7254 u28 28),Z3782,Z3782⟩⟩,⟨⟨(R u65 Z840 65),(R Z5239 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1787 u43 43),(R Z5637 u96 96),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6886,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4120,(R Z7389 u104 104),Z4120,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4260,(R Z7439 u104 104),(R u65 Z20 65)⟩,⟨Z897,Z5274,Z897,Z897⟩,⟨(R u108 Z1859 108),(R (R Z5673 u43 43) u107 107),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u115 115),(R Z6915 u116 116),(R (R (R Z3069 u91 91) u107 107) u115 115),(R (R (R Z3069 u91 91) u107 107) u115 115)⟩⟩,⟨⟨Z268,(R Z4467 u96 96),(R (R Z7559 u104 104) u116 116),Z268⟩,⟨(R u7 Z1135 7),Z5369,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2055,(R (R Z5792 u43 43) u107 107),Z2055,Z2055⟩,⟨Z3447,(R Z7020 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z446,Z4940,Z7712,Z446⟩,⟨(R Z1362 u28 28),(R Z5458 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2454,Z6715,Z2454,Z2454⟩,⟨Z3641,Z7144,Z3641,Z3641⟩⟩,⟨⟨Z689,Z5034,(R Z7821 u116 116),Z689⟩,⟨(R u65 Z1695 65),(R (R Z5557 u43 43) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,(R Z6816 u116 116),Z2825,Z2825⟩,⟨Z3832,Z7295,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4308,Z7462,(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),Z5300,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1909,Z5696,Z1909,Z1909⟩,⟨Z3255,Z6935,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z318 71),Z4574,Z7597,(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R (R Z5388 u43 43) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5815 u43 43) u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3500,Z7055,Z3500,Z3500⟩⟩,⟨⟨Z493,(R Z4960 u91 91),(R Z7742 u28 28),Z493⟩,⟨Z1484,(R (R (R Z5479 u43 43) u91 91) u107 107),Z1484,Z1484⟩,⟨(R u121 Z2550 121),Z6739,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3696,Z7182,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z733 71),Z5196,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1736,(R Z5592 u96 96),Z1736,Z1736⟩,⟨(R Z2872 u115 115),(R (R Z6846 u28 28) u116 116),(R Z2872 u115 115),(R Z2872 u115 115)⟩,⟨Z3875,Z7329,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4368 u91 91),Z7494,(R u65 Z69 65)⟩,⟨Z1047,(R Z5324 u91 91),Z1047,Z1047⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z5725,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨Z3333,Z6962,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z335 7),Z4640,(R (R Z7625 u104 104) u116 116),(R u7 Z335 7)⟩,⟨Z1224,Z5417,Z1224,Z1224⟩,⟨(R (R Z2316 u46 46) u61 61),Z5858,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3548,Z7075,Z3548,Z3548⟩⟩,⟨⟨Z615,Z4992,(R (R Z7766 u28 28) u116 116),Z615⟩,⟨Z1557,(R Z5498 u91 91),Z1557,Z1557⟩,⟨(R u51 Z2618 51),Z6766,(R u51 Z2618 51),(R u51 Z2618 51)⟩,⟨Z3756,(R Z7217 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z788,(R Z5216 u91 91),Z788,Z788⟩,⟨Z1757,(R (R (R Z5619 u43 43) u96 96) u107 107),Z1757,Z1757⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6866,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨(R Z4072 u96 96),Z7363,(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4423 u96 96),(R Z7522 u28 28),(R u84 Z179 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5350 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R (R Z5760 u43 43) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3382,(R Z6993 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R Z386 u104 104),Z4724,Z7667,(R Z386 u104 104)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5437 u91 91) u96 96),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2423 u43 43),Z6313,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3596,(R Z7118 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z651,Z5013,(R Z7788 u104 104),Z651⟩,⟨(R (R Z1604 u91 91) u96 96),Z5529,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2692 u20 20),(R Z6791 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3793,Z7262,Z3793,Z3793⟩⟩,⟨⟨(R u65 Z849 65),(R Z5245 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1816 u107 107) u115 115),(R Z5648 u96 96),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u121 Z2961 121),Z6890,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4196 u91 91),Z7398,(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4266,(R Z7445 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),(R (R Z5278 u43 43) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1876,(R (R Z5678 u43 43) u107 107),Z1876,Z1876⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6920,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z286,Z4484,Z7577,Z286⟩,⟨(R u7 Z1143 7),Z5374,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2100 57),(R (R Z5796 u43 43) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3454,(R (R Z7029 u104 104) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z457,Z4946,Z7720,Z457⟩,⟨(R u84 Z1435 84),(R (R (R Z5464 u43 43) u91 91) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6719,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3651,(R Z7153 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R Z700 u110 110),Z5040,(R Z7826 u104 104),(R Z700 u110 110)⟩,⟨(R u65 Z1703 65),Z5574,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u51 Z2830 51),Z6823,(R u51 Z2830 51),(R u51 Z2830 51)⟩,⟨Z3841,Z7299,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4319 u91 91) u96 96),(R Z7469 u104 104),(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),Z5309,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1920,Z5704,Z1920,Z1920⟩,⟨(R (R Z3260 u125 125) u128 128),Z6939,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4595 u43 43) u107 107),(R Z7603 u116 116),(R u71 Z322 71)⟩,⟨Z1191,Z5395,Z1191,Z1191⟩,⟨(R u108 Z2177 108),Z5821,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3517,Z7060,Z3517,Z3517⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4966 u96 96),(R Z7747 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1499 u125 125),(R Z5484 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2576,Z6745,Z2576,Z2576⟩,⟨Z3712,Z7191,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z742 71),Z5200,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,(R (R (R Z5599 u43 43) u96 96) u107 107),Z1741,Z1741⟩,⟨(R Z2876 u115 115),Z6850,(R Z2876 u115 115),(R Z2876 u115 115)⟩,⟨Z3879,Z7337,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4380,(R Z7502 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1067,Z5328,Z1067,Z1067⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5739,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z3341,(R Z6972 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z339 7),Z4663,Z7636,(R u7 Z339 7)⟩,⟨(R u57 Z1239 57),(R Z5421 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2332,Z5862,Z2332,Z2332⟩,⟨Z3566,Z7083,Z3566,Z3566⟩⟩,⟨⟨Z625,Z4996,(R Z7771 u104 104),Z625⟩,⟨Z1564,(R Z5509 u96 96),Z1564,Z1564⟩,⟨(R u51 Z2629 51),(R Z6774 u104 104),(R u51 Z2629 51),(R u51 Z2629 51)⟩,⟨Z3761,(R Z7236 u116 116),Z3761,Z3761⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5222 u96 96),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1761,(R (R (R Z5624 u43 43) u96 96) u107 107),Z1761,Z1761⟩,⟨(R u57 Z2933 57),Z6871,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R (R Z4087 u43 43) u107 107),Z7371,(R (R Z4087 u43 43) u107 107),(R (R Z4087 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4434 u43 43) u96 96) u107 107),Z7533,Z194⟩,⟨(R u94 Z1104 94),(R (R Z5354 u43 43) u107 107),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2023 71),Z5768,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3388,(R Z6998 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z405 1),Z4921,Z7675,(R u1 Z405 1)⟩,⟨(R u94 Z1315 94),(R Z5443 u91 91),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2430,(R Z6409 u28 28),Z2430,Z2430⟩,⟨Z3611,(R Z7126 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z657,Z5019,Z7795,Z657⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5539,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6799,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3800,(R Z7267 u104 104),Z3800,Z3800⟩⟩,⟨⟨(R u65 Z856 65),Z5250,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R (R Z5654 u43 43) u107 107),Z1821,Z1821⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6894,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4211,Z7411,Z4211,Z4211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4232,(R Z7418 u104 104),(R u1 Z7 1)⟩,⟨Z883,Z5262,Z883,Z883⟩,⟨Z1830,(R (R Z5663 u43 43) u107 107),Z1830,Z1830⟩,⟨(R u57 Z3019 57),Z6900,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4443 u96 96),Z7546,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u94 Z1113 94),Z5360,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2041,Z5783,Z2041,Z2041⟩,⟨Z3433,Z7006,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z424 65),Z4930,(R Z7691 u28 28),(R u65 Z424 65)⟩,⟨Z1322,(R Z5448 u91 91),Z1322,Z1322⟩,⟨Z2443,Z6577,Z2443,Z2443⟩,⟨Z3617,(R (R Z7132 u28 28) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5026 u43 43) u107 107),(R Z7803 u104 104),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z5545,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2761,(R Z6808 u28 28),Z2761,Z2761⟩,⟨Z3809,(R Z7278 u104 104),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4279 u43 43) u107 107),(R (R Z7451 u28 28) u116 116),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),(R (R Z5284 u43 43) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1898,Z5684,Z1898,Z1898⟩,⟨Z3211,Z6926,Z3211,Z3211⟩⟩,⟨⟨Z295,Z4528,(R Z7589 u28 28),Z295⟩,⟨(R u71 Z1161 71),Z5380,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),(R (R Z5803 u43 43) u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3470,(R Z7043 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z486,(R Z4952 u91 91),(R Z7734 u28 28),Z486⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5471 u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z6729 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3675,Z7162,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z714 7),Z5046,(R Z7840 u116 116),(R u7 Z714 7)⟩,⟨Z1724,Z5584,Z1724,Z1724⟩,⟨Z2853,(R Z6837 u116 116),Z2853,Z2853⟩,⟨Z3862,Z7314,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4336 u43 43) u91 91) u107 107),(R Z7477 u116 116),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5315 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1925,Z5714,Z1925,Z1925⟩,⟨Z3321,(R Z6949 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4614 u43 43) u107 107),Z7612,(R u71 Z328 71)⟩,⟨Z1206,Z5404,Z1206,Z1206⟩,⟨(R u108 Z2285 108),Z5839,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3528,Z7068,Z3528,Z3528⟩⟩,⟨⟨(R u12 Z551 12),(R Z4981 u96 96),(R Z7753 u28 28),(R u12 Z551 12)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5490 u91 91),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2596,Z6753,Z2596,Z2596⟩,⟨Z3737,(R Z7197 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z751 71),Z5207,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1750,(R Z5609 u96 96),Z1750,Z1750⟩,⟨Z2888,Z6856,Z2888,Z2888⟩,⟨Z3884,Z7347,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4400,(R Z7510 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1075,(R Z5340 u96 96),Z1075,Z1075⟩,⟨(R u7 Z1987 7),Z5750,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3359,(R Z6980 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z344 7),Z4684,(R (R Z7647 u28 28) u104 104),(R u7 Z344 7)⟩,⟨(R u121 Z1268 121),(R Z5429 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6001,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3574,(R Z7097 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z638,Z5005,(R Z7777 u104 104),Z638⟩,⟨Z1579,(R Z5515 u96 96),Z1579,Z1579⟩,⟨(R u51 Z2669 51),Z6782,(R u51 Z2669 51),(R u51 Z2669 51)⟩,⟨Z3776,(R Z7250 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u1 Z814 1),(R Z5235 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u51 Z1768 51),(R Z5634 u96 96),(R u51 Z1768 51),(R u51 Z1768 51)⟩,⟨(R u57 Z2945 57),(R Z6881 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4108,(R Z7383 u104 104),Z4108,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4251,Z7435,(R u1 Z17 1)⟩,⟨(R u84 Z891 84),Z5269,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u108 Z1846 108),Z5670,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z3031 57),Z6906,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z247,(R Z4456 u96 96),Z7554,Z247⟩,⟨(R Z1125 u118 118),(R (R Z5364 u43 43) u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2052,Z5787,Z2052,Z2052⟩,⟨Z3443,(R Z7014 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z431 65),Z4936,Z7705,(R u65 Z431 65)⟩,⟨(R u94 Z1331 94),(R Z5454 u91 91),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2451,(R Z6653 u104 104),Z2451,Z2451⟩,⟨Z3632,Z7139,Z3632,Z3632⟩⟩,⟨⟨(R u94 Z681 94),Z5030,(R Z7815 u116 116),(R u94 Z681 94)⟩,⟨(R u65 Z1689 65),(R (R Z5552 u43 43) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6812,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3827,(R (R Z7285 u104 104) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4298,Z7458,(R u65 Z34 65)⟩,⟨(R u84 Z999 84),Z5294,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1903,Z5692,Z1903,Z1903⟩,⟨(R (R Z3234 u61 61) u64 64),Z6932,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4545,(R Z7594 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R (R Z5384 u43 43) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5811 u43 43) u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3489,(R Z7051 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z490 u76 76),(R Z4956 u91 91),(R (R Z7739 u28 28) u116 116),(R Z490 u76 76)⟩,⟨(R u94 Z1474 94),(R (R (R Z5475 u43 43) u91 91) u107 107),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u121 Z2538 121),Z6736,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3691,(R Z7172 u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z722 7),Z5056,(R (R Z7848 u104 104) u116 116),(R u7 Z722 7)⟩,⟨Z1731,(R (R (R Z5589 u43 43) u96 96) u107 107),Z1731,Z1731⟩,⟨Z2860,(R Z6842 u28 28),Z2860,Z2860⟩,⟨Z3868,Z7323,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4359 u91 91),(R Z7488 u116 116),(R u65 Z66 65)⟩,⟨Z1036,(R Z5319 u91 91),Z1036,Z1036⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5722 u43 43) u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3327,(R Z6954 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4620 u43 43) u107 107),Z7620,(R u71 Z332 71)⟩,⟨(R u84 Z1215 84),Z5413,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z5850,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,⟨Z3545,(R Z7072 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z4987 u96 96),(R (R Z7760 u28 28) u104 104),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1554,(R Z5495 u91 91),Z1554,Z1554⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6759 u104 104),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3752,Z7204,Z3752,Z3752⟩⟩,⟨⟨Z774,(R (R (R Z5213 u43 43) u91 91) u107 107),Z774,Z774⟩,⟨Z1754,(R Z5616 u96 96),Z1754,Z1754⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6861 u116 116),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4060,(R Z7356 u28 28),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4419,Z7516,(R u12 Z156 12)⟩,⟨Z1082,(R Z5346 u96 96),Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R (R Z5755 u43 43) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3376,Z6986,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z365 71),Z4716,(R Z7658 u116 116),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5434 u43 43) u91 91) u96 96) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2403,Z6209,Z2403,Z2403⟩,⟨Z3591,(R Z7108 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z647,Z5010,(R Z7782 u104 104),Z647⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5523 u43 43) u107 107),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2677,Z6786,Z2677,Z2677⟩,⟨Z3783,(R (R Z7255 u28 28) u116 116),Z3783,Z3783⟩⟩,⟨⟨(R u65 Z843 65),(R Z5240 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1813 u107 107),(R Z5639 u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2955 121),Z6887,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4191,(R (R Z7390 u104 104) u116 116),Z4191,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4263 u96 96),(R Z7442 u116 116),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),Z5275,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5674 u43 43) u107 107),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z3071,Z6917,Z3071,Z3071⟩⟩,⟨⟨Z269,(R Z4468 u96 96),(R Z7568 u28 28),Z269⟩,⟨(R u7 Z1137 7),Z5370,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2056,(R (R Z5793 u43 43) u107 107),Z2056,Z2056⟩,⟨Z3449,(R Z7022 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u12 Z452 12),Z4942,(R Z7713 u104 104),(R u12 Z452 12)⟩,⟨(R Z1363 u28 28),(R Z5460 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2463,Z6716,Z2463,Z2463⟩,⟨Z3642,Z7146,Z3642,Z3642⟩⟩,⟨⟨(R u94 Z690 94),Z5036,Z7822,(R u94 Z690 94)⟩,⟨(R u65 Z1698 65),(R (R Z5558 u43 43) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u51 Z2826 51),Z6817,(R u51 Z2826 51),(R u51 Z2826 51)⟩,⟨Z3833,Z7296,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4312,(R Z7463 u104 104),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),Z5301,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1911,Z5697,Z1911,Z1911⟩,⟨Z3257,(R Z6936 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z319 71),Z4576,Z7598,(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R Z5389 u43 43) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2164 108),(R (R Z5816 u43 43) u107 107),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3501,Z7056,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z499 12),(R Z4962 u91 91),(R (R Z7743 u28 28) u104 104),(R u12 Z499 12)⟩,⟨Z1485,(R (R (R Z5480 u43 43) u91 91) u107 107),Z1485,Z1485⟩,⟨(R u121 Z2551 121),Z6741,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3707,Z7185,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z736 71),Z5197,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1738,(R Z5595 u96 96),Z1738,Z1738⟩,⟨(R Z2873 u115 115),(R Z6847 u28 28),(R Z2873 u115 115),(R Z2873 u115 115)⟩,⟨Z3876,Z7332,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4371 u96 96),Z7495,(R u65 Z70 65)⟩,⟨Z1049,(R Z5325 u91 91),Z1049,Z1049⟩,⟨(R (R Z1972 u104 104) u110 110),Z5730,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3335,Z6965,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z336 7),Z4644,(R Z7626 u104 104),(R u7 Z336 7)⟩,⟨(R u84 Z1227 84),(R (R Z5418 u91 91) u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5859,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3550,Z7076,Z3550,Z3550⟩⟩,⟨⟨Z620,(R (R Z4993 u43 43) u107 107),(R (R Z7768 u28 28) u116 116),Z620⟩,⟨Z1560,(R Z5504 u91 91),Z1560,Z1560⟩,⟨(R u51 Z2619 51),Z6771,(R u51 Z2619 51),(R u51 Z2619 51)⟩,⟨Z3757,Z7221,Z3757,Z3757⟩⟩,⟨⟨Z799,(R Z5218 u91 91),Z799,Z799⟩,⟨Z1758,(R (R (R Z5621 u43 43) u96 96) u107 107),Z1758,Z1758⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z6867 u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩,⟨Z4076,Z7364,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4425 u96 96),(R Z7525 u28 28),(R u84 Z183 84)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5351 u96 96),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z5765,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3384,(R Z6994 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z387,Z4727,(R Z7671 u116 116),Z387⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5439 u91 91) u96 96),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2425,Z6325,Z2425,Z2425⟩,⟨Z3608,Z7119,Z3608,Z3608⟩⟩,⟨⟨Z652,Z5015,(R (R Z7789 u104 104) u116 116),Z652⟩,⟨(R Z1605 u91 91),Z5531,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2719,Z6793,Z2719,Z2719⟩,⟨Z3794,(R Z7263 u116 116),Z3794,Z3794⟩⟩,⟨⟨(R u65 Z851 65),(R Z5246 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z5650 u96 96),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R u121 Z2962 121),(R Z6891 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4200,Z7404,Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4272,(R Z7446 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z905 84),(R (R Z5279 u43 43) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1879,(R (R Z5679 u43 43) u107 107),Z1879,Z1879⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6922 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z288,Z4506,(R Z7578 u28 28),Z288⟩,⟨(R u7 Z1145 7),Z5375,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2115 121),(R (R Z5798 u43 43) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3455,Z7035,Z3455,Z3455⟩⟩,⟨⟨Z459,Z4948,(R Z7721 u116 116),Z459⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z5465 u91 91),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R u108 Z2487 108),Z6720,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3661,(R Z7156 u116 116),Z3661,Z3661⟩⟩,⟨⟨Z705,Z5041,(R Z7830 u116 116),Z705⟩,⟨(R u65 Z1704 65),Z5575,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u51 Z2831 51),(R Z6827 u116 116),(R u51 Z2831 51),(R u51 Z2831 51)⟩,⟨Z3854,Z7300,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4320 u91 91) u96 96),(R Z7472 u116 116),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),Z5310,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1921,Z5705,Z1921,Z1921⟩,⟨(R (R Z3261 u125 125) u128 128),Z6940,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4600 u43 43) u107 107),Z7604,(R u71 Z324 71)⟩,⟨Z1196,Z5397,Z1196,Z1196⟩,⟨(R (R Z2187 u110 110) u122 122),Z5826,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3519,Z7061,Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4967,(R Z7748 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5485 u91 91),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R Z2581 u54 54),(R Z6746 u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3713,(R Z7192 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z745 71),Z5201,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,(R Z5604 u96 96),Z1743,Z1743⟩,⟨(R Z2877 u115 115),(R Z6851 u104 104),(R Z2877 u115 115),(R Z2877 u115 115)⟩,⟨Z3880,(R Z7338 u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4387 u43 43) u107 107),Z7503,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1070,(R (R Z5331 u43 43) u107 107),Z1070,Z1070⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,⟨Z3351,Z6973,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),Z4664,Z7637,(R u7 Z340 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5422 u43 43) u91 91) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2334,Z5869,Z2334,Z2334⟩,⟨Z3568,Z7084,Z3568,Z3568⟩⟩,⟨⟨Z629,Z4998,Z7773,Z629⟩,⟨Z1566,(R Z5510 u96 96),Z1566,Z1566⟩,⟨(R u51 Z2632 51),(R Z6777 u116 116),(R u51 Z2632 51),(R u51 Z2632 51)⟩,⟨Z3762,Z7242,Z3762,Z3762⟩⟩,⟨⟨(R Z808 u96 96),Z5223,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1762,(R Z5625 u96 96),Z1762,Z1762⟩,⟨(R u57 Z2936 57),(R Z6872 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R (R Z4088 u43 43) u107 107),(R Z7372 u104 104),(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4435 u43 43) u96 96) u107 107),Z7536,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z5355,Z1105,Z1105⟩,⟨Z2031,Z5775,Z2031,Z2031⟩,⟨Z3390,(R (R Z6999 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z415 65),(R Z4924 u96 96),(R Z7676 u116 116),(R u65 Z415 65)⟩,⟨Z1316,(R Z5444 u91 91),Z1316,Z1316⟩,⟨Z2431,Z6425,Z2431,Z2431⟩,⟨Z3613,(R Z7128 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z663,Z5020,(R Z7796 u116 116),Z663⟩,⟨(R (R Z1630 u30 30) u64 64),Z5540,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6800,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3801,(R Z7270 u116 116),Z3801,Z3801⟩⟩,⟨⟨Z859,Z5252,Z859,Z859⟩,⟨Z1822,Z5655,Z1822,Z1822⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6895,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4220 u43 43) u107 107),(R Z7413 u28 28),(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34422 ok34422)
